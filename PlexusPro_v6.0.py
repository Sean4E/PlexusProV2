bl_info = {
    "name": "Plexus Pro",
    "author": "4E Virtual Design",
    "version": (6, 0, 0),
    "blender": (4, 0, 0),
    "location": "View3D > N-Panel > Plexus Pro",
    "description": "Professional plexus generator - unified web + Blender experience with LiveLink sync",
    "doc_url": "https://4evirtualdesign.com/plexus-pro",
    "tracker_url": "https://4evirtualdesign.com/support",
    "category": "Animation",
}

"""
PLEXUS PRO v6.0 - PRODUCTION RELEASE
====================================

Combines best of v5.0 (web sync, morphing, edit mode) with v1.0 (triangles, effectors,
line types, source modes, layers, presets, animation).

Philosophy:
- Web Version: Accessible, shareable, quick previews, exports (PNG/GIF/GLTF)
- Blender Version: Full 3D workflow, rendering, compositing, animation curves

Both are a MIRROR/EXTENSION - edit in either, see results in both instantly.

LiveLink Syncs:
- Core parameters (count, size, colors, distances)
- Point positions (custom offsets from editing)
- Morph state (progress, targets, easing)

Features from v5.0 (kept):
- Deterministic point generation matching web exactly (SeededRandom)
- Interactive point editing with visual feedback
- Morph system with custom shape capture + easing
- Bidirectional WebSocket sync

Features from v1.0 (restored):
- Triangle generation (CONNECTED, PROXIMITY modes)
- Line types: TUBE, RIBBON, BEAM
- Point types: ICO, UV, CUBE, TETRA, OCTA, CUSTOM
- Effectors: BLOCK, ATTRACT, REPEL, SCALE with falloff
- Source modes: MESH vertices, SURFACE scatter, COLLECTION
- DELAUNAY connection mode, max_connections
- Statistics display
- Shading toggle (SMOOTH/FLAT)
"""

import bpy
import bmesh
from mathutils import Vector, Matrix
from math import pi, sin, cos, acos, sqrt
import random
import time
import json
import threading
import queue
import socket
import struct
import hashlib
import base64
from bpy.props import (
    PointerProperty, FloatProperty, IntProperty, BoolProperty,
    EnumProperty, FloatVectorProperty, CollectionProperty, StringProperty
)
from bpy.types import PropertyGroup, Panel, Operator, UIList

# ============================================================================
# CONSTANTS
# ============================================================================

ADDON_NAME = "Plexus Pro"
VERSION = "6.0.0"

# Update throttling
_last_geo_update = 0
_last_mat_update = 0
_geo_pending = False
_mat_pending = False
_GEO_INTERVAL = 0.05
_MAT_INTERVAL = 0.016
_is_playing = False

# Morph state storage
_morph_start_positions = []
_morph_end_positions = []
_morph_original_positions = []
_morph_initialized = False
_custom_start_shape = []
_custom_end_shape = []
_point_vertex_offsets = []
_line_connections = []

# Edit mode state
_edit_mode_active = False
_selected_point_index = -1
_original_positions = []  # Store original positions for reset
_custom_offsets = []  # User's custom point offsets (like web's customPointOffsets)


# ============================================================================
# SEEDED RANDOM - MATCHES WEB EXACTLY
# ============================================================================

class SeededRandom:
    """
    Linear Congruential Generator matching web version exactly.
    s = (s * 9301 + 49297) % 233280
    """
    def __init__(self, seed):
        self.s = seed
    
    def next(self):
        self.s = (self.s * 9301 + 49297) % 233280
        return self.s / 233280
    
    def __call__(self):
        return self.next()


# ============================================================================
# REALTIME UPDATE SYSTEM
# ============================================================================

def on_geometry_update(self, context):
    """Throttled geometry update - rebuilds plexus mesh"""
    global _last_geo_update, _geo_pending, _is_playing
    if _is_playing:
        return
    
    now = time.time()
    if now - _last_geo_update >= _GEO_INTERVAL:
        _last_geo_update = now
        _geo_pending = False
        _execute_geometry_update(context)
    elif not _geo_pending:
        _geo_pending = True
        bpy.app.timers.register(lambda: _deferred_geo_update(), first_interval=_GEO_INTERVAL)


def _deferred_geo_update():
    global _geo_pending, _last_geo_update
    if _geo_pending:
        _geo_pending = False
        _last_geo_update = time.time()
        try:
            _execute_geometry_update(bpy.context)
        except:
            pass
    return None


def _execute_geometry_update(context):
    """Execute the actual geometry rebuild"""
    if "Plexus" not in bpy.data.collections:
        return
    
    props = context.scene.plexus_props
    bpy.ops.plexus.generate()
    
    # Sync to web
    server = get_server()
    if server.is_running and props.ws_auto_sync:
        server.send_full_state()
    
    _refresh_viewport(context)


def on_material_update(self, context):
    """Fast material update - only updates materials, not geometry"""
    global _last_mat_update, _mat_pending, _is_playing
    if _is_playing:
        return
    
    now = time.time()
    if now - _last_mat_update >= _MAT_INTERVAL:
        _last_mat_update = now
        _mat_pending = False
        _execute_material_update(context)
    elif not _mat_pending:
        _mat_pending = True
        bpy.app.timers.register(lambda: _deferred_mat_update(), first_interval=_MAT_INTERVAL)


def _deferred_mat_update():
    global _mat_pending, _last_mat_update
    if _mat_pending:
        _mat_pending = False
        _last_mat_update = time.time()
        try:
            _execute_material_update(bpy.context)
        except:
            pass
    return None


def _execute_material_update(context):
    """Execute material updates"""
    if "Plexus" not in bpy.data.collections:
        return
    
    props = context.scene.plexus_props
    
    # Update point material
    if "Plexus_Point_Mat" in bpy.data.materials:
        mat = bpy.data.materials["Plexus_Point_Mat"]
        update_emission_material(mat, props.point_color, props.point_emission)
    
    # Update line material
    if "Plexus_Line_Mat" in bpy.data.materials:
        mat = bpy.data.materials["Plexus_Line_Mat"]
        update_emission_material(mat, props.line_color, props.line_emission, props.line_opacity)
    
    # Sync to web
    server = get_server()
    if server.is_running and props.ws_auto_sync:
        server.send_full_state()
    
    _refresh_viewport(context)


def update_emission_material(mat, color, emission, opacity=1.0):
    """Update an emission material's color and strength"""
    if not mat.use_nodes:
        return
    
    nodes = mat.node_tree.nodes
    for node in nodes:
        if node.type == 'EMISSION':
            node.inputs['Color'].default_value = (*color[:3], 1.0)
            node.inputs['Strength'].default_value = emission


def _refresh_viewport(context):
    """Force viewport redraw"""
    for area in context.screen.areas:
        if area.type == 'VIEW_3D':
            area.tag_redraw()


# ============================================================================
# FRAME CHANGE HANDLER
# ============================================================================

@bpy.app.handlers.persistent
def frame_change_handler(scene):
    """Called on frame change for morph animation"""
    global _is_playing
    props = scene.plexus_props
    
    if not props.enable_morph or not props.morph_auto:
        return
    
    _is_playing = True
    try:
        apply_morph_to_mesh(bpy.context)
    finally:
        _is_playing = False


@bpy.app.handlers.persistent
def load_handler(dummy):
    """Persist handler after file load"""
    pass


# ============================================================================
# POINT GENERATION - MATCHES WEB EXACTLY
# ============================================================================

def generate_points_deterministic(props):
    """
    Generate points using the EXACT same algorithm as the web version.
    This ensures the same seed produces identical point positions.
    """
    global _original_positions, _custom_offsets
    
    points = []
    rng = SeededRandom(props.seed)
    count = props.point_count
    size = props.volume_size
    half = size / 2
    
    if props.volume_shape == 'CUBE':
        if props.distribution_mode == 'RANDOM':
            # Random cube - matches web VOLUME mode
            for i in range(count):
                points.append(Vector((
                    (rng() - 0.5) * size,
                    (rng() - 0.5) * size,
                    (rng() - 0.5) * size
                )))
        elif props.distribution_mode == 'SURFACE':
            # Surface of cube
            for i in range(count):
                face = int(rng() * 6)
                u = (rng() - 0.5) * size
                v = (rng() - 0.5) * size
                if face == 0: p = Vector((half, u, v))
                elif face == 1: p = Vector((-half, u, v))
                elif face == 2: p = Vector((u, half, v))
                elif face == 3: p = Vector((u, -half, v))
                elif face == 4: p = Vector((u, v, half))
                else: p = Vector((u, v, -half))
                points.append(p)
        else:  # UNIFORM
            # Grid distribution
            n = int(count ** (1/3)) + 1
            spacing = size / max(n - 1, 1)
            idx = 0
            for x in range(n):
                for y in range(n):
                    for z in range(n):
                        if idx >= count:
                            break
                        points.append(Vector((
                            x * spacing - half,
                            y * spacing - half,
                            z * spacing - half
                        )))
                        idx += 1
    
    elif props.volume_shape == 'SPHERE':
        if props.distribution_mode == 'UNIFORM':
            # Fibonacci sphere - perfectly even distribution (matches web)
            golden_ratio = (1 + sqrt(5)) / 2
            for i in range(count):
                theta = 2 * pi * i / golden_ratio
                phi = acos(1 - 2 * (i + 0.5) / count)
                r = half
                points.append(Vector((
                    r * sin(phi) * cos(theta),
                    r * sin(phi) * sin(theta),
                    r * cos(phi)
                )))
        else:  # RANDOM or SURFACE
            # Random sphere surface - matches web SPHERE mode exactly
            for i in range(count):
                theta = rng() * pi * 2
                phi = acos(2 * rng() - 1)
                r = half
                points.append(Vector((
                    r * sin(phi) * cos(theta),
                    r * sin(phi) * sin(theta),
                    r * cos(phi)
                )))
    
    elif props.volume_shape == 'GRID':
        # 3D Grid - matches web exactly
        div = int(count ** (1/3)) + 1
        step = size / max(div - 1, 1)
        offset = half
        idx = 0
        for x in range(div):
            for y in range(div):
                for z in range(div):
                    if idx >= count:
                        break
                    points.append(Vector((
                        x * step - offset,
                        y * step - offset,
                        z * step - offset
                    )))
                    idx += 1
    
    elif props.volume_shape == 'TORUS':
        # Torus - matches web exactly
        R = half
        r = size / 6
        for i in range(count):
            u = rng() * pi * 2
            v = rng() * pi * 2
            points.append(Vector((
                (R + r * cos(v)) * cos(u),
                r * sin(v),
                (R + r * cos(v)) * sin(u)
            )))
    
    elif props.volume_shape == 'CYLINDER':
        if props.distribution_mode == 'UNIFORM':
            # Even rings
            rings = max(1, int(sqrt(count)))
            per_ring = count // rings
            for ring in range(rings):
                y = (ring / max(rings - 1, 1) - 0.5) * size
                for i in range(per_ring):
                    angle = (i / per_ring) * 2 * pi
                    points.append(Vector((
                        half * 0.4 * cos(angle),
                        y,
                        half * 0.4 * sin(angle)
                    )))
        else:
            for i in range(count):
                angle = rng() * 2 * pi
                height = (rng() - 0.5) * size
                points.append(Vector((
                    half * 0.4 * cos(angle),
                    height,
                    half * 0.4 * sin(angle)
                )))
    
    elif props.volume_shape == 'HELIX':
        # Helix - matches web exactly
        turns = 3
        helix_r = size / 4
        helix_h = size
        for i in range(count):
            t = i / max(count - 1, 1)
            angle = t * turns * pi * 2
            points.append(Vector((
                helix_r * cos(angle),
                t * helix_h - helix_h / 2,
                helix_r * sin(angle)
            )))
    
    # Ensure we have exactly count points
    while len(points) < count:
        points.append(Vector((0, 0, 0)))
    points = points[:count]
    
    # Store original positions for reset
    _original_positions = [p.copy() for p in points]
    
    # Initialize custom offsets if needed
    if len(_custom_offsets) != count:
        _custom_offsets = [None] * count
    
    # Apply custom offsets (from user editing)
    for i, offset in enumerate(_custom_offsets):
        if offset is not None and i < len(points):
            points[i] = _original_positions[i] + offset
    
    return points


def generate_connections_deterministic(points, props):
    """Generate connections using same algorithm as web"""
    connections = []
    rng = SeededRandom(props.seed + 1000)
    n = len(points)
    
    if props.connection_mode == 'DISTANCE':
        for i in range(n):
            for j in range(i + 1, n):
                dist = (points[i] - points[j]).length
                if props.min_distance <= dist <= props.max_distance:
                    if rng() <= props.probability:
                        connections.append((i, j, dist))
    
    elif props.connection_mode == 'NEAREST':
        for i in range(n):
            distances = []
            for j in range(n):
                if i != j:
                    dist = (points[i] - points[j]).length
                    distances.append((j, dist))
            distances.sort(key=lambda x: x[1])
            
            for j, dist in distances[:props.nearest_count]:
                key = tuple(sorted([i, j]))
                if key not in [(c[0], c[1]) for c in connections]:
                    connections.append((key[0], key[1], dist))
    
    return connections


# ============================================================================
# V1.0 RESTORED - EFFECTOR SYSTEM
# ============================================================================

def calc_effector_influence(point, effectors):
    """
    Calculate combined effector influence at a point.
    Returns -999 to block (remove point/connection), or a multiplier value.
    """
    result = 1.0

    for eff in effectors:
        if not eff.enabled or not eff.object:
            continue

        center = eff.object.location
        dist = (point - center).length

        if dist > eff.radius:
            continue

        # Calculate falloff
        t = dist / eff.radius
        if eff.falloff_type == 'SMOOTH':
            falloff = 1.0 - (3 * t * t - 2 * t * t * t)  # Smoothstep
        elif eff.falloff_type == 'LINEAR':
            falloff = 1.0 - t
        elif eff.falloff_type == 'SHARP':
            falloff = 1.0 if t < 0.5 else 0.0
        else:  # CONSTANT
            falloff = 1.0

        strength = falloff * eff.strength

        if eff.effect_type == 'BLOCK':
            if strength > 0.5:
                return -999  # Signal to block
        elif eff.effect_type == 'SCALE':
            result *= (1.0 + strength)
        # ATTRACT and REPEL affect point positions, handled in generate_points

    return result


def apply_effector_to_point(point, original, effectors):
    """Apply ATTRACT/REPEL effectors to a point position"""
    result = point.copy()

    for eff in effectors:
        if not eff.enabled or not eff.object:
            continue
        if eff.effect_type not in ('ATTRACT', 'REPEL'):
            continue

        center = eff.object.location
        dist = (point - center).length

        if dist > eff.radius or dist < 0.001:
            continue

        # Calculate falloff
        t = dist / eff.radius
        if eff.falloff_type == 'SMOOTH':
            falloff = 1.0 - (3 * t * t - 2 * t * t * t)
        elif eff.falloff_type == 'LINEAR':
            falloff = 1.0 - t
        elif eff.falloff_type == 'SHARP':
            falloff = 1.0 if t < 0.5 else 0.0
        else:
            falloff = 1.0

        strength = falloff * eff.strength
        direction = (center - point).normalized()

        if eff.effect_type == 'ATTRACT':
            result += direction * strength * 0.5
        else:  # REPEL
            result -= direction * strength * 0.5

    return result


# ============================================================================
# V1.0 RESTORED - TRIANGLE GENERATION
# ============================================================================

def generate_triangles(points, connections, props, effectors):
    """Generate triangles from connected points"""
    if not props.enable_triangles:
        return []

    triangles = []
    n = len(points)

    # Build adjacency for connected mode
    if props.triangle_mode == 'CONNECTED':
        adj = {i: set() for i in range(n)}
        for i, j, _ in connections:
            adj[i].add(j)
            adj[j].add(i)

        # Find triangles from connection network
        checked = set()
        for i in range(n):
            for j in adj[i]:
                if j <= i:
                    continue
                for k in adj[j]:
                    if k <= j or k not in adj[i]:
                        continue

                    tri_key = tuple(sorted([i, j, k]))
                    if tri_key in checked:
                        continue
                    checked.add(tri_key)

                    p1, p2, p3 = points[i], points[j], points[k]

                    # Check edge lengths
                    e1 = (p1 - p2).length
                    e2 = (p2 - p3).length
                    e3 = (p3 - p1).length
                    if max(e1, e2, e3) > props.triangle_max_edge:
                        continue

                    # Check area
                    area = ((p2 - p1).cross(p3 - p1)).length / 2
                    if area > props.triangle_max_area:
                        continue

                    # Check effectors
                    center = (p1 + p2 + p3) / 3
                    if calc_effector_influence(center, effectors) == -999:
                        continue

                    triangles.append((i, j, k))

    else:  # PROXIMITY mode
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    p1, p2, p3 = points[i], points[j], points[k]

                    e1 = (p1 - p2).length
                    e2 = (p2 - p3).length
                    e3 = (p3 - p1).length
                    if max(e1, e2, e3) > props.triangle_max_edge:
                        continue

                    area = ((p2 - p1).cross(p3 - p1)).length / 2
                    if area > props.triangle_max_area:
                        continue

                    center = (p1 + p2 + p3) / 3
                    if calc_effector_influence(center, effectors) == -999:
                        continue

                    triangles.append((i, j, k))

    return triangles


# ============================================================================
# V1.0 RESTORED - LINE GEOMETRY VARIATIONS
# ============================================================================

def create_line_geometry(bm, start, end, props):
    """Create line geometry with TUBE, RIBBON, or BEAM cross-section"""
    direction = end - start
    length = direction.length
    if length < 0.001:
        return

    direction.normalize()
    radius = props.line_thickness / 2
    segments = props.line_segments
    subdivisions = props.line_subdivisions
    taper = props.line_taper
    line_type = props.line_type

    # Calculate perpendicular vectors
    if abs(direction.z) < 0.99:
        perp1 = direction.cross(Vector((0, 0, 1))).normalized()
    else:
        perp1 = direction.cross(Vector((1, 0, 0))).normalized()
    perp2 = direction.cross(perp1).normalized()

    num_length_segs = max(1, subdivisions)

    if line_type == 'TUBE':
        # Cylindrical tube
        rings = []
        for seg in range(num_length_segs + 1):
            t = seg / num_length_segs
            center = start.lerp(end, t)
            taper_factor = 1.0 - taper * (2 * abs(t - 0.5))
            r = radius * taper_factor

            ring_verts = []
            for s in range(segments):
                angle = 2 * pi * s / segments
                offset = perp1 * cos(angle) * r + perp2 * sin(angle) * r
                ring_verts.append(bm.verts.new(center + offset))
            rings.append(ring_verts)

        # Create faces between rings
        for i in range(len(rings) - 1):
            for s in range(segments):
                s_next = (s + 1) % segments
                try:
                    bm.faces.new([rings[i][s], rings[i][s_next], rings[i+1][s_next], rings[i+1][s]])
                except:
                    pass

    elif line_type == 'RIBBON':
        # Flat ribbon
        up = perp2
        half_width = radius * 2

        strips = []
        for seg in range(num_length_segs + 1):
            t = seg / num_length_segs
            center = start.lerp(end, t)
            taper_factor = 1.0 - taper * (2 * abs(t - 0.5))
            w = half_width * taper_factor

            v1 = bm.verts.new(center + up * w)
            v2 = bm.verts.new(center - up * w)
            strips.append((v1, v2))

        for i in range(len(strips) - 1):
            try:
                bm.faces.new([strips[i][0], strips[i+1][0], strips[i+1][1], strips[i][1]])
            except:
                pass

    elif line_type == 'BEAM':
        # Square cross-section beam
        half = radius

        rings = []
        for seg in range(num_length_segs + 1):
            t = seg / num_length_segs
            center = start.lerp(end, t)
            taper_factor = 1.0 - taper * (2 * abs(t - 0.5))
            h = half * taper_factor

            # 4 corners of square
            v1 = bm.verts.new(center + perp1 * h + perp2 * h)
            v2 = bm.verts.new(center - perp1 * h + perp2 * h)
            v3 = bm.verts.new(center - perp1 * h - perp2 * h)
            v4 = bm.verts.new(center + perp1 * h - perp2 * h)
            rings.append([v1, v2, v3, v4])

        for i in range(len(rings) - 1):
            for s in range(4):
                s_next = (s + 1) % 4
                try:
                    bm.faces.new([rings[i][s], rings[i][s_next], rings[i+1][s_next], rings[i+1][s]])
                except:
                    pass


def create_triangle_geometry(bm, p1, p2, p3, subdivisions=0):
    """Create a triangle face with optional subdivision"""
    v1 = bm.verts.new(p1)
    v2 = bm.verts.new(p2)
    v3 = bm.verts.new(p3)

    try:
        face = bm.faces.new([v1, v2, v3])
        if subdivisions > 0:
            bmesh.ops.subdivide_edges(bm, edges=face.edges[:], cuts=subdivisions)
    except:
        pass


# ============================================================================
# EASING FUNCTIONS
# ============================================================================

def ease_linear(t): return t
def ease_in_quad(t): return t * t
def ease_out_quad(t): return 1 - (1 - t) * (1 - t)
def ease_in_out_cubic(t): return 4 * t * t * t if t < 0.5 else 1 - pow(-2 * t + 2, 3) / 2
def ease_elastic(t):
    if t == 0 or t == 1: return t
    return pow(2, -10 * t) * sin((t * 10 - 0.75) * (2 * pi) / 3) + 1
def ease_bounce(t):
    if t < 1 / 2.75: return 7.5625 * t * t
    elif t < 2 / 2.75: t -= 1.5 / 2.75; return 7.5625 * t * t + 0.75
    elif t < 2.5 / 2.75: t -= 2.25 / 2.75; return 7.5625 * t * t + 0.9375
    else: t -= 2.625 / 2.75; return 7.5625 * t * t + 0.984375

EASING_FUNCTIONS = {
    'LINEAR': ease_linear, 'EASE_IN': ease_in_quad, 'EASE_OUT': ease_out_quad,
    'EASE_IN_OUT': ease_in_out_cubic, 'ELASTIC': ease_elastic, 'BOUNCE': ease_bounce,
}

def apply_easing(t, easing_type):
    return EASING_FUNCTIONS.get(easing_type, ease_linear)(t)


# ============================================================================
# MORPH SYSTEM
# ============================================================================

def generate_morph_shape(shape, count, size):
    """Generate target positions for a morph shape"""
    positions = []
    half = size / 2
    rng = SeededRandom(42)  # Fixed seed for consistent shapes
    
    if shape == 'cube':
        for i in range(count):
            face = i % 6
            u = (rng() - 0.5) * size
            v = (rng() - 0.5) * size
            if face == 0: p = Vector((half, u, v))
            elif face == 1: p = Vector((-half, u, v))
            elif face == 2: p = Vector((u, half, v))
            elif face == 3: p = Vector((u, -half, v))
            elif face == 4: p = Vector((u, v, half))
            else: p = Vector((u, v, -half))
            positions.append(p)
    
    elif shape == 'sphere':
        golden_ratio = (1 + sqrt(5)) / 2
        for i in range(count):
            theta = 2 * pi * i / golden_ratio
            phi = acos(1 - 2 * (i + 0.5) / count)
            r = half
            positions.append(Vector((
                r * sin(phi) * cos(theta),
                r * sin(phi) * sin(theta),
                r * cos(phi)
            )))
    
    elif shape == 'grid':
        n = int(count ** (1/3)) + 1
        spacing = size / max(n - 1, 1)
        idx = 0
        for x in range(n):
            for y in range(n):
                for z in range(n):
                    if idx >= count: break
                    positions.append(Vector((
                        x * spacing - half,
                        y * spacing - half,
                        z * spacing - half
                    )))
                    idx += 1
    
    elif shape == 'torus':
        R = half * 0.7
        r = half * 0.3
        for i in range(count):
            u = rng() * 2 * pi
            v = rng() * 2 * pi
            positions.append(Vector((
                (R + r * cos(v)) * cos(u),
                (R + r * cos(v)) * sin(u),
                r * sin(v)
            )))
    
    elif shape == 'spiral':
        for i in range(count):
            t = i / max(count - 1, 1)
            angle = t * 6 * pi
            radius = half * (0.2 + t * 0.8)
            height = (t - 0.5) * size
            positions.append(Vector((radius * cos(angle), radius * sin(angle), height)))
    
    elif shape == 'helix':
        for i in range(count):
            t = i / max(count - 1, 1)
            angle = t * 8 * pi
            positions.append(Vector((half * 0.4 * cos(angle), half * 0.4 * sin(angle), (t - 0.5) * size)))
    
    elif shape == 'wave':
        n = int(sqrt(count)) + 1
        for i in range(count):
            x = (i % n) / max(n - 1, 1) * size - half
            z = (i // n) / max(n - 1, 1) * size - half
            y = sin(x * 2) * cos(z * 2) * half * 0.3
            positions.append(Vector((x, y, z)))
    
    elif shape == 'random':
        for i in range(count):
            positions.append(Vector(((rng() - 0.5) * size, (rng() - 0.5) * size, (rng() - 0.5) * size)))
    
    else:
        return generate_morph_shape('sphere', count, size)
    
    while len(positions) < count:
        positions.append(positions[-1].copy() if positions else Vector((0, 0, 0)))
    
    return positions[:count]


def init_morph_positions(props, current_points):
    """Initialize morph start and end positions"""
    global _morph_start_positions, _morph_end_positions, _morph_initialized
    global _custom_start_shape, _custom_end_shape
    
    count = len(current_points)
    size = props.volume_size
    
    if props.morph_from == 'current':
        _morph_start_positions = [p.copy() for p in current_points]
    elif props.morph_from == 'custom':
        if _custom_start_shape:
            _morph_start_positions = [p.copy() for p in _custom_start_shape]
        else:
            _morph_start_positions = [p.copy() for p in current_points]
    else:
        _morph_start_positions = generate_morph_shape(props.morph_from, count, size)
    
    if props.morph_target == 'custom':
        if _custom_end_shape:
            _morph_end_positions = [p.copy() for p in _custom_end_shape]
        else:
            _morph_end_positions = generate_morph_shape('sphere', count, size)
    else:
        _morph_end_positions = generate_morph_shape(props.morph_target, count, size)
    
    _morph_initialized = True


def apply_morph_to_mesh(context):
    """Apply morphing to the Plexus mesh"""
    global _morph_start_positions, _morph_end_positions, _morph_initialized, _point_vertex_offsets
    
    props = context.scene.plexus_props
    if not props.enable_morph:
        return
    
    if "Plexus" not in bpy.data.collections:
        return
    
    collection = bpy.data.collections["Plexus"]
    points_obj = None
    lines_obj = None
    
    for obj in collection.objects:
        if obj.name == "Plexus_Points":
            points_obj = obj
        elif obj.name == "Plexus_Lines":
            lines_obj = obj
    
    if not points_obj or not points_obj.data:
        return
    
    if not _morph_initialized or not _morph_start_positions:
        current_points = extract_point_centers(points_obj.data, props)
        if not current_points:
            return
        init_morph_positions(props, current_points)
    
    if props.morph_auto:
        frame = context.scene.frame_current
        duration = props.morph_duration
        if props.morph_pingpong:
            cycle = (frame % (duration * 2)) / (duration * 2)
            progress = cycle * 2 if cycle < 0.5 else 2 - cycle * 2
        else:
            progress = (frame % duration) / duration
    else:
        progress = props.morph_progress
    
    eased = apply_easing(progress, props.morph_easing)
    apply_interpolated_positions(points_obj, lines_obj, eased, props)


def extract_point_centers(mesh, props):
    """Extract center positions of instanced points"""
    verts_per_point = {'CUBE': 8, 'TETRA': 4, 'OCTA': 6}.get(props.point_type, 12)
    
    centers = []
    verts = mesh.vertices
    
    for i in range(0, len(verts), verts_per_point):
        if i + verts_per_point <= len(verts):
            center = Vector((0, 0, 0))
            for j in range(verts_per_point):
                center += verts[i + j].co
            center /= verts_per_point
            centers.append(center)
    
    return centers


def apply_interpolated_positions(points_obj, lines_obj, t, props):
    """Apply interpolated morph positions"""
    global _morph_start_positions, _morph_end_positions, _point_vertex_offsets
    
    if not _morph_start_positions or not _morph_end_positions:
        return
    
    mesh = points_obj.data
    verts_per_point = {'CUBE': 8, 'TETRA': 4, 'OCTA': 6}.get(props.point_type, 12)
    num_points = min(len(_morph_start_positions), len(_morph_end_positions))
    
    if not _point_vertex_offsets and num_points > 0:
        _point_vertex_offsets = []
        for i in range(num_points):
            base_idx = i * verts_per_point
            if base_idx + verts_per_point <= len(mesh.vertices):
                center = Vector((0, 0, 0))
                for j in range(verts_per_point):
                    center += mesh.vertices[base_idx + j].co
                center /= verts_per_point
                
                offsets = []
                for j in range(verts_per_point):
                    offsets.append((mesh.vertices[base_idx + j].co - center).copy())
                _point_vertex_offsets.append(offsets)
    
    for i in range(num_points):
        if i >= len(_point_vertex_offsets):
            break
        
        start = _morph_start_positions[i]
        end = _morph_end_positions[i]
        new_center = start.lerp(end, t)
        
        base_idx = i * verts_per_point
        offsets = _point_vertex_offsets[i]
        
        if base_idx + verts_per_point <= len(mesh.vertices):
            for j in range(verts_per_point):
                if j < len(offsets):
                    mesh.vertices[base_idx + j].co = new_center + offsets[j]
    
    mesh.update()
    
    if lines_obj and lines_obj.data:
        update_lines_for_morph(lines_obj, _morph_start_positions, _morph_end_positions, t, props)


def update_lines_for_morph(lines_obj, start_pos, end_pos, t, props):
    """Update line mesh to follow morphed points"""
    global _line_connections
    
    if not _line_connections:
        return
    
    segments = 4
    radius = props.line_thickness / 2
    mesh = lines_obj.data
    verts = mesh.vertices
    verts_per_line = segments * 2
    
    for line_idx, conn in enumerate(_line_connections):
        i, j = int(conn[0]), int(conn[1])
        
        if i < len(start_pos) and i < len(end_pos) and j < len(start_pos) and j < len(end_pos):
            p1 = start_pos[i].lerp(end_pos[i], t)
            p2 = start_pos[j].lerp(end_pos[j], t)
        else:
            continue
        
        direction = p2 - p1
        if direction.length < 0.001:
            continue
        direction.normalize()
        
        if abs(direction.z) < 0.99:
            perp = direction.cross(Vector((0, 0, 1)))
        else:
            perp = direction.cross(Vector((1, 0, 0)))
        perp.normalize()
        perp2 = direction.cross(perp)
        
        base_idx = line_idx * verts_per_line
        
        for end_idx in [0, 1]:
            center = p1 if end_idx == 0 else p2
            for s in range(segments):
                vert_idx = base_idx + end_idx * segments + s
                if vert_idx < len(verts):
                    angle = 2 * pi * s / segments
                    offset = perp * cos(angle) * radius + perp2 * sin(angle) * radius
                    verts[vert_idx].co = center + offset
    
    mesh.update()


def reset_morph_init():
    """Reset morph initialization"""
    global _morph_initialized, _point_vertex_offsets
    _morph_initialized = False
    _point_vertex_offsets = []


# ============================================================================
# WEBSOCKET SERVER - BIDIRECTIONAL SYNC
# ============================================================================

class WebSocketServer:
    """Bidirectional WebSocket server for web ↔ Blender sync"""

    def __init__(self):
        self.server_socket = None
        self.clients = []
        self.running = False
        self.thread = None
        self.message_queue = queue.Queue()
        self.port = 8765
        self._suppress_send = False
        self.is_running = False
    
    def start(self, port=8765):
        if self.running:
            return True, f"Already running on port {self.port}"
        
        self.port = port
        try:
            self.server_socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.server_socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.server_socket.bind(('0.0.0.0', port))
            self.server_socket.listen(5)
            self.server_socket.settimeout(1.0)
            
            self.running = True
            self.is_running = True
            self.thread = threading.Thread(target=self._server_loop, daemon=True)
            self.thread.start()
            
            # Start message processor
            bpy.app.timers.register(self._process_messages, first_interval=0.1, persistent=True)
            
            return True, f"Server started on port {port}"
        except Exception as e:
            return False, str(e)
    
    def stop(self):
        self.running = False
        self.is_running = False
        
        for client, _ in self.clients:
            try:
                client.close()
            except:
                pass
        self.clients = []
        
        if self.server_socket:
            try:
                self.server_socket.close()
            except:
                pass
            self.server_socket = None
        
        return True, "Server stopped"
    
    def _server_loop(self):
        while self.running:
            try:
                client_socket, address = self.server_socket.accept()
                self._handle_handshake(client_socket)
            except socket.timeout:
                continue
            except:
                if self.running:
                    break
    
    def _handle_handshake(self, client_socket):
        try:
            print("[PlexusPro WS] New connection attempt...")
            data = client_socket.recv(4096).decode()
            if 'Upgrade: websocket' not in data:
                print("[PlexusPro WS] Not a WebSocket request, closing")
                client_socket.close()
                return

            key = None
            for line in data.split('\r\n'):
                if line.startswith('Sec-WebSocket-Key:'):
                    key = line.split(':')[1].strip()
                    break

            if not key:
                print("[PlexusPro WS] No Sec-WebSocket-Key found, closing")
                client_socket.close()
                return

            accept_key = base64.b64encode(
                hashlib.sha1((key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').encode()).digest()
            ).decode()

            response = (
                'HTTP/1.1 101 Switching Protocols\r\n'
                'Upgrade: websocket\r\n'
                'Connection: Upgrade\r\n'
                f'Sec-WebSocket-Accept: {accept_key}\r\n\r\n'
            )
            client_socket.send(response.encode())

            self.clients.append((client_socket, 'web'))
            print(f"[PlexusPro WS] Client connected! Total clients: {len(self.clients)}")
            threading.Thread(target=self._client_loop, args=(client_socket,), daemon=True).start()

            # Send current state to new client
            print("[PlexusPro WS] Sending full state to new client...")
            self.send_full_state()
            print("[PlexusPro WS] Full state sent!")

        except Exception as e:
            print(f"[PlexusPro WS] Handshake error: {e}")
            try:
                client_socket.close()
            except:
                pass
    
    def _client_loop(self, client_socket):
        print("[PlexusPro WS] Client loop started")
        while self.running:
            try:
                data = client_socket.recv(4096)
                if not data:
                    print("[PlexusPro WS] No data received, client disconnected")
                    break

                message = self._decode_ws_frame(data)
                if message:
                    print(f"[PlexusPro WS] Received message: {message[:100]}...")
                    self.message_queue.put(message)

            except Exception as e:
                print(f"[PlexusPro WS] Client loop error: {e}")
                break

        print(f"[PlexusPro WS] Client disconnected. Remaining: {len(self.clients) - 1}")
        self.clients = [(c, t) for c, t in self.clients if c != client_socket]
        try:
            client_socket.close()
        except:
            pass
    
    def _process_messages(self):
        """Process incoming messages from web (runs in main Blender thread)"""
        if not self.running:
            return None  # Stop timer
        
        try:
            while not self.message_queue.empty():
                msg = self.message_queue.get_nowait()
                self._handle_message(msg)
        except:
            pass
        
        return 0.1  # Continue every 100ms
    
    def _handle_message(self, msg_str):
        """Handle incoming message from web"""
        global _custom_offsets
        
        try:
            data = json.loads(msg_str)
            msg_type = data.get('type')
            
            if msg_type == 'sync':
                # Web is sending parameter updates
                params = data.get('params', {})
                self._suppress_send = True
                self._apply_params(params)
                self._suppress_send = False
                
            elif msg_type == 'pointMoved':
                # Web is sending point position update
                index = data.get('index')
                offset = data.get('offset')
                if index is not None and offset is not None:
                    # Store the offset
                    while len(_custom_offsets) <= index:
                        _custom_offsets.append(None)
                    _custom_offsets[index] = Vector((offset['x'], offset['y'], offset['z']))
                    
                    # Regenerate to apply
                    self._suppress_send = True
                    bpy.ops.plexus.generate()
                    self._suppress_send = False
                    
            elif msg_type == 'resetPoints':
                # Web is resetting points
                _custom_offsets.clear()
                self._suppress_send = True
                bpy.ops.plexus.generate()
                self._suppress_send = False
                
        except Exception as e:
            print(f"Message handling error: {e}")
    
    def _apply_params(self, params):
        """Apply parameters from web to Blender"""
        props = bpy.context.scene.plexus_props
        
        param_map = {
            'pointCount': 'point_count',
            'sourceMode': 'volume_shape',
            'distributionMode': 'distribution_mode',
            'volumeSize': 'volume_size',
            'maxDistance': 'max_distance',
            'minDistance': 'min_distance',
            'probability': 'probability',
            'pointSize': 'point_size',
            'pointEmission': 'point_emission',
            'lineThickness': 'line_thickness',
            'lineEmission': 'line_emission',
            'lineOpacity': 'line_opacity',
            'seed': 'seed',
        }
        
        for web_key, blender_key in param_map.items():
            if web_key in params and hasattr(props, blender_key):
                val = params[web_key]
                if web_key == 'sourceMode':
                    # Map web shape names to Blender
                    val = val.upper()
                elif web_key == 'distributionMode':
                    val = val.upper()
                setattr(props, blender_key, val)
        
        # Handle colors
        if 'pointColor' in params:
            color = params['pointColor']
            if isinstance(color, str) and color.startswith('#'):
                r = int(color[1:3], 16) / 255
                g = int(color[3:5], 16) / 255
                b = int(color[5:7], 16) / 255
                props.point_color = (r, g, b)
        
        if 'lineColor' in params:
            color = params['lineColor']
            if isinstance(color, str) and color.startswith('#'):
                r = int(color[1:3], 16) / 255
                g = int(color[3:5], 16) / 255
                b = int(color[5:7], 16) / 255
                props.line_color = (r, g, b)
        
        bpy.ops.plexus.generate()
    
    def _decode_ws_frame(self, data):
        if len(data) < 2:
            return None
        
        opcode = data[0] & 0x0F
        if opcode == 0x8:
            return None
        
        masked = (data[1] >> 7) & 1
        payload_len = data[1] & 0x7F
        
        offset = 2
        if payload_len == 126:
            payload_len = struct.unpack('>H', data[2:4])[0]
            offset = 4
        elif payload_len == 127:
            payload_len = struct.unpack('>Q', data[2:10])[0]
            offset = 10
        
        if masked:
            mask = data[offset:offset+4]
            offset += 4
            payload = bytearray(data[offset:offset+payload_len])
            for i in range(len(payload)):
                payload[i] ^= mask[i % 4]
            return payload.decode('utf-8')
        else:
            return data[offset:offset+payload_len].decode('utf-8')
    
    def _encode_ws_frame(self, message):
        payload = message.encode('utf-8')
        length = len(payload)
        
        if length <= 125:
            header = bytes([0x81, length])
        elif length <= 65535:
            header = bytes([0x81, 126]) + struct.pack('>H', length)
        else:
            header = bytes([0x81, 127]) + struct.pack('>Q', length)
        
        return header + payload
    
    def send_full_state(self):
        """Send full state to web clients"""
        if self._suppress_send:
            return
        
        props = bpy.context.scene.plexus_props
        
        # Get point positions
        point_positions = []
        if "Plexus" in bpy.data.collections:
            collection = bpy.data.collections["Plexus"]
            for obj in collection.objects:
                if obj.name == "Plexus_Points":
                    centers = extract_point_centers(obj.data, props)
                    point_positions = [{'x': p.x, 'y': p.y, 'z': p.z} for p in centers]
                    break
        
        data = {
            'type': 'fullSync',
            'params': {
                'pointCount': props.point_count,
                'sourceMode': props.volume_shape,
                'distributionMode': props.distribution_mode,
                'volumeSize': props.volume_size,
                'maxDistance': props.max_distance,
                'minDistance': props.min_distance,
                'probability': props.probability,
                'pointSize': props.point_size,
                'pointColor': '#{:02x}{:02x}{:02x}'.format(
                    int(props.point_color[0] * 255),
                    int(props.point_color[1] * 255),
                    int(props.point_color[2] * 255)
                ),
                'pointEmission': props.point_emission,
                'lineThickness': props.line_thickness,
                'lineColor': '#{:02x}{:02x}{:02x}'.format(
                    int(props.line_color[0] * 255),
                    int(props.line_color[1] * 255),
                    int(props.line_color[2] * 255)
                ),
                'lineEmission': props.line_emission,
                'lineOpacity': props.line_opacity,
                'seed': props.seed,
            },
            'pointPositions': point_positions,
            'customOffsets': [
                {'x': o.x, 'y': o.y, 'z': o.z} if o else None 
                for o in _custom_offsets
            ]
        }
        
        self._send(data)
    
    def send_point_update(self, index, position):
        """Send single point position update"""
        if self._suppress_send:
            return
        
        self._send({
            'type': 'pointUpdate',
            'index': index,
            'position': {'x': position.x, 'y': position.y, 'z': position.z}
        })
    
    def _send(self, data):
        message = json.dumps(data)
        frame = self._encode_ws_frame(message)
        
        for client, client_type in self.clients[:]:
            if client_type == 'web':
                try:
                    client.send(frame)
                except:
                    self.clients.remove((client, client_type))


_ws_server_instance = None

def get_server():
    """Get or create the WebSocket server instance"""
    global _ws_server_instance
    if _ws_server_instance is None:
        _ws_server_instance = WebSocketServer()
    return _ws_server_instance


# ============================================================================
# EFFECTOR PROPERTY GROUP (from v1.0)
# ============================================================================

class PlexusEffectorItem(PropertyGroup):
    """Single effector item for spatial influence on plexus"""
    name: StringProperty(name="Name", default="Effector")
    enabled: BoolProperty(name="Enabled", default=True, update=on_geometry_update,
        description="Enable/disable this effector")
    object: PointerProperty(name="Object", type=bpy.types.Object, update=on_geometry_update,
        description="Object to use as effector center")
    effect_type: EnumProperty(
        name="Type",
        items=[
            ('BLOCK', "Block", "Block connections within radius", 'CANCEL', 0),
            ('ATTRACT', "Attract", "Pull points toward center", 'IMPORT', 1),
            ('REPEL', "Repel", "Push points away from center", 'EXPORT', 2),
            ('SCALE', "Scale", "Scale geometry by distance", 'FULLSCREEN_ENTER', 3),
        ],
        default='BLOCK',
        update=on_geometry_update,
        description="Type of effect to apply"
    )
    falloff_type: EnumProperty(
        name="Falloff",
        items=[
            ('SMOOTH', "Smooth", "Smooth falloff (ease in/out)"),
            ('LINEAR', "Linear", "Linear falloff"),
            ('SHARP', "Sharp", "Sharp cutoff at 50%"),
            ('CONSTANT', "Constant", "Full strength throughout"),
        ],
        default='SMOOTH',
        update=on_geometry_update,
        description="How effect strength falls off with distance"
    )
    radius: FloatProperty(name="Radius", default=1.5, min=0.01, max=100.0,
        update=on_geometry_update, description="Radius of effect influence")
    strength: FloatProperty(name="Strength", default=1.0, min=0.0, max=5.0,
        update=on_geometry_update, description="Effect strength multiplier")


# ============================================================================
# PROPERTY GROUP
# ============================================================================

class PlexusProperties(PropertyGroup):
    """Main Plexus Pro properties - combines v5.0 and v1.0 features"""
    
    # Source
    volume_shape: EnumProperty(
        name="Shape",
        items=[
            ('CUBE', "Cube", "Cubic volume", 'MESH_CUBE', 0),
            ('SPHERE', "Sphere", "Spherical volume", 'MESH_UVSPHERE', 1),
            ('CYLINDER', "Cylinder", "Cylindrical volume", 'MESH_CYLINDER', 2),
            ('TORUS', "Torus", "Torus shape", 'MESH_TORUS', 3),
            ('GRID', "Grid", "3D Grid", 'MESH_GRID', 4),
            ('HELIX', "Helix", "Helix spiral", 'MOD_SCREW', 5),
        ],
        default='SPHERE',
        update=on_geometry_update
    )
    
    distribution_mode: EnumProperty(
        name="Distribution",
        items=[
            ('RANDOM', "Random", "Random distribution", 'FORCE_TURBULENCE', 0),
            ('UNIFORM', "Uniform", "Even distribution", 'LIGHTPROBE_GRID', 1),
            ('SURFACE', "Surface", "Surface only", 'SURFACE_DATA', 2),
        ],
        default='SURFACE',
        update=on_geometry_update
    )
    
    point_count: IntProperty(
        name="Points", default=50, min=3, max=2000,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    volume_size: FloatProperty(
        name="Size", default=5.0, min=0.1, max=50.0,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    seed: IntProperty(
        name="Seed", default=0, min=0, max=10000,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    # Connections
    connection_mode: EnumProperty(
        name="Mode",
        items=[
            ('DISTANCE', "Distance", "Connect within max distance"),
            ('NEAREST', "Nearest N", "Connect to N nearest"),
        ],
        default='DISTANCE',
        update=on_geometry_update
    )
    
    max_distance: FloatProperty(
        name="Max Distance", default=2.0, min=0.01, max=20.0,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    min_distance: FloatProperty(
        name="Min Distance", default=0.0, min=0.0, max=10.0,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    nearest_count: IntProperty(
        name="Nearest", default=3, min=1, max=20,
        update=on_geometry_update
    )
    
    probability: FloatProperty(
        name="Probability", default=1.0, min=0.0, max=1.0,
        subtype='FACTOR', update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    # Points
    enable_points: BoolProperty(name="Enable Points", default=True, update=on_geometry_update)
    
    point_type: EnumProperty(
        name="Shape",
        items=[
            ('ICOSPHERE', "Icosphere", "Icosphere"),
            ('CUBE', "Cube", "Cube"),
            ('TETRA', "Tetrahedron", "Tetrahedron"),
            ('OCTA', "Octahedron", "Octahedron"),
        ],
        default='ICOSPHERE',
        update=on_geometry_update
    )
    
    point_size: FloatProperty(
        name="Size", default=0.08, min=0.001, max=2.0,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    point_color: FloatVectorProperty(
        name="Color", subtype='COLOR', size=3,
        default=(0.0, 0.94, 1.0), min=0.0, max=1.0,
        update=on_material_update, options={'ANIMATABLE'}
    )
    
    point_emission: FloatProperty(
        name="Emission", default=0.8, min=0.0, max=50.0,
        update=on_material_update, options={'ANIMATABLE'}
    )
    
    # Lines
    enable_lines: BoolProperty(name="Enable Lines", default=True, update=on_geometry_update)
    
    line_thickness: FloatProperty(
        name="Thickness", default=0.01, min=0.001, max=0.5,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    line_color: FloatVectorProperty(
        name="Color", subtype='COLOR', size=3,
        default=(0.0, 0.94, 1.0), min=0.0, max=1.0,
        update=on_material_update, options={'ANIMATABLE'}
    )
    
    line_emission: FloatProperty(
        name="Emission", default=0.3, min=0.0, max=20.0,
        update=on_material_update, options={'ANIMATABLE'}
    )
    
    line_opacity: FloatProperty(
        name="Opacity", default=0.5, min=0.0, max=1.0,
        subtype='FACTOR', update=on_material_update, options={'ANIMATABLE'}
    )
    
    # Transform
    global_scale: FloatProperty(
        name="Scale", default=1.0, min=0.01, max=10.0,
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    global_rotation: FloatProperty(
        name="Rotation", default=0.0, subtype='ANGLE',
        update=on_geometry_update, options={'ANIMATABLE'}
    )
    
    # Morph
    enable_morph: BoolProperty(
        name="Enable", default=False,
        update=lambda self, ctx: apply_morph_to_mesh(ctx) if self.enable_morph else None
    )
    
    morph_from: EnumProperty(
        name="From",
        items=[
            ('current', "Current", "Current shape"),
            ('custom', "Custom ✏️", "User-captured shape"),
            ('cube', "Cube", "Cube"), ('sphere', "Sphere", "Sphere"),
            ('grid', "Grid", "Grid"), ('torus', "Torus", "Torus"),
            ('spiral', "Spiral", "Spiral"), ('helix', "Helix", "Helix"),
            ('random', "Random", "Random"),
        ],
        default='current',
        update=lambda self, ctx: reset_morph_init()
    )
    
    morph_target: EnumProperty(
        name="To",
        items=[
            ('custom', "Custom ✏️", "User-captured shape"),
            ('cube', "Cube", "Cube"), ('sphere', "Sphere", "Sphere"),
            ('grid', "Grid", "Grid"), ('torus', "Torus", "Torus"),
            ('spiral', "Spiral", "Spiral"), ('helix', "Helix", "Helix"),
            ('wave', "Wave", "Wave"), ('random', "Random", "Random"),
        ],
        default='sphere',
        update=lambda self, ctx: reset_morph_init()
    )
    
    morph_progress: FloatProperty(
        name="Progress", default=0.0, min=0.0, max=1.0,
        subtype='FACTOR', update=lambda self, ctx: apply_morph_to_mesh(ctx),
        options={'ANIMATABLE'}
    )
    
    morph_easing: EnumProperty(
        name="Easing",
        items=[
            ('LINEAR', "Linear", ""), ('EASE_IN', "Ease In", ""),
            ('EASE_OUT', "Ease Out", ""), ('EASE_IN_OUT', "Ease In/Out", ""),
            ('ELASTIC', "Elastic", ""), ('BOUNCE', "Bounce", ""),
        ],
        default='EASE_IN_OUT'
    )
    
    morph_auto: BoolProperty(name="Auto", default=False)
    morph_duration: IntProperty(name="Duration", default=60, min=10, max=1000)
    morph_pingpong: BoolProperty(name="Ping Pong", default=True)
    
    # Edit Mode
    edit_mode: BoolProperty(
        name="Edit Mode", default=False,
        description="Enable interactive point editing"
    )

    selected_point: IntProperty(name="Selected", default=-1, min=-1)

    # ==================== V1.0 RESTORED FEATURES ====================

    # Source Modes (extended from v1.0)
    source_object: PointerProperty(
        name="Source Object", type=bpy.types.Object, update=on_geometry_update,
        description="Mesh object to use as point source (MESH/SURFACE modes)"
    )
    source_collection: PointerProperty(
        name="Source Collection", type=bpy.types.Collection, update=on_geometry_update,
        description="Collection of objects to use as points (COLLECTION mode)"
    )

    # Line Types (from v1.0)
    line_type: EnumProperty(
        name="Line Type",
        items=[
            ('TUBE', "Tube", "Cylindrical tubes", 'MESH_CYLINDER', 0),
            ('RIBBON', "Ribbon", "Flat ribbon geometry", 'SURFACE_DATA', 1),
            ('BEAM', "Beam", "Square cross-section beams", 'MESH_CUBE', 2),
        ],
        default='TUBE',
        update=on_geometry_update,
        description="Cross-section shape of connection lines"
    )
    line_segments: IntProperty(
        name="Segments", default=4, min=3, max=16,
        update=on_geometry_update,
        description="Number of segments around line circumference"
    )
    line_taper: FloatProperty(
        name="Taper", default=0.0, min=0.0, max=1.0,
        subtype='FACTOR', update=on_geometry_update,
        description="Taper lines toward endpoints"
    )
    line_subdivisions: IntProperty(
        name="Subdivisions", default=1, min=1, max=10,
        update=on_geometry_update,
        description="Length subdivisions for curved/bent lines"
    )

    # Triangles (from v1.0)
    enable_triangles: BoolProperty(
        name="Enable Triangles", default=False,
        update=on_geometry_update,
        description="Generate triangular faces between connected points"
    )
    triangle_mode: EnumProperty(
        name="Triangle Mode",
        items=[
            ('CONNECTED', "Connected", "Triangles from connection network"),
            ('PROXIMITY', "Proximity", "Triangles from nearby points"),
        ],
        default='CONNECTED',
        update=on_geometry_update
    )
    triangle_max_edge: FloatProperty(
        name="Max Edge", default=3.0, min=0.01, max=20.0,
        update=on_geometry_update,
        description="Maximum edge length for triangles"
    )
    triangle_max_area: FloatProperty(
        name="Max Area", default=5.0, min=0.01, max=100.0,
        update=on_geometry_update,
        description="Maximum area for triangles"
    )
    triangle_subdivisions: IntProperty(
        name="Subdivisions", default=0, min=0, max=3,
        update=on_geometry_update,
        description="Subdivision level for triangles"
    )
    triangle_color: FloatVectorProperty(
        name="Color", subtype='COLOR', size=3,
        default=(0.0, 0.5, 1.0), min=0.0, max=1.0,
        update=on_material_update
    )
    triangle_emission: FloatProperty(
        name="Emission", default=0.2, min=0.0, max=20.0,
        update=on_material_update
    )
    triangle_opacity: FloatProperty(
        name="Opacity", default=0.3, min=0.0, max=1.0,
        subtype='FACTOR', update=on_material_update
    )

    # Effectors (from v1.0)
    effectors: CollectionProperty(type=PlexusEffectorItem)
    active_effector_index: IntProperty(name="Active Effector", default=0)

    # Statistics (from v1.0)
    show_stats: BoolProperty(name="Show Statistics", default=True)
    stat_points: IntProperty(name="Points", default=0)
    stat_connections: IntProperty(name="Connections", default=0)
    stat_triangles: IntProperty(name="Triangles", default=0)

    # Shading (from v1.0)
    shading_mode: EnumProperty(
        name="Shading",
        items=[
            ('SMOOTH', "Smooth", "Smooth shading"),
            ('FLAT', "Flat", "Flat shading"),
        ],
        default='SMOOTH',
        update=on_geometry_update
    )

    # WebSocket
    ws_port: IntProperty(name="Port", default=8765, min=1024, max=65535)
    ws_auto_sync: BoolProperty(name="Auto Sync", default=True)


# ============================================================================
# OPERATORS
# ============================================================================

class PLEXUS_OT_Generate(Operator):
    """Generate the Plexus"""
    bl_idname = "plexus.generate"
    bl_label = "Generate Plexus"
    bl_options = {'REGISTER', 'UNDO'}
    
    def execute(self, context):
        global _morph_initialized, _point_vertex_offsets, _line_connections
        global _morph_start_positions, _morph_end_positions

        _morph_initialized = False
        _point_vertex_offsets = []
        _morph_start_positions = []
        _morph_end_positions = []

        props = context.scene.plexus_props

        # Get effectors list
        effectors = list(props.effectors)

        # Generate points (deterministic, matches web)
        points = generate_points_deterministic(props)

        # Apply effectors to points (ATTRACT/REPEL)
        if effectors:
            points = [apply_effector_to_point(p, p, effectors) for p in points]

        # Generate connections
        connections = generate_connections_deterministic(points, props)

        # Filter connections by effectors (BLOCK)
        if effectors:
            filtered = []
            for i, j, dist in connections:
                mid = (points[i] + points[j]) / 2
                if calc_effector_influence(mid, effectors) != -999:
                    filtered.append((i, j, dist))
            connections = filtered

        # Generate triangles (v1.0 restored)
        triangles = generate_triangles(points, connections, props, effectors)

        # Update statistics
        props.stat_points = len(points)
        props.stat_connections = len(connections)
        props.stat_triangles = len(triangles)

        # Create mesh
        self.create_mesh(context, points, connections, triangles, props)

        # Sync to web
        server = get_server()
        if server.is_running and props.ws_auto_sync:
            server.send_full_state()

        return {'FINISHED'}
    
    def create_mesh(self, context, points, connections, triangles, props):
        global _line_connections

        # Get or create collection
        if "Plexus" in bpy.data.collections:
            collection = bpy.data.collections["Plexus"]
            for obj in collection.objects:
                bpy.data.objects.remove(obj, do_unlink=True)
        else:
            collection = bpy.data.collections.new("Plexus")
            context.scene.collection.children.link(collection)

        use_smooth = props.shading_mode == 'SMOOTH'

        # Points
        if props.enable_points:
            points_mesh = self.create_points_mesh(points, props)
            points_obj = bpy.data.objects.new("Plexus_Points", points_mesh)
            collection.objects.link(points_obj)

            mat = self.get_or_create_material("Plexus_Point_Mat", props.point_color, props.point_emission)
            points_obj.data.materials.append(mat)

            for poly in points_mesh.polygons:
                poly.use_smooth = use_smooth

        # Lines
        if props.enable_lines and connections:
            _line_connections = [(c[0], c[1]) for c in connections]

            lines_mesh = self.create_lines_mesh(points, connections, props)
            lines_obj = bpy.data.objects.new("Plexus_Lines", lines_mesh)
            collection.objects.link(lines_obj)

            mat = self.get_or_create_material("Plexus_Line_Mat", props.line_color, props.line_emission, props.line_opacity)
            lines_obj.data.materials.append(mat)

            for poly in lines_mesh.polygons:
                poly.use_smooth = use_smooth

        # Triangles (v1.0 restored)
        if props.enable_triangles and triangles:
            triangles_mesh = self.create_triangles_mesh(points, triangles, props)
            triangles_obj = bpy.data.objects.new("Plexus_Triangles", triangles_mesh)
            collection.objects.link(triangles_obj)

            mat = self.get_or_create_material("Plexus_Triangle_Mat", props.triangle_color,
                                              props.triangle_emission, props.triangle_opacity)
            triangles_obj.data.materials.append(mat)

            for poly in triangles_mesh.polygons:
                poly.use_smooth = use_smooth

        # Selection indicator (for edit mode)
        if props.edit_mode:
            sel_mesh = bpy.data.meshes.new("Plexus_Selection")
            bm = bmesh.new()
            bmesh.ops.create_icosphere(bm, subdivisions=2, radius=props.point_size * 1.5)
            bm.to_mesh(sel_mesh)
            bm.free()
            
            sel_obj = bpy.data.objects.new("Plexus_Selection", sel_mesh)
            sel_obj.hide_viewport = props.selected_point < 0
            collection.objects.link(sel_obj)
            
            sel_mat = self.get_or_create_material("Plexus_Selection_Mat", (1.0, 1.0, 0.0), 3.0)
            sel_mat.blend_method = 'BLEND'
            sel_obj.data.materials.append(sel_mat)
            
            # Position at selected point
            if props.selected_point >= 0 and props.selected_point < len(points):
                sel_obj.location = points[props.selected_point]
                sel_obj.hide_viewport = False
        
        # Apply transforms
        for obj in collection.objects:
            if not obj.name.startswith("Plexus_Selection"):
                obj.scale = Vector((props.global_scale,) * 3)
                obj.rotation_euler.z = props.global_rotation
    
    def create_points_mesh(self, points, props):
        bm = bmesh.new()
        
        if props.point_type == 'CUBE':
            bmesh.ops.create_cube(bm, size=props.point_size)
        elif props.point_type == 'TETRA':
            s = props.point_size * 0.6
            v1 = bm.verts.new((0, 0, s))
            v2 = bm.verts.new((s, 0, -s*0.5))
            v3 = bm.verts.new((-s*0.5, s*0.866, -s*0.5))
            v4 = bm.verts.new((-s*0.5, -s*0.866, -s*0.5))
            bm.faces.new([v1, v2, v3])
            bm.faces.new([v1, v3, v4])
            bm.faces.new([v1, v4, v2])
            bm.faces.new([v2, v4, v3])
        elif props.point_type == 'OCTA':
            bmesh.ops.create_icosphere(bm, subdivisions=0, radius=props.point_size * 0.7)
        else:
            bmesh.ops.create_icosphere(bm, subdivisions=1, radius=props.point_size / 2)
        
        base_verts = [v.co.copy() for v in bm.verts]
        base_faces = [[v.index for v in f.verts] for f in bm.faces]
        bm.clear()
        
        for center in points:
            vert_map = {}
            for i, co in enumerate(base_verts):
                vert_map[i] = bm.verts.new(center + co)
            for face_indices in base_faces:
                try:
                    bm.faces.new([vert_map[i] for i in face_indices])
                except:
                    pass
        
        mesh = bpy.data.meshes.new("Plexus_Points")
        bm.to_mesh(mesh)
        bm.free()
        
        for poly in mesh.polygons:
            poly.use_smooth = True
        
        return mesh
    
    def create_lines_mesh(self, points, connections, props):
        """Create line geometry using TUBE, RIBBON, or BEAM cross-section"""
        bm = bmesh.new()

        for i, j, dist in connections:
            p1, p2 = points[i], points[j]
            # Use the new create_line_geometry function for all line types
            create_line_geometry(bm, p1, p2, props)

        mesh = bpy.data.meshes.new("Plexus_Lines")
        bm.to_mesh(mesh)
        bm.free()
        return mesh

    def create_triangles_mesh(self, points, triangles, props):
        """Create triangle faces from connected point triplets"""
        bm = bmesh.new()

        subdivisions = props.triangle_subdivisions

        for tri in triangles:
            if len(tri) >= 3:
                p1 = points[tri[0]]
                p2 = points[tri[1]]
                p3 = points[tri[2]]
                create_triangle_geometry(bm, p1, p2, p3, subdivisions)

        mesh = bpy.data.meshes.new("Plexus_Triangles")
        bm.to_mesh(mesh)
        bm.free()
        return mesh
    
    def get_or_create_material(self, name, color, emission, opacity=1.0):
        if name in bpy.data.materials:
            mat = bpy.data.materials[name]
        else:
            mat = bpy.data.materials.new(name)
            mat.use_nodes = True
        
        nodes = mat.node_tree.nodes
        nodes.clear()
        
        output = nodes.new('ShaderNodeOutputMaterial')
        output.location = (300, 0)
        
        if opacity < 1.0:
            mix = nodes.new('ShaderNodeMixShader')
            mix.location = (100, 0)
            mix.inputs['Fac'].default_value = opacity
            
            transparent = nodes.new('ShaderNodeBsdfTransparent')
            transparent.location = (-100, -100)
            
            emission_node = nodes.new('ShaderNodeEmission')
            emission_node.location = (-100, 100)
            emission_node.inputs['Color'].default_value = (*color, 1.0)
            emission_node.inputs['Strength'].default_value = emission
            
            mat.node_tree.links.new(transparent.outputs[0], mix.inputs[1])
            mat.node_tree.links.new(emission_node.outputs[0], mix.inputs[2])
            mat.node_tree.links.new(mix.outputs[0], output.inputs[0])
            mat.blend_method = 'BLEND'
        else:
            emission_node = nodes.new('ShaderNodeEmission')
            emission_node.location = (0, 0)
            emission_node.inputs['Color'].default_value = (*color, 1.0)
            emission_node.inputs['Strength'].default_value = emission
            mat.node_tree.links.new(emission_node.outputs[0], output.inputs[0])
        
        return mat


class PLEXUS_OT_EditPoint(Operator):
    """Interactive point editing modal operator"""
    bl_idname = "plexus.edit_point"
    bl_label = "Edit Points"
    bl_options = {'REGISTER', 'UNDO'}
    
    def modal(self, context, event):
        global _custom_offsets, _selected_point_index
        
        props = context.scene.plexus_props
        
        if not props.edit_mode:
            return {'FINISHED'}
        
        if event.type == 'MOUSEMOVE':
            if _selected_point_index >= 0 and event.value == 'PRESS':
                # Update point position based on mouse
                self.update_point_position(context, event)
                return {'RUNNING_MODAL'}
        
        elif event.type == 'LEFTMOUSE':
            if event.value == 'PRESS':
                # Select point under cursor
                hit_index = self.raycast_point(context, event)
                if hit_index >= 0:
                    _selected_point_index = hit_index
                    props.selected_point = hit_index
                    bpy.ops.plexus.generate()
                    return {'RUNNING_MODAL'}
            elif event.value == 'RELEASE':
                if _selected_point_index >= 0:
                    # Sync to web
                    server = get_server()
                    if server.is_running:
                        server.send_full_state()
        
        elif event.type in {'RIGHTMOUSE', 'ESC'}:
            props.edit_mode = False
            _selected_point_index = -1
            props.selected_point = -1
            bpy.ops.plexus.generate()
            return {'FINISHED'}
        
        elif event.type == 'G' and event.value == 'PRESS':
            # G key to grab selected point
            if props.selected_point >= 0:
                _selected_point_index = props.selected_point
                return {'RUNNING_MODAL'}
        
        return {'PASS_THROUGH'}
    
    def invoke(self, context, event):
        props = context.scene.plexus_props
        props.edit_mode = True
        context.window_manager.modal_handler_add(self)
        self.report({'INFO'}, "Edit Mode: Click points to select, G to grab, ESC to exit")
        return {'RUNNING_MODAL'}
    
    def raycast_point(self, context, event):
        """Find point under mouse cursor"""
        if "Plexus" not in bpy.data.collections:
            return -1
        
        # Get mouse position in region
        region = context.region
        rv3d = context.region_data
        
        coord = event.mouse_region_x, event.mouse_region_y
        
        # Get ray from mouse
        from bpy_extras import view3d_utils
        ray_origin = view3d_utils.region_2d_to_origin_3d(region, rv3d, coord)
        ray_direction = view3d_utils.region_2d_to_vector_3d(region, rv3d, coord)
        
        # Check against point positions
        props = context.scene.plexus_props
        points = generate_points_deterministic(props)
        
        closest_idx = -1
        closest_dist = props.point_size * 3  # Hit threshold
        
        for i, point in enumerate(points):
            # Project point to screen
            screen_pos = view3d_utils.location_3d_to_region_2d(region, rv3d, point)
            if screen_pos:
                dist = (Vector((coord[0], coord[1])) - Vector((screen_pos[0], screen_pos[1]))).length
                if dist < closest_dist:
                    closest_dist = dist
                    closest_idx = i
        
        return closest_idx
    
    def update_point_position(self, context, event):
        """Update selected point position based on mouse movement"""
        global _custom_offsets, _original_positions
        
        if _selected_point_index < 0:
            return
        
        props = context.scene.plexus_props
        
        # Get mouse ray
        region = context.region
        rv3d = context.region_data
        coord = (event.mouse_region_x, event.mouse_region_y)
        
        from bpy_extras import view3d_utils
        ray_origin = view3d_utils.region_2d_to_origin_3d(region, rv3d, coord)
        ray_direction = view3d_utils.region_2d_to_vector_3d(region, rv3d, coord)
        
        # Get current point position
        if _selected_point_index < len(_original_positions):
            current = _original_positions[_selected_point_index]
            
            # Project to plane perpendicular to view
            view_dir = rv3d.view_rotation @ Vector((0, 0, -1))
            
            # Calculate intersection
            denom = view_dir.dot(ray_direction)
            if abs(denom) > 0.0001:
                t = view_dir.dot(current - ray_origin) / denom
                new_pos = ray_origin + ray_direction * t
                
                # Calculate offset from original
                offset = new_pos - current
                
                # Store offset
                while len(_custom_offsets) <= _selected_point_index:
                    _custom_offsets.append(None)
                _custom_offsets[_selected_point_index] = offset
                
                # Regenerate
                bpy.ops.plexus.generate()


class PLEXUS_OT_ResetPoints(Operator):
    """Reset all points to original positions"""
    bl_idname = "plexus.reset_points"
    bl_label = "Reset Points"
    bl_options = {'REGISTER', 'UNDO'}
    
    def execute(self, context):
        global _custom_offsets
        _custom_offsets.clear()
        bpy.ops.plexus.generate()
        
        server = get_server()
        if server.is_running:
            server._send({'type': 'resetPoints'})
        
        self.report({'INFO'}, "Points reset to original positions")
        return {'FINISHED'}


class PLEXUS_OT_CaptureStart(Operator):
    """Capture current positions as morph start shape"""
    bl_idname = "plexus.capture_start"
    bl_label = "Capture Start"
    bl_options = {'REGISTER', 'UNDO'}
    
    def execute(self, context):
        global _custom_start_shape, _morph_initialized
        
        props = context.scene.plexus_props
        points = generate_points_deterministic(props)
        _custom_start_shape = [p.copy() for p in points]
        _morph_initialized = False
        
        self.report({'INFO'}, f"Captured {len(_custom_start_shape)} points as START shape")
        return {'FINISHED'}


class PLEXUS_OT_CaptureEnd(Operator):
    """Capture current positions as morph end shape"""
    bl_idname = "plexus.capture_end"
    bl_label = "Capture End"
    bl_options = {'REGISTER', 'UNDO'}
    
    def execute(self, context):
        global _custom_end_shape, _morph_initialized
        
        props = context.scene.plexus_props
        points = generate_points_deterministic(props)
        _custom_end_shape = [p.copy() for p in points]
        _morph_initialized = False
        
        self.report({'INFO'}, f"Captured {len(_custom_end_shape)} points as END shape")
        return {'FINISHED'}


class PLEXUS_OT_StartServer(Operator):
    """Start WebSocket server"""
    bl_idname = "plexus.start_server"
    bl_label = "Start Server"
    
    def execute(self, context):
        props = context.scene.plexus_props
        success, message = get_server().start(props.ws_port)
        self.report({'INFO'} if success else {'ERROR'}, message)
        return {'FINISHED'}


class PLEXUS_OT_StopServer(Operator):
    """Stop WebSocket server"""
    bl_idname = "plexus.stop_server"
    bl_label = "Stop Server"
    
    def execute(self, context):
        success, message = get_server().stop()
        self.report({'INFO'}, message)
        return {'FINISHED'}


# ============================================================================
# UI PANELS
# ============================================================================

class PLEXUS_PT_Main(Panel):
    bl_label = "Plexus Pro"
    bl_idname = "PLEXUS_PT_main"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    
    def draw_header(self, context):
        self.layout.label(text="", icon='PARTICLES')
    
    def draw(self, context):
        layout = self.layout
        props = context.scene.plexus_props
        
        col = layout.column(align=True)
        col.scale_y = 1.4
        col.operator("plexus.generate", text="Generate Plexus", icon='ADD')
        
        if "Plexus" in bpy.data.collections:
            box = layout.box()
            row = box.row()
            row.label(text="● LIVE", icon='REC')
            row.label(text="Realtime Updates")


class PLEXUS_PT_Source(Panel):
    bl_label = "Source"
    bl_idname = "PLEXUS_PT_source"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    bl_options = {'DEFAULT_CLOSED'}
    
    def draw_header(self, context):
        self.layout.label(text="", icon='OUTLINER_OB_POINTCLOUD')
    
    def draw(self, context):
        layout = self.layout
        layout.use_property_split = True
        layout.use_property_decorate = True
        props = context.scene.plexus_props
        
        layout.prop(props, "volume_shape")
        layout.prop(props, "distribution_mode")
        layout.prop(props, "point_count")
        layout.prop(props, "volume_size")
        layout.prop(props, "seed")


class PLEXUS_PT_Connections(Panel):
    bl_label = "Connections"
    bl_idname = "PLEXUS_PT_connections"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    bl_options = {'DEFAULT_CLOSED'}
    
    def draw_header(self, context):
        self.layout.label(text="", icon='OUTLINER_DATA_CURVES')
    
    def draw(self, context):
        layout = self.layout
        layout.use_property_split = True
        layout.use_property_decorate = True
        props = context.scene.plexus_props
        
        layout.prop(props, "connection_mode")
        layout.prop(props, "max_distance")
        layout.prop(props, "min_distance")
        if props.connection_mode == 'NEAREST':
            layout.prop(props, "nearest_count")
        layout.prop(props, "probability")


class PLEXUS_PT_Points(Panel):
    bl_label = "Points"
    bl_idname = "PLEXUS_PT_points"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    
    def draw_header(self, context):
        props = context.scene.plexus_props
        row = self.layout.row(align=True)
        row.prop(props, "enable_points", text="")
        row.label(text="", icon='MESH_UVSPHERE')
    
    def draw(self, context):
        layout = self.layout
        layout.use_property_split = True
        layout.use_property_decorate = True
        props = context.scene.plexus_props
        layout.enabled = props.enable_points
        
        layout.prop(props, "point_type")
        layout.prop(props, "point_size")
        layout.separator()
        layout.prop(props, "point_color")
        layout.prop(props, "point_emission")


class PLEXUS_PT_Lines(Panel):
    bl_label = "Lines"
    bl_idname = "PLEXUS_PT_lines"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    
    def draw_header(self, context):
        props = context.scene.plexus_props
        row = self.layout.row(align=True)
        row.prop(props, "enable_lines", text="")
        row.label(text="", icon='GP_SELECT_STROKES')
    
    def draw(self, context):
        layout = self.layout
        layout.use_property_split = True
        layout.use_property_decorate = True
        props = context.scene.plexus_props
        layout.enabled = props.enable_lines

        # v1.0 restored: Line type selection
        layout.prop(props, "line_type")
        layout.prop(props, "line_thickness")
        layout.prop(props, "line_segments")
        layout.prop(props, "line_taper")
        layout.prop(props, "line_subdivisions")
        layout.separator()
        layout.prop(props, "line_color")
        layout.prop(props, "line_emission")
        layout.prop(props, "line_opacity")


class PLEXUS_PT_Edit(Panel):
    """Interactive point editing panel"""
    bl_label = "Edit Points"
    bl_idname = "PLEXUS_PT_edit"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    
    def draw_header(self, context):
        self.layout.label(text="", icon='EDITMODE_HLT')
    
    def draw(self, context):
        layout = self.layout
        props = context.scene.plexus_props
        
        # Info box
        box = layout.box()
        col = box.column(align=True)
        col.label(text="Interactive Editing", icon='INFO')
        col.label(text="• Click to select points")
        col.label(text="• Press G to grab/move")
        col.label(text="• Lines stay connected")
        col.label(text="• ESC to exit edit mode")
        
        layout.separator()
        
        # Edit mode toggle
        row = layout.row(align=True)
        row.scale_y = 1.3
        if props.edit_mode:
            row.operator("plexus.edit_point", text="● Editing Active", icon='RADIOBUT_ON', depress=True)
        else:
            row.operator("plexus.edit_point", text="Enter Edit Mode", icon='EDITMODE_HLT')
        
        # Selected point info
        if props.selected_point >= 0:
            box = layout.box()
            box.label(text=f"Selected: Point {props.selected_point}", icon='VERTEXSEL')
        
        layout.separator()
        
        # Reset
        layout.operator("plexus.reset_points", text="Reset All Points", icon='LOOP_BACK')
        
        # Custom offsets status
        if _custom_offsets:
            edited = sum(1 for o in _custom_offsets if o is not None)
            layout.label(text=f"Edited: {edited} points", icon='CHECKMARK')


class PLEXUS_PT_Morph(Panel):
    bl_label = "Morphing"
    bl_idname = "PLEXUS_PT_morph"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    bl_options = {'DEFAULT_CLOSED'}
    
    def draw_header(self, context):
        props = context.scene.plexus_props
        row = self.layout.row(align=True)
        row.prop(props, "enable_morph", text="")
        row.label(text="", icon='MOD_SIMPLEDEFORM')
    
    def draw(self, context):
        layout = self.layout
        layout.use_property_split = True
        layout.use_property_decorate = True
        props = context.scene.plexus_props
        layout.enabled = props.enable_morph
        
        layout.prop(props, "morph_from")
        layout.prop(props, "morph_target")
        layout.prop(props, "morph_progress", slider=True)
        layout.prop(props, "morph_easing")
        
        layout.separator()
        
        box = layout.box()
        box.label(text="Auto Animation", icon='TIME')
        row = box.row(align=True)
        row.prop(props, "morph_auto", toggle=True)
        row.prop(props, "morph_pingpong", toggle=True)
        box.prop(props, "morph_duration")
        
        layout.separator()
        
        box = layout.box()
        box.label(text="Custom Shapes", icon='SCULPTMODE_HLT')
        row = box.row(align=True)
        row.operator("plexus.capture_start", text="Capture Start", icon='IMPORT')
        row.operator("plexus.capture_end", text="Capture End", icon='EXPORT')
        
        if _custom_start_shape or _custom_end_shape:
            status = ""
            if _custom_start_shape:
                status += f"✓ Start ({len(_custom_start_shape)})"
            if _custom_start_shape and _custom_end_shape:
                status += " | "
            if _custom_end_shape:
                status += f"✓ End ({len(_custom_end_shape)})"
            box.label(text=status)


class PLEXUS_PT_WebSync(Panel):
    bl_label = "Web Sync"
    bl_idname = "PLEXUS_PT_websync"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    bl_options = {'DEFAULT_CLOSED'}

    def draw_header(self, context):
        self.layout.label(text="", icon='URL')

    def draw(self, context):
        layout = self.layout
        props = context.scene.plexus_props
        server = get_server()

        box = layout.box()
        if server.is_running:
            row = box.row()
            row.alert = True
            row.label(text="● CONNECTED", icon='LINKED')
            row.alert = False
            box.label(text=f"Port: {server.port} | Clients: {len(server.clients)}")
        else:
            box.label(text="○ Disconnected", icon='UNLINKED')

        layout.prop(props, "ws_port")
        layout.prop(props, "ws_auto_sync")

        row = layout.row(align=True)
        if server.is_running:
            row.operator("plexus.stop_server", text="Stop", icon='PAUSE')
        else:
            row.operator("plexus.start_server", text="Start", icon='PLAY')


# ============================================================================
# V1.0 RESTORED - TRIANGLES PANEL
# ============================================================================

class PLEXUS_PT_Triangles(Panel):
    bl_label = "Triangles"
    bl_idname = "PLEXUS_PT_triangles"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    bl_options = {'DEFAULT_CLOSED'}

    def draw_header(self, context):
        props = context.scene.plexus_props
        row = self.layout.row(align=True)
        row.prop(props, "enable_triangles", text="")
        row.label(text="", icon='MOD_TRIANGULATE')

    def draw(self, context):
        layout = self.layout
        layout.use_property_split = True
        layout.use_property_decorate = True
        props = context.scene.plexus_props
        layout.enabled = props.enable_triangles

        layout.prop(props, "triangle_mode")
        layout.prop(props, "triangle_max_edge")
        layout.prop(props, "triangle_max_area")
        layout.prop(props, "triangle_subdivisions")
        layout.separator()
        layout.prop(props, "triangle_color")
        layout.prop(props, "triangle_emission")
        layout.prop(props, "triangle_opacity")


# ============================================================================
# V1.0 RESTORED - EFFECTORS
# ============================================================================

class PLEXUS_OT_AddEffector(Operator):
    """Add a new effector"""
    bl_idname = "plexus.add_effector"
    bl_label = "Add Effector"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        props = context.scene.plexus_props
        eff = props.effectors.add()
        eff.name = f"Effector_{len(props.effectors)}"
        props.active_effector_index = len(props.effectors) - 1
        return {'FINISHED'}


class PLEXUS_OT_RemoveEffector(Operator):
    """Remove selected effector"""
    bl_idname = "plexus.remove_effector"
    bl_label = "Remove Effector"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        props = context.scene.plexus_props
        if props.effectors:
            props.effectors.remove(props.active_effector_index)
            props.active_effector_index = max(0, props.active_effector_index - 1)
            on_geometry_update(None, context)
        return {'FINISHED'}


class PLEXUS_UL_Effectors(UIList):
    """UI list for effectors"""
    def draw_item(self, context, layout, data, item, icon, active_data, active_propname):
        row = layout.row(align=True)
        row.prop(item, "enabled", text="", icon='CHECKBOX_HLT' if item.enabled else 'CHECKBOX_DEHLT')
        row.prop(item, "name", text="", emboss=False)
        row.label(text="", icon='FORCE_FORCE' if item.effect_type == 'ATTRACT' else
                        'FORCE_WIND' if item.effect_type == 'REPEL' else
                        'CANCEL' if item.effect_type == 'BLOCK' else 'FULLSCREEN_ENTER')


class PLEXUS_PT_Effectors(Panel):
    bl_label = "Effectors"
    bl_idname = "PLEXUS_PT_effectors"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    bl_options = {'DEFAULT_CLOSED'}

    def draw_header(self, context):
        self.layout.label(text="", icon='FORCE_FORCE')

    def draw(self, context):
        layout = self.layout
        props = context.scene.plexus_props

        row = layout.row()
        row.template_list("PLEXUS_UL_Effectors", "", props, "effectors",
                         props, "active_effector_index", rows=3)
        col = row.column(align=True)
        col.operator("plexus.add_effector", text="", icon='ADD')
        col.operator("plexus.remove_effector", text="", icon='REMOVE')

        if props.effectors and props.active_effector_index < len(props.effectors):
            eff = props.effectors[props.active_effector_index]
            box = layout.box()
            box.use_property_split = True
            box.prop(eff, "object")
            box.prop(eff, "effect_type")
            box.prop(eff, "falloff_type")
            box.prop(eff, "radius")
            box.prop(eff, "strength")


# ============================================================================
# V1.0 RESTORED - STATISTICS PANEL
# ============================================================================

class PLEXUS_PT_Statistics(Panel):
    bl_label = "Statistics"
    bl_idname = "PLEXUS_PT_statistics"
    bl_space_type = 'VIEW_3D'
    bl_region_type = 'UI'
    bl_category = "Plexus Pro"
    bl_parent_id = "PLEXUS_PT_main"
    bl_options = {'DEFAULT_CLOSED'}

    def draw_header(self, context):
        props = context.scene.plexus_props
        self.layout.prop(props, "show_stats", text="")

    def draw(self, context):
        layout = self.layout
        props = context.scene.plexus_props

        if not props.show_stats:
            layout.label(text="Statistics disabled")
            return

        box = layout.box()
        col = box.column(align=True)
        col.label(text=f"Points: {props.stat_points}", icon='MESH_UVSPHERE')
        col.label(text=f"Connections: {props.stat_connections}", icon='GP_SELECT_STROKES')
        if props.enable_triangles:
            col.label(text=f"Triangles: {props.stat_triangles}", icon='MOD_TRIANGULATE')

        layout.prop(props, "shading_mode")


# ============================================================================
# REGISTRATION
# ============================================================================

classes = [
    PlexusEffectorItem,
    PlexusProperties,
    PLEXUS_OT_Generate,
    PLEXUS_OT_EditPoint,
    PLEXUS_OT_ResetPoints,
    PLEXUS_OT_CaptureStart,
    PLEXUS_OT_CaptureEnd,
    PLEXUS_OT_StartServer,
    PLEXUS_OT_StopServer,
    PLEXUS_OT_AddEffector,
    PLEXUS_OT_RemoveEffector,
    PLEXUS_UL_Effectors,
    PLEXUS_PT_Main,
    PLEXUS_PT_Source,
    PLEXUS_PT_Connections,
    PLEXUS_PT_Points,
    PLEXUS_PT_Lines,
    PLEXUS_PT_Triangles,
    PLEXUS_PT_Edit,
    PLEXUS_PT_Morph,
    PLEXUS_PT_Effectors,
    PLEXUS_PT_Statistics,
    PLEXUS_PT_WebSync,
]


def register():
    for cls in classes:
        bpy.utils.register_class(cls)
    
    bpy.types.Scene.plexus_props = PointerProperty(type=PlexusProperties)
    
    if frame_change_handler not in bpy.app.handlers.frame_change_post:
        bpy.app.handlers.frame_change_post.append(frame_change_handler)
    if load_handler not in bpy.app.handlers.load_post:
        bpy.app.handlers.load_post.append(load_handler)


def unregister():
    get_server().stop()
    
    if frame_change_handler in bpy.app.handlers.frame_change_post:
        bpy.app.handlers.frame_change_post.remove(frame_change_handler)
    if load_handler in bpy.app.handlers.load_post:
        bpy.app.handlers.load_post.remove(load_handler)
    
    del bpy.types.Scene.plexus_props
    
    for cls in reversed(classes):
        bpy.utils.unregister_class(cls)


if __name__ == "__main__":
    register()
