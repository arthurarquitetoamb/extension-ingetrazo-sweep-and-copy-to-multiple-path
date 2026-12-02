#!/usr/bin/env python
# -*- coding: utf-8 -*-
# SPDX-License-Identifier: GPL-3.0-or-later
# Copyright (C) 2026 Marco Sumari Tellez and IngeTrazo contributors.

"""Sweep and Copy Along Multiple Paths — IngeTrazo plugin.

Operations on a selection of **edges** (the path):

* **Sweep the face (profile)** — select the **group that holds the profile
  face** and the path edges; the face is swept along every edge chain,
  giving a surface/solid "profiled" by that face.
* **Copy the face along the path** — distribute a chosen number of copies of
  the reference face along each edge chain.
* **Copy the group along the path** — select the **group** (the object) and
  the path edges; the group is copied along each path with a chosen
  distribution (at the vertices, an even count, or a fixed spacing). Choose
  a local reference plane (XY, XZ or YZ); its normal follows the path tangent.
* **Parallel copy the group along the path** — the selected reference plane's
  normal stays fixed in world space instead of following the path.
* **Parallel copy the face along the path** — like face copying, but the
  reference face keeps its original orientation instead of following the path.

The sweep starts and ends exactly on the selected edges: nothing is
extended or extrapolated, not even to reach the reference face's plane.
The profile's own normal is turned to follow the first edge, so the section
always stands perpendicular to the path.

"Create copies as components" makes generated copies linked instances of
their reference geometry.
The "Special modes" controls can twist, offset, scale and create multiple
rows of copies, as well as leave margins at open-path endpoints.

Install (per user):
    %APPDATA%\\ingetrazo\\plugins\\sweep_and_copy_along_multiple_paths.py
Then restart IngeTrazo and choose
    Extensions > Sweep and Copy Along Multiple Paths…
"""

from __future__ import annotations

import copy
import os
import tempfile
import traceback
from collections import defaultdict
from typing import Dict, List, Optional, Sequence, Tuple

try:
    from core.group import Group, iter_placements
    from core.history import SnapshotImport
    from core.mesh import Edge, Face, Mesh
    CORE_OK = True
    CORE_ERR: Optional[BaseException] = None
except ImportError as exc:  # pragma: no cover - only outside IngeTrazo
    CORE_OK = False
    CORE_ERR = exc

try:
    from core.history import CompoundCommand, GroupToComponentCommand
    COMPONENTS_SUPPORTED = True
except Exception:  # pragma: no cover - older IngeTrazo builds
    CompoundCommand = GroupToComponentCommand = None
    COMPONENTS_SUPPORTED = False

from PySide6.QtCore import Qt
from PySide6.QtGui import QMatrix4x4, QQuaternion, QVector3D
from PySide6.QtWidgets import (
    QCheckBox,
    QComboBox,
    QDoubleSpinBox,
    QFormLayout,
    QGroupBox,
    QLabel,
    QMessageBox,
    QPushButton,
    QSpinBox,
    QVBoxLayout,
    QWidget,
)

PLUGIN_NAME = "Sweep and Copy Along Multiple Paths"
DEFAULT_COLOR = (0.72, 0.80, 0.92)
_GROUP_COPY_MODES = {"copy", "parallel_copy"}
_FACE_COPY_MODES = {"face_copy", "parallel_face_copy"}

_EPS = 1e-9
_WELD = 1e-6


# ---------------------------------------------------------------------------
# Small logging / notification helpers
# ---------------------------------------------------------------------------
def dlog(message: str) -> None:
    """Append to a log beside the plugin; never raise."""
    try:
        path = os.path.join(tempfile.gettempdir(),
                            "ingetrazo_sweep_and_copy_along_multiple_paths.log")
        with open(path, "a", encoding="utf-8") as fh:
            fh.write(str(message).rstrip() + "\n")
    except Exception:
        pass


def ulog(viewport, title: str, message: str,
         icon=QMessageBox.Icon.Warning) -> None:
    try:
        if icon == QMessageBox.Icon.Critical:
            QMessageBox.critical(viewport, title, message)
        else:
            QMessageBox.warning(viewport, title, message)
    except Exception:
        dlog(f"{title}: {message}")


# ---------------------------------------------------------------------------
# Vector helpers
# ---------------------------------------------------------------------------
def _vkey(p: QVector3D) -> Tuple[float, float, float]:
    return (round(float(p.x()), 6), round(float(p.y()), 6),
            round(float(p.z()), 6))


def _map_point(point: QVector3D, matrix) -> Optional[QVector3D]:
    try:
        if matrix is not None:
            point = matrix.map(point)
        return QVector3D(float(point.x()), float(point.y()), float(point.z()))
    except Exception:
        return None


def _newell(points: Sequence[QVector3D]) -> QVector3D:
    """Polygon normal by Newell's method (works for non-planar loops)."""
    nx = ny = nz = 0.0
    n = len(points)
    for i in range(n):
        a = points[i]
        b = points[(i + 1) % n]
        nx += (a.y() - b.y()) * (a.z() + b.z())
        ny += (a.z() - b.z()) * (a.x() + b.x())
        nz += (a.x() - b.x()) * (a.y() + b.y())
    return QVector3D(nx, ny, nz)


def _normalized(v: QVector3D) -> Optional[QVector3D]:
    length = v.length()
    if length < 1e-12:
        return None
    return QVector3D(v.x() / length, v.y() / length, v.z() / length)


def _centroid(points: Sequence[QVector3D]) -> QVector3D:
    n = float(len(points))
    sx = sum(p.x() for p in points) / n
    sy = sum(p.y() for p in points) / n
    sz = sum(p.z() for p in points) / n
    return QVector3D(sx, sy, sz)


# ---------------------------------------------------------------------------
# Profile (the selected face, in its own 2D frame)
# ---------------------------------------------------------------------------
class _Profile:
    """A face as a 2D section: outer loop CCW, holes CW, plus its frame.

    ``outer2d`` / ``holes2d`` hold coordinates in the ``u``/``v`` basis of
    the face plane, relative to its centroid. Sweeping then only rotates
    ``u``/``v`` and translates the centroid — the section never distorts.
    """

    def __init__(self, outer: Sequence[QVector3D],
                 holes: Sequence[Sequence[QVector3D]] = (),
                 color=None, appearance=None) -> None:
        if len(outer) < 3:
            raise ValueError("a profile needs at least three vertices")
        self.outer = [QVector3D(p) for p in outer]
        normal = _newell(self.outer)
        self.normal = _normalized(normal)
        if self.normal is None:
            raise ValueError("degenerate profile face")
        self.centroid = _centroid(self.outer)
        self.u, self.v = _plane_axes(self.normal)

        outer2d = self._to2d(self.outer)
        if _signed_area(outer2d) < 0.0:
            self.outer.reverse()
            outer2d = self._to2d(self.outer)
        self.outer2d = outer2d

        self.holes: List[List[QVector3D]] = []
        self.holes2d: List[List[Tuple[float, float]]] = []
        for loop in holes:
            pts = [QVector3D(p) for p in loop]
            if len(pts) < 3:
                continue
            pts2d = self._to2d(pts)
            if abs(_signed_area(pts2d)) < 1e-12:
                continue
            if _signed_area(pts2d) > 0.0:
                pts.reverse()
                pts2d = self._to2d(pts)
            self.holes.append(pts)
            self.holes2d.append(pts2d)
        self.has_color = color is not None
        self.color = color if color is not None else DEFAULT_COLOR
        self.appearance = dict(appearance or {})

    def _to2d(self, points: Sequence[QVector3D]):
        out = []
        c, u, v = self.centroid, self.u, self.v
        for p in points:
            d = p - c
            out.append((float(QVector3D.dotProduct(d, u)),
                        float(QVector3D.dotProduct(d, v))))
        return out


def _plane_axes(normal: QVector3D) -> Tuple[QVector3D, QVector3D]:
    """A right-handed ``(u, v)`` basis with ``u x v = normal``."""
    if abs(normal.z()) < 0.9:
        ref = QVector3D(0.0, 0.0, 1.0)
    else:
        ref = QVector3D(1.0, 0.0, 0.0)
    u = _normalized(QVector3D.crossProduct(ref, normal))
    if u is None:  # pragma: no cover - impossible for a unit normal
        u = QVector3D(1.0, 0.0, 0.0)
    v = QVector3D.crossProduct(normal, u)
    return u, v


def _signed_area(points: Sequence[Tuple[float, float]]) -> float:
    area = 0.0
    n = len(points)
    for i in range(n):
        x1, y1 = points[i]
        x2, y2 = points[(i + 1) % n]
        area += x1 * y2 - x2 * y1
    return area * 0.5


def _face_color(face) -> Optional[Tuple[float, float, float]]:
    try:
        raw = (getattr(face, "attrs", None) or {}).get("color")
        if raw is not None and len(raw) >= 3:
            return (float(raw[0]), float(raw[1]), float(raw[2]))
    except Exception:
        pass
    return None


def _face_appearance(face) -> dict:
    try:
        attrs = getattr(face, "attrs", None) or {}
        return {key: copy.deepcopy(attrs[key])
                for key in ("mat", "material", "opacity") if key in attrs}
    except Exception as exc:
        dlog(f"could not read reference face appearance: {exc}")
        return {}


def _stamp_profile_appearance(face, profile: _Profile) -> None:
    try:
        has_material = (profile.appearance.get("mat") is not None
                        or profile.appearance.get("material") is not None)
        if profile.has_color or not has_material:
            face.attrs["color"] = list(profile.color)
        else:
            face.attrs.pop("color", None)
        face.attrs.update(copy.deepcopy(profile.appearance))
    except Exception as exc:
        dlog(f"could not apply reference face appearance: {exc}")


# ---------------------------------------------------------------------------
# Path (chains of selected edges)
# ---------------------------------------------------------------------------
class _Path:
    __slots__ = ("points", "closed")

    def __init__(self, points: Sequence[QVector3D], closed: bool) -> None:
        self.points = [QVector3D(p) for p in points]
        self.closed = bool(closed)

    def __repr__(self) -> str:  # pragma: no cover - debug aid
        return f"_Path({len(self.points)} pts, closed={self.closed})"


def _chains(segments: Sequence[Tuple[QVector3D, QVector3D]]) -> List[_Path]:
    """Join raw edge segments into the longest possible polylines."""
    adjacency: Dict[Tuple[float, float, float], List[Tuple[tuple, int]]] = \
        defaultdict(list)
    vpos: Dict[tuple, QVector3D] = {}
    for idx, (a, b) in enumerate(segments):
        ka, kb = _vkey(a), _vkey(b)
        vpos[ka] = QVector3D(a)
        vpos[kb] = QVector3D(b)
        adjacency[ka].append((kb, idx))
        adjacency[kb].append((ka, idx))

    used = set()
    paths: List[_Path] = []

    def next_unused(vkey):
        for nkey, eidx in adjacency[vkey]:
            if eidx not in used:
                return nkey, eidx
        return None

    for idx, (a, b) in enumerate(segments):
        if idx in used:
            continue
        used.add(idx)
        ka, kb = _vkey(a), _vkey(b)
        pts = [QVector3D(a), QVector3D(b)]
        closed = False

        cur = kb
        while True:
            nxt = next_unused(cur)
            if nxt is None:
                break
            nkey, eidx = nxt
            used.add(eidx)
            pts.append(vpos[nkey])
            cur = nkey
            if cur == ka and len(pts) > 2:
                closed = True
                pts.pop()
                break

        if not closed:
            cur = ka
            while True:
                nxt = next_unused(cur)
                if nxt is None:
                    break
                nkey, eidx = nxt
                used.add(eidx)
                pts.insert(0, vpos[nkey])
                cur = nkey

        cleaned = [pts[0]]
        for p in pts[1:]:
            if (p - cleaned[-1]).length() > _WELD:
                cleaned.append(p)
        if closed and len(cleaned) > 2 and \
                (cleaned[0] - cleaned[-1]).length() <= _WELD:
            cleaned.pop()
        if len(cleaned) >= 2:
            paths.append(_Path(cleaned, closed))
    return paths


# ---------------------------------------------------------------------------
# Selection
# ---------------------------------------------------------------------------
def _selection(scene) -> list:
    try:
        return list(getattr(scene, "selection", None) or ())
    except Exception:
        return []


def _selected_profiles(scene) -> List[_Profile]:
    """Profiles: one face per selected group (the largest), or a face.

    Selection is meant to be done by GROUP: pick the group that holds the
    profile face. When a group has several faces (a solid), its largest face
    is used as the section, which is the flat one people mean in practice.
    Directly selected faces still work for convenience.
    """
    items = _selection(scene)
    profiles: List[_Profile] = []
    if not CORE_OK:
        return profiles

    for item in items:
        if not isinstance(item, Group):
            continue
        best = None
        best_area = -1.0
        try:
            for placement, matrix in iter_placements(item):
                mesh = getattr(placement, "mesh", None)
                for face in list(getattr(mesh, "faces", ()) or ()):
                    if getattr(face, "interior", False):
                        continue
                    outer = [_map_point(p, matrix) for p in face.vertices]
                    if len(outer) < 3 or any(p is None for p in outer):
                        continue
                    area = _newell(outer).length() * 0.5
                    if area > best_area:
                        best_area = area
                        best = (face, matrix, outer)
        except Exception as exc:
            dlog(f"skipping group profile: {exc}")
        if best is None:
            continue
        face, matrix, outer = best
        holes = [[_map_point(p, matrix) for p in loop] for loop in face.holes]
        if any(p is None for loop in holes for p in loop):
            holes = []
        try:
            profiles.append(_Profile(outer, holes, _face_color(face),
                                     _face_appearance(face)))
        except Exception as exc:
            dlog(f"skipping group profile face: {exc}")
    if profiles:
        return profiles

    for item in items:
        if isinstance(item, Face):
            try:
                profiles.append(_Profile(getattr(item, "vertices", ()),
                                         getattr(item, "holes", ()),
                                         _face_color(item),
                                         _face_appearance(item)))
            except Exception as exc:
                dlog(f"skipping face profile: {exc}")
    return profiles


def _edge_key(p0: QVector3D, p1: QVector3D):
    k0, k1 = _vkey(p0), _vkey(p1)
    return (k0, k1) if k0 <= k1 else (k1, k0)


def _profile_boundary_keys(scene) -> set:
    """Undirected edges belonging to the selected profile faces."""
    keys = set()
    for profile in _selected_profiles(scene):
        for loop in [profile.outer] + profile.holes:
            for index, point in enumerate(loop):
                keys.add(_edge_key(point, loop[(index + 1) % len(loop)]))
    return keys


def _set_hidden(entity, hide: bool) -> bool:
    """Hide a reference entity, keeping group visibility in sync."""
    try:
        entity.hidden = bool(hide)
        if hasattr(entity, "visible"):
            entity.visible = not bool(hide)
        return True
    except Exception as exc:
        dlog(f"could not {'hide' if hide else 'show'} reference: {exc}")
        return False


def _profile_group_ids(scene) -> set:
    """Placements that act as the profile (every selected group does)."""
    ids = set()
    if not CORE_OK:
        return ids
    for item in _selection(scene):
        if not isinstance(item, Group):
            continue
        try:
            for placement, _matrix in iter_placements(item):
                ids.add(id(placement))
        except Exception:
            pass
    return ids


def _selected_groups(scene) -> List[Group]:
    """Selected top-level groups, in scene order when possible."""
    if not CORE_OK:
        return []
    groups = [item for item in _selection(scene)
              if isinstance(item, Group) and not getattr(item, "hidden", False)]
    return groups


def _group_reference_normals(
        groups: Sequence[Group], plane: str) -> Optional[List[QVector3D]]:
    """Get each group's chosen local-plane normal in world space."""
    if plane == "XY":
        local_u, local_v = QVector3D(1.0, 0.0, 0.0), QVector3D(0.0, 1.0, 0.0)
    elif plane == "XZ":
        local_u, local_v = QVector3D(0.0, 0.0, 1.0), QVector3D(1.0, 0.0, 0.0)
    elif plane == "YZ":
        local_u, local_v = QVector3D(0.0, 1.0, 0.0), QVector3D(0.0, 0.0, 1.0)
    else:
        return None

    normals: List[QVector3D] = []
    for group in groups:
        u, v = QVector3D(local_u), QVector3D(local_v)
        matrix = getattr(group, "xform", None)
        if matrix is None:
            matrix = getattr(group, "axes", None)
        try:
            if matrix is not None:
                u = matrix.mapVector(u)
                v = matrix.mapVector(v)
        except Exception as exc:
            dlog(f"could not transform group reference plane: {exc}")
            return None
        normal = _normalized(QVector3D.crossProduct(u, v))
        if normal is None:
            return None
        normals.append(normal)
    return normals


def _selected_paths(scene, skip_ids=None,
                    skip_profile_edges: bool = True) -> List[_Path]:
    """Paths: directly selected loose edges plus every edge of a group.

    ``skip_ids`` leaves out placements whose edges must not be used as a
    path (the profile group, or the group being copied along the path).
    """
    segments: List[Tuple[QVector3D, QVector3D]] = []
    seen = set()
    skip_groups = set(_profile_group_ids(scene)) | set(skip_ids or ())
    profile_edges = (_profile_boundary_keys(scene)
                     if skip_profile_edges else set())

    def add(p0, p1) -> None:
        if p0 is None or p1 is None:
            return
        p0 = QVector3D(p0)
        p1 = QVector3D(p1)
        if (p1 - p0).length() < _WELD:
            return
        key = _edge_key(p0, p1)
        if key in profile_edges:
            return
        if key in seen:
            return
        seen.add(key)
        segments.append((p0, p1))

    for item in _selection(scene):
        if CORE_OK and isinstance(item, Edge):
            add(getattr(item.v0, "position", None),
                getattr(item.v1, "position", None))

    if not CORE_OK:
        return _chains(segments)
    for item in _selection(scene):
        if not isinstance(item, Group):
            continue
        try:
            for placement, matrix in iter_placements(item):
                if id(placement) in skip_groups:
                    continue
                mesh = getattr(placement, "mesh", None)
                for edge in list(getattr(mesh, "edges", ()) or ()):
                    add(_map_point(edge.v0.position, matrix),
                        _map_point(edge.v1.position, matrix))
        except Exception as exc:
            dlog(f"skipping group edges: {exc}")
    return _chains(segments)


# ---------------------------------------------------------------------------
# Sweep
# ---------------------------------------------------------------------------
def _stations_for(path: _Path) -> Tuple[List[QVector3D], Optional[QVector3D]]:
    """The path points exactly as selected, plus the first tangent.

    Nothing is added before the first point or after the last one: the
    sweep is tied to the shape of the lines, never extrapolated towards the
    profile face.
    """
    pts = [QVector3D(p) for p in path.points]
    if len(pts) < 2:
        return [], None
    first = _normalized(pts[1] - pts[0])
    if first is None:
        return [], None
    return pts, first


def _clean_loop(points: Sequence[QVector3D]) -> List[QVector3D]:
    clean: List[QVector3D] = []
    for p in points:
        if not clean or (p - clean[-1]).length() > _WELD:
            clean.append(p)
    while len(clean) > 1 and (clean[0] - clean[-1]).length() <= _WELD:
        clean.pop()
    return clean


def _add_face(mesh, points: Sequence[QVector3D],
              holes: Sequence[Sequence[QVector3D]] = (),
              outward: Optional[QVector3D] = None) -> bool:
    """Add one face, winding it so its normal points along ``outward``."""
    clean = _clean_loop(points)
    if len(clean) < 3:
        return False
    clean_holes = [h for h in (_clean_loop(loop) for loop in holes)
                   if len(h) >= 3]
    if outward is not None:
        normal = _normalized(_newell(clean))
        if normal is not None and float(
                QVector3D.dotProduct(normal, outward)) < 0.0:
            clean.reverse()
            clean_holes = [list(reversed(h)) for h in clean_holes]
    try:
        face = mesh.add_face(clean, clean_holes or None)
    except Exception as exc:
        dlog(f"add_face failed: {exc}")
        return False
    try:
        face.attrs["color"] = list(DEFAULT_COLOR)
    except Exception:
        pass
    return True


def _add_quad(mesh, quad: Sequence[QVector3D],
              outward: QVector3D) -> int:
    """Add a planar quad as one face; split a twisted one into triangles."""
    a, b, c, d = quad
    normal = _normalized(_newell([a, b, c, d]))
    planar = normal is not None
    if planar:
        for p in (b, c, d):
            if abs(float(QVector3D.dotProduct(p - a, normal))) > 1e-5:
                planar = False
                break
    if planar:
        return 1 if _add_face(mesh, [a, b, c, d], outward=outward) else 0
    added = 0
    if _add_face(mesh, [a, b, c], outward=outward):
        added += 1
    if _add_face(mesh, [a, c, d], outward=outward):
        added += 1
    return added


def _path_tangents(stations: Sequence[QVector3D],
                   closed: bool) -> List[QVector3D]:
    """Travel direction at every station, mitred at interior corners.

    Using the bisector at a corner keeps the two adjacent wall runs meeting
    on the mitre plane instead of twisting one section through the other.
    """
    n = len(stations)
    out: List[QVector3D] = []
    for i in range(n):
        if closed:
            d_in = stations[i] - stations[i - 1]
            d_out = stations[(i + 1) % n] - stations[i]
        elif i == 0:
            out.append(_normalized(stations[1] - stations[0]))
            continue
        elif i == n - 1:
            out.append(_normalized(stations[-1] - stations[-2]))
            continue
        else:
            d_in = stations[i] - stations[i - 1]
            d_out = stations[i + 1] - stations[i]
        incoming = _normalized(d_in)
        outgoing = _normalized(d_out)
        if incoming is None:
            out.append(outgoing)
        elif outgoing is None:
            out.append(incoming)
        else:
            bisector = _normalized(incoming + outgoing)
            out.append(bisector if bisector is not None else outgoing)
    return [t if t is not None else QVector3D(0.0, 0.0, 1.0) for t in out]


def _emit_sweep(mesh, profile: _Profile, stations: Sequence[QVector3D],
                closed: bool, cap_start: bool, cap_end: bool) -> int:
    """Rigid sweep of ``profile`` along ``stations``. Returns faces added."""
    if len(stations) < 2:
        return 0
    n = len(stations)
    tangents = _path_tangents(stations, closed)
    ref = tangents[0]

    rings: List[Tuple[List[QVector3D], List[List[QVector3D]]]] = []
    frames: List[Tuple[QVector3D, QVector3D]] = []
    # The profile's own normal follows the first edge, so the section stands
    # perpendicular to the path from the very first station.
    base = QQuaternion.rotationTo(profile.normal, ref)
    base_u = base.rotatedVector(profile.u)
    base_v = base.rotatedVector(profile.v)
    for i in range(n):
        rotation = QQuaternion.rotationTo(ref, tangents[i])
        u = rotation.rotatedVector(base_u)
        v = rotation.rotatedVector(base_v)
        frames.append((u, v))
        base_point = stations[i]
        outer = [base_point + u * x + v * y for (x, y) in profile.outer2d]
        holes = [[base_point + u * x + v * y for (x, y) in loop]
                 for loop in profile.holes2d]
        rings.append((outer, holes))

    added = 0
    span = n if closed else n - 1
    for i in range(span):
        j = (i + 1) % n
        outer_i, holes_i = rings[i]
        outer_j, holes_j = rings[j]
        u, v = frames[i]
        pairs = [(outer_i, outer_j, profile.outer2d, 1.0)]
        pairs += [(hi, hj, h2, -1.0) for hi, hj, h2
                  in zip(holes_i, holes_j, profile.holes2d)]
        for loop_i, loop_j, loop2d, sign in pairs:
            m = min(len(loop_i), len(loop_j), len(loop2d))
            for k in range(m):
                k2 = (k + 1) % m
                a, b = loop_i[k], loop_i[k2]
                c, d = loop_j[k2], loop_j[k]
                x0, y0 = loop2d[k]
                x1, y1 = loop2d[k2]
                radial = u * ((x0 + x1) * 0.5) + v * ((y0 + y1) * 0.5)
                outward = radial if sign > 0.0 else -radial
                if outward.length() < 1e-9:
                    outward = _normalized(b - a) or u
                added += _add_quad(mesh, [a, b, c, d], outward)

    if not closed:
        if cap_start:
            outer, holes = rings[0]
            if _add_face(mesh, outer, holes, outward=-ref):
                added += 1
        if cap_end:
            outer, holes = rings[-1]
            if _add_face(mesh, outer, holes, outward=tangents[-1]):
                added += 1
    return added


def _build_mesh(profiles: Sequence[_Profile], paths: Sequence[_Path],
                settings: dict) -> Tuple[Optional[Mesh], int, int]:
    """Sweep every profile along every path. Returns (mesh, sweeps, faces)."""
    mesh = Mesh()
    sweeps = 0
    faces = 0
    for profile in profiles:
        for path in paths:
            if path.closed and settings.get("skip_closed", False):
                continue
            stations, _first = _stations_for(path)
            face_start = len(getattr(mesh, "faces", ()) or ())
            added = _emit_sweep(
                mesh, profile, stations, path.closed,
                bool(settings.get("cap_start", True)),
                bool(settings.get("cap_end", True)))
            if added:
                sweeps += 1
                faces += added
                for face in list(getattr(mesh, "faces", ()) or ())[face_start:]:
                    _stamp_profile_appearance(face, profile)
    if faces == 0:
        return None, 0, 0
    try:
        mesh.prune_orphan_vertices()
    except Exception:
        pass
    for edge in getattr(mesh, "edges", ()) or ():
        try:
            if settings.get("soft_edges", False):
                edge.soft = True
        except Exception:
            pass
    return mesh, sweeps, faces


def _build_profile_copies(
        profiles: Sequence[_Profile], paths: Sequence[_Path],
        skip_closed: bool,
        align_to_path: bool, settings: dict) -> Tuple[Optional[Mesh], int]:
    """Place a face copy at evenly spaced stations along every path."""
    mesh = Mesh()
    copies = 0
    for profile in profiles:
        for path in paths:
            if path.closed and skip_closed:
                continue
            for target, tangent, _progress, scale, twist, twist_axis in \
                    _copy_samples(path, settings, align_to_path,
                                  profile.normal):
                rotation = (QQuaternion.rotationTo(profile.normal, tangent)
                            if align_to_path else None)

                def place(x: float, y: float) -> QVector3D:
                    offset = (profile.u * x + profile.v * y) * scale
                    if rotation is not None:
                        offset = rotation.rotatedVector(offset)
                    if abs(twist) > _EPS:
                        offset = QQuaternion.fromAxisAndAngle(
                            twist_axis, twist).rotatedVector(offset)
                    return target + offset

                outer = [place(x, y) for x, y in profile.outer2d]
                holes = [[place(x, y) for x, y in loop]
                         for loop in profile.holes2d]
                try:
                    face = mesh.add_face(outer, holes or None)
                except Exception as exc:
                    dlog(f"profile copy face failed: {exc}")
                    continue
                _stamp_profile_appearance(face, profile)
                copies += 1
    return (mesh if copies else None), copies


# ---------------------------------------------------------------------------
# Copy the selected group along the paths
# ---------------------------------------------------------------------------
def _bbox_center(mesh) -> Optional[QVector3D]:
    points = [v.position for v in getattr(mesh, "vertices", ()) or ()]
    if not points:
        return None
    xs = [p.x() for p in points]
    ys = [p.y() for p in points]
    zs = [p.z() for p in points]
    return QVector3D((min(xs) + max(xs)) * 0.5,
                     (min(ys) + max(ys)) * 0.5,
                     (min(zs) + max(zs)) * 0.5)


def _placement_matrix(anchor: QVector3D, target: QVector3D,
                      rotation: Optional[QQuaternion], scale: float = 1.0,
                      twist_degrees: float = 0.0,
                      twist_axis: Optional[QVector3D] = None) -> QMatrix4x4:
    matrix = QMatrix4x4()
    matrix.translate(QVector3D(target))
    if abs(twist_degrees) > _EPS and twist_axis is not None:
        matrix.rotate(float(twist_degrees), QVector3D(twist_axis))
    if rotation is not None:
        matrix.rotate(rotation)
    if abs(scale - 1.0) > _EPS:
        matrix.scale(float(scale))
    matrix.translate(-QVector3D(anchor))
    return matrix


def _copy_shared_attrs(source, target) -> None:
    for attr in ("layer", "ifc", "billboard", "text3d", "ext", "hidden",
                 "locked", "source"):
        try:
            value = getattr(source, attr, None)
            if attr in ("ifc", "text3d", "ext"):
                value = copy.deepcopy(value) if value else None
            setattr(target, attr, value)
        except Exception:
            pass
    try:
        material = getattr(source, "material", None)
        target.material = copy.deepcopy(material) if material else None
    except Exception:
        pass
    try:
        target.images = list(getattr(source, "images", None) or ())
    except Exception:
        pass


def _shared_placement(group):
    placement = Group(group.mesh, name=getattr(group, "name", None))
    xform = getattr(group, "xform", None)
    placement.xform = QMatrix4x4(xform) if xform is not None else QMatrix4x4()
    placement.component = bool(getattr(group, "component", False))
    _copy_shared_attrs(group, placement)
    placement.children = [
        _shared_placement(child)
        for child in (getattr(group, "children", None) or ())
    ]
    return placement


def _component_instance(prototype, matrix):
    base = (QMatrix4x4(prototype.xform)
            if getattr(prototype, "xform", None) is not None
            else QMatrix4x4())
    instance = Group(prototype.mesh, name=getattr(prototype, "name", None))
    instance.xform = QMatrix4x4(matrix) * base
    instance.component = True
    _copy_shared_attrs(prototype, instance)
    instance.children = [
        _shared_placement(child)
        for child in (getattr(prototype, "children", None) or ())
    ]
    return instance


def _vertex_tangent(points: Sequence[QVector3D], closed: bool,
                    i: int) -> Optional[QVector3D]:
    n = len(points)
    if i < n - 1:
        direction = points[i + 1] - points[i]
    elif closed:
        direction = points[0] - points[i]
    else:
        direction = points[i] - points[i - 1]
    return _normalized(direction)


def _path_segments(path: _Path):
    pts = [QVector3D(p) for p in path.points]
    n = len(pts)
    segs = []
    total = 0.0
    for i in range(n if path.closed else n - 1):
        a = pts[i]
        b = pts[(i + 1) % n]
        length = (b - a).length()
        if length > _WELD:
            segs.append((a, b, length, total))
            total += length
    return segs, total


def _point_at(segs, s: float):
    for a, b, length, start in segs:
        if s <= start + length + 1e-9:
            t = min(max((s - start) / length, 0.0), 1.0)
            tangent = _normalized(b - a)
            if tangent is None:
                return None
            return a + (b - a) * t, tangent
    if not segs:
        return None
    a, b, _length, _start = segs[-1]
    tangent = _normalized(b - a)
    return (QVector3D(b), tangent) if tangent is not None else None


def _path_samples(
        path: _Path, distribution: str, count: int, spacing: float,
        start_margin: float = 0.0, end_margin: float = 0.0
        ) -> List[Tuple[QVector3D, QVector3D, float]]:
    """(point, tangent, normalized distance) samples along ``path``."""
    pts = [QVector3D(p) for p in path.points]
    if len(pts) < 2:
        return []

    segs, total = _path_segments(path)
    if not segs or total <= _WELD:
        return []
    start = max(float(start_margin), 0.0) if not path.closed else 0.0
    end = total - (max(float(end_margin), 0.0) if not path.closed else 0.0)
    if start >= end:
        return []

    if distribution == "vertices":
        out = []
        distance = 0.0
        for i, point in enumerate(pts):
            if not path.closed and (distance < start - _EPS
                                    or distance > end + _EPS):
                if i < len(pts) - 1:
                    distance += (pts[i + 1] - point).length()
                continue
            tangent = _vertex_tangent(pts, path.closed, i)
            if tangent is not None:
                span = total if path.closed else end - start
                progress = distance / span if path.closed else (
                    (distance - start) / span)
                out.append((point, tangent, min(max(progress, 0.0), 1.0)))
            if i < len(pts) - 1:
                distance += (pts[i + 1] - point).length()
        return out

    positions: List[float] = []
    if distribution == "spacing":
        step = max(float(spacing), _WELD)
        steps = int((end - start) / step + 1e-9)
        positions = [start + i * step for i in range(steps + 1)]
        if path.closed:
            positions = [s for s in positions if s < total - _WELD]
    else:  # even count
        copies = max(int(count), 1)
        if copies == 1:
            positions = [start]
        elif path.closed:
            positions = [total * i / copies for i in range(copies)]
        else:
            positions = [start + (end - start) * i / (copies - 1)
                         for i in range(copies)]
    out = []
    for s in positions:
        sample = _point_at(segs, s)
        if sample is not None:
            progress = s / total if path.closed else (s - start) / (end - start)
            out.append((sample[0], sample[1],
                        min(max(progress, 0.0), 1.0)))
    return out


def _path_offset_frame(tangent: QVector3D):
    up = QVector3D(0.0, 0.0, 1.0)
    up = _normalized(up - tangent * QVector3D.dotProduct(up, tangent))
    if up is None:
        fallback = QVector3D(1.0, 0.0, 0.0)
        up = _normalized(
            fallback - tangent * QVector3D.dotProduct(fallback, tangent))
    if up is None:
        return None, None
    side = _normalized(QVector3D.crossProduct(up, tangent))
    return side, up


def _copy_samples(path: _Path, settings: dict, align_to_path: bool,
                  fixed_normal: QVector3D):
    samples = _path_samples(
        path, str(settings.get("distribution", "count")),
        int(settings.get("count", 3)), float(settings.get("spacing", 1.0)),
        float(settings.get("start_margin", 0.0)),
        float(settings.get("end_margin", 0.0)))
    rows = (max(int(settings.get("row_count", 1)), 1)
            if settings.get("multiple_rows", False) else 1)
    use_offset = bool(settings.get("use_offset", False))
    side_offset = float(settings.get("side_offset", 0.0)) if use_offset else 0.0
    up_offset = float(settings.get("up_offset", 0.0)) if use_offset else 0.0
    row_spacing = float(settings.get("row_spacing", 1.0))
    for point, tangent, progress in samples:
        frame_side, frame_up = _path_offset_frame(tangent)
        for row in range(rows):
            target = QVector3D(point)
            if frame_side is not None and frame_up is not None:
                lateral = side_offset + (row - (rows - 1) * 0.5) * row_spacing
                target = target + frame_side * lateral + frame_up * up_offset
            scale = 1.0
            if settings.get("use_scale", False):
                start_scale = float(settings.get("scale_start", 1.0))
                end_scale = float(settings.get("scale_end", 1.0))
                scale = start_scale + (end_scale - start_scale) * progress
            twist = (float(settings.get("twist_degrees", 0.0)) * progress
                     if settings.get("use_twist", False) else 0.0)
            twist_axis = tangent if align_to_path else fixed_normal
            yield target, tangent, progress, scale, twist, twist_axis


def _transform_copy(src_mesh, anchor: QVector3D, target: QVector3D,
                    rotation: Optional[QQuaternion], scale: float = 1.0,
                    twist_degrees: float = 0.0,
                    twist_axis: Optional[QVector3D] = None) -> Mesh:
    dst = Mesh()
    for face in list(getattr(src_mesh, "faces", ()) or ()):
        def place(point):
            offset = (QVector3D(point) - anchor) * scale
            if rotation is not None:
                offset = rotation.rotatedVector(offset)
            if abs(twist_degrees) > _EPS and twist_axis is not None:
                offset = QQuaternion.fromAxisAndAngle(
                    twist_axis, twist_degrees).rotatedVector(offset)
            return target + offset

        outer = [place(p) for p in face.vertices]
        holes = [[place(p) for p in loop] for loop in face.holes]
        try:
            new_face = dst.add_face(outer, holes or None)
        except Exception as exc:
            dlog(f"copy face failed: {exc}")
            continue
        try:
            new_face.attrs.update(
                {k: (list(v) if isinstance(v, (list, tuple)) else v)
                 for k, v in (getattr(face, "attrs", None) or {}).items()})
        except Exception:
            pass
    return dst


def _build_copies(groups: Sequence[Group], paths: Sequence[_Path],
                  reference_normals: Sequence[QVector3D],
                  settings: dict,
                  align_to_path: bool) -> List[Tuple[Mesh, str]]:
    """Copies of every group along every path. Returns (mesh, name) pairs."""
    from core.group import world_mesh

    copies: List[Tuple[Mesh, str]] = []
    for group, reference_normal in zip(groups, reference_normals):
        try:
            source = world_mesh(group)
        except Exception as exc:
            dlog(f"world_mesh failed: {exc}")
            continue
        anchor = _bbox_center(source)
        if anchor is None:
            continue
        for path in paths:
            if path.closed and settings.get("skip_closed", False):
                continue
            for target, path_tangent, _progress, scale, twist, twist_axis in \
                    _copy_samples(path, settings, align_to_path,
                                  reference_normal):
                rotation = (QQuaternion.rotationTo(
                    reference_normal, path_tangent) if align_to_path else None)
                mesh = _transform_copy(
                    source, anchor, target, rotation, scale, twist, twist_axis)
                if mesh.faces:
                    copies.append((mesh, f"{group.name} · copy"))
    return copies


def _build_group_component_placements(
        groups: Sequence[Group], paths: Sequence[_Path],
        reference_normals: Sequence[QVector3D], settings: dict,
        align_to_path: bool):
    from core.group import world_mesh

    placements = []
    for group, reference_normal in zip(groups, reference_normals):
        try:
            source = world_mesh(group)
        except Exception as exc:
            dlog(f"world_mesh failed for component copies: {exc}")
            continue
        anchor = _bbox_center(source)
        if anchor is None:
            continue
        for path in paths:
            if path.closed and settings.get("skip_closed", False):
                continue
            for target, tangent, _progress, scale, twist, twist_axis in \
                    _copy_samples(path, settings, align_to_path,
                                  reference_normal):
                rotation = (QQuaternion.rotationTo(reference_normal, tangent)
                            if align_to_path else None)
                placements.append((group, _placement_matrix(
                    anchor, target, rotation, scale, twist, twist_axis)))
    return placements


def _build_profile_component_placements(
        profiles: Sequence[_Profile], paths: Sequence[_Path],
        skip_closed: bool, align_to_path: bool,
        settings: dict):
    prototypes = []
    placements = []
    for profile in profiles:
        mesh = Mesh()
        try:
            face = mesh.add_face(profile.outer, profile.holes or None)
            _stamp_profile_appearance(face, profile)
        except Exception as exc:
            dlog(f"profile component definition failed: {exc}")
            continue
        prototype = Group(mesh, name="Profile Face")
        prototypes.append(prototype)
        for path in paths:
            if path.closed and skip_closed:
                continue
            for target, tangent, _progress, scale, twist, twist_axis in \
                    _copy_samples(path, settings, align_to_path,
                                  profile.normal):
                rotation = (QQuaternion.rotationTo(profile.normal, tangent)
                            if align_to_path else None)
                placements.append((
                    prototype,
                    _placement_matrix(profile.centroid, target, rotation,
                                      scale, twist, twist_axis),
                ))
    return prototypes, placements


def _component_import_command(
        prototypes: Sequence[Group], placements, add_prototypes: bool,
        remove_prototypes: bool, layer=None, after_create=None):
    commands = []
    if add_prototypes:
        def add_definitions(scene):
            for prototype in prototypes:
                if layer is not None:
                    prototype.layer = layer
                scene.groups.append(prototype)
        commands.append(SnapshotImport(add_definitions))

    for prototype in prototypes:
        if not getattr(prototype, "component", False):
            commands.append(GroupToComponentCommand(prototype))

    def create_instances(scene):
        made = []
        for prototype, matrix in placements:
            instance = _component_instance(prototype, matrix)
            scene.groups.append(instance)
            made.append(instance)
        if remove_prototypes:
            for prototype in prototypes:
                if prototype in scene.groups:
                    scene.groups.remove(prototype)
        try:
            scene.selection.clear()
            for instance in made:
                scene.selection.add(instance)
        except Exception:
            pass
        if after_create is not None:
            after_create(scene)

    commands.append(SnapshotImport(create_instances))
    return (commands[0] if len(commands) == 1
            else CompoundCommand(commands))


def _selected_reference_entities(scene):
    selected_items = _selection(scene)
    profile_edges = _profile_boundary_keys(scene)
    groups = [item for item in selected_items if isinstance(item, Group)]
    faces = [item for item in selected_items if isinstance(item, Face)]
    edges = []
    for item in selected_items:
        if not isinstance(item, Edge):
            continue
        p0 = getattr(getattr(item, "v0", None), "position", None)
        p1 = getattr(getattr(item, "v1", None), "position", None)
        if p0 is not None and p1 is not None \
                and _edge_key(p0, p1) not in profile_edges:
            edges.append(item)
    return groups, faces, edges


def _hide_reference_entities(references, settings) -> None:
    groups, faces, edges = references
    if settings.get("hide_reference_face", False):
        for reference in groups + faces:
            _set_hidden(reference, True)
    if settings.get("hide_reference_lines", False):
        for reference in edges:
            _set_hidden(reference, True)


def _run(viewport, settings: dict) -> bool:
    scene = getattr(viewport, "scene", None)
    if scene is None:
        return False
    mode = str(settings.get("mode", "sweep"))
    use_components = bool(settings.get("components", False)
                          and COMPONENTS_SUPPORTED)

    if mode in _GROUP_COPY_MODES:
        groups = _selected_groups(scene)
        if not groups:
            ulog(viewport, PLUGIN_NAME,
                 "Select the group you want to copy along the path.")
            return False
        reference_normals = _group_reference_normals(
            groups, str(settings.get("reference_plane", "XY")))
        if reference_normals is None:
            ulog(viewport, PLUGIN_NAME,
                 "Could not determine the normal of the selected reference "
                 "plane for each group.")
            return False
        skip = set()
        for group in groups:
            for placement, _matrix in iter_placements(group):
                skip.add(id(placement))
        paths = _selected_paths(scene, skip, skip_profile_edges=False)
        if not paths:
            ulog(viewport, PLUGIN_NAME,
                 "Select one or more edges to use as the path.")
            return False
        align_to_path = mode == "copy"
        if use_components:
            placements = _build_group_component_placements(
                groups, paths, reference_normals, settings, align_to_path)
            if not placements:
                ulog(viewport, PLUGIN_NAME,
                     "Nothing was generated. Check the groups and paths.")
                return False
            prototypes = []
            for prototype, _matrix in placements:
                if not any(prototype is existing for existing in prototypes):
                    prototypes.append(prototype)
            command = _component_import_command(
                prototypes, placements, add_prototypes=False,
                remove_prototypes=False)
            result_count = len(placements)
            summary = f"{result_count} component instance(s)"
        else:
            copies = _build_copies(
                groups, paths, reference_normals, settings, align_to_path)
            if not copies:
                ulog(viewport, PLUGIN_NAME,
                     "Nothing was generated. Check the groups and paths.")
                return False

            def mutate(current_scene):
                made = []
                for mesh, name in copies:
                    group = Group(mesh, name=name)
                    try:
                        group.layer = getattr(current_scene, "active_layer", None)
                    except Exception:
                        pass
                    current_scene.groups.append(group)
                    made.append(group)
                try:
                    current_scene.selection.clear()
                    for group in made:
                        current_scene.selection.add(group)
                except Exception:
                    pass

            command = SnapshotImport(mutate)
            result_count = len(copies)
            summary = f"{result_count} copy(ies)"
    elif mode in _FACE_COPY_MODES:
        profiles = _selected_profiles(scene)
        paths = _selected_paths(scene)
        if not profiles:
            ulog(viewport, PLUGIN_NAME,
                 "Select the group that holds the profile face.")
            return False
        if not paths:
            ulog(viewport, PLUGIN_NAME,
                 "Select one or more edges to use as the path.")
            return False

        align_to_path = mode == "face_copy"
        references = _selected_reference_entities(scene)
        if use_components:
            prototypes, placements = _build_profile_component_placements(
                profiles, paths, bool(settings.get("skip_closed", False)),
                align_to_path, settings)
            if not placements:
                ulog(viewport, PLUGIN_NAME,
                     "Nothing was generated. Check the profile and paths.")
                return False
            command = _component_import_command(
                prototypes, placements, add_prototypes=True,
                remove_prototypes=True,
                layer=getattr(scene, "active_layer", None),
                after_create=lambda current_scene: _hide_reference_entities(
                    references, settings))
            result_count = len(placements)
            summary = f"{result_count} face component instance(s)"
        else:
            mesh, result_count = _build_profile_copies(
                profiles, paths, bool(settings.get("skip_closed", False)),
                align_to_path, settings)
            if mesh is None or not result_count:
                ulog(viewport, PLUGIN_NAME,
                     "Nothing was generated. Check the profile and paths.")
                return False

            def mutate(current_scene):
                group = Group(mesh, name="Profile Face Copies")
                try:
                    group.layer = getattr(current_scene, "active_layer", None)
                except Exception:
                    pass
                current_scene.groups.append(group)
                try:
                    current_scene.selection.clear()
                    current_scene.selection.add(group)
                except Exception:
                    pass
                _hide_reference_entities(references, settings)

            command = SnapshotImport(mutate)
            summary = f"{result_count} face copy(ies)"
    else:
        profiles = _selected_profiles(scene)
        paths = _selected_paths(scene)
        if not profiles:
            ulog(viewport, PLUGIN_NAME,
                 "Select the group that holds the profile face.")
            return False
        if not paths:
            ulog(viewport, PLUGIN_NAME,
                 "Select one or more edges to use as the path.")
            return False
        mesh, sweeps, result_count = _build_mesh(profiles, paths, settings)
        if mesh is None or not result_count:
            ulog(viewport, PLUGIN_NAME,
                 "Nothing was generated. Check that the edges are not "
                 "zero-length and that the profile is a valid face.")
            return False
        references = _selected_reference_entities(scene)

        def mutate(current_scene):
            group = Group(mesh, name=PLUGIN_NAME)
            try:
                group.layer = getattr(current_scene, "active_layer", None)
            except Exception:
                pass
            current_scene.groups.append(group)
            try:
                current_scene.selection.clear()
                current_scene.selection.add(group)
            except Exception:
                pass
            _hide_reference_entities(references, settings)

        command = SnapshotImport(mutate)
        summary = f"{sweeps} sweep(s), {result_count} face(s)"

    viewport.history.execute(command)
    if getattr(viewport.history, "last_error", None):
        ulog(viewport, "History Error", str(viewport.history.last_error))
        return False

    notify = getattr(viewport, "notify_scene_changed", None)
    if callable(notify):
        notify()
    viewport.update()
    try:
        viewport.flash_status(f"{PLUGIN_NAME}: {summary}.", 6000)
    except Exception:
        pass
    dlog(f"OK [{mode}]: {summary}")
    return True


# ---------------------------------------------------------------------------
# UI panel
# ---------------------------------------------------------------------------
class ProfileAlongEdgesPanel:
    def __init__(self, app) -> None:
        self._app = app
        self.widget = QWidget()
        self._build()

    def _build(self) -> None:
        root = QVBoxLayout(self.widget)
        root.setContentsMargins(8, 8, 8, 8)
        root.setSpacing(8)

        box = QGroupBox(PLUGIN_NAME)
        form = QFormLayout(box)

        self.mode_combo = QComboBox()
        self.mode_combo.addItems([
            "Sweep the face (profile)",
            "Copy the group along the path",
            "Parallel copy the group along the path",
            "Copy the face along the path",
            "Parallel copy the face along the path",
        ])
        self.mode_combo.currentIndexChanged.connect(self._update_mode)
        form.addRow("Mode", self.mode_combo)

        self.hint = QLabel()
        self.hint.setWordWrap(True)
        self.hint.setTextFormat(Qt.RichText)
        form.addRow(self.hint)

        # --- sweep controls ------------------------------------------------
        self.sweep_box = QWidget()
        sweep_form = QFormLayout(self.sweep_box)
        sweep_form.setContentsMargins(0, 0, 0, 0)

        self.cap_start_cb = QCheckBox("Cap the start (profile end)")
        self.cap_start_cb.setChecked(True)
        sweep_form.addRow(self.cap_start_cb)

        self.cap_end_cb = QCheckBox("Cap the far end")
        self.cap_end_cb.setChecked(True)
        sweep_form.addRow(self.cap_end_cb)

        self.soft_cb = QCheckBox("Smooth (soft) side edges")
        self.soft_cb.setChecked(False)
        sweep_form.addRow(self.soft_cb)

        self.skip_closed_cb = QCheckBox("Skip closed paths")
        self.skip_closed_cb.setChecked(False)
        self.skip_closed_cb.setToolTip(
            "Ignore edge loops that close on themselves.")
        sweep_form.addRow(self.skip_closed_cb)
        form.addRow(self.sweep_box)

        self.reference_box = QWidget()
        reference_form = QFormLayout(self.reference_box)
        reference_form.setContentsMargins(0, 0, 0, 0)
        self.hide_reference_face_cb = QCheckBox(
            "Hide the reference face after operation")
        reference_form.addRow(self.hide_reference_face_cb)

        self.hide_reference_lines_cb = QCheckBox(
            "Hide the reference lines after operation")
        reference_form.addRow(self.hide_reference_lines_cb)
        form.addRow(self.reference_box)

        # --- copy controls -------------------------------------------------
        self.copy_box = QWidget()
        copy_form = QFormLayout(self.copy_box)
        copy_form.setContentsMargins(0, 0, 0, 0)

        self.reference_plane_combo = QComboBox()
        self.reference_plane_combo.addItems([
            "XY (normal +Z)", "XZ (normal +Y)", "YZ (normal +X)",
        ])
        copy_form.addRow("Reference plane", self.reference_plane_combo)

        self.dist_combo = QComboBox()
        self.dist_combo.addItems(["At path vertices", "Even count",
                                  "Fixed spacing"])
        self.dist_combo.setCurrentIndex(1)
        self.dist_combo.currentIndexChanged.connect(self._update_distribution)
        copy_form.addRow("Distribution", self.dist_combo)

        self.count_spin = QSpinBox()
        self.count_spin.setRange(1, 1000)
        self.count_spin.setValue(3)
        copy_form.addRow("Copies", self.count_spin)

        self.spacing_spin = QDoubleSpinBox()
        self.spacing_spin.setRange(0.001, 10000.0)
        self.spacing_spin.setDecimals(3)
        self.spacing_spin.setSingleStep(0.1)
        self.spacing_spin.setValue(1.0)
        self.spacing_spin.setSuffix(" m")
        copy_form.addRow("Spacing", self.spacing_spin)

        self.skip_closed_copy_cb = QCheckBox("Skip closed paths")
        self.skip_closed_copy_cb.setChecked(False)
        copy_form.addRow(self.skip_closed_copy_cb)
        form.addRow(self.copy_box)

        # --- face copy controls -------------------------------------------
        self.face_copy_box = QWidget()
        face_copy_form = QFormLayout(self.face_copy_box)
        face_copy_form.setContentsMargins(0, 0, 0, 0)

        self.face_count_spin = QSpinBox()
        self.face_count_spin.setRange(1, 1000)
        self.face_count_spin.setValue(3)
        face_copy_form.addRow("Face copies per path", self.face_count_spin)

        self.skip_closed_face_cb = QCheckBox("Skip closed paths")
        self.skip_closed_face_cb.setChecked(False)
        face_copy_form.addRow(self.skip_closed_face_cb)
        form.addRow(self.face_copy_box)

        self.special_box = QGroupBox("Special modes")
        special_form = QFormLayout(self.special_box)

        self.twist_cb = QCheckBox("Twist along path")
        self.twist_spin = QDoubleSpinBox()
        self.twist_spin.setRange(-3600.0, 3600.0)
        self.twist_spin.setDecimals(1)
        self.twist_spin.setSingleStep(15.0)
        self.twist_spin.setValue(360.0)
        self.twist_spin.setSuffix("° total")
        self.twist_spin.setToolTip(
            "Total twist from the first to the last copy. Parallel modes "
            "twist around the fixed reference normal.")
        self.twist_cb.toggled.connect(self.twist_spin.setEnabled)
        special_form.addRow(self.twist_cb, self.twist_spin)

        self.offset_cb = QCheckBox("Offset from path")
        self.side_offset_spin = QDoubleSpinBox()
        self.side_offset_spin.setRange(-10000.0, 10000.0)
        self.side_offset_spin.setDecimals(3)
        self.side_offset_spin.setSingleStep(0.1)
        self.side_offset_spin.setSuffix(" m side")
        self.up_offset_spin = QDoubleSpinBox()
        self.up_offset_spin.setRange(-10000.0, 10000.0)
        self.up_offset_spin.setDecimals(3)
        self.up_offset_spin.setSingleStep(0.1)
        self.up_offset_spin.setSuffix(" m up")
        self.side_offset_spin.setToolTip(
            "Side direction is derived from each path tangent and world up.")
        self.up_offset_spin.setToolTip(
            "Up is projected from the world Z axis onto the plane "
            "perpendicular to the path.")
        self.offset_cb.toggled.connect(self.side_offset_spin.setEnabled)
        self.offset_cb.toggled.connect(self.up_offset_spin.setEnabled)
        offset_inputs = QWidget()
        offset_layout = QVBoxLayout(offset_inputs)
        offset_layout.setContentsMargins(0, 0, 0, 0)
        offset_layout.addWidget(self.side_offset_spin)
        offset_layout.addWidget(self.up_offset_spin)
        special_form.addRow(self.offset_cb, offset_inputs)

        margins = QWidget()
        margins_layout = QVBoxLayout(margins)
        margins_layout.setContentsMargins(0, 0, 0, 0)
        self.start_margin_spin = QDoubleSpinBox()
        self.start_margin_spin.setRange(0.0, 10000.0)
        self.start_margin_spin.setDecimals(3)
        self.start_margin_spin.setSingleStep(0.1)
        self.start_margin_spin.setSuffix(" m from start")
        self.end_margin_spin = QDoubleSpinBox()
        self.end_margin_spin.setRange(0.0, 10000.0)
        self.end_margin_spin.setDecimals(3)
        self.end_margin_spin.setSingleStep(0.1)
        self.end_margin_spin.setSuffix(" m from end")
        self.start_margin_spin.setToolTip(
            "Margins are measured along open paths; closed paths ignore them.")
        self.end_margin_spin.setToolTip(
            "Margins are measured along open paths; closed paths ignore them.")
        margins_layout.addWidget(self.start_margin_spin)
        margins_layout.addWidget(self.end_margin_spin)
        special_form.addRow("Start/end margins", margins)

        self.scale_cb = QCheckBox("Scale along path")
        self.scale_start_spin = QDoubleSpinBox()
        self.scale_start_spin.setRange(0.001, 10000.0)
        self.scale_start_spin.setDecimals(3)
        self.scale_start_spin.setValue(1.0)
        self.scale_start_spin.setSuffix("x at start")
        self.scale_start_spin.setToolTip(
            "Uniform scale multiplier for the first copy.")
        self.scale_end_spin = QDoubleSpinBox()
        self.scale_end_spin.setRange(0.001, 10000.0)
        self.scale_end_spin.setDecimals(3)
        self.scale_end_spin.setValue(1.0)
        self.scale_end_spin.setSuffix("x at end")
        self.scale_end_spin.setToolTip(
            "Uniform scale multiplier for the last copy.")
        self.scale_cb.toggled.connect(self.scale_start_spin.setEnabled)
        self.scale_cb.toggled.connect(self.scale_end_spin.setEnabled)
        scale_inputs = QWidget()
        scale_layout = QVBoxLayout(scale_inputs)
        scale_layout.setContentsMargins(0, 0, 0, 0)
        scale_layout.addWidget(self.scale_start_spin)
        scale_layout.addWidget(self.scale_end_spin)
        special_form.addRow(self.scale_cb, scale_inputs)

        self.rows_cb = QCheckBox("Multiple rows")
        self.row_count_spin = QSpinBox()
        self.row_count_spin.setRange(2, 1000)
        self.row_count_spin.setValue(3)
        self.row_spacing_spin = QDoubleSpinBox()
        self.row_spacing_spin.setRange(0.001, 10000.0)
        self.row_spacing_spin.setDecimals(3)
        self.row_spacing_spin.setSingleStep(0.1)
        self.row_spacing_spin.setValue(1.0)
        self.row_spacing_spin.setSuffix(" m row spacing")
        self.row_spacing_spin.setToolTip(
            "Rows are centered around the path and spaced laterally.")
        self.rows_cb.toggled.connect(self.row_count_spin.setEnabled)
        self.rows_cb.toggled.connect(self.row_spacing_spin.setEnabled)
        row_inputs = QWidget()
        row_layout = QVBoxLayout(row_inputs)
        row_layout.setContentsMargins(0, 0, 0, 0)
        row_layout.addWidget(self.row_count_spin)
        row_layout.addWidget(self.row_spacing_spin)
        special_form.addRow(self.rows_cb, row_inputs)
        self.twist_spin.setEnabled(False)
        self.side_offset_spin.setEnabled(False)
        self.up_offset_spin.setEnabled(False)
        self.scale_start_spin.setEnabled(False)
        self.scale_end_spin.setEnabled(False)
        self.row_count_spin.setEnabled(False)
        self.row_spacing_spin.setEnabled(False)
        form.addRow(self.special_box)

        self.component_box = QWidget()
        component_form = QFormLayout(self.component_box)
        component_form.setContentsMargins(0, 0, 0, 0)
        self.components_cb = QCheckBox("Create reference copies as components")
        self.components_cb.setChecked(False)
        self.components_cb.setToolTip(
            "Copies share a component definition with their source reference. "
            "For face modes, each selected profile face gets its own "
            "component definition.")
        if not COMPONENTS_SUPPORTED:
            self.components_cb.setEnabled(False)
            self.components_cb.setToolTip(
                "This IngeTrazo version has no component commands.")
        component_form.addRow(self.components_cb)
        form.addRow(self.component_box)

        self.button = QPushButton("Profile along edges")
        self.button.setStyleSheet(
            "font-weight: bold; padding: 10px; background-color: #2a6; "
            "color: white; font-size: 13px;"
        )
        self.button.setEnabled(False)
        self.button.clicked.connect(self._do)
        form.addRow(self.button)
        root.addWidget(box)

        self.status = QLabel("Ready.")
        self.status.setWordWrap(True)
        root.addWidget(self.status)
        root.addStretch(1)

        self._update_distribution()
        self._update_mode()

    # -- mode / distribution -------------------------------------------
    def _mode(self) -> str:
        return ("sweep", "copy", "parallel_copy", "face_copy",
                "parallel_face_copy")[
            self.mode_combo.currentIndex()]

    def _update_mode(self, *_args) -> None:
        mode = self._mode()
        group_copy = mode in _GROUP_COPY_MODES
        face_copy = mode in _FACE_COPY_MODES
        copy_mode = group_copy or face_copy
        self.sweep_box.setVisible(mode == "sweep")
        self.reference_box.setVisible(mode == "sweep" or face_copy)
        self.copy_box.setVisible(group_copy)
        self.face_copy_box.setVisible(face_copy)
        self.special_box.setVisible(copy_mode)
        self.component_box.setVisible(copy_mode)
        self.button.setText({
            "sweep": "Profile along edges",
            "copy": "Copy group along path",
            "parallel_copy": "Parallel copy the group along the path",
            "face_copy": "Copy face along path",
            "parallel_face_copy": "Parallel copy the face along the path",
        }[mode])
        if group_copy:
            direction = (
                "follows the path tangent" if mode == "copy" else
                "stays fixed and does not rotate with the path")
            self.hint.setText(
                "<b>Select the group</b> and the <b>edges</b> (the path). "
                "Choose a plane relative to the group. Its normal "
                f"{direction}.")
        elif face_copy:
            direction = (
                "follows the path tangent" if mode == "face_copy" else
                "stays fixed and does not rotate with the path")
            self.hint.setText(
                "<b>Select the group</b> that holds the reference face and "
                "the <b>edges</b> (the path).<br>"
                "The face is copied the requested number of times along "
                f"each path, evenly spaced; its normal {direction}.")
        else:
            self.hint.setText(
                "<b>Select the group</b> that holds the profile face and the "
                "<b>edges</b> (the path).<br>"
                "Connected edges are joined into one path; each path sweeps "
                "the profile as a rigid section.<br>"
                "The profile's own edges are excluded from the paths.<br>"
                "The sweep starts and ends exactly on the selected edges.")
        self.refresh()

    def _update_distribution(self, *_args) -> None:
        index = self.dist_combo.currentIndex()
        self.count_spin.setEnabled(index == 1)
        self.spacing_spin.setEnabled(index == 2)

    # -- state ----------------------------------------------------------
    def refresh(self) -> None:
        try:
            scene = self._app.scene
            if self._mode() in _GROUP_COPY_MODES:
                groups = _selected_groups(scene)
                reference_normals = _group_reference_normals(
                    groups, self._reference_plane())
                skip = set()
                for group in groups:
                    for placement, _matrix in iter_placements(group):
                        skip.add(id(placement))
                paths = _selected_paths(scene, skip, skip_profile_edges=False)
                self.status.setText(
                    f"{len(groups)} group(s), "
                    f"{len(paths)} path(s).")
                self.button.setEnabled(
                    bool(groups) and reference_normals is not None
                    and bool(paths))
            else:
                profiles = _selected_profiles(scene)
                paths = _selected_paths(scene)
                self.status.setText(
                    f"{len(profiles)} profile face(s), {len(paths)} path(s).")
                self.button.setEnabled(bool(profiles) and bool(paths))
        except Exception:
            self.button.setEnabled(False)
            self.status.setText("Ready.")

    def _reference_plane(self) -> str:
        return ("XY", "XZ", "YZ")[
            max(0, min(self.reference_plane_combo.currentIndex(), 2))]

    def _settings(self) -> dict:
        distributions = ["vertices", "count", "spacing"]
        index = self.dist_combo.currentIndex()
        mode = self._mode()
        group_copy = mode in _GROUP_COPY_MODES
        face_copy = mode in _FACE_COPY_MODES
        skip_closed = (
            self.skip_closed_copy_cb.isChecked() if group_copy else
            self.skip_closed_face_cb.isChecked() if face_copy else
            self.skip_closed_cb.isChecked())
        return {
            "mode": mode,
            "cap_start": self.cap_start_cb.isChecked(),
            "cap_end": self.cap_end_cb.isChecked(),
            "soft_edges": self.soft_cb.isChecked(),
            "hide_reference_face": self.hide_reference_face_cb.isChecked(),
            "hide_reference_lines": self.hide_reference_lines_cb.isChecked(),
            "skip_closed": skip_closed,
            "reference_plane": self._reference_plane(),
            "components": self.components_cb.isChecked(),
            "use_twist": self.twist_cb.isChecked(),
            "twist_degrees": self.twist_spin.value(),
            "use_offset": self.offset_cb.isChecked(),
            "side_offset": self.side_offset_spin.value(),
            "up_offset": self.up_offset_spin.value(),
            "start_margin": self.start_margin_spin.value(),
            "end_margin": self.end_margin_spin.value(),
            "use_scale": self.scale_cb.isChecked(),
            "scale_start": self.scale_start_spin.value(),
            "scale_end": self.scale_end_spin.value(),
            "multiple_rows": self.rows_cb.isChecked(),
            "row_count": self.row_count_spin.value(),
            "row_spacing": self.row_spacing_spin.value(),
            "distribution": distributions[max(0, min(index, 2))],
            "count": (self.face_count_spin.value() if face_copy
                      else self.count_spin.value()),
            "spacing": self.spacing_spin.value(),
        }

    def _do(self) -> None:
        try:
            _run(self._app.viewport, self._settings())
        except Exception as exc:  # pragma: no cover - defensive
            dlog("CRASH:\n" + traceback.format_exc())
            ulog(self._app.viewport, PLUGIN_NAME,
                 "Unexpected error:\n" + str(exc) +
                 "\n\nSee the log for the full traceback.")
        self.refresh()


def setup(app) -> None:
    dlog(">>> setup: " + PLUGIN_NAME)
    if not CORE_OK:
        try:
            QMessageBox.critical(None, PLUGIN_NAME,
                                 f"IngeTrazo core unavailable: {CORE_ERR}")
        except Exception:
            pass
        return
    try:
        panel = ProfileAlongEdgesPanel(app)
        dock = app.add_panel(
            PLUGIN_NAME,
            panel.widget,
            name="sweep_and_copy_along_multiple_paths",
        )
        app.add_menu_action(
            "Sweep and Copy Along Multiple Paths…",
            lambda: app.show_panel(dock),
            tip=("Sweep profiles, copy faces or groups parallel to or along "
                 "selected edges; optionally create component instances."),
        )
        try:
            app.on_document_changed(panel.refresh)
        except Exception:
            pass
        panel.refresh()
        dlog(">>> setup SUCCESS")
    except Exception:  # pragma: no cover - defensive
        dlog("SETUP CRASH:\n" + traceback.format_exc())
        try:
            QMessageBox.critical(None, PLUGIN_NAME,
                                 "Could not load the plugin.\n"
                                 + traceback.format_exc())
        except Exception:
            pass
