# Sweep and Copy Along Multiple Paths

An IngeTrazo extension for sweeping a profile face or distributing copies of a face or group along selected edge paths.

**Tested with IngeTrazo 0.6.4.2.**

## Features

### Sweep the face (profile)

Select a group containing the profile face and the path edges. The plugin sweeps the largest non-interior face in each selected group along each connected path.

- The profile is oriented perpendicular to the path, following its initial direction.
- The sweep begins and ends at the path endpoints; it does not extend to the reference face.
- Optional start/end caps, side-edge smoothing, and skipping closed paths.
- Generated faces preserve the reference face's color, material, and opacity.

### Copy along paths

Choose one of four copy modes:

| Mode | Orientation |
| --- | --- |
| **Copy the group along the path** | Aligns the selected local reference-plane normal with the path tangent. |
| **Parallel copy the group along the path** | Keeps the selected reference-plane normal fixed in world space. |
| **Copy the face along the path** | Copies the reference face with its normal following the path tangent. |
| **Parallel copy the face along the path** | Keeps the reference face's normal fixed. |

Group copies can be placed at path vertices, by an even copy count, or at fixed spacing. Select a local **XY**, **XZ**, or **YZ** reference plane for group copies. Face copies use the requested count and are evenly distributed along each path.

### Special modes

The **Special modes** section is available for all copy modes:

- **Twist along path** — applies a progressive twist. In parallel modes, the twist is around the fixed reference normal.
- **Offset from path** — applies lateral and vertical offsets.
- **Start/end margins** — keep copies away from the endpoints of open paths. Closed paths ignore these margins.
- **Scale along path** — interpolates a uniform scale factor from the first copy to the last.
- **Multiple rows** — creates centered lateral rows with a configurable count and spacing.

### Components and references

**Create reference copies as components** creates linked component instances. Group copies share the selected group as their definition. Face copies use a separate definition for each selected profile face.

For sweep and face-copy operations, optional controls can hide the reference face/group and selected path lines after generation.

<img width="596" height="371" alt="Paths" src="https://github.com/user-attachments/assets/19ed151d-762e-4180-903d-3226abd53624" />


## Installation

1. Copy `sweep_and_copy_along_multiple_paths.py` to:

   ```text
   %APPDATA%\ingetrazo\plugins\
   ```

2. Restart IngeTrazo.
3. Open **Extensions > Sweep and Copy Along Multiple Paths…**.

## Usage

- **Sweep or copy a face:** select the group containing the reference profile and the path edges. Directly selected faces are also supported.
- **Copy a group:** select the group(s) to copy, choose the reference plane, and select the path edges.
- Connect path edges at shared endpoints. Connected edges are combined into paths.
- Enable **Create reference copies as components** to create linked instances instead of independent geometry copies.

## License

Licensed under **GNU General Public License v3.0 or later** (`GPL-3.0-or-later`). See the SPDX identifier in the source file and the [GNU GPLv3 license](https://www.gnu.org/licenses/gpl-3.0.html).
