# Architecture, proof map and compatibility

## Canonical public entry points

```
C19FieldSectors.lean             umbrella import
C19FieldSectors/Action.lean      action, equations of motion
C19FieldSectors/Gravity.lean     weak-source inverse-distance magnitude clock
C19FieldSectors/Maxwell.lean     source-free prepared vacuum light
C19FieldSectors/Dirac.lean       prepared free Dirac tangent and rest mode
C19FieldSectors/Unified.lean     exact joint theorem and distinct-state obstruction
LeanEinstein.lean                historical umbrella (preserved)
LeanEinstein/                    historical modules, mostly owner-package shims
tools/                           legacy import and axiom audits + canonical audit
results/                         recorded research and historical reviews
paper/                           archived paper and notice (unchanged)
```

The canonical thematic names are Lean export aliases, not duplicated theorems
or new physics. The two joint theorems in `Unified.lean` are new canonical
theorem declarations with the exact original statements, proved by the
original theorems. The legacy tree, all historical theorem names, old imports,
paper archive, DOI and package lock are preserved byte-for-byte. Both
interfaces can be loaded together.

| Canonical access | Existing owner declaration | Mathematical scope |
|---|---|---|
| `C19FieldSectors.Action.equations_of_motion` | `LeanEinstein.Stage1.equations_of_motion` | Variational native equations under the reciprocal lattice assumptions |
| `C19FieldSectors.Gravity.massive_ball_clock` | `LeanEinstein.Stage2.massive_ball_clock` | Positive first-order energy, solid-ball magnitude-clock integral and inverse-distance tail |
| `C19FieldSectors.Maxwell.vacuum_maxwell` | `LeanEinstein.Stage2.CorkscrewMaxwell.vacuum_maxwell` | Prepared free vacuum circular wave, staggered curl and divergence laws |
| `C19FieldSectors.Maxwell.continuum_maxwell` | `LeanEinstein.Stage2.CorkscrewMaxwell.continuum_maxwell` | Source-free continuum axial field equations |
| `C19FieldSectors.Dirac.action_agrees` | `LeanEinstein.Stage2.FreeDiracSector.action_agrees` | Equality of the normalized action and native action on a finite reciprocal lattice |
| `C19FieldSectors.Dirac.action_to_dirac` | `LeanEinstein.Stage2.FreeDiracSector.action_to_dirac` | Prepared transverse tangent and controlled free continuum comparison |
| `C19FieldSectors.three_sectors` | `LeanEinstein.Stage2.three_sectors` | Eleven conjuncts for distinct prepared states, common continuum speed |
| `C19FieldSectors.ball_distinct_from_vacuum_launch` | `LeanEinstein.Stage2.ball_distinct_from_vacuum_launch` | Populated body history cannot be replaced by the vacuum launch near zero source |

## Why the old name remains

The original work was a five-stage program toward weak-field Einstein gravity.
The Dec 9 rename commit [04d1a573](https://github.com/gpartin/C19FieldSectors/commit/04d1a57326b30c368095cc8e95f18757ae48890e)
adopted LeanPool's C19FieldSectors project title. On Dec 17, [PR #4](https://github.com/gpartin/C19FieldSectors/pull/4)
moved shared mathematics to individual pinned owners while retaining the joint
theorem. [PR #5](https://github.com/gpartin/C19FieldSectors/pull/5) explicitly
restored historical Corkscrew/ApprovedLight exports required by legacy
clients. Removing or renaming the old namespace would break real import and
declaration contracts even though the mathematical scope is narrower than
the original research goal.

## Source and dependency pins (unchanged)

- Owner base: [18a291bf](https://github.com/gpartin/C19FieldSectors/tree/18a291bfac49d5a692527f5149f12fcfe969ed21).
- [C19Core 08d4e14](https://github.com/gpartin/C19Core/tree/08d4e14fc0b26857a08f631224cb58794a5abeae): native action, stationarity, compatibility.
- [LeanGravityDerivation dc5d8fa](https://github.com/gpartin/LeanGravityDerivation/tree/dc5d8faa1a1dc758f769272e4662f26356aca88e): populated histories, Green function, clock readout.
- [LeanMaxwellDerivation d449d19](https://github.com/gpartin/LeanMaxwellDerivation/tree/d449d19b82332a442e2d974a8455f0fb38c575c5): Maxwell field observations and waves.
- [LeanDiracDerivation 7571880](https://github.com/gpartin/LeanDiracDerivation/tree/75718806f18c53429acbafd907627b794a8ea7ce): action-to-free-Dirac bridge.
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; Lean 4.36.0.
- [Original accepted owner release v1.0.0](https://github.com/gpartin/C19FieldSectors/tree/e30a7ca6ec72e5f1f3bb55879993af4def112fe8),
  incorporated in [LeanPool PR #1194](https://github.com/LeanPool/lean-pool/pull/1194),
  merged as 637c9f6c34aad74f5b0fb3650df7a4103f99cc24.
- LeanPool stores its own adapted files, not a live dependency on this
  branch. At the inspected snapshot [461356cc](https://github.com/LeanPool/lean-pool/tree/461356cc66e1895595587307bd530681cc0aa4d1),
  the [current card](https://github.com/LeanPool/lean-pool/blob/461356cc66e1895595587307bd530681cc0aa4d1/LeanPool/projects/c19-field-sectors.yaml)
  points to [LeanGravityDerivation 52589ed](https://github.com/gpartin/LeanGravityDerivation/tree/52589ede1eba48c1dfff09ede11b4b1c09073dc7),
  while the original joint theorem remains in the vendored tree. The later
  Newton shell extension [PR #1674](https://github.com/LeanPool/lean-pool/pull/1674)
  merged at 64bba6db5b5be88c4f89539444186f89f236a95a. The owner repository
  paper and exact release references have separate historical roles.

## Downstream checks

The legacy standalone clients in this repository import Corkscrew,
ApprovedLight and Stage2.CorkscrewMaxwell separately and check the historical
body-history export. They remain part of CI alongside existing Stage1/Stage2
axiom audits, new canonical import checks and the canonical joint declaration
axiom audit. C19Workspace's integration build explicitly retains the legacy
library targets, so this change preserves every target and root import. At
inspected owner revisions LeanMetricDerivation and LeanLorentzInvariance cite
C19FieldSectors but use the separated owners; their Lake manifests do not
depend directly on this package. LeanPool has its own adapted import tree.
There is no LeanPool modification or dependency-pin upgrade in this cleanup.
