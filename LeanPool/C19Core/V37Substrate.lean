/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import PalomarC19ThreeSectorsNativeDefinitions

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import LeanPool.C19Core.C19Geometry

/-! Native V3.7 starting action for the static weak-field derivation.
The sums use directed C19 incidences, including both ends of each physical bond.
The native field and cubical definitions retain the conventions of the checked
research action and share the C19 stencil with the Dirac development.

The offsets, reverse-direction identity, and periodic geometry originate in
G. D. Partin's earlier [Dirac geometry formalization][dirac-geometry].

[dirac-geometry]: https://github.com/gpartin/LeanDiracDerivation/blob/9eaf90dfb7cb59f69c519f58d79038bc1b1a5da8/LeanDirac/C19Geometry.lean#L21-L125
-/

@[expose] public section

namespace LeanEinstein.V37Substrate
noncomputable section
open BigOperators























end
end LeanEinstein.V37Substrate
