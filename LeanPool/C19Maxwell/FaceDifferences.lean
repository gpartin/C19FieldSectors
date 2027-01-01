/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation
and gpartin/LeanMaxwellDerivation. -/
module

public import PalomarC19ThreeSectorsNativeDefinitions

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Tactic.FinCases

/-! # Shared data for Maxwell face differences -/

@[expose] public section

namespace LeanEinstein

open Filter Topology




theorem tendsto_antisymmetricComponents {α β : Type*}
    [Sub α] [TopologicalSpace α] [ContinuousSub α]
    {differences : β → Fin 3 → Fin 3 → α} {limit : Fin 3 → Fin 3 → α} {l : Filter β}
    (converges : ∀ a j, Tendsto (fun x => differences x a j) l (𝓝 (limit a j)))
    (j : Fin 3) :
    Tendsto (fun x => antisymmetricComponents (differences x) j) l
      (𝓝 (antisymmetricComponents limit j)) := by
  fin_cases j <;> exact (converges _ _).sub (converges _ _)

end LeanEinstein
