/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import PalomarC19ThreeSectorsNativeDefinitions

public import LeanPool.C19Core.Foundation

/-!
DIRAC-001 substrate geometry. C19 consists of the owning center site plus
eighteen neighbors: six face neighbors and twelve edge neighbors. This module
indexes those eighteen neighbors; the center is represented by `Site` itself.
-/

@[expose] public section

namespace LeanDirac

variable {Site : Type} {Edge : Type*}






theorem c19_reverse_involutive (neighbor : C19Neighbor) :
    c19Reverse (c19Reverse neighbor) = neighbor := by
  fin_cases neighbor <;> rfl

theorem c19_reverse_weight (neighbor : C19Neighbor) :
    c19Weight (c19Reverse neighbor) = c19Weight neighbor := by
  fin_cases neighbor <;> rfl

theorem c19_weight_positive (neighbor : C19Neighbor) :
    0 < c19Weight neighbor := by
  unfold c19Weight
  split <;> norm_num




theorem c19_bond_weight_positive (geometry : C19Lattice Site)
    (edge : C19Edge Site) :
    0 < (c19Bond geometry edge).weight :=
  c19_weight_positive edge.2

/-- The reversed directed C19 edge, starting at the target of `edge` and pointing in the reverse
direction. -/
def reverseC19Edge (geometry : C19Lattice Site)
    (edge : C19Edge Site) : C19Edge Site :=
  (geometry.neighbor edge.1 edge.2, c19Reverse edge.2)

/-! The directed-edge reversal is an involutive permutation. -/
/-- The permutation induced by reversing every directed C19 edge. -/
def c19EdgeReverseEquiv (geometry : C19Lattice Site) : Equiv.Perm (C19Edge Site) :=
  Function.Involutive.toPerm (reverseC19Edge geometry) (by
    rintro ⟨site, direction⟩
    simp [reverseC19Edge, geometry.neighbor_reverse, c19_reverse_involutive])

theorem c19_reverse_bond_source (geometry : C19Lattice Site)
    (edge : C19Edge Site) :
    (c19Bond geometry (reverseC19Edge geometry edge)).source =
      (c19Bond geometry edge).target := by
  rfl

theorem c19_reverse_bond_target (geometry : C19Lattice Site)
    (edge : C19Edge Site) :
    (c19Bond geometry (reverseC19Edge geometry edge)).target =
      (c19Bond geometry edge).source := by
  exact geometry.neighbor_reverse edge.1 edge.2

theorem c19_reverse_bond_weight (geometry : C19Lattice Site)
    (edge : C19Edge Site) :
    (c19Bond geometry (reverseC19Edge geometry edge)).weight =
      (c19Bond geometry edge).weight := by
  exact c19_reverse_weight edge.2





end LeanDirac
