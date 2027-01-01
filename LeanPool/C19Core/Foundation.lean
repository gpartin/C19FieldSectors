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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

/-! The two native complex-C3 fields and their ordinary positive kinetic law. -/

@[expose] public section

namespace LeanDirac

variable {Site : Type} {Edge : Type*}

noncomputable section
open BigOperators Complex







/-!
The oriented plane order is `(01, 02, 12)`.  The Euclidean cubical Hodge map
sends vector coordinates `(x, y, z)` to bivector coordinates `(z, -y, x)`.
The geometrically normalized action uses one Euclidean Clifford metric on these two grades,
so corresponding unit vector and unit bivector blades carry equal kinetic
weight. This fixes the relative chi kinetic normalization to one. The two
native fields remain distinct; the grade map is a representation used for the
shared metric, not a field identification.
-/


/-- The inverse cubical Euclidean Hodge map from bivector to vector coordinates. -/
def cubicalBivectorToVector (b : C3) : C3
  | 0 => b 2
  | 1 => -b 1
  | _ => b 0

theorem cube_bivector_to_vector_left_inverse (v : C3) :
    cubicalBivectorToVector (cubicalVectorToBivector v) = v := by
  funext component
  fin_cases component <;>
    simp [cubicalVectorToBivector, cubicalBivectorToVector]

theorem cube_vector_to_bivector_left_inverse (b : C3) :
    cubicalVectorToBivector (cubicalBivectorToVector b) = b := by
  funext component
  fin_cases component <;>
    simp [cubicalVectorToBivector, cubicalBivectorToVector]

theorem cube_vector_bivector_density_isometry (v : C3) :
    density (cubicalVectorToBivector v) = density v := by
  simp [density, cubicalVectorToBivector, Fin.sum_univ_three]
  ring

theorem cube_bivector_vector_density_isometry (b : C3) :
    density (cubicalBivectorToVector b) = density b := by
  simp [density, cubicalBivectorToVector, Fin.sum_univ_three]
  ring

/-- A vector and corresponding bivector equipped with the common cubical metric. -/
structure CubicalVectorBivectorFiber where
  /-- The vector-grade component. -/
  vector : C3
  /-- The bivector-grade component. -/
  bivector : C3

/-- The sum of the vector- and bivector-grade densities in the common cubical metric. -/
def cubicalCliffordKineticDensity
    (fiber : CubicalVectorBivectorFiber) : ℝ :=
  density fiber.vector + density fiber.bivector




theorem chi_kinetic_normalization_eq_one :
    chiKineticNormalization = 1 := by
  rw [chiKineticNormalization,
    cube_vector_bivector_density_isometry cubicalReferenceUnitVector]
  norm_num [density, cubicalReferenceUnitVector, Fin.sum_univ_three,
    Complex.normSq]

theorem kappa_eq_nineteen : kappa = 19 := by
  rw [kappa, chi_kinetic_normalization_eq_one]
  norm_num [chi0]

/-- The Hermitian inner product `∑ i, conj (u i) * v i`, conjugate-linear in `u`. -/
def inner (u v : C3) : ℂ :=
  ∑ component, star (u component) * v component



/-- Kinetic energy specialized to the geometrically derived equal-grade weight. -/
def equalMetricKinetic [Fintype Site] (velocity : Velocity Site) : ℝ :=
  kinetic chiKineticNormalization velocity

theorem equal_metric_kinetic_has_equal_grade_weights [Fintype Site]
    (velocity : Velocity Site) :
    equalMetricKinetic velocity =
      (∑ site, density (velocity.psiDot site)) / 2 +
        (∑ site, density (velocity.chiDot site)) / 2 := by
  rw [equalMetricKinetic, kinetic, chi_kinetic_normalization_eq_one]
  ring

theorem density_nonnegative (v : C3) : 0 ≤ density v := by
  unfold density
  exact Finset.sum_nonneg (fun component _ =>
    Complex.normSq_nonneg (v component))

theorem kinetic_nonnegative [Fintype Site]
    (B : ℝ) (velocity : Velocity Site) (hB : 0 ≤ B) :
    0 ≤ kinetic B velocity := by
  unfold kinetic
  have hp : 0 ≤ ∑ site, density (velocity.psiDot site) :=
    Finset.sum_nonneg (fun site _ =>
      density_nonnegative (velocity.psiDot site))
  have hx : 0 ≤ ∑ site, density (velocity.chiDot site) :=
    Finset.sum_nonneg (fun site _ =>
      density_nonnegative (velocity.chiDot site))
  positivity

theorem state_has_exactly_two_field_families (state : State Site) :
    state = ⟨state.psi, state.chi⟩ := by
  cases state
  rfl

end
end LeanDirac
