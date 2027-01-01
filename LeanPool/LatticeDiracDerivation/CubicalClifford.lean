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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic

/-!
# Cubical Clifford algebra without a prepared field background

This module constructs the three spatial Clifford generators and the parity
grading from the oriented incidence geometry of one abstract cube.  It does
not import the native-field action, the prepared tetrahedral rays, or any
previous Dirac stage.  Conventional four-component matrices occur only
downstream, as coordinates on the two rank-four flavor sectors of the
eight-corner incidence representation.
-/

@[expose] public section

namespace LeanDirac

noncomputable section
open Complex


/-! ## Oriented cube incidence -/






/-- The third cube coordinate in the corner ordering. -/
def cubicalBit2 : CubicalCorner → Nat
  | 0 | 2 | 4 | 6 => 0
  | _ => 1




/-- The cube parity grading, acting by the parity of the sum of the coordinate bits. -/
def cubicalBeta (amplitude : CubicalCell8) : CubicalCell8 := fun corner =>
  if (cubicalBit0 corner + cubicalBit1 corner + cubicalBit2 corner) % 2 = 0 then
    amplitude corner
  else
    -amplitude corner

theorem cubical_gamma_square (axis : Fin 3) (amplitude : CubicalCell8) :
    cubicalGamma axis (cubicalGamma axis amplitude) = amplitude := by
  funext corner
  fin_cases axis <;> fin_cases corner <;>
    simp [cubicalGamma, cubicalIncidenceSign, cubicalFlip,
      cubicalFlip0, cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1]

theorem cubical_gamma_anticommute
    (axis other : Fin 3) (haxis : axis ≠ other) (amplitude : CubicalCell8) :
    cubicalGamma axis (cubicalGamma other amplitude) =
      fun corner => -cubicalGamma other (cubicalGamma axis amplitude) corner := by
  fin_cases axis <;> fin_cases other <;> try { contradiction }
  all_goals
    funext corner
    fin_cases corner <;>
      simp [cubicalGamma, cubicalIncidenceSign, cubicalFlip,
        cubicalFlip0, cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1]

theorem cubical_beta_square (amplitude : CubicalCell8) :
    cubicalBeta (cubicalBeta amplitude) = amplitude := by
  funext corner
  fin_cases corner <;>
    simp [cubicalBeta, cubicalBit0, cubicalBit1, cubicalBit2]

theorem cubical_beta_anticommutes
    (axis : Fin 3) (amplitude : CubicalCell8) :
    cubicalBeta (cubicalGamma axis amplitude) =
      fun corner => -cubicalGamma axis (cubicalBeta amplitude) corner := by
  fin_cases axis
  all_goals
    funext corner
    fin_cases corner <;>
      simp [cubicalBeta, cubicalGamma, cubicalIncidenceSign, cubicalFlip,
        cubicalFlip0, cubicalFlip1, cubicalFlip2,
        cubicalBit0, cubicalBit1, cubicalBit2]


theorem cubical_incidence_linear_square
    (k0 k1 k2 : ℂ) (amplitude : CubicalCell8) :
    cubicalIncidenceLinear k0 k1 k2
        (cubicalIncidenceLinear k0 k1 k2 amplitude) =
      fun corner => (k0 ^ 2 + k1 ^ 2 + k2 ^ 2) * amplitude corner := by
  funext corner
  fin_cases corner <;>
    simp [cubicalIncidenceLinear, cubicalGamma, cubicalIncidenceSign,
      cubicalFlip, cubicalFlip0, cubicalFlip1, cubicalFlip2,
      cubicalBit0, cubicalBit1] <;> ring

/-! ## The two geometry-derived rank-four flavor sectors -/

/-- The orientation sign in the composition of the two flavor flips. -/
def cubicalFlavorSign (corner : CubicalCorner) : ℝ :=
  if cubicalBit2 corner % 2 = 0 then 1 else -1

/-- The involution whose eigenspaces give the two four-component sectors. -/
def cubicalFlavor (amplitude : CubicalCell8) : CubicalCell8 := fun corner =>
  I * (cubicalFlavorSign corner : ℂ) *
    amplitude (cubicalFlip1 (cubicalFlip2 corner))

theorem cubical_flavor_involution (amplitude : CubicalCell8) :
    cubicalFlavor (cubicalFlavor amplitude) = amplitude := by
  funext corner
  fin_cases corner <;>
    simp [cubicalFlavor, cubicalFlavorSign, cubicalFlip1, cubicalFlip2,
      cubicalBit2] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem cubical_flavor_commutes_gamma
    (axis : Fin 3) (amplitude : CubicalCell8) :
    cubicalFlavor (cubicalGamma axis amplitude) =
      cubicalGamma axis (cubicalFlavor amplitude) := by
  funext corner
  fin_cases axis <;> fin_cases corner <;>
    simp [cubicalFlavor, cubicalFlavorSign, cubicalGamma,
      cubicalIncidenceSign, cubicalFlip, cubicalFlip0, cubicalFlip1,
      cubicalFlip2, cubicalBit0, cubicalBit1, cubicalBit2]

theorem cubical_flavor_commutes_beta (amplitude : CubicalCell8) :
    cubicalFlavor (cubicalBeta amplitude) =
      cubicalBeta (cubicalFlavor amplitude) := by
  funext corner
  fin_cases corner <;>
    simp [cubicalFlavor, cubicalFlavorSign, cubicalBeta,
      cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1, cubicalBit2]


/-- Extend four coordinates to an amplitude in the positive flavor eigenspace. -/
def cubicalEmbedPlus (z : CubicalCell4) : CubicalCell8
  | 0 => z 0 | 1 => z 1 | 2 => I * z 1 | 3 => -I * z 0
  | 4 => z 2 | 5 => z 3 | 6 => I * z 3 | _ => -I * z 2

theorem cubical_embed_minus_injective : Function.Injective cubicalEmbedMinus := by
  intro first second h
  funext component
  fin_cases component
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 4
  · exact congrFun h 5

theorem cubical_embed_plus_injective : Function.Injective cubicalEmbedPlus := by
  intro first second h
  funext component
  fin_cases component
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 4
  · exact congrFun h 5

theorem cubical_embed_minus_has_negative_flavor (z : CubicalCell4) :
    cubicalFlavor (cubicalEmbedMinus z) =
      fun corner => -cubicalEmbedMinus z corner := by
  funext corner
  fin_cases corner <;>
    simp [cubicalFlavor, cubicalFlavorSign, cubicalEmbedMinus,
      cubicalFlip1, cubicalFlip2, cubicalBit2] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem cubical_embed_plus_has_positive_flavor (z : CubicalCell4) :
    cubicalFlavor (cubicalEmbedPlus z) = cubicalEmbedPlus z := by
  funext corner
  fin_cases corner <;>
    simp [cubicalFlavor, cubicalFlavorSign, cubicalEmbedPlus,
      cubicalFlip1, cubicalFlip2, cubicalBit2] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

/-! ## Downstream standard four-component coordinates -/





/-- The momentum-weighted spatial Dirac matrix in standard coordinates. -/
def cubicalStandardSpatial
    (px py pz : ℂ) (z : CubicalCell4) : CubicalCell4 := fun component =>
  px * cubicalStandardAlphaX z component +
    py * cubicalStandardAlphaY z component +
    pz * cubicalStandardAlphaZ z component

/-- The free Dirac Hamiltonian with mass and all three momentum components. -/
def cubicalStandardHamiltonian
    (mass px py pz : ℂ) (z : CubicalCell4) : CubicalCell4 := fun component =>
  mass * cubicalStandardBeta z component +
    cubicalStandardSpatial px py pz z component


/-- Change from standard coordinates to the four independent positive-sector coordinates. -/
def standardToCubicalPlus (z : CubicalCell4) : CubicalCell4
  | 0 => -z 1 | 1 => z 2 | 2 => z 3 | _ => z 0


/-- Embed a standard spinor in the positive flavor sector of the cube. -/
def cubicalDiracEmbedPlus (z : CubicalCell4) : CubicalCell8 :=
  cubicalEmbedPlus (standardToCubicalPlus z)

theorem cubical_dirac_embed_minus_injective :
    Function.Injective cubicalDiracEmbedMinus := by
  intro first second h
  have hcube := cubical_embed_minus_injective h
  funext component
  fin_cases component
  · exact congrFun hcube 0
  · exact congrFun hcube 3
  · exact congrFun hcube 2
  · have := congrFun hcube 1
    simpa [standardToCubicalMinus] using congrArg Neg.neg this

theorem cubical_dirac_embed_plus_injective :
    Function.Injective cubicalDiracEmbedPlus := by
  intro first second h
  have hcube := cubical_embed_plus_injective h
  funext component
  fin_cases component
  · exact congrFun hcube 3
  · have := congrFun hcube 0
    simpa [standardToCubicalPlus] using congrArg Neg.neg this
  · exact congrFun hcube 1
  · exact congrFun hcube 2


/-- The massive native cube Hamiltonian before restriction to a flavor sector. -/
def cubicalNativeHamiltonian
    (mass px py pz : ℂ) (amplitude : CubicalCell8) : CubicalCell8 :=
  fun corner => mass * cubicalBeta amplitude corner +
    cubicalNativeSpatial px py pz amplitude corner

theorem cubical_beta_intertwines_minus (z : CubicalCell4) :
    cubicalBeta (cubicalDiracEmbedMinus z) =
      cubicalDiracEmbedMinus (cubicalStandardBeta z) := by
  funext corner
  fin_cases corner <;>
    simp [cubicalBeta, cubicalDiracEmbedMinus, cubicalEmbedMinus,
      standardToCubicalMinus, cubicalStandardBeta,
      cubicalBit0, cubicalBit1, cubicalBit2]

theorem cubical_beta_intertwines_plus (z : CubicalCell4) :
    cubicalBeta (cubicalDiracEmbedPlus z) =
      cubicalDiracEmbedPlus (cubicalStandardBeta z) := by
  funext corner
  fin_cases corner <;>
    simp [cubicalBeta, cubicalDiracEmbedPlus, cubicalEmbedPlus,
      standardToCubicalPlus, cubicalStandardBeta,
      cubicalBit0, cubicalBit1, cubicalBit2]

theorem cubical_native_spatial_intertwines_minus
    (px py pz : ℂ) (z : CubicalCell4) :
    cubicalNativeSpatial px py pz (cubicalDiracEmbedMinus z) =
      cubicalDiracEmbedMinus (cubicalStandardSpatial px py pz z) := by
  funext corner
  fin_cases corner <;>
    simp [cubicalNativeSpatial, cubicalIncidenceLinear, cubicalGamma,
      cubicalIncidenceSign, cubicalFlip, cubicalFlip0, cubicalFlip1,
      cubicalFlip2, cubicalDiracEmbedMinus, cubicalEmbedMinus,
      standardToCubicalMinus, cubicalStandardSpatial,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, cubicalBit0, cubicalBit1] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem cubical_native_spatial_intertwines_plus
    (px py pz : ℂ) (z : CubicalCell4) :
    cubicalNativeSpatial px py pz (cubicalDiracEmbedPlus z) =
      cubicalDiracEmbedPlus (cubicalStandardSpatial px py pz z) := by
  funext corner
  fin_cases corner <;>
    simp [cubicalNativeSpatial, cubicalIncidenceLinear, cubicalGamma,
      cubicalIncidenceSign, cubicalFlip, cubicalFlip0, cubicalFlip1,
      cubicalFlip2, cubicalDiracEmbedPlus, cubicalEmbedPlus,
      standardToCubicalPlus, cubicalStandardSpatial,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, cubicalBit0, cubicalBit1] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem cubical_hamiltonian_intertwines_minus
    (mass px py pz : ℂ) (z : CubicalCell4) :
    cubicalNativeHamiltonian mass px py pz (cubicalDiracEmbedMinus z) =
      cubicalDiracEmbedMinus
        (cubicalStandardHamiltonian mass px py pz z) := by
  funext corner
  rw [show cubicalNativeHamiltonian mass px py pz
      (cubicalDiracEmbedMinus z) corner =
      mass * cubicalBeta (cubicalDiracEmbedMinus z) corner +
        cubicalNativeSpatial px py pz (cubicalDiracEmbedMinus z) corner by rfl]
  rw [congrFun (cubical_beta_intertwines_minus z) corner,
    congrFun (cubical_native_spatial_intertwines_minus px py pz z) corner]
  fin_cases corner <;>
    simp [cubicalDiracEmbedMinus, cubicalEmbedMinus,
      standardToCubicalMinus, cubicalStandardHamiltonian,
      cubicalStandardBeta, cubicalStandardSpatial,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ] <;> ring

theorem cubical_hamiltonian_intertwines_plus
    (mass px py pz : ℂ) (z : CubicalCell4) :
    cubicalNativeHamiltonian mass px py pz (cubicalDiracEmbedPlus z) =
      cubicalDiracEmbedPlus
        (cubicalStandardHamiltonian mass px py pz z) := by
  funext corner
  rw [show cubicalNativeHamiltonian mass px py pz
      (cubicalDiracEmbedPlus z) corner =
      mass * cubicalBeta (cubicalDiracEmbedPlus z) corner +
        cubicalNativeSpatial px py pz (cubicalDiracEmbedPlus z) corner by rfl]
  rw [congrFun (cubical_beta_intertwines_plus z) corner,
    congrFun (cubical_native_spatial_intertwines_plus px py pz z) corner]
  fin_cases corner <;>
    simp [cubicalDiracEmbedPlus, cubicalEmbedPlus,
      standardToCubicalPlus, cubicalStandardHamiltonian,
      cubicalStandardBeta, cubicalStandardSpatial,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ] <;> ring

private theorem cubical_beta_at_corner (amplitude : CubicalCell8) (corner : CubicalCorner) :
    cubicalBeta amplitude corner =
      (if (cubicalBit0 corner + cubicalBit1 corner + cubicalBit2 corner) % 2 = 0 then 1 else -1) *
        amplitude corner := by
  unfold cubicalBeta
  split <;> simp only [one_mul, neg_mul]

/-- The native square follows from the Clifford and parity relations on the cube. -/
theorem cubical_native_hamiltonian_square (mass px py pz : ℂ) (amplitude : CubicalCell8) :
    cubicalNativeHamiltonian mass px py pz
        (cubicalNativeHamiltonian mass px py pz amplitude) =
      (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) • amplitude := by
  funext corner
  let spatial := cubicalNativeSpatial px py pz
  let parity : ℂ := if (cubicalBit0 corner + cubicalBit1 corner + cubicalBit2 corner) % 2 = 0
    then 1 else -1
  have hBeta (field : CubicalCell8) : cubicalBeta field corner = parity * field corner :=
    cubical_beta_at_corner field corner
  have hAxis (axis : Fin 3) : parity * cubicalGamma axis amplitude corner =
      -cubicalGamma axis (cubicalBeta amplitude) corner :=
    (hBeta _).symm.trans (congrFun (cubical_beta_anticommutes axis amplitude) corner)
  have hAnti : parity * spatial amplitude corner = -spatial (cubicalBeta amplitude) corner := by
    simp only [spatial, cubicalNativeSpatial, cubicalIncidenceLinear]
    linear_combination pz * hAxis 0 - py * hAxis 1 - px * hAxis 2
  have hSpatialAdd : spatial (fun j => mass * cubicalBeta amplitude j + spatial amplitude j)
        corner = mass * spatial (cubicalBeta amplitude) corner +
          spatial (spatial amplitude) corner := by
    simp only [spatial, cubicalNativeSpatial, cubicalIncidenceLinear, cubicalGamma]
    ring
  have hSpatialSquare : spatial (spatial amplitude) corner =
      (px ^ 2 + py ^ 2 + pz ^ 2) * amplitude corner := by
    simpa only [spatial, cubicalNativeSpatial, neg_sq, add_assoc, add_left_comm, add_comm] using
      congrFun (cubical_incidence_linear_square pz (-py) (-px) amplitude) corner
  have hBetaSquare : parity * cubicalBeta amplitude corner = amplitude corner :=
    (hBeta _).symm.trans (congrFun (cubical_beta_square amplitude) corner)
  change mass * cubicalBeta
      (fun j => mass * cubicalBeta amplitude j + spatial amplitude j) corner +
    spatial (fun j => mass * cubicalBeta amplitude j + spatial amplitude j) corner = _
  rw [hBeta, hSpatialAdd, hSpatialSquare]
  change _ = (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) * amplitude corner
  linear_combination mass ^ 2 * hBetaSquare + mass * hAnti

theorem cubical_standard_hamiltonian_square
    (mass px py pz : ℂ) (z : CubicalCell4) :
    cubicalStandardHamiltonian mass px py pz
        (cubicalStandardHamiltonian mass px py pz z) =
      fun component => (mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) * z component := by
  funext component
  fin_cases component <;>
    simp [cubicalStandardHamiltonian, cubicalStandardBeta,
      cubicalStandardSpatial, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

end
end LeanDirac
