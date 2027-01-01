/- Copyright (c) 2026 G. D. Partin. MIT. Verification branch: independent statement surface. -/
module
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.RCLike.Inner
/-! This independent statement surface is undergoing hosted mechanical verification.
It states a precise projection of the original target, retaining all three core sectors.
The source snapshot is not a registry entry or experimental validation. -/
@[expose] public section
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
noncomputable section
open BigOperators Complex
abbrev C3 := Fin 3 → ℂ
def chi0 : ℝ := 19
structure State (Site : Type) where
  psi : Site → C3
  chi : Site → C3
structure Velocity (Site : Type) where
  psiDot : Site → C3
  chiDot : Site → C3
structure Bond (Site : Type) where
  source : Site
  target : Site
  weight : ℝ
def density (v : C3) : ℝ :=
  ∑ component, Complex.normSq (v component)
def cubicalVectorToBivector (v : C3) : C3
  | 0 => v 2
  | 1 => -v 1
  | _ => v 0
def cubicalReferenceUnitVector : C3
  | 0 => 1
  | _ => 0
def chiKineticNormalization : ℝ :=
  density (cubicalVectorToBivector cubicalReferenceUnitVector) /
    density cubicalReferenceUnitVector
def kappa : ℝ := chi0 / chiKineticNormalization
def difference (u v : C3) : C3 :=
  fun component => v component - u component
def kinetic [Fintype Site] (B : ℝ) (velocity : Velocity Site) : ℝ :=
  (∑ site, density (velocity.psiDot site)) / 2 +
    B * (∑ site, density (velocity.chiDot site)) / 2
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
noncomputable section
open Complex
def wedge (u v : C3) : C3
  | 0 => u 0 * v 1 - u 1 * v 0
  | 1 => u 0 * v 2 - u 2 * v 0
  | _ => u 1 * v 2 - u 2 * v 1
def exteriorAreaBond (chi0 : ℝ) (state : State Site)
    (edge : Bond Site) : ℝ :=
  edge.weight / (2 * chi0 ^ 2) * density
    (difference
      (wedge (state.chi edge.source) (state.psi edge.source))
      (wedge (state.chi edge.target) (state.psi edge.target)))
def basis (selected : Fin 3) : C3 :=
  fun component => if component = selected then 1 else 0
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
abbrev C19Neighbor := Fin 18
def c19Coord (axis : Fin 3) (neighbor : C19Neighbor) : ℤ :=
  match neighbor.val, axis.val with
  | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1
  | 4, 2 => 1 | 5, 2 => -1
  | 6, 0 => -1 | 6, 1 => -1
  | 7, 0 => -1 | 7, 1 => 1
  | 8, 0 => 1 | 8, 1 => -1
  | 9, 0 => 1 | 9, 1 => 1
  | 10, 0 => -1 | 10, 2 => -1
  | 11, 0 => -1 | 11, 2 => 1
  | 12, 0 => 1 | 12, 2 => -1
  | 13, 0 => 1 | 13, 2 => 1
  | 14, 1 => -1 | 14, 2 => -1
  | 15, 1 => -1 | 15, 2 => 1
  | 16, 1 => 1 | 16, 2 => -1
  | 17, 1 => 1 | 17, 2 => 1
  | _, _ => 0
def c19Weight (neighbor : C19Neighbor) : ℝ :=
  if neighbor.val < 6 then 2 else 1
def c19Reverse (neighbor : C19Neighbor) : C19Neighbor :=
  ⟨match neighbor.val with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
    | 6 => 9 | 7 => 8 | 8 => 7 | 9 => 6
    | 10 => 13 | 11 => 12 | 12 => 11 | 13 => 10
    | 14 => 17 | 15 => 16 | 16 => 15 | _ => 14,
    by
      have h := neighbor.isLt
      interval_cases neighbor.val <;> decide⟩
theorem c19_reverse_coord (axis : Fin 3) (neighbor : C19Neighbor) :
    c19Coord axis (c19Reverse neighbor) = -c19Coord axis neighbor := by
  fin_cases axis <;> fin_cases neighbor <;> rfl
structure C19Lattice (Site : Type) where
  neighbor : Site → C19Neighbor → Site
  neighbor_reverse : ∀ site direction,
    neighbor (neighbor site direction) (c19Reverse direction) = site
abbrev C19Edge (Site : Type) := Site × C19Neighbor
def c19Bond (geometry : C19Lattice Site) (edge : C19Edge Site) : Bond Site where
  source := edge.1
  target := geometry.neighbor edge.1 edge.2
  weight := c19Weight edge.2
abbrev PeriodicCubicSite (L : ℕ) := Fin 3 → ZMod L
def periodicC19Neighbor (L : ℕ) (site : PeriodicCubicSite L)
    (neighbor : C19Neighbor) : PeriodicCubicSite L :=
  fun axis => site axis + (c19Coord axis neighbor : ℤ)
theorem periodic_c19_neighbor_reverse (L : ℕ)
    (site : PeriodicCubicSite L) (neighbor : C19Neighbor) :
    periodicC19Neighbor L (periodicC19Neighbor L site neighbor)
      (c19Reverse neighbor) = site := by
  funext axis
  simp [periodicC19Neighbor, c19_reverse_coord]
def periodicC19Geometry (L : ℕ) : C19Lattice (PeriodicCubicSite L) where
  neighbor := periodicC19Neighbor L
  neighbor_reverse := periodic_c19_neighbor_reverse L
end LeanDirac
namespace LeanEinstein.V37Substrate
noncomputable section
open BigOperators
/-- Three complex field components at a lattice site. -/ abbrev C3 := Fin 3 → ℂ
/-- Fixed native vacuum scale, not an SI calibration. -/ def chi0 : ℝ := 19
def kappa : ℝ := 19
structure State (Site : Type) where
  psi : Site → C3
  chi : Site → C3
structure Velocity (Site : Type) where
  psiDot : Site → C3
  chiDot : Site → C3
def density (v : C3) : ℝ :=
  ∑ component, Complex.normSq (v component)
def difference (u v : C3) : C3 :=
  fun component => v component - u component
def wedge (u v : C3) : C3
  | 0 => u 0 * v 1 - u 1 * v 0
  | 1 => u 0 * v 2 - u 2 * v 0
  | _ => u 1 * v 2 - u 2 * v 1
abbrev C19Neighbor := Fin 18
def c19Coord (axis : Fin 3) (neighbor : C19Neighbor) : ℤ :=
  LeanDirac.c19Coord axis neighbor
def c19Weight (neighbor : C19Neighbor) : ℝ :=
  LeanDirac.c19Weight neighbor
def c19Reverse (neighbor : C19Neighbor) : C19Neighbor :=
  LeanDirac.c19Reverse neighbor
theorem c19_reverse_coord (axis : Fin 3) (neighbor : C19Neighbor) :
    c19Coord axis (c19Reverse neighbor) = -c19Coord axis neighbor :=
  LeanDirac.c19_reverse_coord axis neighbor
/-- A reciprocal lattice geometry with exactly the declared directions. -/ structure C19Lattice (Site : Type) where
  neighbor : Site → C19Neighbor → Site
  neighbor_reverse : ∀ site direction,
    neighbor (neighbor site direction) (c19Reverse direction) = site
abbrev C19Edge (Site : Type) := Site × C19Neighbor
abbrev PeriodicCubicSite (L : ℕ) := Fin 3 → ZMod L
def periodicC19Neighbor (L : ℕ) (site : PeriodicCubicSite L)
    (neighbor : C19Neighbor) : PeriodicCubicSite L :=
  LeanDirac.periodicC19Neighbor L site neighbor
theorem periodic_c19_neighbor_reverse (L : ℕ)
    (site : PeriodicCubicSite L) (neighbor : C19Neighbor) :
    periodicC19Neighbor L (periodicC19Neighbor L site neighbor)
      (c19Reverse neighbor) = site :=
  LeanDirac.periodic_c19_neighbor_reverse L site neighbor
def periodicC19Geometry (L : ℕ) : C19Lattice (PeriodicCubicSite L) where
  neighbor := periodicC19Neighbor L
  neighbor_reverse := periodic_c19_neighbor_reverse L
/-- Equal kinetic weights for the two complex triplet fields in the finite action. -/ def kinetic [Fintype S] (v : Velocity S) : ℝ :=
  (∑ i, density (v.psiDot i)) / 2 + 1 * (∑ i, density (v.chiDot i)) / 2
/-- Sixth-power radial potential at the fixed native vacuum scale. -/ def radialWell (y : ℝ) : ℝ := (y - chi0^2)^6 / (4 * chi0^8)
/-- Full finite onsite, cross-area, and direct substrate bond potential. -/ def potential [Fintype S] (g : C19Lattice S) (q : State S) : ℝ :=
  (∑ i, (radialWell (density (q.chi i)) +
    density (q.chi i) * density (q.psi i) / 2 + density (q.psi i)^2 / 4)) +
  (∑ e : C19Edge S, c19Weight e.2 / (2 * chi0^2) * density
    (difference (wedge (q.chi e.1) (q.psi e.1))
      (wedge (q.chi (g.neighbor e.1 e.2)) (q.psi (g.neighbor e.1 e.2))))) +
  ∑ e : C19Edge S, c19Weight e.2 / 2 * density
    (difference (q.chi e.1) (q.chi (g.neighbor e.1 e.2)))
/-- The finite native Lagrangian, kinetic minus potential. -/ def action [Fintype S] (g : C19Lattice S) (q : State S) (v : Velocity S) : ℝ :=
  kinetic v - potential g q
end
end LeanEinstein.V37Substrate
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
noncomputable section
open BigOperators
def c3RealPair (u v : C3) : ℝ :=
  ∑ component, (u component * star (v component)).re
def c3Add (u v : C3) : C3 := fun component => u component + v component
def c3ScaleReal (a : ℝ) (u : C3) : C3 :=
  fun component => (a : ℂ) * u component
def c3Zero : C3 := fun _ => 0
def c3Line (u v : C3) (eps : ℝ) : C3 :=
  c3Add u (c3ScaleReal eps v)
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
noncomputable section
open BigOperators Complex
abbrev LatticeMomentum := Fin 3 → ℝ
def c19PhaseAngle (momentum : LatticeMomentum)
    (direction : C19Neighbor) : ℝ :=
  ∑ axis, momentum axis * (c19Coord axis direction : ℝ)
def c19Character (momentum : LatticeMomentum)
    (direction : C19Neighbor) : ℂ :=
  Complex.exp (I * (c19PhaseAngle momentum direction : ℂ))
def c19TransportSymbol (momentum : LatticeMomentum) : ℝ :=
  ∑ direction,
    c19Weight direction *
      Complex.normSq (1 - c19Character momentum direction)
/-- Native common propagation speed, square root of twelve. -/ def c19ContinuumSpeed : ℝ := Real.sqrt 12
def c19QuadraticSymbol (momentum : LatticeMomentum) : ℝ :=
  12 * (momentum 0 ^ 2 + momentum 1 ^ 2 + momentum 2 ^ 2)
/-- Exact finite C19 symbol minus its quadratic continuum approximation. -/ def c19SpatialRemainder (momentum : LatticeMomentum) : ℝ :=
  c19TransportSymbol momentum - c19QuadraticSymbol momentum
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
open Complex
noncomputable section
def uniformTransverseState (r eps : ℝ) (f g : Site → ℂ) : State Site where
  psi := fun site component =>
    if component = 0 then (eps : ℂ) * f site
    else if component = 1 then (eps : ℂ) * g site
    else 0
  chi := fun _ component => if component = 2 then (r : ℂ) else 0
def uniformTransverseVelocity (eps : ℝ) (fDot gDot : Site → ℂ) :
    Velocity Site where
  psiDot := fun site component =>
    if component = 0 then (eps : ℂ) * fDot site
    else if component = 1 then (eps : ℂ) * gDot site
    else 0
  chiDot := fun _ _ => 0
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
open Complex Filter Topology
noncomputable section
abbrev UniformCell2 := Fin 2 → ℂ
abbrev UniformTwoChannelPhase := UniformCell2 × UniformCell2
def uniformCell2Density (z : UniformCell2) : ℝ :=
  ∑ component, Complex.normSq (z component)
def uniformVacuumModalSquare (r : ℝ) (momentum : LatticeMomentum) : ℝ :=
  r ^ 2 + c19TransportSymbol momentum
def uniformVacuumModalKinetic (velocity : UniformCell2) : ℝ :=
  uniformCell2Density velocity / 2
def uniformVacuumModalPotential
    (r : ℝ) (momentum : LatticeMomentum)
    (position : UniformCell2) : ℝ :=
  uniformVacuumModalSquare r momentum * uniformCell2Density position / 2
def uniformVacuumModalLagrangian
    (r : ℝ) (momentum : LatticeMomentum)
    (position velocity : UniformCell2) : ℝ :=
  uniformVacuumModalKinetic velocity -
    uniformVacuumModalPotential r momentum position
def uniformVacuumModalAcceleration
    (r : ℝ) (momentum : LatticeMomentum)
    (position : UniformCell2) : UniformCell2 :=
  fun component =>
    -(uniformVacuumModalSquare r momentum : ℂ) * position component
/-- The exact action-derived transverse phase-space vector field. -/ def uniformVacuumNativeGenerator
    (r : ℝ) (momentum : LatticeMomentum)
    (phase : UniformTwoChannelPhase) : UniformTwoChannelPhase :=
  (phase.2, uniformVacuumModalAcceleration r momentum phase.1)
def uniformVacuumContinuumAcceleration
    (r : ℝ) (momentum : LatticeMomentum)
    (position : UniformCell2) : UniformCell2 :=
  fun component =>
    -((r ^ 2 + c19QuadraticSymbol momentum : ℝ) : ℂ) * position component
/-- The continuum reference phase-space generator using the quadratic native symbol. -/ def uniformVacuumContinuumGenerator
    (r : ℝ) (momentum : LatticeMomentum)
    (phase : UniformTwoChannelPhase) : UniformTwoChannelPhase :=
  (phase.2, uniformVacuumContinuumAcceleration r momentum phase.1)
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
variable {Mode : Type}
open Complex BigOperators Filter Topology
noncomputable section
/-- The periodic character and its exact neighbour phase law. -/ structure PeriodicC19FourierMode (L : ℕ) [NeZero L]
    (momentum : LatticeMomentum) where
  character : PeriodicCubicSite L → ℂ
  normSq_one : ∀ site, Complex.normSq (character site) = 1
  neighbor_character : ∀ site direction,
    character (periodicC19Neighbor L site direction) =
      character site * c19Character momentum direction
def periodicModeField {L : ℕ} [NeZero L]
    {momentum : LatticeMomentum}
    (mode : PeriodicC19FourierMode L momentum) (amplitude : ℂ) :
    PeriodicCubicSite L → ℂ :=
  fun site => mode.character site * amplitude
def periodicModeState {L : ℕ} [NeZero L]
    {momentum : LatticeMomentum}
    (r eps : ℝ) (mode : PeriodicC19FourierMode L momentum)
    (position : UniformCell2) : State (PeriodicCubicSite L) :=
  uniformTransverseState r eps
    (periodicModeField mode (position 0))
    (periodicModeField mode (position 1))
def periodicModeVelocity {L : ℕ} [NeZero L]
    {momentum : LatticeMomentum}
    (eps : ℝ) (mode : PeriodicC19FourierMode L momentum)
    (velocity : UniformCell2) : Velocity (PeriodicCubicSite L) :=
  uniformTransverseVelocity eps
    (periodicModeField mode (velocity 0))
    (periodicModeField mode (velocity 1))
def periodicSiteCount (L : ℕ) [NeZero L] : ℝ :=
  Fintype.card (PeriodicCubicSite L)
def periodicC19LinearizedAcceleration
    {L : ℕ}
    (r : ℝ) (field : PeriodicCubicSite L → ℂ)
    (site : PeriodicCubicSite L) : ℂ :=
  -(r ^ 2 : ℂ) * field site -
    2 * ∑ direction : C19Neighbor,
      (c19Weight direction : ℂ) *
        (field site - field (periodicC19Neighbor L site direction))
end
end LeanDirac
namespace LeanDirac
noncomputable section
open Complex
abbrev CubicalCorner := Fin 8
abbrev CubicalCell8 := CubicalCorner → ℂ
abbrev CubicalCell4 := Fin 4 → ℂ
def cubicalFlip0 : CubicalCorner → CubicalCorner
  | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7
  | 4 => 0 | 5 => 1 | 6 => 2 | _ => 3
def cubicalFlip1 : CubicalCorner → CubicalCorner
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  | 4 => 6 | 5 => 7 | 6 => 4 | _ => 5
def cubicalFlip2 : CubicalCorner → CubicalCorner
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  | 4 => 5 | 5 => 4 | 6 => 7 | _ => 6
def cubicalBit0 : CubicalCorner → Nat
  | 0 | 1 | 2 | 3 => 0
  | _ => 1
def cubicalBit1 : CubicalCorner → Nat
  | 0 | 1 | 4 | 5 => 0
  | _ => 1
def cubicalFlip (axis : Fin 3) : CubicalCorner → CubicalCorner :=
  match axis with
  | 0 => cubicalFlip0
  | 1 => cubicalFlip1
  | _ => cubicalFlip2
def cubicalIncidenceSign (axis : Fin 3) (corner : CubicalCorner) : ℂ :=
  match axis with
  | 0 => 1
  | 1 => if cubicalBit0 corner = 0 then 1 else -1
  | _ => if (cubicalBit0 corner + cubicalBit1 corner) % 2 = 0 then 1 else -1
def cubicalGamma (axis : Fin 3) (amplitude : CubicalCell8) : CubicalCell8 :=
  fun corner => cubicalIncidenceSign axis corner *
    amplitude (cubicalFlip axis corner)
def cubicalIncidenceLinear
    (k0 k1 k2 : ℂ) (amplitude : CubicalCell8) : CubicalCell8 := fun corner =>
  k0 * cubicalGamma 0 amplitude corner +
    k1 * cubicalGamma 1 amplitude corner +
    k2 * cubicalGamma 2 amplitude corner
def cubicalEmbedMinus (z : CubicalCell4) : CubicalCell8
  | 0 => z 0 | 1 => z 1 | 2 => -I * z 1 | 3 => I * z 0
  | 4 => z 2 | 5 => z 3 | 6 => -I * z 3 | _ => I * z 2
def cubicalStandardBeta (z : CubicalCell4) : CubicalCell4
  | 0 => z 0 | 1 => z 1 | 2 => -z 2 | _ => -z 3
def cubicalStandardAlphaX (z : CubicalCell4) : CubicalCell4
  | 0 => z 3 | 1 => z 2 | 2 => z 1 | _ => z 0
def cubicalStandardAlphaY (z : CubicalCell4) : CubicalCell4
  | 0 => -I * z 3 | 1 => I * z 2 | 2 => -I * z 1 | _ => I * z 0
def cubicalStandardAlphaZ (z : CubicalCell4) : CubicalCell4
  | 0 => z 2 | 1 => -z 3 | 2 => z 0 | _ => -z 1
def standardToCubicalMinus (z : CubicalCell4) : CubicalCell4
  | 0 => z 0 | 1 => -z 3 | 2 => z 2 | _ => z 1
def cubicalDiracEmbedMinus (z : CubicalCell4) : CubicalCell8 :=
  cubicalEmbedMinus (standardToCubicalMinus z)
def cubicalNativeSpatial
    (px py pz : ℂ) (amplitude : CubicalCell8) : CubicalCell8 :=
  cubicalIncidenceLinear pz (-py) (-px) amplitude
end
end LeanDirac
namespace LeanDirac
open Complex
noncomputable section
def negativeFlavorCoordinateRead (amplitude : CubicalCell8) : CubicalCell4
  | 0 => amplitude 0
  | 1 => amplitude 5
  | 2 => amplitude 4
  | _ => -amplitude 1
def orientedCubicalSpatialCoordinates
    (px py pz : ℂ) (z : CubicalCell4) : CubicalCell4 :=
  negativeFlavorCoordinateRead
    (cubicalNativeSpatial px py pz (cubicalDiracEmbedMinus z))
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
variable {Mode : Type}
open Complex Filter Topology
noncomputable section
def uniformContinuumPx (momentum : LatticeMomentum) : ℂ :=
  (c19ContinuumSpeed * momentum 0 : ℝ)
def uniformContinuumPy (momentum : LatticeMomentum) : ℂ :=
  (c19ContinuumSpeed * momentum 1 : ℝ)
def uniformContinuumPz (momentum : LatticeMomentum) : ℂ :=
  (c19ContinuumSpeed * momentum 2 : ℝ)
def cubicalUpperEmbedding (position : UniformCell2) : CubicalCell4
  | 0 => position 0
  | 1 => position 1
  | _ => 0
def cubicalSpatialLower
    (px py pz : ℂ) (position : UniformCell2) : UniformCell2
  | 0 => orientedCubicalSpatialCoordinates px py pz
      (cubicalUpperEmbedding position) 2
  | _ => orientedCubicalSpatialCoordinates px py pz
      (cubicalUpperEmbedding position) 3
def cubicalPhaseLower
    (mass px py pz : ℂ) (phase : UniformTwoChannelPhase) : UniformCell2 :=
  fun component =>
    (I * phase.2 component +
      cubicalSpatialLower px py pz phase.1 component) / mass
def cubicalPhaseReadout
    (mass px py pz : ℂ) (phase : UniformTwoChannelPhase) : CubicalCell4
  | 0 => phase.1 0 + cubicalPhaseLower mass px py pz phase 0
  | 1 => phase.1 1 + cubicalPhaseLower mass px py pz phase 1
  | 2 => -phase.1 0 + cubicalPhaseLower mass px py pz phase 0
  | _ => -phase.1 1 + cubicalPhaseLower mass px py pz phase 1
def uniformActionToStandardDirac
    (r : ℝ) (momentum : LatticeMomentum)
    (phase : UniformTwoChannelPhase) : CubicalCell4 :=
  cubicalPhaseReadout (r : ℂ)
    (uniformContinuumPx momentum)
    (uniformContinuumPy momentum)
    (uniformContinuumPz momentum) phase
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
open Complex BigOperators
noncomputable section
def uniformPlaneWaveSpatialDerivative
    (momentum : LatticeMomentum) (z : CubicalCell4) :
    Fin 3 → CubicalCell4 :=
  fun axis component => I * (momentum axis : ℂ) * z component
end
end LeanDirac
namespace LeanDirac
variable {Site : Type} {Edge : Type*}
variable {Mode : Type}
open Complex
noncomputable section
def periodicNativeTangentState
    {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (mode : PeriodicC19FourierMode L momentum)
    (position : UniformCell2) : State (PeriodicCubicSite L) where
  psi := fun site component =>
    if component = 0 then periodicModeField mode (position 0) site
    else if component = 1 then periodicModeField mode (position 1) site
    else 0
  chi := fun _ _ => 0
def periodicNativeTangentVelocity
    {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (mode : PeriodicC19FourierMode L momentum)
    (velocity : UniformCell2) : Velocity (PeriodicCubicSite L) where
  psiDot := fun site component =>
    if component = 0 then periodicModeField mode (velocity 0) site
    else if component = 1 then periodicModeField mode (velocity 1) site
    else 0
  chiDot := fun _ _ => 0
def periodicFullNativeTangentEmbed
    {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (mode : PeriodicC19FourierMode L momentum)
    (phase : UniformTwoChannelPhase) :
    State (PeriodicCubicSite L) × Velocity (PeriodicCubicSite L) :=
  (periodicNativeTangentState mode phase.1,
    periodicNativeTangentVelocity mode phase.2)
def periodicNativeTransverseTangentGenerator
    {L : ℕ} (r : ℝ)
    (native : State (PeriodicCubicSite L) ×
      Velocity (PeriodicCubicSite L)) :
    State (PeriodicCubicSite L) × Velocity (PeriodicCubicSite L) :=
  ({ psi := native.2.psiDot
     chi := native.2.chiDot },
   { psiDot := fun site component =>
       if component = 0 then
         periodicC19LinearizedAcceleration r
           (fun neighbor => native.1.psi neighbor 0) site
       else if component = 1 then
         periodicC19LinearizedAcceleration r
           (fun neighbor => native.1.psi neighbor 1) site
       else 0
     chiDot := fun _ _ => 0 })
end
end LeanDirac
namespace LeanDirac
open Complex BigOperators
noncomputable section
def cubicalGammaTime (z : CubicalCell4) : CubicalCell4 :=
  cubicalStandardBeta z
def cubicalAlpha (axis : Fin 3) (z : CubicalCell4) : CubicalCell4 :=
  match axis with
  | 0 => cubicalStandardAlphaX z
  | 1 => cubicalStandardAlphaY z
  | _ => cubicalStandardAlphaZ z
def cubicalGammaSpace (axis : Fin 3) (z : CubicalCell4) : CubicalCell4 :=
  cubicalGammaTime (cubicalAlpha axis z)
/-- Free Dirac residual using the cube-derived gamma operators. -/ def cubicalCovariantDiracResidual
    (mass : ℝ) (z timeDerivative : CubicalCell4)
    (spatialDerivative : Fin 3 → CubicalCell4) : CubicalCell4 :=
  fun component =>
    I * cubicalGammaTime timeDerivative component +
      I * ∑ axis : Fin 3,
        (c19ContinuumSpeed : ℂ) *
          cubicalGammaSpace axis (spatialDerivative axis) component -
      (mass : ℂ) * z component
end
end LeanDirac
namespace LeanEinstein.Stage2.FreeDiracSector
noncomputable section
open LeanDirac Filter Topology
def state {S : Type} (q : LeanDirac.State S) : V37Substrate.State S := ⟨q.psi,q.chi⟩
def velocity {S : Type} (v : LeanDirac.Velocity S) : V37Substrate.Velocity S := ⟨v.psiDot,v.chiDot⟩
def lattice {S : Type} (g : LeanDirac.C19Lattice S) : V37Substrate.C19Lattice S :=
  ⟨g.neighbor,g.neighbor_reverse⟩
/-- Same finite action evaluated on a prepared periodic Fourier perturbation. -/ def modeAction {L : ℕ} [NeZero L] {k : LatticeMomentum}
    (mode : PeriodicC19FourierMode L k) (phase : UniformTwoChannelPhase) (a : ℝ) :=
  V37Substrate.action (V37Substrate.periodicC19Geometry L)
    (state (periodicModeState chi0 a mode phase.1))
    (velocity (periodicModeVelocity a mode phase.2))
/-- Punctured action Hessian, actual tangent intertwining, spatial defect bound, and covariant free Dirac residual. -/ def ModeCertificate {L : ℕ} [NeZero L] (k : LatticeMomentum)
    (mode : PeriodicC19FourierMode L k) (s : UniformTwoChannelPhase)
    (radius : ℝ) : Prop :=
    Tendsto (fun a : ℝ => (modeAction mode s a+modeAction mode s (-a)-2*modeAction mode s 0)/a^2)
      (𝓝[≠] 0) (𝓝 (2*periodicSiteCount L*uniformVacuumModalLagrangian chi0 k s.1 s.2)) ∧
    Function.Injective (periodicFullNativeTangentEmbed mode) ∧
    periodicNativeTransverseTangentGenerator chi0 (periodicFullNativeTangentEmbed mode s)=
      periodicFullNativeTangentEmbed mode (uniformVacuumNativeGenerator chi0 k s) ∧
    |c19SpatialRemainder k|≤40*radius^4 ∧
    cubicalCovariantDiracResidual chi0 (uniformActionToStandardDirac chi0 k s)
      (uniformActionToStandardDirac chi0 k (uniformVacuumContinuumGenerator chi0 k s))
      (uniformPlaneWaveSpatialDerivative k (uniformActionToStandardDirac chi0 k s))=fun _ => 0
end
end LeanEinstein.Stage2.FreeDiracSector
namespace Stage1Native
export LeanEinstein.V37Substrate (C3 chi0 State Velocity density difference C19Neighbor c19Coord c19Weight c19Reverse c19_reverse_coord C19Lattice C19Edge wedge)
end Stage1Native
namespace Stage1Native
noncomputable section
open BigOperators Complex
structure Bond (Site : Type) where
  source : Site
  target : Site
  weight : ℝ
def kinetic [Fintype Site] (B : ℝ) (velocity : Velocity Site) : ℝ :=
  (∑ site, density (velocity.psiDot site)) / 2 +
    B * (∑ site, density (velocity.chiDot site)) / 2
end
end Stage1Native
namespace Stage1Native
def c19Bond (geometry : C19Lattice Site) (edge : C19Edge Site) : Bond Site where
  source := edge.1
  target := geometry.neighbor edge.1 edge.2
  weight := c19Weight edge.2
end Stage1Native
namespace Stage1Native
noncomputable section
open Complex
def exteriorAreaBond (chi0 : ℝ) (state : State Site)
    (edge : Bond Site) : ℝ :=
  edge.weight / (2 * chi0^2) * density
    (difference
      (wedge (state.chi edge.source) (state.psi edge.source))
      (wedge (state.chi edge.target) (state.psi edge.target)))
def basis (selected : Fin 3) : C3 :=
  fun component => if component = selected then 1 else 0
end
end Stage1Native
namespace Stage1Native
variable {Site Edge : Type}
noncomputable section
open BigOperators
def sitePotential (chi0 : ℝ) (state : State Site) (site : Site) : ℝ :=
  let rhoPsi := density (state.psi site)
  let rhoChi := density (state.chi site)
  (rhoChi - chi0^2)^2 / 4 + rhoChi * rhoPsi / 2 + rhoPsi^2 / 4
def potential [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state : State Site) (bond : Edge → Bond Site) : ℝ :=
  (∑ site, sitePotential chi0 state site) +
    ∑ edge, exteriorAreaBond chi0 state (bond edge)
end
end Stage1Native
namespace Stage1Native
noncomputable section
open BigOperators
abbrev c3RealPair (u v : C3) : ℝ := LeanDirac.c3RealPair u v
abbrev c3Add (u v : C3) : C3 := LeanDirac.c3Add u v
abbrev c3ScaleReal (a : ℝ) (u : C3) : C3 := LeanDirac.c3ScaleReal a u
abbrev c3Zero : C3 := LeanDirac.c3Zero
abbrev c3Line (u v : C3) (eps : ℝ) : C3 := LeanDirac.c3Line u v eps
end
end Stage1Native
namespace LeanEinstein.Stage1
noncomputable section
open BigOperators V37Substrate
def onsite (p c : C3) :=
  radialWell (density c) + density c * density p / 2 + density p ^ 2 / 4
def bond (n : C19Neighbor) (p c p' c' : C3) :=
  c19Weight n / (2 * chi0 ^ 2) * density (difference (wedge c p) (wedge c' p')) +
    c19Weight n / 2 * density (difference c c')
theorem potential_split [Fintype S] (g : C19Lattice S) (q : State S) :
    potential g q = (∑ i, onsite (q.psi i) (q.chi i)) +
      ∑ e : C19Edge S, bond e.2 (q.psi e.1) (q.chi e.1)
        (q.psi (g.neighbor e.1 e.2)) (q.chi (g.neighbor e.1 e.2)) := by
  simp only [potential, onsite, bond, Finset.sum_add_distrib]
  ring
/-- Onsite contribution plus both directed incident copies of every physical bond. -/ def incidentPotential (g : C19Lattice S) (q : State S) (i : S) (p c : C3) :=
  onsite p c + ∑ n, (bond n p c (q.psi (g.neighbor i n)) (q.chi (g.neighbor i n)) +
    bond (c19Reverse n) (q.psi (g.neighbor i n)) (q.chi (g.neighbor i n)) p c)
end
end LeanEinstein.Stage1
namespace Stage1Native
noncomputable section
open BigOperators Complex
def c3ScaleComplex (a : ℂ) (u : C3) : C3 :=
  fun component => a * u component
end
end Stage1Native
namespace Stage1Native
noncomputable section
open BigOperators Complex
def haloDirection : C3 := basis 2
end
end Stage1Native
namespace Stage1Native.V2
noncomputable section
def centeredPhaseRateSq (dt k : ℝ) : ℝ := k * (1 - dt^2 * k / 4)
def harmonicPhaseStep (dt k : ℝ) : ℂ :=
  ⟨1 - dt^2 * k / 2, dt * Real.sqrt (centeredPhaseRateSq dt k)⟩
end
end Stage1Native.V2
namespace Stage1Native.V2
open Complex
noncomputable section
def clockAmplitude (x dt k : ℝ) (n : ℕ) : ℂ :=
  harmonicPhaseStep dt k ^ n * (Real.sqrt x : ℝ)
end
end Stage1Native.V2
namespace Stage1Native.SharedAction
noncomputable section
open BigOperators
def normalizedWeight (d : C19Neighbor) : ℝ := c19Weight d / 6
def radialLaplacian (g : C19Lattice Site) (q : Site → ℝ) (i : Site) : ℝ :=
  ∑ d, normalizedWeight d * (q i - q (g.neighbor i d))
abbrev CubicSite := Fin 3 → ℤ
def infiniteGeometry : C19Lattice CubicSite where
  neighbor i d a := i a + c19Coord a d
  neighbor_reverse i d := by
    ext a
    simp [c19_reverse_coord]
end
end Stage1Native.SharedAction
namespace LeanEinstein
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction Complex
open Stage1Native.V2 (clockAmplitude centeredPhaseRateSq)
/-- Stationarity at each site for both complete complex field variation directions. -/ def EulerStepForSitePotential
    (sitePotential : State CubicSite → CubicSite → C3 → C3 → ℝ)
    (B dt : ℝ) (prev q next : State CubicSite) : Prop :=
  ∀ (i : CubicSite) (p c : C3), ∃ grad : ℝ,
    HasDerivAt (fun t => sitePotential q i
      (c3Line (q.psi i) p t) (c3Line (q.chi i) c t)) grad 0 ∧
    c3RealPair (fun j => next.psi i j - 2*q.psi i j + prev.psi i j) p +
      B*c3RealPair (fun j => next.chi i j - 2*q.chi i j + prev.chi i j) c + dt^2*grad = 0
end
end LeanEinstein
namespace LeanEinstein.V37WeakSourceBalance
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction
def rotatingLayers (h K : ℝ) (f ρ : CubicSite → ℝ) (n : ℕ) : State CubicSite :=
  ⟨fun i => c3ScaleComplex (V2.clockAmplitude (ρ i) h (f i^2+ρ i) n) haloDirection,
   fun i => c3ScaleComplex (V2.clockAmplitude 1 h K n) (c3ScaleReal (f i) haloDirection)⟩
end
end LeanEinstein.V37WeakSourceBalance
namespace LeanEinstein.V37CycleClockLoad
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction
open V37WeakSourceBalance
def y (q : State CubicSite) (i : CubicSite) := density (q.chi i)
/-- Native clock proxy from the prepared rotating substrate density. -/ def clock (q : State CubicSite) (i : CubicSite) := Real.sqrt (y q i)/chi0
end
end LeanEinstein.V37CycleClockLoad
namespace LeanEinstein.FlatClock
noncomputable section
open BigOperators Filter Topology Set Stage1Native Stage1Native.SharedAction
open scoped ENNReal
abbrev Site := CubicSite
abbrev L := radialLaplacian infiniteGeometry
end
end LeanEinstein.FlatClock
namespace LeanEinstein.Stage1
noncomputable section
open BigOperators Filter Topology Set V37Substrate
open Stage1Native.SharedAction (CubicSite infiniteGeometry)
/-- All centered native stationarity rows on an infinite-lattice history. -/ def FreelyEvolves (h : ℝ) (q : ℕ → State CubicSite) :=
  ∀ n, EulerStepForSitePotential (incidentPotential infiniteGeometry) 1 h
    (q n) (q (n+1)) (q (n+2))
end
end LeanEinstein.Stage1
namespace LeanEinstein.Stage2
abbrev Site := FlatClock.Site
end LeanEinstein.Stage2
namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance
scoped notation "χref" => (7565233 / 500000 : ℝ)
/-- Radial sixth-power well derivative per unit amplitude. -/ def w (y : ℝ) := 3*(y-19^2)^5/19^8
def slope : ℝ := 15*(χref^2-19^2 : ℝ)^4/19^8
def bath : ℝ := (slope*χref^2-w (χref^2))/(3/2*(1-slope))
/-- Native rotating background frequency-squared parameter. -/ def K := bath + w (χref^2)
/-- Prepared clock-response coefficient from radius and background population. -/ def D := (χref:ℝ)^2 + 3*bath/2
/-- Prepared substrate radius around the fixed rotating reference. -/ def radius (s x : ℝ) := χref-s*x
/-- Matter density chosen by the native radial Euler balance at that radius. -/ def population (s x lap : ℝ) := K-w ((radius s x)^2)+12*s*lap/radius s x
def nativeEnergy (q next : State FlatClock.Site) (i : FlatClock.Site) :=
  (density (difference (q.psi i) (next.psi i)) + density (difference (q.chi i) (next.chi i))) /
    (2*(1/19:ℝ)^2) + Stage1.onsite (q.psi i) (q.chi i) +
    ∑ d : C19Neighbor, Stage1.bond d (q.psi i) (q.chi i)
      (q.psi (infiniteGeometry.neighbor i d)) (q.chi (infiniteGeometry.neighbor i d))
end
end LeanEinstein.Stage2
namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance
/-- Prepared rotating populated history with radius and matter population determined by the declared source profile. -/ def bodyHistory (u : Site → ℝ) (s : ℝ) := rotatingLayers (1/19) K
  (fun i => radius s (u i))
  (fun i => population s (u i) (FlatClock.L u i))
def bodyDent (u : Site → ℝ) (s : ℝ) (n : ℕ) (i : Site) :=
  1 - V37CycleClockLoad.clock (bodyHistory u s n) i / (χref/19)
end
end LeanEinstein.Stage2
namespace LeanEinstein.Corkscrew
noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology
open Stage2 (Site)
def field (a s b θ : ℝ) : C3 :=
  ![((a*Real.cos θ : ℝ):ℂ), ((s*a*Real.sin θ : ℝ):ℂ), (b:ℂ)]
def history (a s b k ω : ℝ) (n : ℕ) : State Site :=
  ⟨fun _ => c3Zero, fun i => field a s b (k*(i 2:ℝ)-n*ω)⟩
def face (a s b k ω : ℝ) (j : Fin 3) (n : ℕ) (z : ℤ) :=
  field a s b (k*(z:ℝ)-n*ω) j
def electric (A : ℕ → ℤ → ℂ) (h : ℝ) (n : ℕ) (z : ℤ) := (A (n+1) z-A n z)/(h:ℂ)
def circulation (A : ℕ → ℤ → ℂ) (n : ℕ) (z : ℤ) := A n (z+1)-A n z
end
end LeanEinstein.Corkscrew
namespace LeanEinstein.ApprovedLight
noncomputable section
open Stage1Native Stage1Native.SharedAction Filter Topology
inductive Probe where | left | right
  deriving DecidableEq
def Probe.rightHand : Probe → Bool
  | .left => false
  | .right => true
def Probe.hand (p : Probe) : ℝ := if p.rightHand then 1 else -1
def pitch₀ : ℝ := Real.pi/2
def step : ℝ := 1/19
def angle₀ := Real.arccos (1-12*step^2*(1-Real.cos pitch₀))
def launch (p : Probe) := Corkscrew.history 1 p.hand (Real.sqrt 360) pitch₀ angle₀
def face (p : Probe) := Corkscrew.face 1 p.hand (Real.sqrt 360) pitch₀ angle₀
end
end LeanEinstein.ApprovedLight
namespace LeanEinstein
/-- The oriented antisymmetric components of three face-difference rows. -/
def antisymmetricComponents {α : Type*} [Sub α] (differences : Fin 3 → Fin 3 → α) : Fin 3 → α :=
  ![differences 1 2 - differences 2 1, differences 2 0 - differences 0 2,
    differences 0 1 - differences 1 0]
end LeanEinstein
namespace LeanEinstein.Stage2.CorkscrewMaxwell
noncomputable section
open Stage1Native Stage1Native.SharedAction Corkscrew Filter Topology
abbrev h := ApprovedLight.step
abbrev F := ℕ → CubicSite → C3
def shift (i : Fin 3 → ℤ) (axis : Fin 3) (s : ℤ) : Fin 3 → ℤ :=
  fun j => i j + if j = axis then s else 0
def E (p : ApprovedLight.Probe) : F := fun n i j =>
  -electric (ApprovedLight.face p j) h n (i 2)
def B (p : ApprovedLight.Probe) : F := fun n i =>
  ![-circulation (ApprovedLight.face p 1) n (i 2),
    circulation (ApprovedLight.face p 0) n (i 2),0]
def diff (forward : Bool) (v : CubicSite → C3) (i : CubicSite) (a j : Fin 3) :=
  if forward then v (shift i a 1) j-v i j else v i j-v (shift i a (-1)) j
def curl (s : Bool) (v : CubicSite → C3) (i : CubicSite) : C3 :=
  antisymmetricComponents (diff s v i)
def divg (s : Bool) (v : CubicSite → C3) (i : CubicSite) :=
  diff s v i 0 0+diff s v i 1 1+diff s v i 2 2
/-- All four staggered source-free Maxwell identities and the actual freely evolving approved history. -/ def LatticeMaxwell (p : ApprovedLight.Probe) : Prop :=
    Stage1.FreelyEvolves h (ApprovedLight.launch p) ∧
    (B p 0 (fun _ => 0) 1= -1) ∧ ∀ n i,
    divg false (E p n) i=0 ∧ divg true (B p n) i=0 ∧
    (∀ j,B p (n+1) i j-B p n i j= -(h:ℂ)*curl true (E p n) i j) ∧
    (∀ j,E p (n+1) i j-E p n i j=12*(h:ℂ)*curl false (B p (n+1)) i j)
/-- Actual axial centered-time phase obtained from the native dispersion. -/ def phaseAdvance (k : ℝ) := 2*Real.arcsin (Real.sqrt 12*h*Real.sin (k/2))
def profile (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) :=
  (Corkscrew.field 1 p.hand (Real.sqrt 360) θ j).re
def tangent (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) : ℝ :=
  ![-Real.sin θ,p.hand*Real.cos θ,0] j
def electricField (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) :=
  Real.sqrt 12*k*tangent p j (k*z-Real.sqrt 12*k*t)
def magneticField (p : ApprovedLight.Probe) (k t z : ℝ) : Fin 3 → ℝ :=
  let θ := k*z-Real.sqrt 12*k*t
  ![-k*tangent p 1 θ,k*tangent p 0 θ,0]
/-- Limits identifying continuum fields from the native face and temporal differences. -/ def MeasuredFields (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) : Prop :=
    let θ := k*z-Real.sqrt 12*k*t
    let spatial (a : Fin 3) (ε : ℝ) := (profile p a (θ+k*ε)-profile p a θ)/ε
    Tendsto (fun ε => -(profile p j (θ-phaseAdvance (k*ε))-profile p j θ)/(ε*h))
      (𝓝[≠] 0) (𝓝 (electricField p k t z j)) ∧
    Tendsto (fun ε => (![-spatial 1 ε,spatial 0 ε,0] : Fin 3 → ℝ) j)
      (𝓝[≠] 0) (𝓝 (magneticField p k t z j))
def axialCurl (f : ℝ → Fin 3 → ℝ) (z : ℝ) : Fin 3 → ℝ :=
  ![-deriv (fun s => f s 1) z,deriv (fun s => f s 0) z,0]
/-- Four axial continuum Maxwell identities for the readout fields. -/ def ContinuumMaxwell (p : ApprovedLight.Probe) (k t z : ℝ) : Prop :=
    deriv (fun s => electricField p k t s 2) z=0 ∧
    deriv (fun s => magneticField p k t s 2) z=0 ∧
    (∀ j,deriv (fun s => magneticField p k s z j) t= -axialCurl (electricField p k t) z j) ∧
    ∀ j,deriv (fun s => electricField p k s z j) t=12*axialCurl (magneticField p k t) z j
end
end LeanEinstein.Stage2.CorkscrewMaxwell
namespace LeanEinstein
noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology MeasureTheory Set
def c19SliceDiagonal (x y : ℝ) : ℝ :=
  (2/3)*(6-Real.cos x-Real.cos y-Real.cos x*Real.cos y)
def c19SliceAdjacent (x y : ℝ) : ℝ :=
  (2/3)*(1+Real.cos x+Real.cos y)
def latticeSliceDiscriminant (a b : ℝ) : ℝ := Real.sqrt (a^2-b^2)
def latticeSliceRoot (a b : ℝ) : ℝ := b/(a+latticeSliceDiscriminant a b)
def latticeSliceGreen (a b : ℝ) (n : ℤ) : ℝ :=
  (latticeSliceRoot a b) ^ n.natAbs / latticeSliceDiscriminant a b
def c19FrequencyInterval : Set ℝ := Icc (-Real.pi) Real.pi
def c19FrequencySquare : Set (ℝ × ℝ) := c19FrequencyInterval ×ˢ c19FrequencyInterval
def c19ShiftedFrequencySlice (shift : ℝ) (p : ℝ × ℝ) (n : ℤ) : ℝ :=
  latticeSliceGreen (c19SliceDiagonal p.1 p.2+shift) (c19SliceAdjacent p.1 p.2) n
def c19ShiftedSliceWave (shift : ℝ) (p : ℝ × ℝ) (i : CubicSite) : ℝ :=
  Real.cos ((i 0 : ℝ)*p.1)*Real.cos ((i 1 : ℝ)*p.2)*c19ShiftedFrequencySlice shift p (i 2)
/-- Integral of the explicit two-dimensional frequency slice of the C19 lattice Green function. -/ def c19ShiftedSliceKernel (shift : ℝ) (i : CubicSite) : ℝ :=
  (∫ p in c19FrequencySquare, c19ShiftedSliceWave shift p i)/(2*Real.pi)^2
abbrev c19SliceKernel := c19ShiftedSliceKernel 0
end
end LeanEinstein
namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance
def potential (cut : Finset Site) (p : Site → ℝ) (i : Site) :=
  ∑ j ∈ cut, c19SliceKernel (i-j)*p j
/-- Derivative of the mesh-scaled native energy readout at zero source amplitude. -/ def cellEnergy (u : Site → ℝ) (a : ℝ) (t : ℕ) (i : Site) :=
  deriv (fun s => a*nativeEnergy (bodyHistory u (s/a) t) (bodyHistory u (s/a) (t+1)) i) 0
/-- Derivative of the relative native clock deficit at zero source amplitude. -/ def cellDent (u : Site → ℝ) (a : ℝ) (t : ℕ) (i : Site) :=
  deriv (fun s => bodyDent u (s/a) t i) 0
end
end LeanEinstein.Stage2
namespace LeanEinstein.Stage2
noncomputable section
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance MeasureTheory
open BigOperators Filter Topology Set
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
abbrev PhysicalSpace := EuclideanSpace ℝ (Fin 3)
def cellOf (a : ℝ) (x : PhysicalSpace) : Site := fun j => ⌊x j/a⌋
def cellMass (cell : Ω → Site) (i : Site) := μ.real (cell ⁻¹' {i})
def cover (R a : ℝ) : Finset Site :=
  Finset.Icc (fun _ => ⌊-R/a⌋) (fun _ => ⌊R/a⌋)
def loadAt (X : Ω → PhysicalSpace) (a : ℝ) := cellMass μ (fun x => cellOf a (X x))
/-- Discrete source masses convolved with the exact C19 lattice Green kernel. -/ def bodyProfile (X : Ω → PhysicalSpace) (R a : ℝ) := potential (cover R a) (loadAt μ X a)
end
end LeanEinstein.Stage2
namespace LeanEinstein.Stage2
noncomputable section
open BigOperators Filter Topology Set MeasureTheory
/-- Lebesgue measure restricted to the declared closed Euclidean ball. -/ def ballSource (R : ℝ) : Measure PhysicalSpace := volume.restrict (Metric.closedBall 0 R)
/-- Position map agreeing with the source inside its support. -/ def ballPosition (R : ℝ) (x : PhysicalSpace) : PhysicalSpace := by
  classical
  exact if x ∈ Metric.closedBall (0:PhysicalSpace) R then x else 0
end
end LeanEinstein.Stage2
namespace LeanEinstein.Stage2
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Stage2
/-- Positive native energy, actual free histories, both mesh limits, and the inverse-distance far-field clock coefficient. -/ def SolidBallClock (R : ℝ) (mesh : ℕ → ℝ) (t : ℕ) : Prop :=
  let μ := ballSource R
  let u n := bodyProfile μ (ballPosition R) R (mesh n)
  let M := (12*D/χref)*μ.real univ
  0<M ∧
  (∀ n,∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (bodyHistory (u n) (s/mesh n))) ∧
  Tendsto (fun n => ∑ i ∈ cover R (mesh n),cellEnergy (u n) (mesh n) t i) atTop (𝓝 M) ∧
  (∀ y : PhysicalSpace, Tendsto (fun n => cellDent (u n) (mesh n) t (cellOf (mesh n) y)) atTop
    (𝓝 (∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y-x‖) ∂μ))) ∧
  ∀ y : ℕ → PhysicalSpace, Tendsto (fun n => ‖y n‖) atTop atTop →
    Tendsto (fun n => ‖y n‖ * ∫ x, (12*D/χref)/(4*Real.pi*(12*D)*‖y n-x‖) ∂μ) atTop
      (𝓝 (M/(4*Real.pi*(12*D))))
end
end LeanEinstein.Stage2
/-! # Three scoped consequences of one reciprocal two-field lattice action
The exact finite action is explicit above. The infinite-lattice stationarity test
for light and gravity uses the onsite term and both directed incident copies of
that action; the periodic Dirac mode uses its actual punctured action Hessian.
The preparations differ. This is a mathematical conditional result, not an
interacting or calibrated physical unification. -/
namespace PalomarC19ThreeSectors
noncomputable section
open LeanEinstein LeanEinstein.Stage2 Filter Topology MeasureTheory Set
open scoped LeanEinstein.Stage2
/-- Native prepared light/four Maxwell laws, periodic free Dirac mode, and
positive-mass prepared solid-ball clock response from the same action. -/
theorem common_action_three_sectors (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    SolidBallClock R a t ∧
    (∀ p,CorkscrewMaxwell.LatticeMaxwell p) ∧
    (∀ k (p : ApprovedLight.Probe),Stage1.FreelyEvolves ApprovedLight.step
      (Corkscrew.history 1 p.hand (Real.sqrt 360) k (CorkscrewMaxwell.phaseAdvance k))) ∧
    (∀ p k t z,CorkscrewMaxwell.ContinuumMaxwell p k t z) ∧
    (∀ p k t z j,CorkscrewMaxwell.MeasuredFields p k t z j) ∧
    CorkscrewMaxwell.phaseAdvance ApprovedLight.pitch₀=ApprovedLight.angle₀ ∧
    HasDerivAt (fun k => CorkscrewMaxwell.phaseAdvance k/ApprovedLight.step)
      LeanDirac.c19ContinuumSpeed 0 ∧
    (∀ {L : ℕ} [NeZero L] (k : LeanDirac.LatticeMomentum)
      (m : LeanDirac.PeriodicC19FourierMode L k) (s : LeanDirac.UniformTwoChannelPhase) (r : ℝ),
      0≤r → (∀ j, |k j|≤r) → 2*r≤1 → FreeDiracSector.ModeCertificate k m s r) := by
  sorry
/-- The populated solid-ball history is not an approved vacuum light launch. -/
theorem distinct_preparations (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (mesh : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    let u := bodyProfile (ballSource R) (ballPosition R) R (a n)
    ∀ᶠ s : ℝ in 𝓝 0, ∀ m p,bodyHistory u (s/a n) m≠ApprovedLight.launch p m := by
  sorry
end
end PalomarC19ThreeSectors
