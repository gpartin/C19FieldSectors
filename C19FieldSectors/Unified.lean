/- Copyright (c) 2026 G. D. Partin. MIT license. -/
module

public import C19FieldSectors.Action
public import C19FieldSectors.Gravity
public import C19FieldSectors.Maxwell
public import C19FieldSectors.Dirac
public import LeanEinstein.Stage2.ThreeSectors


@[expose] public section

/-! # Three sectors from one action
New canonical theorem entry points, with the exact original statements and
proofs. The sectors have distinct prepared states, not one simultaneously
interacting solution. -/

namespace C19FieldSectors
noncomputable section
open LeanEinstein LeanEinstein.Stage2 Filter Topology MeasureTheory Set
open scoped LeanEinstein.Stage2

/-- Exact original joint certificate in the canonical namespace. -/
theorem three_sectors (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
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
    (∀ {S : Type} [Fintype S] (q : LeanDirac.State S) (v : LeanDirac.Velocity S)
      (g : LeanDirac.C19Lattice S), V37Substrate.action (FreeDiracSector.lattice g)
      (FreeDiracSector.state q) (FreeDiracSector.velocity v)=LeanDirac.normalizedSubstrateC19Lagrangian q v g) ∧
    (∀ {L : ℕ} [NeZero L] (k : LeanDirac.LatticeMomentum)
      (m : LeanDirac.PeriodicC19FourierMode L k) (s : LeanDirac.UniformTwoChannelPhase) (r : ℝ),
      0≤r → (∀ j, |k j|≤r) → 2*r≤1 → FreeDiracSector.ModeCertificate k m s r) ∧
    LeanDirac.uniformPhaseSpaceDensity LeanDirac.chi0 (fun _ => 0) FreeDiracSector.rest=4 ∧
    ∀ j,LeanDirac.uniformPhaseSpaceCurrent j LeanDirac.chi0 (fun _ => 0) FreeDiracSector.rest=0 := by
  exact LeanEinstein.Stage2.three_sectors R hR a ha mesh t

/-- Exact original obstruction to replacing the populated history by the light launch. -/
theorem ball_distinct_from_vacuum_launch (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (mesh : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    let u := bodyProfile (ballSource R) (ballPosition R) R (a n)
    ∀ᶠ s : ℝ in 𝓝 0, ∀ m p,bodyHistory u (s/a n) m≠ApprovedLight.launch p m := by
  exact LeanEinstein.Stage2.ball_distinct_from_vacuum_launch R hR a ha mesh n

end
end C19FieldSectors
