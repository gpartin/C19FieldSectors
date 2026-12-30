/- Copyright (c) 2026 G. D. Partin; MIT. AI-assisted review interface. -/
import LeanGravityDerivation.Stage2.SolidBallClock
import LeanEinstein.Stage2.CorkscrewMaxwell
import LeanEinstein.Stage2.FreeDiracSector

import LeanEinstein.Stage2.ThreeSectors

namespace LeanEinstein.Stage2.CorkscrewMaxwell
noncomputable section
open Stage1Native Stage1Native.SharedAction Corkscrew Filter Topology
def ReviewLatticeMaxwell (p : ApprovedLight.Probe) : Prop :=
    Stage1.FreelyEvolves h (ApprovedLight.launch p) ∧
    (B p 0 (fun _ => 0) 1= -1) ∧ ∀ n i,
    divg false (E p n) i=0 ∧ divg true (B p n) i=0 ∧
    (∀ j,B p (n+1) i j-B p n i j= -(h:ℂ)*curl true (E p n) i j) ∧
    (∀ j,E p (n+1) i j-E p n i j=12*(h:ℂ)*curl false (B p (n+1)) i j)

def ReviewContinuumMaxwell (p : ApprovedLight.Probe) (k t z : ℝ) : Prop :=
    deriv (fun s => electricField p k t s 2) z=0 ∧
    deriv (fun s => magneticField p k t s 2) z=0 ∧
    (∀ j,deriv (fun s => magneticField p k s z j) t= -axialCurl (electricField p k t) z j) ∧
    ∀ j,deriv (fun s => electricField p k s z j) t=12*axialCurl (magneticField p k t) z j
end
end LeanEinstein.Stage2.CorkscrewMaxwell

namespace LeanEinstein.Stage2.FreeDiracSector
noncomputable section
open LeanDirac Filter Topology
def ReviewModeCertificate {L : ℕ} [NeZero L] (k : LatticeMomentum)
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

namespace LeanEinstein.Stage2
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Stage2

def ReviewSolidBallClock (R : ℝ) (mesh : ℕ → ℝ) (t : ℕ) : Prop :=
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

theorem review_three_sectors (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    ReviewSolidBallClock R a t ∧
    (∀ p,CorkscrewMaxwell.ReviewLatticeMaxwell p) ∧
    (∀ k (p : ApprovedLight.Probe),Stage1.FreelyEvolves ApprovedLight.step
      (Corkscrew.history 1 p.hand (Real.sqrt 360) k (CorkscrewMaxwell.phaseAdvance k))) ∧
    (∀ p k t z,CorkscrewMaxwell.ReviewContinuumMaxwell p k t z) ∧
    (∀ p k t z j,CorkscrewMaxwell.MeasuredFields p k t z j) ∧
    CorkscrewMaxwell.phaseAdvance ApprovedLight.pitch₀=ApprovedLight.angle₀ ∧
    HasDerivAt (fun k => CorkscrewMaxwell.phaseAdvance k/ApprovedLight.step)
      LeanDirac.c19ContinuumSpeed 0 ∧
    (∀ {S : Type} [Fintype S] (q : LeanDirac.State S) (v : LeanDirac.Velocity S)
      (g : LeanDirac.C19Lattice S), V37Substrate.action (FreeDiracSector.lattice g)
      (FreeDiracSector.state q) (FreeDiracSector.velocity v)=LeanDirac.normalizedSubstrateC19Lagrangian q v g) ∧
    (∀ {L : ℕ} [NeZero L] (k : LeanDirac.LatticeMomentum)
      (m : LeanDirac.PeriodicC19FourierMode L k) (s : LeanDirac.UniformTwoChannelPhase) (r : ℝ),
      0≤r → (∀ j, |k j|≤r) → 2*r≤1 → FreeDiracSector.ReviewModeCertificate k m s r) ∧
    LeanDirac.uniformPhaseSpaceDensity LeanDirac.chi0 (fun _ => 0) FreeDiracSector.rest=4 ∧
    ∀ j,LeanDirac.uniformPhaseSpaceCurrent j LeanDirac.chi0 (fun _ => 0) FreeDiracSector.rest=0 := by
  exact LeanEinstein.Stage2.three_sectors R hR a ha mesh t

theorem review_ball_distinct_from_vacuum_launch (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (mesh : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    let u := bodyProfile (ballSource R) (ballPosition R) R (a n)
    ∀ᶠ s : ℝ in 𝓝 0, ∀ m p,bodyHistory u (s/a n) m≠ApprovedLight.launch p m := by
  exact LeanEinstein.Stage2.ball_distinct_from_vacuum_launch R hR a ha mesh n

end
end LeanEinstein.Stage2
