# One Action, Three Laws: Maxwell, Free Dirac and Inverse-Distance Clock Response

## Independent statement review (Palomar preparation)

**Research question.** Can one fixed reciprocal two-field lattice action give these three scoped mathematical readouts under distinct preparations? This is not a claim of experimentally established unification.

Each site carries complex triplets Ψ and χ. Write ρΨ = |Ψ|², ρχ = |χ|², W = χ ∧ Ψ, and Δ for directed bond differences. The action is kinetic minus potential, with equal kinetic weights 1/2, site energy `(ρχ−19²)⁶/(4·19⁸) + ρχρΨ/2 + ρΨ²/4`, and bond energy `w|ΔW|²/(2·19²) + w|Δχ|²/2`. The weights are 2 on six face offsets and 1 on twelve edge offsets. The infinite-lattice local stationarity test includes both incoming and outgoing directed contributions. The finite action and the preparations are explicit in the independent statement.

The selected declaration `PalomarC19ThreeSectors.common_action_three_sectors` contains these results:

| Prepared sector | Hypotheses and result |
|---|---|
| Light | Infinite integer lattice, approved axial transverse vacuum launches in either handedness. The actual freely evolving history satisfies the four staggered source-free Maxwell identities; the propagating phase family, measured-field limit, four axial continuum relations and native long-wave speed √12 are proved. |
| Free matter | Finite periodic lattice, the declared transverse Fourier preparation, 0 ≤ r, maximum absolute momentum component ≤ r, and 2r ≤ 1. The punctured native action Hessian, injective native tangent embedding, exact generator intertwining, controlled spatial remainder and free continuum Dirac residual are proved. |
| Clock response | Infinite integer lattice, positive-radius solid ball, positive meshes tending to zero and the declared rotating populated family near zero source strength. Positive native energy, mesh-convergent first-order energy and magnitude-clock dent, and inverse-distance far-field coefficient M/(4π·12D) are proved. The reference amplitude A = 7565233/500000 = 15.130466 came from an earlier finite redshift comparison; D = A² + 3p₀/2 depends on that preparation. Neither A nor a physical gravitational constant is independently calibrated here. |

The second selected declaration, `PalomarC19ThreeSectors.distinct_preparations`, separates the weak populated history from the approved vacuum light launch. It does not establish that the three sectors coexist or interact in one nonlinear history, or rule such interaction out. The compared clock is a relative magnitude-deficit proxy, not an independently established physical ticking clock. [Separate accepted phase-rate work on a prepared material history](https://github.com/LeanPool/lean-pool/blob/e17b20495593b6877267a3fdd9856c17959b4e30/LeanPool/C19Newton/Phase.lean#L93) is supporting context, not a selected theorem. No exact finite-spacing Lorentz covariance, localized electron, physical gravity calibration, full Einstein equations or empirical validation is asserted.

**Mathematical interest and prior work.** [Białynicki-Birula (1994)](https://doi.org/10.1103/PhysRevD.49.6920), [Bisio et al. (2016)](https://arxiv.org/abs/1601.04832) and [D’Ariano–Perinotti (2016)](https://arxiv.org/abs/1608.02004) give prior discrete automaton routes to relativistic wave equations. [Uchiyama (1998)](https://doi.org/10.1112/S0024611598000458) provides general discrete Green-function asymptotics; [Sindoni (2011)](https://doi.org/10.1103/PhysRevD.83.024022) studies emergent long-range analogue gravity in a multicomponent system. The novelty question here is not recovery of standard equations or a bare 1/r tail: it is the specific explicit common nonlinear action and exact preparation-to-endpoint proof chains, including the positive native energy source and magnitude response. No general priority or uniqueness claim is made.

**Reproduce and audit.** At this immutable verification snapshot, start with [independent Challenge](PalomarC19ThreeSectorsChallenge.lean), [Solution](PalomarC19ThreeSectorsSolution.lean), [Comparator configuration](comparator.json) and [formalization metadata](formalization.yaml); Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The Challenge imports only Mathlib and contains two deliberate statement holes. The Solution does not import it; an identical explicit definition prefix is elaborated independently and the substantive proofs are adapted from [accepted LeanPool source](https://github.com/LeanPool/lean-pool/blob/e17b20495593b6877267a3fdd9856c17959b4e30/LeanPool/C19FieldSectors/Stage2/ThreeSectors.lean). See [preparation and scope](docs/PALOMAR_THREE_SECTORS_PREPARATION.md), [upstream provenance](docs/PALOMAR_ACCEPTED_SOURCE_MANIFEST.json), [exact definition/source adaptation](docs/PALOMAR_SHARED_PREFIX_REFACTOR.json), [upstream licence](LeanPool/LICENSE) and [notice](LeanPool/NOTICE). The selected conjunction retains the core three-sector proof and omits separately reported all-state action equality and ancillary rest density/current clauses. Related project proofs in metadata are not selected declarations. The checked branch's [locked official preflight workflow](.github/workflows/palomar-three-sectors-preflight.yml) runs the independent statement and substantive proof builds, exact Comparator and configured official kernel checks. Inspect the matching commit’s mechanical report; a local build or older receipt is not equivalent. AI assistance (ChatGPT and Codex) is disclosed; no independent human peer review is claimed.

The historical owner documentation follows for provenance. Its earlier proof entrypoints, commands, comparator receipts and dependency references describe the archived owner snapshot, not this independent Palomar configuration. For this verification snapshot use the entrypoints and workflow above; do not infer current Palomar acceptance from the historical receipt.

---

# C19 Field Sectors: three laws, one action

[Explore the research](https://emergentphysicslab.com/research) · [Support the lab monthly](https://emergentphysicslab.com/sponsor)

This repository brings together three **separately prepared** sectors of the same reciprocal cubic lattice V3.7 action: an inverse-distance magnitude-clock response, source-free Maxwell waves, and free Dirac dynamics. It proves precise conditional mathematical results, not a complete interacting unification or the full Einstein field equations.

## Start here

| Research question | Canonical Lean import | Result |
|---|---|---|
| What is the starting action? | [C19FieldSectors.Action](C19FieldSectors/Action.lean) | Native action, variational equations, matched free histories |
| Where does the inverse-distance law arise? | [C19FieldSectors.Gravity](C19FieldSectors/Gravity.lean) | Measured-energy solid-ball clock law and far-field coefficient |
| How do the light modes behave? | [C19FieldSectors.Maxwell](C19FieldSectors/Maxwell.lean) | Prepared vacuum staggered Maxwell equations and continuum wave |
| How does the free Dirac sector arise? | [C19FieldSectors.Dirac](C19FieldSectors/Dirac.lean) | Action equality, tangent certificate and zero-current rest mode |
| How do the three connect? | [C19FieldSectors.Unified](C19FieldSectors/Unified.lean) | Exact eleven-part joint theorem and distinct-launch obstruction |

```lean
import C19FieldSectors

#check C19FieldSectors.three_sectors
#check C19FieldSectors.ball_distinct_from_vacuum_launch
#check C19FieldSectors.Gravity.massive_ball_clock
#check C19FieldSectors.Maxwell.continuum_maxwell
#check C19FieldSectors.Dirac.action_to_dirac
```

The thematic files expose the existing proofs rather than copying them. The two canonical joint theorem declarations have precisely the original statements and delegate to the established proofs. The old `LeanEinstein.*` paths and declaration names remain supported for clients, archived editions, and LeanPool. They originated in a historical five-stage weak-field Einstein program, not a claim that Einstein's field equations were derived. [Architecture, proof map, dependencies and immutable provenance](docs/PROOF_MAP.md).

[LeanPool project](https://github.com/LeanPool/lean-pool/blob/main/LeanPool/C19FieldSectors.lean) · [Original three-sector proof and scope](results/stage2/THREE_SECTORS.md).

## Reproduce the formal verification

The exact combined statement and a separate proof were accepted by all six checker modes in the official Lean Comparator on 2026-12-30 UTC. [Verification receipt](docs/COMPARATOR_RECEIPT.md) · [Hosted check](https://github.com/gpartin/C19FieldSectors/actions/runs/52645838457/job/162918770824).

A reviewer can start with the immutable [review snapshot](https://github.com/gpartin/C19FieldSectors/tree/c15ed7a80d70ed0f77b8a5db448ce9c48f746630), read [Challenge.lean](https://github.com/gpartin/C19FieldSectors/blob/c15ed7a80d70ed0f77b8a5db448ce9c48f746630/Challenge.lean), then inspect [Solution.lean](https://github.com/gpartin/C19FieldSectors/blob/c15ed7a80d70ed0f77b8a5db448ce9c48f746630/Solution.lean) and the pinned dependencies. To reproduce it in the configured Linux environment, follow the review branch workflow setup and run:

```text
lake comparator --config comparator.json --paranoid
```

The checker validates the *stated mathematics* against its proofs and permitted axioms. Because the challenge imports the owner's pinned mathematical definitions, this is not a separate Mathlib-only rederivation, human referee report, novelty assessment or empirical confirmation. Reviewers are especially invited to scrutinize the action-to-readout mappings and the hypotheses for each distinct prepared sector. See the [proof map](docs/PROOF_MAP.md) for the relationship between the canonical API and original sources.

## Paper and archived proof version

**Current edition:** [V1.1, DOI 10.5281/zenodo.25694183](https://doi.org/10.5281/zenodo.25694183) updates the clock-sector paper with the reviewed uniform weak-source shell theorem, now maintained in [LeanGravityDerivation](https://github.com/gpartin/LeanGravityDerivation) ([exact proof pin](https://github.com/gpartin/LeanGravityDerivation/tree/74b436532a45665b8e94b6b01970c58dbea0e308); [LeanPool PR #1674](https://github.com/LeanPool/lean-pool/pull/1674)). The two editions retain the same [concept DOI 10.5281/zenodo.24899714](https://doi.org/10.5281/zenodo.24899714). The V1.0 PDF and historical proof tag in this repository remain unchanged; cite V1.0 for that exact historical release.

Greg D. Partin (2026). *Machine-Checked Weak-Field Clock Sourcing from a Directed C19 Lattice Action*, version V1.0. Zenodo. [DOI 10.5281/zenodo.24899715](https://doi.org/10.5281/zenodo.24899715). [Download paper (PDF)](paper/LFM_PAPER_121_LeanEinstein_Stage2_v1.0.0.pdf).

The [v1.0.0 source tag](https://github.com/gpartin/C19FieldSectors/tree/v1.0.0) identifies commit `e30a7ca6ec72e5f1f3bb55879993af4def112fe8`, the upstream Stage 2 proof imported in [LeanPool PR #1194](https://github.com/LeanPool/lean-pool/pull/1194).

## Stage 1 verification

Run these commands from this checkout with the recorded Lean toolchain and pinned Mathlib. Stage 1 now uses the independent stationarity presentation in C19Core and histories from LeanGravityDerivation. The default build also checks the Stage 2 bridge to the pinned Dirac package.

```text
lake build
lake env lean tools/Stage1Audit.lean
lake env lean tools/Stage2Audit.lean
lake env lean tools/CanonicalApiAudit.lean
```

The action is `LeanEinstein.V37Substrate.action`. On any finite reciprocal C19 lattice, stationarity in all independent complex Ψ and χ directions is equivalent to both centered equations of motion for every nonzero timestep. On the infinite cubic lattice, varying one site involves its onsite energy and the incoming and outgoing copies of its 18 bonds. Lean identifies that local energy with the one used to prove the histories solve the equations. [Finite variational equations and bond accounting](LeanEinstein/Stage1/Equations.lean) · [Local energy identity and paired histories](LeanEinstein/Stage1.lean)

The paired theorem holds at every committed layer. The reference has χ magnitude 10 and uniform positive Ψ density determined by the action's stationarity condition. Both histories use the same dimensionless timestep 1/19. For every sufficiently small positive source strength N, the body has precisely N more Ψ density at each of eight sites and the reference density everywhere else. Its χ magnitude is lower in the core and tends to 10 with distance. The matter phase evolves freely. The static χ profile solves its own variational equation. No sites are held fixed during evolution.

The far-field statement is at fixed spacing and source strength. On this aligned populated solution the inverse-distance clock coefficient vanishes. Stage 1 proves admissibility. Stage 2 below derives a nonzero energy-sourced clock potential on a second populated family. For the proposed continuum derivation take the weak-source derivative on each mesh before refining at fixed physical positions, using the same ambient population and clock calibration. The numerical timestep, physical time unit and inhabitant clock rate have separate meanings.

The audit checks the finite equations, directed-bond decomposition and reciprocity, the local-energy identity, the eight-site count, and the matched free histories against Lean’s standard axiom allowlist. The standalone build and all six axiom checks passed. G. D. Partin signed off on Stage 1 on 2026-12-05. [Verification record](results/stage1/verification.json)

## Historical five-stage research roadmap (not completed)

1. Vary V3.7 and establish admissible native histories.
2. Derive the sphere’s inverse-distance clock dent, the corkscrew Maxwell wave and the free Dirac equation with its rest mode from V3.7.
3. Recover spatial geometry from the same histories’ waves and clocks.
4. Identify the remaining leading momentum and stress on that family.
5. Assemble the sourced static weak-field Einstein equation in the continuum.

Each stage requires proof and sign-off before release.

## Stage 2 · Gravity, light and free matter

Start with the canonical joint theorem [C19FieldSectors.three_sectors](C19FieldSectors/Unified.lean), which preserves the exact [original joint proof](LeanEinstein/Stage2/ThreeSectors.lean). The Maxwell and Dirac waves share the continuum speed √12 in the repository’s units. The Dirac proof uses the pinned public LeanDiracDerivation and checks its full action against the local action. The sphere’s freely rotating populated state and the two wave sectors have distinct hypotheses. Localized electron binding, motion beside the sphere and observational calibration remain separate research questions.

### Energy sources the weak-field clock

Stage 1's body has a vanishing inverse-distance clock coefficient in its populated exterior. A different occupied state of the same action has a nonzero coefficient. Both native fields rotate along a common internal direction. The distant χ amplitude is A = 15.130466 and the spacing and time conventions are inherited from Stage 1. This starting amplitude was selected from one finite redshift comparison. Given that radius, the cancellation condition below fixes its population. The proof assumes this preparation. The earlier public example used amplitude 16. The present example fixes 15.130466 as initial data and makes no claim that observations determine this value.

Write `y = |χ|²`, `p = |Ψ|²`, `w(y) = 3(y−361)⁵/19⁸`, and `m = w′(A²)`. The homogeneous Euler row sets the squared χ frequency to `K = p₀ + w(A²)`. Independently, summing the two kinetic terms and the onsite energy of that motion gives the bulk energy `(y−361)⁶/(4·19⁸) + yp + 3p²/4 + Ky/2`. The directed χ bonds also contribute to the exact local energy. They start at second order about the homogeneous state. The exterior-area term vanishes on the aligned family.

On that family the coefficient of a local clock perturbation in the first energy variation vanishes when `m(A² + 3p₀/2) = K + p₀/2`. Solving gives `p₀ ≈ 62.546867` and `K ≈ 55.449507`. These are state data. The V3.7 action and its coefficients are exactly those released in Stage 1.

The remaining first-order term is `E₁ = 12D Ld₁`, where `D = A² + 3p₀/2`, `L` is the positive normalized C19 operator, and `d₁` is the fractional clock deficit relative to the distant clock. For the lattice fundamental solution, the independently read energy derivative is positive on one site and zero elsewhere. The matched reference has positive Ψ everywhere, and all sufficiently weak perturbed histories retain positive Ψ at every site and every time. They obey the released Euler equations at every update. The clock returns to the same calibration at infinity.

At fixed spacing, `r d₁ → M/(4π·12D)` with `M = 12D/A` in the theorem's source-strength units. At fixed physical separation, the proof differentiates first on each mesh and then refines with fixed physical source strength. The large-distance and refinement limits are distinct.

### The extended-body result

**Stage 2 establishes the static, first-order source law for the declared clock on the rotating populated family.** Place a bounded distribution of material into its containing cells at each mesh spacing. The first variation of the native two-layer energy determines its physical energy measure, `dE₁ = (12D/A) dμ`, where μ is the input material measure in physical space. This calculation includes both fields, the onsite energy and the directed bonds. The source for the clock equation is that measured excess energy.

With the far clock held at A/19, write `d₁` for the positive fractional clock dent and `Φ = −d₁`. The continuum result in three-dimensional space is

```text
ΔΦ = E₁/(12D)                         (Poisson equation in Green form)
d₁(y) = ∫ dE₁(x) / (4π · 12D · |y−x|)
lim |y| d₁(y) = total E₁ / (4π · 12D)   as |y| → ∞
```

The same integral covers the source, its surface and its exterior wherever the detector carries no point mass and inverse distance is integrable against the material measure. The solid-ball theorem discharges this condition for **every** observation point of a uniform three-dimensional ball of any positive radius, including its centre. Inside the body, the answer depends on the distribution of energy. Only the far-field coefficient is determined by total energy alone. [General body and total-mass limit](LeanEinstein/Stage2/BodyContinuum.lean) · [Solid ball](LeanEinstein/Stage2/SolidBody.lean)

At spacing `a`, first differentiate the same freely evolving history with respect to physical source strength. The physical cell mass is `a` times the derivative of its native site energy with respect to physical source strength, evaluated on the history with lattice strength `s/a`. Divide cell mass by `a³` to obtain density. The positive C19 Laplacian of the measured dent divided by `a²` equals that density divided by `12D` at **every site**. On refinement, both cell energy and clock curvature converge when tested against bounded continuous functions. The independent stencil calculation recovers minus the trace of the ordinary Hessian on smooth functions. The Green-function limit determines the clock itself, including at interior points. This is a weak-source result on each mesh followed by a mesh limit. [Native measurements](LeanEinstein/Stage2/Extended.lean) · [Continuum stencil](LeanEinstein/Stage2/Stencil.lean)

A converse theorem starts from any bounded, decaying perturbation on this family with compactly supported measured first-order energy. The native C19 equation and the calibration at infinity uniquely determine the clock profile. The local energy used for this measurement sums to the V3.7 kinetic plus potential energy on a finite lattice, with the directed bonds counted exactly as in the action. The continuum coupling uses the mesh and energy units stated above. [Source and uniqueness proofs](LeanEinstein/Stage2/SourceAudit.lean)

**Clock interpretation.** The framework defines the clock reading as χ magnitude divided by 19. Lean proves that the χ phase advances by the same factor at every site on these histories, even where the magnitude varies. Identifying this readout with the ticking of a freely running inhabitant clock requires a separate physical argument. The released inverse-distance law applies to the declared magnitude readout.

The localization statement concerns first-order excess total energy. The freely running Ψ and χ can vary outside the body. The construction uses the selected rotating reference and prepared initial data. The spatial metric is the subject of Stage 3.

Run `lake build`, `lake env lean tools/Stage1Audit.lean`, and `lake env lean tools/Stage2Audit.lean`. [Three-sector review](results/stage2/THREE_SECTORS.md) · [Historical verification at A = 16](results/stage2/verification.json) · [Source audit](results/stage2/REVIEW.md)

The archived PDF is reproduced unchanged under its [paper-specific license](paper/NOTICE.md), separate from the repository code license.
