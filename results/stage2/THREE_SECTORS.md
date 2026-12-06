# Stage 2 review of the sphere, Maxwell light and free Dirac matter

[The joint Lean theorem](../../LeanEinstein/Stage2/ThreeSectors.lean) starts from the V3.7 action used in Stage 1. The three results below use its existing C19 weights, unit χ inertia, χ-neighbor energy and sixth-power radial well. Each row identifies the preparation and the observable so the result can be reproduced.

| Result | Native preparation | What Lean checks |
|---|---|---|
| Sphere clock | A positive-radius solid ball on the freely rotating, populated Stage 2 reference | Its first-order excess energy integrates to a positive mass parameter M. At fixed physical positions, the native clock deficit converges upon grid refinement. Taking distance to infinity in that continuum solution gives a coefficient M/(4π·12D) multiplying 1/r. D is the response coefficient of this reference. |
| Maxwell light | The approved four-face circular χ wave along the z axis, either handedness, with Ψ zero and χ magnitude 19 | Its unrestricted two-field update holds. Electric and magnetic fields read directly from temporal and spatial differences obey both source-free curl equations and both divergence laws. A magnetic component is −1 at launch, excluding the zero solution. |
| Free Dirac matter | Two transverse Ψ components about uniform vacuum, with native velocities and periodic C19 momentum | The quadratic response of the local action yields the low-momentum four-component free Dirac equation. The finite-spacing spatial remainder is bounded by 40 times the fourth power of the momentum bound. At zero momentum a positive-frequency mode has nonzero density and zero current along every axis. |

## Why the light and matter results use the same speed

For the corkscrew the native centered update gives

$$1-\cos\Omega(k)=12h^2(1-\cos k),\qquad h=1/19.$$

The continuation through the approved quarter-turn gives $\left.\frac{d}{dk}(\Omega(k)/h)\right|_{0}=\sqrt{12}$. Lean also takes the small-spacing limits of the actual face differences. The resulting circular wave satisfies $\partial_t B=-\nabla\times E$, $\partial_t E=12\nabla\times B$ and both divergences vanish. The Dirac spatial coefficient is the same $\sqrt{12}$ in these lattice units. [Corkscrew proofs](../../LeanEinstein/Stage2/CorkscrewMaxwell.lean)

The matter proof reuses the public Dirac derivation at a pinned revision. Lean verifies equality of **the full actions** for every finite reciprocal C19 lattice, state and velocity, then takes the quadratic limit of the Einstein repository’s own action. The rest example fixes one amplitude to unity, giving density four in that normalization. [Local action bridge and rest mode](../../LeanEinstein/Stage2/FreeDiracSector.lean) · [Pinned Dirac source](https://github.com/gpartin/LeanDiracDerivation/tree/b9a928a71746a23a154c91f3211110e12fe18a22)

## Scope and sign-off

### What the action supplies and what the observer supplies

* **Sphere.** The freely running family is prepared. Its population and rotation satisfy the Euler equations. The amplitude 15.130466 is a chosen initial condition with a history in a finite redshift comparison. It is absent from the governing action. The energy response and Green coefficient follow on this family. A converse for any bounded, decaying profile with compactly supported measured excess energy fixes its clock response uniquely. The clock observable is defined as |χ|/19. The χ phase advances by the same factor at all sites. Interpreting the magnitude as the rate of a physical oscillator would require an additional result. [Converse and phase check](../../LeanEinstein/Stage2/SourceAudit.lean)
* **Light.** The launch sets a circular polarization and identifies two internal components with transverse spatial axes. The time update follows from variation of the native energy on that state. Faraday's law also follows kinematically from the difference definitions. The dynamical test is the other curl law, with coefficient 12 from the C19 bonds. The quarter-turn and the long-wave limit belong to one dispersion branch. The physical differences converge to the very fields used in the continuum Maxwell equations. This gives a vacuum solution for either handedness along the selected axis. A universal identification of the internal and spatial frames and coupling to charges are separate questions.
* **Dirac.** Equality of the two full actions is checked before any linearization. The joint theorem then takes the punctured quadratic limit of the Einstein repository’s action itself. The cubical spinor is a phase-space readout. The covariant residual vanishes for the continuum generator, while the finite-spacing symbol has an explicit remainder. The proof makes no claim of nonlinear electron localization or a unique microscopic spinor ontology.

The sphere uses positive Ψ everywhere. The exact Maxwell launch uses Ψ zero everywhere. Lean proves that substituting the vacuum launch for the populated sphere would change the state. The Dirac rest example is spatially extended. A localized, self-bound electron and light propagating beside the same sphere would each require additional results. The light theorem treats one family of source-free waves. Emission by charges and the general sourced Maxwell equations are outside its statement.

Observational calibration and Newtonian two-body motion are separate research questions. Sign-off on this Stage 2 package concerns the three scoped statements above. Stage 3 measures spatial response on the populated body and reference.

## Reproduce

```sh
lake build
lake env lean tools/Stage1Audit.lean
lake env lean tools/Stage2Audit.lean
```

The Stage 2 audit checks the joint theorem, the action bridge, the Maxwell limits, the rest mode and the vacuum/body distinction against the standard axiom allowlist.
