# Einstein weak-field derivation

The proof starts from the native [V3.7 action](LeanEinstein/V37Substrate.lean), with the two live complex fields, C19 geometry, unit χ inertia and the sixth-power radial well. This checkout builds the action directly with pinned Mathlib.

## Stage 1 verification

Run the two commands from this checkout with the recorded Lean toolchain and pinned Mathlib. The standalone proof imports only local Einstein modules and Mathlib.

```text
lake build
lake env lean tools/Stage1Audit.lean
```

The action is `LeanEinstein.V37Substrate.action`. On any finite reciprocal C19 lattice, stationarity in all independent complex Ψ and χ directions is equivalent to both centered equations of motion for every nonzero timestep. On the infinite cubic lattice, varying one site involves its onsite energy and the incoming and outgoing copies of its 18 bonds. Lean identifies that local energy with the one used to prove the histories solve the equations. [Finite variational equations and bond accounting](LeanEinstein/Stage1/Equations.lean) · [Local energy identity and paired histories](LeanEinstein/Stage1.lean)

The paired theorem holds at every committed layer. The reference has χ magnitude 10 and uniform positive Ψ density determined by the action's stationarity condition. Both histories use the same dimensionless timestep 1/19. For every sufficiently small positive source strength N, the body has precisely N more Ψ density at each of eight sites and the reference density everywhere else. Its χ magnitude is lower in the core and tends to 10 with distance. The matter phase evolves freely. The static χ profile solves its own variational equation. No sites are held fixed during evolution.

The far-field statement is at fixed spacing and source strength. On this aligned populated solution the inverse-distance clock coefficient vanishes. Stage 1 proves admissibility. Stage 2 must derive a nonzero energy-sourced clock potential on an admissible family. For the proposed continuum derivation take the weak-source derivative on each mesh before refining at fixed physical positions, using the same ambient population and clock calibration. The numerical timestep, physical time unit and inhabitant clock rate have separate meanings.

The audit checks the finite equations, directed-bond decomposition and reciprocity, the local-energy identity, the eight-site count, and the matched free histories against Lean’s standard axiom allowlist. The standalone build and all six axiom checks passed. G. D. Partin signed off on Stage 1 on 2026-12-05. [Verification record](results/stage1/verification.json)

## Five-stage order

1. Vary V3.7 and establish admissible native histories.
2. Relate independently measured native energy to the clock potential.
3. Recover spatial geometry from the same histories’ waves and clocks.
4. Identify the remaining leading momentum and stress on that family.
5. Assemble the sourced static weak-field Einstein equation in the continuum.

Each stage requires proof and sign-off before release.
