# Three-sector formal verification receipt

This is an owner-maintained transcription of the bounded result of the official Lean Comparator workflow; it is not a third-party human review, registry acceptance, or experimental confirmation.

- Original proof source: [18a291bfac49d5a692527f5149f12fcfe969ed21](https://github.com/gpartin/C19FieldSectors/tree/18a291bfac49d5a692527f5149f12fcfe969ed21)
- Review snapshot: [c15ed7a80d70ed0f77b8a5db448ce9c48f746630](https://github.com/gpartin/C19FieldSectors/tree/c15ed7a80d70ed0f77b8a5db448ce9c48f746630)
- Hosted workflow: [52645838457](https://github.com/gpartin/C19FieldSectors/actions/runs/52645838457)
- Job: [162918770824](https://github.com/gpartin/C19FieldSectors/actions/runs/52645838457/job/162918770824), conclusion success, 2026-12-30 UTC.
- [Challenge](https://github.com/gpartin/C19FieldSectors/blob/c15ed7a80d70ed0f77b8a5db448ce9c48f746630/Challenge.lean), [Solution](https://github.com/gpartin/C19FieldSectors/blob/c15ed7a80d70ed0f77b8a5db448ce9c48f746630/Solution.lean), [configuration](https://github.com/gpartin/C19FieldSectors/blob/c15ed7a80d70ed0f77b8a5db448ce9c48f746630/comparator.json).
- Command: `lake comparator --config comparator.json --paranoid` (after the pinned Ubuntu runner setup, Lean toolchain and dependencies documented by the workflow).
- Lean: `leanprover/lean4:v4.36.0`; Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; C19Core: `08d4e14fc0b26857a08f631224cb58794a5abeae`; LeanDiracDerivation: `75718806f18c53429acbafd907627b794a8ea7ce`; LeanMaxwellDerivation: `d449d19b82332a442e2d974a8455f0fb38c575c5`; LeanGravityDerivation: `dc5d8faa1a1dc758f769272e4662f26356aca88e`.
- Targets: `LeanEinstein.Stage2.review_three_sectors`, `LeanEinstein.Stage2.review_ball_distinct_from_vacuum_launch`.
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`.

Selected exact log lines, UTC (all six checker modes accepted):

```text
2026-12-30T00:34:43.0889467Z Lean paranoid kernel accepts the solution
2026-12-30T00:35:45.5218446Z lean4lean kernel accepts the solution
2026-12-30T00:35:57.8346459Z nanoda kernel accepts the solution
2026-12-30T00:36:25.7450829Z con-leche: accepted 50317 declarations (--verified)
2026-12-30T00:36:25.7547651Z con-leche kernel accepts the solution
2026-12-30T00:36:59.6386496Z con-ron: accepted 50317 declarations (--verified)
2026-12-30T00:37:00.2996726Z con-ron kernel accepts the solution
2026-12-30T00:38:03.1889773Z Lean default kernel accepts the solution
```

The statement is restated with four expanded proposition definitions, including the solid-ball clock law, vacuum lattice and continuum Maxwell statements and periodic free-Dirac action-mode certificate; the solution invokes the pinned owner proofs. The compare checks those specified statements under their imports and assumptions. It does not independently reconstruct the entire proof chain in Mathlib alone, adjudicate novelty, or establish that the mathematical readouts correspond to physical measurements. The distinct-state theorem explicitly rules out identifying the populated clock preparation with the prepared vacuum light launch. All sectors share the pinned V3.7 action, but they are not asserted to be one simultaneous interacting solution.

The canonical public API documented on main was introduced subsequently by PR #12 and checked by its own hosted Lean proof workflow (52647159545); it retains the exact legacy proof statements/imports. That cleanup is distinct from the immutable comparator snapshot.
