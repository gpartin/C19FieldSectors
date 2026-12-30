# Three-sector exact owner theorem comparator review

This review-only branch is based on [owner commit 18a291bfac49d5a692527f5149f12fcfe969ed21](https://github.com/gpartin/C19FieldSectors/tree/18a291bfac49d5a692527f5149f12fcfe969ed21).
It targets the joint theorem `LeanEinstein.Stage2.three_sectors` and the
distinct-launch obstruction `LeanEinstein.Stage2.ball_distinct_from_vacuum_launch`
in `LeanEinstein/Stage2/ThreeSectors.lean`. Target source SHA256:
`be8b9d4e3215dcf36a53e311a8edff61e80a9ae93ab983e8871dc54137bab03b`.

The new comparison challenge restates the entire eleven-part joint theorem
under a fresh name and expands four imported proposition definitions exactly:
the solid-ball clock certificate, the staggered lattice Maxwell laws, the
continuum Maxwell laws, and the free-Dirac mode certificate. These definitions
retain each original dependency, preparation and hypothesis. Its solution
applies the exact original owner theorem. The second theorem preserves the
explicit obstruction showing the populated solid-ball history is not the
vacuum light launch near zero source strength. This is an AI-assisted
owner-dependent mechanical comparison, NOT a Mathlib-only independent
derivation, literature novelty assessment, or experimental validation.

## What the joint result actually contains
- Inverse-distance: weak-source derivative on a rotating populated family,
  then positive-mesh refinement and solid-ball clock readout with positive total
  first-order energy; inverse-distance integral and far-field coefficient. The
  declared clock is a magnitude readout, not calibrated observed gravity.
- Maxwell: exact staggered divergence and curl identities for a prepared
  freely evolving axial circular vacuum family, its dispersion/speed derivative,
  and corresponding source-free continuum fields.
- Dirac: equality of the normalized substrate action and the local V3.7 action
  on finite reciprocal lattices, punctured quadratic response, injective native
  tangent embedding, exact tangent generator, bounded fourth-order symbol
  remainder and vanishing free continuum Dirac residual. The rest-mode
  normalization gives density 4 and zero current.
- All use the pinned V3.7 action lineage. Light and matter share the continuum
  speed sqrt(12) in native units. They are **different prepared states**, not
  three simultaneous arbitrary coupled solutions. Neither general interacting
  dynamics nor full Einstein gravity is proved. The hypotheses are not evidence
  that the proposed model describes nature.

## Exact dependency pins
- C19Core: 08d4e14fc0b26857a08f631224cb58794a5abeae
- LeanDiracDerivation: 75718806f18c53429acbafd907627b794a8ea7ce
- LeanMaxwellDerivation: d449d19b82332a442e2d974a8455f0fb38c575c5
- LeanGravityDerivation: dc5d8faa1a1dc758f769272e4662f26356aca88e
- Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- Lean: leanprover/lean4:v4.36.0

No owner source, paper, or dependency pin is changed. The review branch adds
only the two challenge/solution modules, config, documentation and the isolated
hosted check. Two intentional challenge holes must not be introduced into the
solution. The official bundled comparator runs with paranoid external checker
options and standard permitted axioms. At branch creation verification is
pending; consult the immutable GitHub Actions receipt for the actual verdict.
No external registration or reviewer outreach is part of this workflow.
