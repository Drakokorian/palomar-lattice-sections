# A non-quasi-polynomial count of maximal lattice sections

**Daniel Cahill** · [Preprint](https://hexagonmath.org/2612.12323v1) · [Statement](Challenge.lean) · [Proof](Solution.lean)

For an explicit four-dimensional lattice polytope, the number of distinct sections maximizing lattice-point population under integer dilation is not eventually quasi-polynomial.

## What the proof covers

The witness uses real affine three-planes in four-space. The proof covers both counting all intersections and requiring dimension three. The result concerns the number of maximizing sections. The theorem about one-dimensional diameter segments remains unaffected.

- `Sections.counterexample` — Counterexample under both dimension conventions
- `Sections.conjecture_4_8_false` — Negation of Conjecture 4.8 for full three-dimensional sections

## Proof outline

The proof identifies the polytope from its integral corners and reduces the maximum over affine three-planes to a comparison of horizontal slices. The maximizing count is one or two for dilations at least two. The arithmetic of ties excludes eventual polynomial behavior on residue classes.

## Sources and earlier work

- [On lattice diameter segments: algorithms and structure](https://arxiv.org/abs/2508.20009v2). Conjecture 4.8 on page 17 includes the dimension pair used here.
- [Earlier Lean work](https://hexagonmath.org/src/2612.12323v1). The Lean 4.19.0 source was combined into one public module and ported to Lean 4.37.1. The port updates the names of two set cardinality lemmas.

## Reproduction

Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The theorem statements in `Challenge.lean` use deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

The preprint credits OpenAI GPT-6.2 Astra and GPT-6.3 Astra for research, proof development, Lean formalization, verification and writing. OpenAI Codex (GPT-6) packaged the proof for Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
