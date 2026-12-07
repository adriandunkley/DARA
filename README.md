# DARA — Dunkley Adaptive Relief Algorithm

Research by Adrian Dunkley. Geometry-guided adaptive sampling for physical systems. This repository contains the formal mathematical certificate layer, not a claim of universal neural-network training acceleration.

## Formal proof status (7 December 2026)

The saved 6 December 2026 verification report records a successful Lean 4.19.0 / Mathlib v4.19.0 build of the original 6 theorems in `Dunkley.lean` and 11 theorems in `DunkleyExt.lean`, with only standard axioms. These source files are copied unchanged. Their historical comments are preserved. This is reported prior verification, not a fresh compiler run on this Git commit.

`DunkleyInterpolation.lean` is a NEW, compiler-unverified candidate. It derives the pointwise interpolation remainder and sharp uniform bound from explicit first/second derivative hypotheses using the convex quadratic correction. It also gives the acceptance rule, sharpness example, and metric indistinguishability bound. No proof placeholders are intentionally used. A successful build and axiom inspection are required before counting its declarations as machine-checked.

The certificate guarantees interpolation error given valid curvature bounds. It does not prove that such bounds can be inferred from arbitrary sparse data, guarantee detection of narrow peaks, or establish sample/time efficiency of neural networks. The two-dimensional certificate in DunkleyExt still takes component bounds as hypotheses.

## Reproduce

Install elan, then from this repository root:

```sh
lake update
lake exe cache get
lake build Dunkley DunkleyExt
lake build DunkleyInterpolation
```

Lean toolchain: 4.19.0. Mathlib revision: v4.19.0. Inspect printed axiom reports; propext, Classical.choice, and Quot.sound are allowed. Do not treat a build containing sorryAx or a proof placeholder as verification.

## Experimental context

Synthetic experiments show that adaptive sampling can help for localised structure, but can perform worse than space-filling sampling in oscillatory or hidden-feature regimes. General training efficiency has not been established. The earlier 128-vs-2048 comparison was confounded by undertraining and should not be used as evidence of converged equivalence.

See the existing research archive for experimental sources, logs and numerical results. No new empirical claims are made here.

## Phase 4 — interpolation and training-loss transfer

DunkleyLearning.lean adds a tensor-product (bilinear) interpolation certificate derived from the one-dimensional calculus proof, a direct cell acceptance theorem, a weighted empirical loss bound for representative replacement in a metric space, and a transfer guarantee for approximate minimizers. All new statements are proof candidates until the CI build and axiom audit succeed. The guarantee is conditional on valid coordinatewise curvature bounds and uniform loss regularity over the model parameter class; it does not establish that DARA can estimate those bounds from a sparse pilot, improve test risk, or reduce runtime.

The initial CI failed before compilation because the dependency manifest was absent. The updated workflow installs the pinned toolchain, resolves dependencies, fetches the Mathlib cache, builds every module, checks the printed axioms, and preserves logs. Run `lake build` locally after dependency setup.
