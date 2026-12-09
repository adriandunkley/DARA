# DARA — Dunkley Adaptive Relief Algorithm

Research by Adrian Dunkley on geometry-guided adaptive sampling for physical systems. This repository contains the Lean proofs for the mathematical certificates used by DARA.

## Lean verification

[GitHub Actions run 47941526948](https://github.com/adriandunkley/DARA/actions/runs/47941526948) built all four modules at [commit `82cfae3`](https://github.com/adriandunkley/DARA/commit/82cfae31d2c97ab34e9ce44aa34459ef04cf88fe) on 7 December 2026 using Lean 4.19.0 and Mathlib v4.19.0. The audit covered all 32 public theorems. Every axiom report used only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

| Module | Audited theorems | Scope |
| --- | ---: | --- |
| [`Dunkley.lean`](Dunkley.lean) | 6 | Geometric, shading, and conditional error bounds |
| [`DunkleyExt.lean`](DunkleyExt.lean) | 11 | Graph normals, finite weighted bounds, and a cell rule given component error bounds |
| [`DunkleyInterpolation.lean`](DunkleyInterpolation.lean) | 7 | Pointwise and sharp uniform linear interpolation bounds, an interval acceptance rule, and a metric indistinguishability condition |
| [`DunkleyLearning.lean`](DunkleyLearning.lean) | 8 | Bilinear interpolation and cell acceptance, weighted empirical loss, and approximate minimizer transfer |

The interpolation proof derives the error bound `M * (b - a)^2 / 8` from continuity on the cell, first and second derivatives on its interior, and the curvature bound `|f''| ≤ M`. The bilinear result uses coordinatewise curvature bounds. The learning result controls weighted empirical loss when loss differences obey the stated metric bound uniformly over model parameters. Test risk, runtime, and the ability to infer valid curvature bounds from sparse samples remain open empirical questions.

## Reproduce

Install elan, then from this repository root:

```sh
lake update
lake exe cache get
lake build
for module in Dunkley DunkleyExt DunkleyInterpolation DunkleyLearning; do
  lake env lean "$module.lean"
done
```

The repository pins the Lean and Mathlib versions. The [verification workflow](.github/workflows/lean.yml) checks the axiom allowlist and report count and saves the audit logs.

## Experimental context

Synthetic experiments show that adaptive sampling can help for localised structure, but can perform worse than space-filling sampling in oscillatory or hidden-feature regimes. General training efficiency has not been established. The earlier 128-vs-2048 comparison was confounded by undertraining and should not be used as evidence of converged equivalence.

See the existing research archive for experimental sources, logs and numerical results.
