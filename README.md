# Quadratic Optimization with Relative Gradient Errors

**Exact Minimax Values and the First Guaranteed Improvement**

[Read the paper](paper/paper.pdf) · [Download the paper source and reproducibility materials](https://github.com/ChJray/quadratic-relative-gradient-errors/releases/latest) · [Lean proof entry point](lean/PaperThreeTheorems.lean)

## Research credit

My research area is outside theory. I initiated an overnight research sprint and am releasing the results. **Astra in OpenAI Codex identified the specific problem studied in this paper and worked out the solution itself.** Astra derived the main results, designed the algorithms, developed the proofs, and drafted the manuscript. Follow-up work included a separate review by Claude and machine checking of the three main theorems in Lean.

我的研究方向不在理论。这次夜间研究由我发起，成果由我整理发布。**稿件所研究的具体问题由 OpenAI Codex 里的 Astra 自己发现并解决。** 主要定理、算法和证明由 Astra 推导，论文初稿也由 Astra 撰写。后续请 Claude 做了独立审阅，并用 Lean 对主稿的三个主定理做了形式化核验。

## Main results

The paper studies strongly convex quadratics with adversarial relative gradient error. Performance is measured by distance to the minimizer in the worst case over finite dimensions.

| Result | Lean entry point |
| --- | --- |
| At each query budget, the optimum of a three-moment SDP gives the exact squared minimax distance for fixed affine, changing, and conditional second-moment oracle models. | [Finite-horizon equivalence](lean/GradedPrimal.lean) |
| At every budget, the minimax distance is between the Green-function factor raised to the query count and 14 times that quantity. The lower bound covers arbitrary measurable randomized queries, and deterministic span methods achieve the upper bound. | [Distance bounds and randomized witness](lean/PaperCurve.lean) · [Upper-bound controller](lean/PaperThreeTheorems.lean) |
| At any fixed positive error tolerance below one, the first guaranteed strict improvement takes order κᵖ queries, with p = (1 + 2 arccos(δ)/π)⁻¹. The minimax distance ratio is exactly one at every smaller budget. | [Escape time](lean/CurvatureScaling.lean) · [Fixed hard instance before escape](lean/FaberVerifiedEscapeWitness.lean) |

This is the unsubmitted working manuscript. The Lean verification covers the three main theorem statements. See the paper for its model assumptions, literature references, and additional results.

## Reproduce the Lean check

Install [Lean via Elan](https://lean-lang.org/install/) and Python 3.9 or newer, then run from this repository:

```sh
cd lean
python3 verify.py --fetch
```

The project pins Lean 4.24.0 and a mathlib revision. The shipped proof sources were rebuilt from an empty project object directory. All 204 Lean files compiled, and the audit of 2,419 theorem declarations found only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

[Lean instructions and third-party credits](lean/README.md) · [Cold-build log](verification/lean-cold-build.txt) · [核验报告](verification/lean-report.zh.md) · [Release checksums](verification/SHA256SUMS)
