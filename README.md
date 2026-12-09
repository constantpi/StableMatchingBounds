# StableMatchingBounds

## Overview

StableMatchingBounds is a Lean 4 formalization of *A Sub-3ⁿ Upper Bound on
the Number of Stable Matchings* by Ken-ichi Kawarabayashi, Hikaru Wada, and
Masataka Yoneda (2026). [arXiv:2611.06604](https://arxiv.org/abs/2611.06604)

The project formalizes three exponential upper bounds on the number of stable
matchings in the classical stable marriage problem with $n$ men and $n$ women
and complete, strict preference lists. The underlying stable matching theory,
including rotations and their correspondence with lower sets, comes from
[StableMatchingLean](https://github.com/constantpi/StableMatchingLean).

## Main Results

The following theorems are in the `StableMatchingBounds` namespace and are
available through `import StableMatchingBounds`. For each base $b$, the strict
bound $< b^n$ assumes $n > 0$. The non-strict bound $\le b^n$ holds for every
natural number $n$, including $n = 0$.

| Upper bound | Strict ($n > 0$) | Non-strict (all $n$) |
| --- | --- | --- |
| $3.332^n$ | [`card_stableMatching_lt_pow_3332`](StableMatchingBounds/GeometricBenchmark/Bound.lean) | [`card_stableMatching_le_pow_3332`](StableMatchingBounds/GeometricBenchmark/Bound.lean) |
| $3.060^n$ | [`card_stableMatching_lt_pow_3060`](StableMatchingBounds/BasicSavings/Bound.lean) | [`card_stableMatching_le_pow_3060`](StableMatchingBounds/BasicSavings/Bound.lean) |
| $2.999^n$ | [`card_stableMatching_lt_pow_2999`](StableMatchingBounds/LocalCharging/MainTheorem.lean) | [`card_stableMatching_le_pow_2999`](StableMatchingBounds/LocalCharging/MainTheorem.lean) |

The following excerpt shows the two final theorem statements with the proof
bodies omitted.

```lean
theorem card_stableMatching_lt_pow_2999
    {n : ℕ} (smp : SMP n) (hn : 0 < n) :
    (Fintype.card smp.StableMatching : ℝ) < (2.999 : ℝ) ^ n

theorem card_stableMatching_le_pow_2999
    {n : ℕ} (smp : SMP n) :
    (Fintype.card smp.StableMatching : ℝ) ≤ (2.999 : ℝ) ^ n
```

## Formalization Structure

The table locates the Lean definitions and proofs corresponding to the
indicated sections of the paper. Section numbers refer to
[arXiv:2611.06604v1](https://arxiv.org/html/2611.06604v1).

| Lean source | Paper section | Formalized material |
| --- | --- | --- |
| [`Preliminaries/`](StableMatchingBounds/Preliminaries/) | §2 Preliminaries (§2.3–§2.5) | Boundaries of lower sets, outward orders, and entropy of finite distributions |
| [`Reveal.lean`](StableMatchingBounds/Reveal.lean) | §3.1 The PP22 Approach and Its Limitation | Reveal priorities, reveal histories, and candidate sets and counts for boundary values |
| [`Reveal/`](StableMatchingBounds/Reveal/) | §3.1 The PP22 Approach and Its Limitation | Priority distributions, conditional entropy, and bounds in terms of candidate counts |
| [`Cone.lean`](StableMatchingBounds/Cone.lean) | §3.2 Cones and Supports | Definitions of cones and supports |
| [`Cone/`](StableMatchingBounds/Cone/) | §3.2 Cones and Supports, §2.4 Outward Orders | Principal cones, nesting of supports, execution of cones, and partner changes |
| [`ConeCandidates/`](StableMatchingBounds/ConeCandidates/) | §3.3 Bounding Number of Candidates Using Cones | Maximum unrevealed depth, candidate-count bounds, lower bounds on support size, and depth tail probabilities |
| [`GeometricBenchmark/`](StableMatchingBounds/GeometricBenchmark/) | §3.4 The Geometric Benchmark | Witness separation, comparison with geometric distributions, the benchmark $C_0$, and the $3.332^n$ bound |
| [`AdditiveSavings/`](StableMatchingBounds/AdditiveSavings/) | §4 Frameworks for Further Improvements: Additive Savings | Tail-probability deficits, savings $\delta_d$ integrated over reveal priorities, and additivity across directions and depths |
| [`BasicSavings/`](StableMatchingBounds/BasicSavings/) | §5 The $3.060^n$ Bound | Three-person cones, simple men and their images, basic credits, a bijection between pointed matchings, and the $3.060^n$ bound |
| [`LocalCharging/`](StableMatchingBounds/LocalCharging/) | §6 The $2.999^n$ Bound | Clean four-person cones, charge recipients and load bounds, averaging of additional credits, and the $2.999^n$ bound |
| [`Numerics/`](StableMatchingBounds/Numerics/) | Appendix A (Credit Budgets) and Appendix B (Numerical Certificates) | Credit-budget inequalities, rational logarithm bounds, and numerical certificates for the three upper bounds |

## Numerical Certificates

[LogApproximation.lean](StableMatchingBounds/Numerics/LogApproximation.lean)
proves upper and lower rational bounds on `Real.log` for rational inputs
greater than one. The bounds use a truncated series and an explicit
geometric bound on its remainder.
[CreditBudgets.lean](StableMatchingBounds/Numerics/CreditBudgets.lean) proves
the inequalities from Appendix A used to justify credit assignments and
averaging in the local charging argument.

The Appendix B certificates bound the geometric benchmark $C_0$ and its
variants after subtracting basic and additional savings. Lean checks the
finite comparisons with exact rational arithmetic using `norm_num` and proves
the resulting real inequalities against $\log 3.332$, $\log 3.060$, and
$\log 2.999$. The three counting theorems combine these inequalities with
logarithmic bounds on the number of stable matchings and use monotonicity of
the logarithm to obtain the stated powers.
[Geometric benchmark](StableMatchingBounds/Numerics/GeometricBenchmark.lean) ·
[Basic savings](StableMatchingBounds/Numerics/BasicSavings.lean) ·
[Local charging](StableMatchingBounds/Numerics/LocalCharging.lean)

## Installation and Building

StableMatchingBounds 0.2.0 uses Lean v4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. Install Git and the Lean toolchain
manager [Elan](https://github.com/leanprover/elan). The repository's
[lean-toolchain](lean-toolchain) selects the Lean version.

```bash
git clone https://github.com/constantpi/StableMatchingBounds.git
cd StableMatchingBounds
lake exe cache get
bash ./build.sh
```

`lake exe cache get` downloads Mathlib's official precompiled artifacts.
The [build script](build.sh) runs Lake to build the library. Use
`import StableMatchingBounds` to access the results. The
[Lake configuration](lakefile.lean) pins StableMatchingLean to `v0.2.0`,
which supplies the Mathlib dependency. The exact revisions are recorded in
[lake-manifest.json](lake-manifest.json).

## Verification

After building, run the following checks from the repository root.

```bash
bash ./check-imports.sh
bash ./check-axioms.sh
bash ./check-main-theorem.sh
```

- [`check-imports.sh`](check-imports.sh) checks that all library source modules
  are reachable from the root module.
- [`check-axioms.sh`](check-axioms.sh) checks build diagnostics for unfinished
  proofs and audits the transitive axiom dependencies of all
  StableMatchingBounds declarations, including dependencies through external
  libraries. It allows only `propext`, `Classical.choice`, and `Quot.sound`.
  For standalone `example` commands, detection relies on Lean emitting an
  unfinished-proof warning. StableMatchingLean is pinned to the verified version
  listed above.
- [`check-main-theorem.sh`](check-main-theorem.sh) checks all six main theorems
  against their expected types and prints their axiom dependencies,
  foundational definitions, and key lemmas for the numerical certificates.

The following Lean example reproduces the part of the main theorem check
that inspects the two $2.999^n$ bounds and the definition of `SMP`.

```lean
import StableMatchingBounds

#check @StableMatchingBounds.card_stableMatching_lt_pow_2999
#check @StableMatchingBounds.card_stableMatching_le_pow_2999

#print axioms StableMatchingBounds.card_stableMatching_lt_pow_2999
#print axioms StableMatchingBounds.card_stableMatching_le_pow_2999

#print StableMatching.SMP
```

[GitHub Actions](https://github.com/constantpi/StableMatchingBounds/actions)
automatically builds the project and runs all three checks.

## Citation

If you use this formalization in your research, please cite the paper below.

Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda (2026).
*A Sub-3ⁿ Upper Bound on the Number of Stable Matchings*.
arXiv preprint [arXiv:2611.06604](https://arxiv.org/abs/2611.06604) (cs.DS).

```bibtex
@article{kawarabayashi2026stable,
  author  = {Kawarabayashi, Ken-ichi and Wada, Hikaru and Yoneda, Masataka},
  title   = {A Sub-$3^n$ Upper Bound on the Number of Stable Matchings},
  journal = {arXiv preprint arXiv:2611.06604},
  year    = {2026},
  url     = {https://arxiv.org/abs/2611.06604}
}
```

See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.

## License

This project is licensed under the Apache License 2.0.
See the [LICENSE](LICENSE) file for details.
