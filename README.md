# retargetable-power-seeking-lean

Machine-checked Lean 4 formalization, audit, and extensions of:

> **Alexander Matt Turner & Prasad Tadepalli**, *Parametrically Retargetable Decision-Makers Tend To Seek Power*, NeurIPS 2022 (`arXiv:2206.13477v2`).

## Summary

- **84 verified theorems and lemmas** across 3 modules (`Core`, `Rationalities`, `Extensions`).
- **Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only** (`[propext, Classical.choice, Quot.sound]`, verified in `axioms.txt` via `AxiomCheck.lean`).
- **Pinned toolchain:** Lean `v4.37.0-rc2` / Mathlib `af91b10639455980660a841248276e69b23846b7`.

## What Is Formalized

| Module | Count | Main Contents |
|---|---:|---|
| `RetargetablePower/Core.lean` | 42 (15 thms, 27 lems) | Arbitrary finite group action `(G, ·)` generalization of orbits `Orbit|_Θ(θ)` (Def. 3.1), `≥_most^n` (Def. 3.2), simple & multiple retargetability (Defs. 3.3, 3.5), **Prop. 3.4**, **Theorem 3.6**, **Lemmas B.1–B.3**, **B.6**, **B.7** (counterexample + repair), **B.9**, **B.10**, and `S_d` permutation-matrix orthogonality (`dot_permVec`). |
| `RetargetablePower/Rationalities.lean` | 32 (14 thms, 18 lems) | `S_d` action on outcome-lottery sets (Defs. A.6–A.7), **repaired Lemma B.5** (finite-support distributions + `det = -1` counterexample), EU-determined functions (Def. A.12, **Lemma B.11**, **Theorem A.13**), **Proposition A.11** across 5 rationality models (`IsOptimal`, `FracOptimal`, `AntiOpt`, `Boltzmann_T`, `Satisfice_t`), and **Lemma C.7**. |
| `RetargetablePower/Extensions.lean` | 10 (9 thms, 1 lem) | Exact sharpness of Lemma B.3's `n/(n+1)` bound + strict tie-boost theorem, Condorcet non-transitivity of `≥_most^1`, `L∞`-perturbation / margin-retargetability robustness, Boltzmann temperature-regime properties, and concrete 3-outcome Pac-Man witness across all 5 rationalities. |

## Formal Audit Catches (Verified Directly Against `arXiv:2206.13477v2`)

1. **Lemma B.7 (Quantitative General Orbit Lemma) is FALSE as stated (`lemma_B7_false_as_stated` / `lemma_B7_repaired`):**
   - In `arXiv:2206.13477v2` (pp. 18–19), Item 1 guards `f(A | θ*) ≤ f(Bᵢ^? | φᵢ · θ*)` with a **strict inequality** `f(B | θ*) < f(A | θ*)`. However, Eq. (25) applies Item 1 at `φᵢ · θ*`, where a tie `f(A | φᵢ · θ*) = f(B | φᵢ · θ*)` can occur.
   - We formalize an explicit 2-element counterexample on `S₂` with `n = 1` (`f(A|0)=1, f(B|0)=0, f(A|1)=f(B|1)=1`) satisfying all four stated hypotheses of Lemma B.7 while violating `f(B | ·) ≥_most^1 f(A | ·)` (`0 < 1`).
   - **Minimal exact repair (`lemma_B7_repaired`):** Weaken Item 1's guard from `f(B | θ*) < f(A | θ*)` to `f(B | θ*) ≤ f(A | θ*)`, which closes Eq. (24)–(29) cleanly via case-splitting. (Downstream Lemma B.9, Theorem A.13, and Proposition A.11 remain true because their joint-permutation-increasing assumption holds unconditionally.)
2. **Lemma B.6 Remark on multiplication is FALSE without nonnegativity (`lemma_B6_mul_counterexample` / `lemma_B6_mul_nonneg`):**
   - The remark after Lemma B.6 claims `g` may multiply two increasing functions `f₁, f₂`. Multiplication is not monotone on `ℝ × ℝ` when negative values occur (formalized via an explicit counterexample). Adding `f₁, f₂ ≥ 0` repairs closure (`lemma_B6_mul_nonneg`).
3. **Lemma B.5 determinant-sign error (`swap_matrix_det_neg_one` + `lemma_B5_expectation_increasing`):**
   - Eq. (13)–(14) of Lemma B.5 writes `det(P_φ) = 1` ("all permutation matrices have unitary determinant"), whereas odd permutations have `det(P_φ) = -1`. We formalize `det(P_{swap}) = -1` and prove the finite-support expectation preservation directly by bijective pushforward reindexing.
4. **Lemma B.1 proof reversal & Proposition A.11.2 omitted `C.Nonempty`:**
   - Lemma B.1's proof reverses `f₀ ≥ f₁` and `f₂ ≥ f₃` (statement is true; corrected in `lemma_B1_limited_transitivity`).
   - Proposition A.11 Item 2 claims finiteness alone keeps `FracOptimal`'s denominator nonzero; `fracOptimal_empty_denom_zero` records that `C.Nonempty` is required.

## Novel Extensions

1. **Arbitrary Finite Group Actions `(G, ·)`:** Entire core orbit & retargetability engine generalized from `S_d` to any finite group `G`.
2. **Exact Sharpness of Lemma B.3 & Strict Tie-Boost (`lemma_B3_sharpness`, `lemma_B3_strict_tie_boost`):** For every `n : ℕ`, an explicit `S_{n+1}`-orbit attains `n / (n + 1)` with exact equality, and any orbit with `≥ 1` tie strictly exceeds `n / (n + 1)`.
3. **Condorcet Non-Transitivity of `≥_most^1` (`orbitMostGE_not_transitive_condorcet`):** Explicit 3-function cycle `(f₁, f₂, f₃)` on `S₃` with `f₁ ≥_most^1 f₂`, `f₂ ≥_most^1 f₃`, `f₃ ≥_most^1 f₁`, and `¬(f₁ ≥_most^1 f₃)`, proving Lemma B.1's limited transitivity cannot be upgraded to full transitivity.
4. **`L∞`-Perturbation Robustness (`orbitMostGE_linf_perturbation_robust`, `margin_retargetable_robust`):** Margin-`2ε` `n`-retargetability guarantees exact `≥_most^n` orbit dominance for every `ε`-close perturbation.
5. **Boltzmann Temperature-Regime Analysis & Concrete Pac-Man Witness (`boltzmann_zero_utility_eq_card_ratio`, `boltzmann_card_dominance_at_zero`, `boltzmann_scale_invariance`, `pacman_all_rationalities_two_thirds`):** Exact scaling symmetry, zero-utility cardinality limit `|X|/|C|`, and a concrete 3-outcome Pac-Man witness simultaneously verifying `≥_most^2` across all 5 rationality models.

## Limitations & Open Problems

- Lemma B.5 is formalized for finite-support utility distributions (`FinUtilDist d`) rather than general Borel probability measures on `ℝ^d` (extending to Mathlib `MeasureTheory.Measure` pushforwards is straightforward).
- Proposition A.11 Items 5 (`best-of-k`) and 7 (`Quantilize`), the Montezuma's Revenge empirical application (Section 4 / Appendix C), and MDP recurrent-state-distribution results (Appendix D) are not formalized in this repository.

## Building & Checking

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

## License

Apache-2.0 (see `LICENSE`).
