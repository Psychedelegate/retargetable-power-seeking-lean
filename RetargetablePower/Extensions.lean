import RetargetablePower.Rationalities

/-!
# Novel Extensions to Parametrically Retargetable Power-Seeking

Four original results extending Turner & Tadepalli (NeurIPS 2022, arXiv:2206.13477v2):

1. **Exact Sharpness of Lemma B.3 & Strict Tie-Boost Theorem:**
   - `lemma_B3_sharpness`: For every `n : ℕ`, there is an explicit `S_{n+1}`-orbit attaining
     the weak orbital fraction `n / (n + 1)` with exact equality.
   - `lemma_B3_strict_tie_boost`: Any orbit with at least one tie strictly exceeds `n / (n + 1)`.
2. **Condorcet Non-Transitivity of `≥_most^1`:**
   - `orbitMostGE_not_transitive_condorcet`: Explicit 3-function witness `(f₁, f₂, f₃)` on
     `S_3` with `f₁ ≥_most^1 f₂`, `f₂ ≥_most^1 f₃`, `f₃ ≥_most^1 f₁`, and `¬(f₁ ≥_most^1 f₃)`,
     proving Lemma B.1's *limited* transitivity cannot be upgraded to full transitivity.
3. **`ε`-Perturbation Robustness (Approximate Retargetability):**
   - `orbitMostGE_linf_perturbation_robust`: If `(fB - 2ε) ≥_most^n fA`, then every
     `L∞`-perturbation `(fB', fA')` within `ε` preserves exact `fB' ≥_most^n fA'`.
   - `margin_retargetable_robust`: Margin-`2ε` `n`-retargetability implies exact `≥_most^n`
     for all `ε`-perturbed decision-makers.
4. **Boltzmann Temperature-Regime Analysis & Concrete Pac-Man Witness:**
   - `boltzmann_zero_utility_eq_card_ratio`, `boltzmann_card_dominance_at_zero`,
     `boltzmann_scale_invariance`, and `pacman_all_rationalities_two_thirds` (simultaneous
     `≥_most^2` and `≥ 2/3` orbital fraction across all 5 rationality models on Pac-Man).
-/

open scoped BigOperators

namespace RetargetablePower

section SharpnessAndTieBoost

/-- **Extension 1a (Exact Sharpness of Lemma B.3):**
For every `n : ℕ`, on `G = S_{n+1}` acting on `Fin (n + 1)`, the functions `fB x = if x = 0 then 0 else 1`
and `fA x = if x = 0 then 1 else 0` satisfy `fB ≥_most^n fA` and attain the weak orbital
fraction `n / (n + 1)` with exact equality at every `θ`. -/
theorem lemma_B3_sharpness (n : ℕ) :
    ∃ (fB fA : Fin (n + 1) → ℝ),
      OrbitMostGE (Equiv.Perm (Fin (n + 1))) Set.univ n fB fA ∧
      ∀ θ : Fin (n + 1),
        ((orbitGE (Equiv.Perm (Fin (n + 1))) Set.univ fB fA θ).card : ℝ) /
          ((orbitIn (Equiv.Perm (Fin (n + 1))) Set.univ θ).card : ℝ) =
        (n : ℝ) / ((n : ℝ) + 1) := by
  classical
  let fB : Fin (n + 1) → ℝ := fun x => if x = 0 then 0 else 1
  let fA : Fin (n + 1) → ℝ := fun x => if x = 0 then 1 else 0
  have horb : ∀ θ : Fin (n + 1),
      orbitIn (Equiv.Perm (Fin (n + 1))) Set.univ θ = Finset.univ := by
    intro θ
    ext x
    simp only [mem_orbitIn, Set.mem_univ, and_true, Finset.mem_univ, iff_true]
    exact ⟨Equiv.swap θ x, by simp⟩
  have hgtBA : ∀ θ : Fin (n + 1),
      orbitGT (Equiv.Perm (Fin (n + 1))) Set.univ fB fA θ = Finset.univ.erase 0 := by
    intro θ
    ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    by_cases hx : x = 0 <;> simp [fB, fA, hx]
  have hgeBA : ∀ θ : Fin (n + 1),
      orbitGE (Equiv.Perm (Fin (n + 1))) Set.univ fB fA θ = Finset.univ.erase 0 := by
    intro θ
    ext x
    simp only [mem_orbitGE, horb, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    by_cases hx : x = 0 <;> simp [fB, fA, hx]
  have hgtAB : ∀ θ : Fin (n + 1),
      orbitGT (Equiv.Perm (Fin (n + 1))) Set.univ fA fB θ = {0} := by
    intro θ
    ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hx : x = 0 <;> simp [fB, fA, hx]
  refine ⟨fB, fA, ?_, ?_⟩
  · intro θ _
    rw [hgtBA, hgtAB, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    simp
  · intro θ
    rw [hgeBA, horb, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]
    push_cast
    simp

/-- **Extension 1b (Strict Tie-Boost Theorem):**
Whenever `f₁ ≥_most^n f₂` and an orbit contains at least one tie (`orbitEQ ≠ ∅`), the weak
orbital fraction is **strictly greater** than `n / (n + 1)`. -/
theorem lemma_B3_strict_tie_boost
    (G : Type*) [Group G] [Fintype G]
    {α : Type*} [MulAction G α] [DecidableEq α]
    {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f₁ f₂ : α → ℝ} (hm : OrbitMostGE G Θ n f₁ f₂)
    {θ : α} (hθ : θ ∈ Θ) (htie : 0 < (orbitEQ G Θ f₁ f₂ θ).card) :
    ((orbitGE G Θ f₁ f₂ θ).card : ℝ) / ((orbitIn G Θ θ).card : ℝ) >
      (n : ℝ) / ((n : ℝ) + 1) := by
  have hnat := lemma_B3_tie_boosted_nat G hm hθ
  have hstrict_nat : n * (orbitIn G Θ θ).card < (n + 1) * (orbitGE G Θ f₁ f₂ θ).card := by
    omega
  have hpos_orb : (0 : ℝ) < ((orbitIn G Θ θ).card : ℝ) := by
    exact_mod_cast orbitIn_card_pos G hθ
  have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [gt_iff_lt, div_lt_div_iff₀ hpos_n hpos_orb]
  have hreal : ((n * (orbitIn G Θ θ).card : ℕ) : ℝ) <
      (((n + 1) * (orbitGE G Θ f₁ f₂ θ).card : ℕ) : ℝ) := by
    exact_mod_cast hstrict_nat
  push_cast at hreal
  linarith

end SharpnessAndTieBoost

section CondorcetNonTransitivity

/-- **Extension 2 (Condorcet Non-Transitivity of `≥_most^1`):**
On `G = S_3` acting on `Fin 3`, there exist three functions `f₁, f₂, f₃ : Fin 3 → ℝ` forming
a strict Condorcet cycle:
`f₁ ≥_most^1 f₂`, `f₂ ≥_most^1 f₃`, `f₃ ≥_most^1 f₁`, yet `¬(f₁ ≥_most^1 f₃)`.
Hence Lemma B.1's *limited* transitivity cannot be upgraded to full transitivity. -/
theorem orbitMostGE_not_transitive_condorcet :
    ∃ (f₁ f₂ f₃ : Fin 3 → ℝ),
      OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 1 f₁ f₂ ∧
      OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 1 f₂ f₃ ∧
      OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 1 f₃ f₁ ∧
      ¬ OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 1 f₁ f₃ := by
  classical
  let f₁ : Fin 3 → ℝ := ![3, 1, 2]
  let f₂ : Fin 3 → ℝ := ![2, 3, 1]
  let f₃ : Fin 3 → ℝ := ![1, 2, 3]
  have horb : ∀ θ : Fin 3, orbitIn (Equiv.Perm (Fin 3)) Set.univ θ = Finset.univ := by
    intro θ
    ext x
    simp only [mem_orbitIn, Set.mem_univ, and_true, Finset.mem_univ, iff_true]
    exact ⟨Equiv.swap θ x, by simp⟩
  have h12 : ∀ θ : Fin 3, orbitGT (Equiv.Perm (Fin 3)) Set.univ f₁ f₂ θ = {0, 2} := by
    intro θ; ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> norm_num [f₁, f₂]
  have h21 : ∀ θ : Fin 3, orbitGT (Equiv.Perm (Fin 3)) Set.univ f₂ f₁ θ = {1} := by
    intro θ; ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases x <;> norm_num [f₁, f₂]
  have h23 : ∀ θ : Fin 3, orbitGT (Equiv.Perm (Fin 3)) Set.univ f₂ f₃ θ = {0, 1} := by
    intro θ; ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> norm_num [f₂, f₃]
  have h32 : ∀ θ : Fin 3, orbitGT (Equiv.Perm (Fin 3)) Set.univ f₃ f₂ θ = {2} := by
    intro θ; ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases x <;> norm_num [f₂, f₃]
  have h31 : ∀ θ : Fin 3, orbitGT (Equiv.Perm (Fin 3)) Set.univ f₃ f₁ θ = {1, 2} := by
    intro θ; ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> norm_num [f₁, f₃]
  have h13 : ∀ θ : Fin 3, orbitGT (Equiv.Perm (Fin 3)) Set.univ f₁ f₃ θ = {0} := by
    intro θ; ext x
    simp only [mem_orbitGT, horb, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases x <;> norm_num [f₁, f₃]
  refine ⟨f₁, f₂, f₃, ?_, ?_, ?_, ?_⟩
  · intro θ _; rw [h12, h21]; decide
  · intro θ _; rw [h23, h32]; decide
  · intro θ _; rw [h31, h13]; decide
  · intro hbad
    have h0 := hbad (0 : Fin 3) trivial
    rw [h13, h31] at h0
    have : ({0} : Finset (Fin 3)).card = 1 := by decide
    have : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    omega

end CondorcetNonTransitivity

section PerturbationRobustness

variable (G : Type*) [Group G] [Fintype G]
variable {α : Type*} [MulAction G α] [DecidableEq α]

/-- **Extension 3a (`L∞`-Perturbation Robustness of `≥_most^n`):**
If `(fB - 2ε) ≥_most^n fA` on `Θ`, then any `ε`-close perturbed functions `fB', fA'`
(`|fB' θ - fB θ| ≤ ε` and `|fA' θ - fA θ| ≤ ε`) satisfy exact `fB' ≥_most^n fA'` on `Θ`. -/
theorem orbitMostGE_linf_perturbation_robust
    {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ} {ε : ℝ}
    {fA fB fA' fB' : α → ℝ}
    (hm : OrbitMostGE G Θ n (fun θ => fB θ - 2 * ε) fA)
    (hB : ∀ θ ∈ Θ, |fB' θ - fB θ| ≤ ε)
    (hA : ∀ θ ∈ Θ, |fA' θ - fA θ| ≤ ε) :
    OrbitMostGE G Θ n fB' fA' := by
  have hm' : OrbitMostGE G Θ n (fun θ => fB θ - ε) (fun θ => fA θ + ε) := by
    have h1 : (fun θ => fB θ - 2 * ε + ε) = (fun θ => fB θ - ε) := by ext θ; ring
    simpa [h1] using orbitMostGE_const_add G ε hm
  apply lemma_B1_limited_transitivity G hm'
  · intro θ hθ
    have := (abs_le.mp (hB θ hθ)).1
    linarith
  · intro θ hθ
    have := (abs_le.mp (hA θ hθ)).2
    linarith

/-- **Extension 3b (Margin-Retargetability Implies Perturbation-Robust Power-Seeking):**
If `f` is `n`-retargetable with margin `2ε`, then every `ε`-perturbation `(fA', fB')`
retains exact `≥_most^n` orbit dominance. -/
theorem margin_retargetable_robust
    {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ} {ε : ℝ}
    {fA fB fA' fB' : α → ℝ}
    (hret : MultiplyRetargetable G Θ n fA (fun θ => fB θ - 2 * ε))
    (hB : ∀ θ ∈ Θ, |fB' θ - fB θ| ≤ ε)
    (hA : ∀ θ ∈ Θ, |fA' θ - fA θ| ≤ ε) :
    OrbitMostGE G Θ n fB' fA' :=
  orbitMostGE_linf_perturbation_robust G (theorem_3_6_multiply_retargetable G hret) hB hA

end PerturbationRobustness

section BoltzmannRegimesAndPacMan

/-- **Extension 4a (Zero-Utility / Infinite-Temperature Boltzmann Limit):**
At `u = 0`, `Boltzmann_T(X | C, 0)` equals the pure option-count ratio `|X| / |C|` for every `T`. -/
theorem boltzmann_zero_utility_eq_card_ratio {d : ℕ}
    (T : ℝ) (X C : Finset (Fin d → ℝ)) :
    boltzmann T X C 0 = (X.card : ℝ) / (C.card : ℝ) := by
  unfold boltzmann dot
  simp

/-- **Extension 4b (Cardinality Dominance at Zero Utility):**
If `|A| < |B|` and `C` is nonempty, then `Boltzmann_T(A | C, 0) < Boltzmann_T(B | C, 0)`. -/
theorem boltzmann_card_dominance_at_zero {d : ℕ}
    (T : ℝ) {A B C : Finset (Fin d → ℝ)} (hC : C.Nonempty) (hcard : A.card < B.card) :
    boltzmann T A C 0 < boltzmann T B C 0 := by
  rw [boltzmann_zero_utility_eq_card_ratio, boltzmann_zero_utility_eq_card_ratio]
  have hpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hC
  exact div_lt_div_of_pos_right (by exact_mod_cast hcard) hpos

/-- **Extension 4c (Temperature-Utility Scaling Symmetry):**
Scaling both temperature `T` and utility `u` by any `c ≠ 0` leaves `Boltzmann_T` unchanged. -/
theorem boltzmann_scale_invariance {d : ℕ}
    {c : ℝ} (hc : c ≠ 0) (T : ℝ) (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) :
    boltzmann (c * T) X C (fun i => c * u i) = boltzmann T X C u := by
  unfold boltzmann dot
  have hterm : ∀ x : Fin d → ℝ,
      (c * T)⁻¹ * (∑ i : Fin d, x i * (c * u i)) = T⁻¹ * (∑ i : Fin d, x i * u i) := by
    intro x
    have hsum : ∑ i : Fin d, x i * (c * u i) = c * ∑ i : Fin d, x i * u i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hsum, mul_inv]
    field_simp [hc]
  simp_rw [hterm]

/-- Standard basis vector `e_k ∈ ℝ^3` for the 3-outcome Pac-Man environment (Section 2). -/
def stdBasis3 (k : Fin 3) : Fin 3 → ℝ := fun i => if i = k then 1 else 0

lemma permVec_stdBasis3 (φ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    permVec φ (stdBasis3 k) = stdBasis3 (φ k) := by
  ext i
  simp only [permVec, stdBasis3]
  by_cases h : i = φ k
  · subst h; simp
  · simp only [h, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
    intro heq; exact h (by rw [← heq]; exact (Equiv.apply_symm_apply φ i).symm)

/-- **Concrete Pac-Man Witness (Section 2, Figure 1 & Table 2):**
With `A = {e_0}` (death), `B = {e_1, e_2}` (cherry, apple), `C = {e_0, e_1, e_2}`,
`B` contains `2` copies of `A` via `swap 0 1` and `swap 0 2`, both fixing `C`, so
**all 5 rationality models** (`IsOptimal`, `FracOptimal`, `AntiOpt`, `Boltzmann_T`,
`Satisfice_t`) simultaneously satisfy `≥_most^2` (and hence `≥ 2/3` weak orbital fraction)! -/
theorem pacman_all_rationalities_two_thirds (T t : ℝ) :
    let A : Finset (Fin 3 → ℝ) := {stdBasis3 0}
    let B : Finset (Fin 3 → ℝ) := {stdBasis3 1, stdBasis3 2}
    let C : Finset (Fin 3 → ℝ) := {stdBasis3 0, stdBasis3 1, stdBasis3 2}
    OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 2 (isOptimal B C) (isOptimal A C) ∧
    OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 2 (fracOptimal B C) (fracOptimal A C) ∧
    OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 2 (antiOpt B C) (antiOpt A C) ∧
    OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 2 (boltzmann T B C) (boltzmann T A C) ∧
    OrbitMostGE (Equiv.Perm (Fin 3)) Set.univ 2 (satisfice t B C) (satisfice t A C) := by
  classical
  intro A B C
  let φ : Fin 2 → Equiv.Perm (Fin 3) := fun i =>
    if i = 0 then Equiv.swap 0 1 else Equiv.swap 0 2
  have hcopy_eq : ∀ i : Fin 2, φ i • A = {stdBasis3 (if i = 0 then 1 else 2)} := by
    intro i
    ext y
    simp only [mem_permSet, A, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      rw [permVec_stdBasis3]
      fin_cases i <;> simp [φ]
    · rintro rfl
      refine ⟨stdBasis3 0, rfl, ?_⟩
      rw [permVec_stdBasis3]
      fin_cases i <;> simp [φ]
  let hc : ContainsCopies 2 A B := {
    φ := φ
    inv := fun i => by fin_cases i <;> simp [φ, Equiv.swap_mul_self]
    copy_sub := fun i => by
      rw [hcopy_eq]
      fin_cases i <;> simp [B]
    fix_other := fun i j hij => by
      rw [hcopy_eq j]
      ext y
      simp only [mem_permSet, Finset.mem_singleton]
      have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have h02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · constructor
        · rintro ⟨_, rfl, rfl⟩; rw [permVec_stdBasis3]; simp [φ, h01_2]
        · rintro rfl; exact ⟨stdBasis3 2, rfl, by rw [permVec_stdBasis3]; simp [φ, h01_2]⟩
      · constructor
        · rintro ⟨_, rfl, rfl⟩; rw [permVec_stdBasis3]; simp [φ, h02_1]
        · rintro rfl; exact ⟨stdBasis3 1, rfl, by rw [permVec_stdBasis3]; simp [φ, h02_1]⟩
  }
  have hfixC : ∀ i : Fin 2, hc.φ i • C = C := by
    intro i
    change φ i • C = C
    have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have h02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    ext y
    simp only [mem_permSet, C, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · constructor
      · rintro ⟨x, (rfl | rfl | rfl), rfl⟩ <;> rw [permVec_stdBasis3] <;> simp [φ, h01_2]
      · rintro (rfl | rfl | rfl)
        · exact ⟨stdBasis3 1, Or.inr (Or.inl rfl), by rw [permVec_stdBasis3]; simp [φ]⟩
        · exact ⟨stdBasis3 0, Or.inl rfl, by rw [permVec_stdBasis3]; simp [φ]⟩
        · exact ⟨stdBasis3 2, Or.inr (Or.inr rfl), by rw [permVec_stdBasis3]; simp [φ, h01_2]⟩
    · constructor
      · rintro ⟨x, (rfl | rfl | rfl), rfl⟩ <;> rw [permVec_stdBasis3] <;> simp [φ, h02_1]
      · rintro (rfl | rfl | rfl)
        · exact ⟨stdBasis3 2, Or.inr (Or.inr rfl), by rw [permVec_stdBasis3]; simp [φ]⟩
        · exact ⟨stdBasis3 1, Or.inr (Or.inl rfl), by rw [permVec_stdBasis3]; simp [φ, h02_1]⟩
        · exact ⟨stdBasis3 0, Or.inl rfl, by rw [permVec_stdBasis3]; simp [φ]⟩
  exact ⟨prop_A11_1_isOptimal hc hfixC,
         prop_A11_2_fracOptimal hc hfixC,
         prop_A11_3_antiOpt hc hfixC,
         prop_A11_4_boltzmann T hc hfixC,
         prop_A11_6_satisfice t hc hfixC⟩

end BoltzmannRegimesAndPacMan

end RetargetablePower
