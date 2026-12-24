import RetargetablePower.Core

/-!
# EU-Determined Decision-Makers and Proposition A.11 Rationality Models

Formalization of Appendix A & B.2–B.3 of:
Alexander Matt Turner & Prasad Tadepalli,
*Parametrically Retargetable Decision-Makers Tend To Seek Power* (NeurIPS 2022, arXiv:2206.13477v2).

## Contents
- **Permutation action on outcome-lottery sets (Definitions A.6–A.7):** `permSet`, `MulAction`
  instances for `S_d = Equiv.Perm (Fin d)` on `Fin d → ℝ` and `Finset (Fin d → ℝ)`, and
  `ContainsCopies` (which yields `SupersetCopies`).
- **Audit Catch #3 & Repaired Lemma B.5:** Explicit proof (`swap_matrix_det_neg_one`) that odd
  permutation matrices have `det = -1 ≠ 1` (correcting Lemma B.5's claim that all permutation
  matrices have `det P_φ = 1`), plus finite-distribution expectation preservation
  (`lemma_B5_expectation_increasing`, `lemma_B5_expectation_invariant`).
- **EU-Determined Functions (Definition A.12, Lemma B.11, Theorem A.13):** Multiset expected-utility
  invariance (`euMultiset_perm`), joint-permutation invariance (`lemma_B11_euDetermined_invariant`),
  and the general orbit-tendency theorem (`theorem_A13_euDetermined_orbit_tendency`).
- **Proposition A.11 (Orbit incentives across 5 rationality models) & Lemma C.7:**
  1. `IsOptimal` (Definition A.2)
  2. `FracOptimal` (Proposition A.11.2, `Lemma C.7`, + Audit Catch #4 documenting `C.Nonempty`)
  3. `AntiOpt` (Definition A.3)
  4. `Boltzmann_T` (Definition A.4, for all `T > 0` with `C.Nonempty`)
  5. `Satisfice_t` (Definition A.5, for all `t ∈ ℝ`)
-/

open scoped BigOperators

namespace RetargetablePower

section PermActionInstances

variable {d : ℕ}

/-- `S_d = Equiv.Perm (Fin d)` acts on `Fin d → ℝ` via row-permutation `(φ • u) i = u (φ⁻¹ i)`. -/
instance instMulActionPermVec : MulAction (Equiv.Perm (Fin d)) (Fin d → ℝ) where
  smul := permVec
  one_smul := permVec_one
  mul_smul := permVec_mul

@[simp]
lemma permVec_smul_eq (φ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    φ • u = permVec φ u := rfl

/-- Definition A.6: Permutation action on finite sets of outcome lotteries `φ • X := {P_φ x | x ∈ X}`. -/
noncomputable def permSet (φ : Equiv.Perm (Fin d)) (X : Finset (Fin d → ℝ)) :
    Finset (Fin d → ℝ) := by
  classical
  exact X.image (permVec φ)

lemma permSet_one (X : Finset (Fin d → ℝ)) :
    permSet (1 : Equiv.Perm (Fin d)) X = X := by
  classical
  ext y
  simp [permSet, permVec_one]

lemma permSet_mul (φ ψ : Equiv.Perm (Fin d)) (X : Finset (Fin d → ℝ)) :
    permSet (φ * ψ) X = permSet φ (permSet ψ X) := by
  classical
  ext y
  simp only [permSet, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨permVec ψ x, ⟨x, hx, rfl⟩, (permVec_mul φ ψ x).symm⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, permVec_mul φ ψ x⟩

noncomputable instance instMulActionPermSet :
    MulAction (Equiv.Perm (Fin d)) (Finset (Fin d → ℝ)) where
  smul := permSet
  one_smul := permSet_one
  mul_smul := permSet_mul

@[simp]
lemma mem_permSet {φ : Equiv.Perm (Fin d)} {X : Finset (Fin d → ℝ)} {y : Fin d → ℝ} :
    y ∈ φ • X ↔ ∃ x ∈ X, permVec φ x = y := by
  classical
  change y ∈ permSet φ X ↔ _
  simp [permSet]

lemma permSet_card (φ : Equiv.Perm (Fin d)) (X : Finset (Fin d → ℝ)) :
    (φ • X).card = X.card := by
  classical
  change (permSet φ X).card = X.card
  exact Finset.card_image_of_injective X (permVec_injective φ)

lemma permSet_subset_permSet {φ : Equiv.Perm (Fin d)} {X Y : Finset (Fin d → ℝ)}
    (h : X ⊆ Y) : φ • X ⊆ φ • Y := by
  intro y hy
  rw [mem_permSet] at hy ⊢
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-- **Definition A.7 (Containment of `n` set copies):**
`B` contains `n` copies of `A` via involutions `φ : Fin n → S_d` such that `φᵢ • A ⊆ B`
and `φᵢ • (φⱼ • A) = φⱼ • A` for all `i ≠ j`. -/
structure ContainsCopies (n : ℕ) (A B : Finset (Fin d → ℝ)) where
  φ : Fin n → Equiv.Perm (Fin d)
  inv : ∀ i, φ i * φ i = 1
  copy_sub : ∀ i, φ i • A ⊆ B
  fix_other : ∀ i j, i ≠ j → φ i • (φ j • A) = φ j • A

/-- Every `ContainsCopies` immediately yields a `SupersetCopies` with `Bi i := φ i • A`. -/
noncomputable def ContainsCopies.toSupersetCopies {n : ℕ} {A B : Finset (Fin d → ℝ)}
    (hc : ContainsCopies n A B) :
    SupersetCopies (Equiv.Perm (Fin d)) n A B where
  φ := hc.φ
  Bi := fun i => hc.φ i • A
  inv := hc.inv
  copy_le := fun _ => Finset.Subset.refl _
  sub_B := hc.copy_sub
  fix_other := hc.fix_other

end PermActionInstances

section AuditCatch3LemmaB5

/-!
## Audit Catch #3 & Repaired Lemma B.5

In Lemma B.5 (arXiv:2206.13477v2, p. 17, Eq. 13–14), the paper writes
`∫ f(φ · X | u') det(P_φ) dF_φ(u') = ∫ f(φ · X | u') dF_φ(u')`
claiming "all permutation matrices have unitary determinant" (`det P_φ = 1`).
In fact, odd permutations have `det(P_φ) = -1`. The true change-of-variables factor is
`|det(P_φ)| = 1`, or directly the pushforward definition without any Jacobian.
-/

/-- **Audit Catch #3:** The swap permutation matrix on `Fin 2` has determinant `-1 ≠ 1`. -/
theorem swap_matrix_det_neg_one :
    (Equiv.Perm.permMatrix ℝ (Equiv.swap (0 : Fin 2) 1)).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [Equiv.Perm.permMatrix]

/-- Finite-support utility distribution: a finite set of support points `supp` with weights `w`. -/
structure FinUtilDist (d : ℕ) where
  supp : Finset (Fin d → ℝ)
  weight : (Fin d → ℝ) → ℝ
  nonneg : ∀ u ∈ supp, 0 ≤ weight u

/-- Pushforward of a finite utility distribution by `φ ∈ S_d`. -/
noncomputable def pushforwardDist {d : ℕ} (φ : Equiv.Perm (Fin d)) (D : FinUtilDist d) :
    FinUtilDist d where
  supp := φ • D.supp
  weight := fun u' => D.weight (φ⁻¹ • u')
  nonneg := by
    intro u' hu'
    rw [mem_permSet] at hu'
    rcases hu' with ⟨u, hu, rfl⟩
    have hinv : φ⁻¹ • permVec φ u = u := by
      change (φ⁻¹ * φ) • u = u
      simp
    rw [hinv]
    exact D.nonneg u hu

/-- Expectation of `f X ·` under a finite utility distribution `D`. -/
def finExpect {d : ℕ} {E : Type*} (f : E → (Fin d → ℝ) → ℝ) (X : E) (D : FinUtilDist d) : ℝ :=
  ∑ u ∈ D.supp, D.weight u * f X u

/-- **Repaired Lemma B.5 (Expectations preserve joint-permutation-increasing):**
Proved directly via bijective pushforward reindexing (no `det P_φ = 1` fallacy). -/
theorem lemma_B5_expectation_increasing {d : ℕ} {E : Type*} [MulAction (Equiv.Perm (Fin d)) E]
    {P : Set (Equiv.Perm (Fin d))} {f : E → (Fin d → ℝ) → ℝ}
    (hinc : JointActionIncreasing (Equiv.Perm (Fin d)) P f)
    {φ : Equiv.Perm (Fin d)} (hφ : φ ∈ P) (X : E) (D : FinUtilDist d) :
    finExpect f X D ≤ finExpect f (φ • X) (pushforwardDist φ D) := by
  classical
  unfold finExpect pushforwardDist
  dsimp only
  change ∑ u ∈ D.supp, D.weight u * f X u ≤
    ∑ u' ∈ permSet φ D.supp, D.weight (φ⁻¹ • u') * f (φ • X) u'
  unfold permSet
  rw [Finset.sum_image (fun a _ b _ h => permVec_injective φ h)]
  apply Finset.sum_le_sum
  intro u hu
  have hinv : φ⁻¹ • permVec φ u = u := by
    change (φ⁻¹ * φ) • u = u
    simp
  rw [hinv]
  exact mul_le_mul_of_nonneg_left (hinc φ hφ X u) (D.nonneg u hu)

/-- **Repaired Lemma B.5 (Invariance case):** -/
theorem lemma_B5_expectation_invariant {d : ℕ} {E : Type*} [MulAction (Equiv.Perm (Fin d)) E]
    {P : Set (Equiv.Perm (Fin d))} {f : E → (Fin d → ℝ) → ℝ}
    (hinv_f : JointActionInvariant (Equiv.Perm (Fin d)) P f)
    {φ : Equiv.Perm (Fin d)} (hφ : φ ∈ P) (X : E) (D : FinUtilDist d) :
    finExpect f X D = finExpect f (φ • X) (pushforwardDist φ D) := by
  classical
  unfold finExpect pushforwardDist
  dsimp only
  change ∑ u ∈ D.supp, D.weight u * f X u =
    ∑ u' ∈ permSet φ D.supp, D.weight (φ⁻¹ • u') * f (φ • X) u'
  unfold permSet
  rw [Finset.sum_image (fun a _ b _ h => permVec_injective φ h)]
  apply Finset.sum_congr rfl
  intro u _
  have hinv : φ⁻¹ • permVec φ u = u := by
    change (φ⁻¹ * φ) • u = u
    simp
  rw [hinv, hinv_f φ hφ X u, permVec_smul_eq]

end AuditCatch3LemmaB5

section EUDetermined

variable {d : ℕ}

/-- The multiset of expected utilities `[xᵀ u | x ∈ X]` for a finite set of lotteries `X`. -/
def euMultiset (X : Finset (Fin d → ℝ)) (u : Fin d → ℝ) : Multiset ℝ :=
  X.val.map (fun x => dot x u)

/-- Core invariance: permuting both `X` and `u` leaves the expected-utility multiset unchanged. -/
theorem euMultiset_perm (φ : Equiv.Perm (Fin d)) (X : Finset (Fin d → ℝ)) (u : Fin d → ℝ) :
    euMultiset (φ • X) (φ • u) = euMultiset X u := by
  classical
  unfold euMultiset
  change (permSet φ X).val.map (fun x => dot x (permVec φ u)) = X.val.map (fun x => dot x u)
  unfold permSet
  rw [Finset.image_val_of_injOn (fun a _ b _ h => permVec_injective φ h)]
  rw [Multiset.map_map]
  congr 1
  ext x
  exact dot_permVec φ x u

/-- **Definition A.12 (EU-determined 2-argument function):**
`h(X, C | u)` depends only on the expected-utility multisets `[xᵀ u | x ∈ X]` and
`[cᵀ u | c ∈ C]`. -/
def EUDetermined (h : Finset (Fin d → ℝ) → Finset (Fin d → ℝ) → (Fin d → ℝ) → ℝ) : Prop :=
  ∃ g : Multiset ℝ → Multiset ℝ → ℝ, ∀ X C u, h X C u = g (euMultiset X u) (euMultiset C u)

/-- **Lemma B.11 (EU-determined functions are invariant under joint permutation):** -/
theorem lemma_B11_euDetermined_invariant
    {h : Finset (Fin d → ℝ) → Finset (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (heu : EUDetermined h) (φ : Equiv.Perm (Fin d))
    (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) :
    h X C u = h (φ • X) (φ • C) (φ • u) := by
  rcases heu with ⟨g, hg⟩
  rw [hg X C u, hg (φ • X) (φ • C) (φ • u), euMultiset_perm, euMultiset_perm]

/-- **Theorem A.13 (Orbit tendencies occur for EU-determined decision-making functions):**
If `B` contains `n` copies of `A` via involutions `φᵢ` fixing `C`, and `h` is EU-determined
and monotone in its first argument `X`, then `h B C ≥_most^n h A C` on `ℝ^d`. -/
theorem theorem_A13_euDetermined_orbit_tendency
    {n : ℕ} {A B C : Finset (Fin d → ℝ)}
    {h : Finset (Fin d → ℝ) → Finset (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hc : ContainsCopies n A B)
    (hfixC : ∀ i : Fin n, hc.φ i • C = C)
    (heu : EUDetermined h)
    (hmono : ∀ X₁ X₂ u, X₁ ⊆ X₂ → h X₁ C u ≤ h X₂ C u) :
    OrbitMostGE (Equiv.Perm (Fin d)) Set.univ n (h B C) (h A C) := by
  classical
  have hinv : JointActionInvariant (Equiv.Perm (Fin d)) (Set.range hc.φ) (fun X u => h X C u) := by
    apply lemma_B10_hiding_invariant_arg_eq (Equiv.Perm (Fin d))
    · rintro _ ⟨i, rfl⟩; exact hfixC i
    · intro φ _ X u; exact lemma_B11_euDetermined_invariant heu φ X C u
  exact lemma_B9_superset_copies (Equiv.Perm (Fin d))
    (fun _ _ _ => trivial)
    hc.toSupersetCopies
    (jointActionInvariant_imp_increasing (Equiv.Perm (Fin d)) hinv)
    hmono


/-- General helper: any joint-permutation-invariant, `X`-monotone decision-making function
`h X C u` induces `≥_most^n` whenever `B` contains `n` copies of `A` via involutions fixing `C`. -/
theorem orbitMostGE_of_perm_invariant_mono
    {n : ℕ} {A B C : Finset (Fin d → ℝ)}
    {h : Finset (Fin d → ℝ) → Finset (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hc : ContainsCopies n A B)
    (hfixC : ∀ i : Fin n, hc.φ i • C = C)
    (hperm : ∀ (φ : Equiv.Perm (Fin d)) (X : Finset (Fin d → ℝ)) (u : Fin d → ℝ),
      h X C u = h (φ • X) (φ • C) (φ • u))
    (hmono : ∀ X₁ X₂ u, X₁ ⊆ X₂ → h X₁ C u ≤ h X₂ C u) :
    OrbitMostGE (Equiv.Perm (Fin d)) Set.univ n (h B C) (h A C) := by
  classical
  have hinv : JointActionInvariant (Equiv.Perm (Fin d)) (Set.range hc.φ) (fun X u => h X C u) := by
    apply lemma_B10_hiding_invariant_arg_eq (Equiv.Perm (Fin d))
    · rintro _ ⟨i, rfl⟩; exact hfixC i
    · intro φ _ X u; exact hperm φ X u
  exact lemma_B9_superset_copies (Equiv.Perm (Fin d))
    (fun _ _ _ => trivial)
    hc.toSupersetCopies
    (jointActionInvariant_imp_increasing (Equiv.Perm (Fin d)) hinv)
    hmono

end EUDetermined

section PropositionA11Rationalities

variable {d : ℕ}

/-! ### 1. Rational Choice / Optimality Indicator (Definition A.2) -/

/-- **Definition A.2 (Optimality indicator function):**
Returns `1` if some `x ∈ X` achieves expected utility `≥ cᵀ u` for all `c ∈ C`, else `0`. -/
noncomputable def isOptimal (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ := by
  classical
  exact if ∃ x ∈ X, ∀ c ∈ C, dot c u ≤ dot x u then 1 else 0

lemma isOptimal_euDetermined : EUDetermined (isOptimal (d := d)) := by
  classical
  refine ⟨fun mX mC => if ∃ vx ∈ mX, ∀ vc ∈ mC, vc ≤ vx then 1 else 0, ?_⟩
  intro X C u
  unfold isOptimal euMultiset
  congr 1
  simp only [eq_iff_iff, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨x, hx, hmax⟩
    exact ⟨dot x u, ⟨x, hx, rfl⟩, fun vc ⟨c, hc, hvc⟩ => hvc ▸ hmax c hc⟩
  · rintro ⟨vx, ⟨x, hx, rfl⟩, hmax⟩
    exact ⟨x, hx, fun c hc => hmax (dot c u) ⟨c, hc, rfl⟩⟩

lemma isOptimal_mono (X₁ X₂ C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) (h : X₁ ⊆ X₂) :
    isOptimal X₁ C u ≤ isOptimal X₂ C u := by
  classical
  unfold isOptimal
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    rcases h1 with ⟨x, hx, hmax⟩
    exact h2 ⟨x, h hx, hmax⟩
  · norm_num
  · exact le_rfl

/-- **Proposition A.11 (Item 1 — Rational choice):** -/
theorem prop_A11_1_isOptimal {n : ℕ} {A B C : Finset (Fin d → ℝ)}
    (hc : ContainsCopies n A B) (hfixC : ∀ i, hc.φ i • C = C) :
    OrbitMostGE (Equiv.Perm (Fin d)) Set.univ n (isOptimal B C) (isOptimal A C) :=
  theorem_A13_euDetermined_orbit_tendency hc hfixC isOptimal_euDetermined
    (fun X₁ X₂ u h => isOptimal_mono X₁ X₂ C u h)

/-! ### 2. Uniformly Random Optimal Choice (FracOptimal, Prop. A.11.2 & Lemma C.7) -/

/-- Set of expected-utility-maximizing lotteries in `C` under `u`. -/
noncomputable def argmaxSet (C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) : Finset (Fin d → ℝ) := by
  classical
  exact C.filter (fun c => ∀ c' ∈ C, dot c' u ≤ dot c u)

lemma argmaxSet_nonempty {C : Finset (Fin d → ℝ)} (hC : C.Nonempty) (u : Fin d → ℝ) :
    (argmaxSet C u).Nonempty := by
  classical
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image C (fun c => dot c u) hC
  exact ⟨c, Finset.mem_filter.mpr ⟨hc, hmax⟩⟩

/-- **Proposition A.11 (Item 2) — `FracOptimal`:**
Fraction of `argmax_{c ∈ C} cᵀ u` that lies in `X`. -/
noncomputable def fracOptimal (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ := by
  classical
  exact ((X ∩ argmaxSet C u).card : ℝ) / ((argmaxSet C u).card : ℝ)

/-- **Audit Catch #4 (`C.Nonempty` omitted in Prop. A.11 Item 2):**
When `C = ∅`, `argmaxSet ∅ u = ∅` so its cardinality is `0`, contradicting the paper's claim
that finiteness alone makes the denominator of `FracOptimal` nonzero. -/
theorem fracOptimal_empty_denom_zero (u : Fin d → ℝ) :
    (argmaxSet (∅ : Finset (Fin d → ℝ)) u).card = 0 := by
  classical
  simp [argmaxSet]

/-- **Lemma C.7 (`FracOptimal` monotonicity in `X`):** -/
theorem lemma_C7_fracOptimal_mono (X₁ X₂ C : Finset (Fin d → ℝ)) (u : Fin d → ℝ)
    (h : X₁ ⊆ X₂) :
    fracOptimal X₁ C u ≤ fracOptimal X₂ C u := by
  classical
  unfold fracOptimal
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right h)

lemma fracOptimal_perm (φ : Equiv.Perm (Fin d)) (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) :
    fracOptimal (φ • X) (φ • C) (φ • u) = fracOptimal X C u := by
  classical
  unfold fracOptimal
  have harg : argmaxSet (φ • C) (φ • u) = φ • argmaxSet C u := by
    ext y
    simp only [argmaxSet, Finset.mem_filter, mem_permSet]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hmax⟩
      refine ⟨c, ⟨hc, ?_⟩, rfl⟩
      intro c' hc'
      have := hmax (permVec φ c') ⟨c', hc', rfl⟩
      rwa [permVec_smul_eq, dot_permVec, dot_permVec] at this
    · rintro ⟨c, ⟨hc, hmax⟩, rfl⟩
      refine ⟨⟨c, hc, rfl⟩, ?_⟩
      rintro y' ⟨c', hc', rfl⟩
      rw [permVec_smul_eq, dot_permVec, dot_permVec]
      exact hmax c' hc'
  have hinter : (φ • X) ∩ (φ • argmaxSet C u) = φ • (X ∩ argmaxSet C u) := by
    ext y
    simp only [Finset.mem_inter, mem_permSet]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨c, hc, heq⟩⟩
      have hxc : x = c := permVec_injective φ heq.symm
      exact ⟨x, ⟨hx, hxc ▸ hc⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x, hc, rfl⟩⟩
  congr 1
  · exact_mod_cast (by rw [harg, hinter, permSet_card] : ((φ • X) ∩ argmaxSet (φ • C) (φ • u)).card = (X ∩ argmaxSet C u).card)
  · exact_mod_cast (by rw [harg, permSet_card] : (argmaxSet (φ • C) (φ • u)).card = (argmaxSet C u).card)

/-- **Proposition A.11 (Item 2 — `FracOptimal`):** -/
theorem prop_A11_2_fracOptimal {n : ℕ} {A B C : Finset (Fin d → ℝ)}
    (hc : ContainsCopies n A B) (hfixC : ∀ i, hc.φ i • C = C) :
    OrbitMostGE (Equiv.Perm (Fin d)) Set.univ n (fracOptimal B C) (fracOptimal A C) :=
  orbitMostGE_of_perm_invariant_mono hc hfixC
    (fun φ X u => (fracOptimal_perm φ X C u).symm)
    (fun X₁ X₂ u h => lemma_C7_fracOptimal_mono X₁ X₂ C u h)

/-! ### 3. Anti-Rational Choice (Definition A.3) -/

/-- **Definition A.3 (Anti-optimality indicator function):**
Returns `1` if some `x ∈ X` minimizes expected utility over `C`, else `0`. -/
noncomputable def antiOpt (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ := by
  classical
  exact if ∃ x ∈ X, ∀ c ∈ C, dot x u ≤ dot c u then 1 else 0

lemma antiOpt_eq_isOptimal_neg (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) :
    antiOpt X C u = isOptimal X C (-u) := by
  classical
  unfold antiOpt isOptimal
  congr 1
  simp only [eq_iff_iff]
  have hdot : ∀ a : Fin d → ℝ, dot a (-u) = -dot a u := by
    intro a; unfold dot; simp [Finset.sum_neg_distrib]
  constructor
  · rintro ⟨x, hx, hmin⟩
    exact ⟨x, hx, fun c hc => by rw [hdot, hdot]; exact neg_le_neg (hmin c hc)⟩
  · rintro ⟨x, hx, hmax⟩
    exact ⟨x, hx, fun c hc => by
      have := hmax c hc; rw [hdot, hdot] at this; linarith⟩

lemma antiOpt_euDetermined : EUDetermined (antiOpt (d := d)) := by
  classical
  refine ⟨fun mX mC => if ∃ vx ∈ mX, ∀ vc ∈ mC, vx ≤ vc then 1 else 0, ?_⟩
  intro X C u
  unfold antiOpt euMultiset
  congr 1
  simp only [eq_iff_iff, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨x, hx, hmin⟩
    exact ⟨dot x u, ⟨x, hx, rfl⟩, fun vc ⟨c, hc, hvc⟩ => hvc ▸ hmin c hc⟩
  · rintro ⟨vx, ⟨x, hx, rfl⟩, hmin⟩
    exact ⟨x, hx, fun c hc => hmin (dot c u) ⟨c, hc, rfl⟩⟩

lemma antiOpt_mono (X₁ X₂ C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) (h : X₁ ⊆ X₂) :
    antiOpt X₁ C u ≤ antiOpt X₂ C u := by
  rw [antiOpt_eq_isOptimal_neg, antiOpt_eq_isOptimal_neg]
  exact isOptimal_mono X₁ X₂ C (-u) h

/-- **Proposition A.11 (Item 3 — Anti-rational choice):** -/
theorem prop_A11_3_antiOpt {n : ℕ} {A B C : Finset (Fin d → ℝ)}
    (hc : ContainsCopies n A B) (hfixC : ∀ i, hc.φ i • C = C) :
    OrbitMostGE (Equiv.Perm (Fin d)) Set.univ n (antiOpt B C) (antiOpt A C) :=
  theorem_A13_euDetermined_orbit_tendency hc hfixC antiOpt_euDetermined
    (fun X₁ X₂ u h => antiOpt_mono X₁ X₂ C u h)

/-! ### 4. Boltzmann Rationality (Definition A.4) -/

/-- **Definition A.4 (Boltzmann rationality):**
For temperature `T > 0`, `Boltzmann_T(X | C, u) = (∑_{x ∈ X} exp(T⁻¹ xᵀ u)) / (∑_{c ∈ C} exp(T⁻¹ cᵀ u))`. -/
noncomputable def boltzmann (T : ℝ) (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ :=
  (∑ x ∈ X, Real.exp (T⁻¹ * dot x u)) / (∑ c ∈ C, Real.exp (T⁻¹ * dot c u))

lemma boltzmann_denom_pos {C : Finset (Fin d → ℝ)} (hC : C.Nonempty) (T : ℝ) (u : Fin d → ℝ) :
    0 < ∑ c ∈ C, Real.exp (T⁻¹ * dot c u) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hC

lemma boltzmann_euDetermined (T : ℝ) : EUDetermined (boltzmann (d := d) T) := by
  refine ⟨fun mX mC => (mX.map (fun v => Real.exp (T⁻¹ * v))).sum /
      (mC.map (fun v => Real.exp (T⁻¹ * v))).sum, ?_⟩
  intro X C u
  unfold boltzmann euMultiset
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

lemma boltzmann_mono (T : ℝ) (X₁ X₂ C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) (h : X₁ ⊆ X₂) :
    boltzmann T X₁ C u ≤ boltzmann T X₂ C u := by
  unfold boltzmann
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_of_lt (Real.exp_pos _))

/-- **Proposition A.11 (Item 4 — Boltzmann rationality):** -/
theorem prop_A11_4_boltzmann {n : ℕ} {A B C : Finset (Fin d → ℝ)} (T : ℝ)
    (hc : ContainsCopies n A B) (hfixC : ∀ i, hc.φ i • C = C) :
    OrbitMostGE (Equiv.Perm (Fin d)) Set.univ n (boltzmann T B C) (boltzmann T A C) :=
  theorem_A13_euDetermined_orbit_tendency hc hfixC (boltzmann_euDetermined T)
    (fun X₁ X₂ u h => boltzmann_mono T X₁ X₂ C u h)

/-! ### 5. Satisficing (Definition A.5) -/

/-- Set of lotteries in `C` meeting expected-utility threshold `t`. -/
noncomputable def satisficeSet (t : ℝ) (C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) :
    Finset (Fin d → ℝ) := by
  classical
  exact C.filter (fun c => t ≤ dot c u)

/-- **Definition A.5 (Satisficing):**
Fraction of threshold-exceeding lotteries in `C` that belong to `X` (evaluates to `0` when
the denominator is `0`, matching Lean's `x / 0 = 0`). -/
noncomputable def satisfice (t : ℝ) (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ := by
  classical
  exact ((X ∩ satisficeSet t C u).card : ℝ) / ((satisficeSet t C u).card : ℝ)

lemma satisfice_mono (t : ℝ) (X₁ X₂ C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) (h : X₁ ⊆ X₂) :
    satisfice t X₁ C u ≤ satisfice t X₂ C u := by
  classical
  unfold satisfice
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right h)

lemma satisfice_perm (t : ℝ) (φ : Equiv.Perm (Fin d)) (X C : Finset (Fin d → ℝ)) (u : Fin d → ℝ) :
    satisfice t (φ • X) (φ • C) (φ • u) = satisfice t X C u := by
  classical
  unfold satisfice
  have hsat : satisficeSet t (φ • C) (φ • u) = φ • satisficeSet t C u := by
    ext y
    simp only [satisficeSet, Finset.mem_filter, mem_permSet]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, ht⟩
      rw [permVec_smul_eq, dot_permVec] at ht
      exact ⟨c, ⟨hc, ht⟩, rfl⟩
    · rintro ⟨c, ⟨hc, ht⟩, rfl⟩
      refine ⟨⟨c, hc, rfl⟩, ?_⟩
      rwa [permVec_smul_eq, dot_permVec]
  have hinter : (φ • X) ∩ (φ • satisficeSet t C u) = φ • (X ∩ satisficeSet t C u) := by
    ext y
    simp only [Finset.mem_inter, mem_permSet]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨c, hc, heq⟩⟩
      have hxc : x = c := permVec_injective φ heq.symm
      exact ⟨x, ⟨hx, hxc ▸ hc⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x, hc, rfl⟩⟩
  congr 1
  · exact_mod_cast (by rw [hsat, hinter, permSet_card] : ((φ • X) ∩ satisficeSet t (φ • C) (φ • u)).card = (X ∩ satisficeSet t C u).card)
  · exact_mod_cast (by rw [hsat, permSet_card] : (satisficeSet t (φ • C) (φ • u)).card = (satisficeSet t C u).card)

/-- **Proposition A.11 (Item 6 — Satisficing):** -/
theorem prop_A11_6_satisfice {n : ℕ} {A B C : Finset (Fin d → ℝ)} (t : ℝ)
    (hc : ContainsCopies n A B) (hfixC : ∀ i, hc.φ i • C = C) :
    OrbitMostGE (Equiv.Perm (Fin d)) Set.univ n (satisfice t B C) (satisfice t A C) :=
  orbitMostGE_of_perm_invariant_mono hc hfixC
    (fun φ X u => (satisfice_perm t φ X C u).symm)
    (fun X₁ X₂ u h => satisfice_mono t X₁ X₂ C u h)

end PropositionA11Rationalities

end RetargetablePower
