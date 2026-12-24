import Mathlib

/-!
# Parametrically Retargetable Decision-Makers Tend To Seek Power — Core Theory

Formalization of the core orbit-level power-seeking and parametric retargetability theory from:
Alexander Matt Turner & Prasad Tadepalli,
*Parametrically Retargetable Decision-Makers Tend To Seek Power* (NeurIPS 2022, arXiv:2206.13477v2).

## Generalization & Audit Results in Slice 1
- **Arbitrary finite group actions:** Every core orbit and retargetability theorem is proved for an
  arbitrary finite group `G` acting on a parameter space `α`, with `S_d = Equiv.Perm (Fin d)`
  recovered as an immediate specialization.
- **Definitions 3.1–3.3, 3.5, Proposition 3.4, Theorem 3.6:** Orbits inside `Θ`, `≥_most^n`,
  simple retargetability, multiple retargetability, and the main orbit-tendency theorem.
- **Lemmas B.1, B.2, B.3:** Limited transitivity (with corrected proof), order inversion (as `iff`),
  and the `n / (n + 1)` weak orbital fraction bound + exact tie-boosted identity.
- **Audit Catch #1 (Lemma B.7):** Formal counterexample (`lemma_B7_false_as_stated`) showing that
  Lemma B.7 as stated in the paper is false due to the strict `<` guard in Item 1 allowing ties
  at `φᵢ • θ*`, together with the minimal exact repair (`lemma_B7_repaired`) using `≤`.
- **Audit Catch #2 (Lemma B.6):** Formalization of Lemma B.6, counterexample showing raw
  multiplication fails without nonnegativity (`lemma_B6_mul_counterexample`), and repaired
  nonnegative product closure (`lemma_B6_mul_nonneg`).
- **Lemmas B.9 & B.10:** Superset-of-copy containment (Definition B.8) and hiding an invariant
  argument.
-/

open scoped BigOperators

namespace RetargetablePower

section Orbits

variable (G : Type*) [Group G] [Fintype G]
variable {α : Type*} [MulAction G α] [DecidableEq α]

/-- Definition 3.1: The orbit of `θ` under `G` intersected with a subset `Θ ⊆ α`. -/
def orbitIn (Θ : Set α) [DecidablePred (· ∈ Θ)] (θ : α) : Finset α :=
  (Finset.univ.image (fun g : G => g • θ)).filter (· ∈ Θ)

@[simp]
lemma mem_orbitIn {Θ : Set α} [DecidablePred (· ∈ Θ)] {θ θ' : α} :
    θ' ∈ orbitIn G Θ θ ↔ (∃ g : G, g • θ = θ') ∧ θ' ∈ Θ := by
  simp [orbitIn]

lemma self_mem_orbitIn {Θ : Set α} [DecidablePred (· ∈ Θ)] {θ : α} (hθ : θ ∈ Θ) :
    θ ∈ orbitIn G Θ θ := by
  rw [mem_orbitIn]
  exact ⟨⟨1, one_smul G θ⟩, hθ⟩

lemma orbitIn_nonempty {Θ : Set α} [DecidablePred (· ∈ Θ)] {θ : α} (hθ : θ ∈ Θ) :
    (orbitIn G Θ θ).Nonempty :=
  ⟨θ, self_mem_orbitIn G hθ⟩

lemma orbitIn_card_pos {Θ : Set α} [DecidablePred (· ∈ Θ)] {θ : α} (hθ : θ ∈ Θ) :
    0 < (orbitIn G Θ θ).card :=
  Finset.card_pos.mpr (orbitIn_nonempty G hθ)

lemma smul_mem_orbitIn {Θ : Set α} [DecidablePred (· ∈ Θ)] {θ θ' : α} {g : G}
    (hθ' : θ' ∈ orbitIn G Θ θ) (hg : g • θ' ∈ Θ) :
    g • θ' ∈ orbitIn G Θ θ := by
  rw [mem_orbitIn] at hθ' ⊢
  rcases hθ' with ⟨⟨h, rfl⟩, _⟩
  exact ⟨⟨g * h, by rw [mul_smul]⟩, hg⟩

lemma orbitIn_eq_of_mem {Θ : Set α} [DecidablePred (· ∈ Θ)] {θ θ' : α}
    (h : θ' ∈ orbitIn G Θ θ) :
    orbitIn G Θ θ' = orbitIn G Θ θ := by
  rw [mem_orbitIn] at h
  rcases h with ⟨⟨g₀, rfl⟩, _⟩
  ext x
  simp only [mem_orbitIn, and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g * g₀, by rw [mul_smul]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g * g₀⁻¹, by rw [mul_smul, inv_smul_smul]⟩

lemma orbitIn_smul {Θ : Set α} [DecidablePred (· ∈ Θ)] {θ : α} {g : G}
    (hg : g • θ ∈ Θ) :
    orbitIn G Θ (g • θ) = orbitIn G Θ θ :=
  orbitIn_eq_of_mem G (mem_orbitIn G |>.mpr ⟨⟨g, rfl⟩, hg⟩)

/-- Elements of `Orbit|_Θ(θ)` where `f₁ > f₂`. -/
noncomputable def orbitGT (Θ : Set α) [DecidablePred (· ∈ Θ)]
    (f₁ f₂ : α → ℝ) (θ : α) : Finset α :=
  (orbitIn G Θ θ).filter (fun θ' => f₂ θ' < f₁ θ')

/-- Elements of `Orbit|_Θ(θ)` where `f₁ ≥ f₂`. -/
noncomputable def orbitGE (Θ : Set α) [DecidablePred (· ∈ Θ)]
    (f₁ f₂ : α → ℝ) (θ : α) : Finset α :=
  (orbitIn G Θ θ).filter (fun θ' => f₂ θ' ≤ f₁ θ')

/-- Elements of `Orbit|_Θ(θ)` where `f₁ = f₂`. -/
noncomputable def orbitEQ (Θ : Set α) [DecidablePred (· ∈ Θ)]
    (f₁ f₂ : α → ℝ) (θ : α) : Finset α :=
  (orbitIn G Θ θ).filter (fun θ' => f₁ θ' = f₂ θ')

@[simp]
lemma mem_orbitGT {Θ : Set α} [DecidablePred (· ∈ Θ)] {f₁ f₂ : α → ℝ} {θ θ' : α} :
    θ' ∈ orbitGT G Θ f₁ f₂ θ ↔ θ' ∈ orbitIn G Θ θ ∧ f₂ θ' < f₁ θ' := by
  classical
  simp [orbitGT]

@[simp]
lemma mem_orbitGE {Θ : Set α} [DecidablePred (· ∈ Θ)] {f₁ f₂ : α → ℝ} {θ θ' : α} :
    θ' ∈ orbitGE G Θ f₁ f₂ θ ↔ θ' ∈ orbitIn G Θ θ ∧ f₂ θ' ≤ f₁ θ' := by
  classical
  simp [orbitGE]

@[simp]
lemma mem_orbitEQ {Θ : Set α} [DecidablePred (· ∈ Θ)] {f₁ f₂ : α → ℝ} {θ θ' : α} :
    θ' ∈ orbitEQ G Θ f₁ f₂ θ ↔ θ' ∈ orbitIn G Θ θ ∧ f₁ θ' = f₂ θ' := by
  classical
  simp [orbitEQ]

lemma orbitGE_eq_union (Θ : Set α) [DecidablePred (· ∈ Θ)] (f₁ f₂ : α → ℝ) (θ : α) :
    orbitGE G Θ f₁ f₂ θ = orbitGT G Θ f₁ f₂ θ ∪ orbitEQ G Θ f₁ f₂ θ := by
  ext x
  simp only [mem_orbitGE, Finset.mem_union, mem_orbitGT, mem_orbitEQ]
  constructor
  · rintro ⟨hx, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, heq.symm⟩
  · rintro (⟨hx, hlt⟩ | ⟨hx, heq⟩)
    · exact ⟨hx, le_of_lt hlt⟩
    · exact ⟨hx, le_of_eq heq.symm⟩

lemma orbitGT_disjoint_orbitEQ (Θ : Set α) [DecidablePred (· ∈ Θ)] (f₁ f₂ : α → ℝ) (θ : α) :
    Disjoint (orbitGT G Θ f₁ f₂ θ) (orbitEQ G Θ f₁ f₂ θ) := by
  rw [Finset.disjoint_left]
  intro x hgt heq
  rw [mem_orbitGT] at hgt
  rw [mem_orbitEQ] at heq
  linarith

lemma orbitGE_card_eq (Θ : Set α) [DecidablePred (· ∈ Θ)] (f₁ f₂ : α → ℝ) (θ : α) :
    (orbitGE G Θ f₁ f₂ θ).card =
      (orbitGT G Θ f₁ f₂ θ).card + (orbitEQ G Θ f₁ f₂ θ).card := by
  rw [orbitGE_eq_union, Finset.card_union_of_disjoint (orbitGT_disjoint_orbitEQ G Θ f₁ f₂ θ)]

lemma orbitIn_eq_union_ge_lt (Θ : Set α) [DecidablePred (· ∈ Θ)] (f₁ f₂ : α → ℝ) (θ : α) :
    orbitIn G Θ θ = orbitGE G Θ f₁ f₂ θ ∪ orbitGT G Θ f₂ f₁ θ := by
  ext x
  simp only [Finset.mem_union, mem_orbitGE, mem_orbitGT]
  constructor
  · intro hx
    rcases le_or_gt (f₂ x) (f₁ x) with hle | hlt
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ⟨hx, hlt⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

lemma orbitGE_disjoint_orbitGT_rev (Θ : Set α) [DecidablePred (· ∈ Θ)] (f₁ f₂ : α → ℝ) (θ : α) :
    Disjoint (orbitGE G Θ f₁ f₂ θ) (orbitGT G Θ f₂ f₁ θ) := by
  rw [Finset.disjoint_left]
  intro x hge hlt
  rw [mem_orbitGE] at hge
  rw [mem_orbitGT] at hlt
  linarith

/-- Exact trichotomy partition of an orbit into `f₁ > f₂`, `f₁ = f₂`, and `f₂ > f₁`. -/
lemma orbitIn_card_partition (Θ : Set α) [DecidablePred (· ∈ Θ)] (f₁ f₂ : α → ℝ) (θ : α) :
    (orbitIn G Θ θ).card =
      (orbitGT G Θ f₁ f₂ θ).card + (orbitEQ G Θ f₁ f₂ θ).card + (orbitGT G Θ f₂ f₁ θ).card := by
  have h1 : (orbitIn G Θ θ).card = (orbitGE G Θ f₁ f₂ θ).card + (orbitGT G Θ f₂ f₁ θ).card := by
    rw [orbitIn_eq_union_ge_lt G Θ f₁ f₂ θ,
      Finset.card_union_of_disjoint (orbitGE_disjoint_orbitGT_rev G Θ f₁ f₂ θ)]
  rw [h1, orbitGE_card_eq]

/-- Definition 3.2: `f₁ ≥_most^n f₂` on `Θ` under group action `G`.
For every `θ ∈ Θ`, at least `n` times as many elements of `Orbit|_Θ(θ)` satisfy `f₁ > f₂`
as satisfy `f₁ < f₂`. -/
def OrbitMostGE (Θ : Set α) [DecidablePred (· ∈ Θ)] (n : ℕ) (f₁ f₂ : α → ℝ) : Prop :=
  ∀ θ ∈ Θ, (orbitGT G Θ f₁ f₂ θ).card ≥ n * (orbitGT G Θ f₂ f₁ θ).card

lemma orbitMostGE_refl (Θ : Set α) [DecidablePred (· ∈ Θ)] (n : ℕ) (f : α → ℝ) :
    OrbitMostGE G Θ n f f := by
  intro θ _
  have hempty : orbitGT G Θ f f θ = ∅ := by
    ext x
    simp
  simp [hempty]

lemma orbitMostGE_zero (Θ : Set α) [DecidablePred (· ∈ Θ)] (f₁ f₂ : α → ℝ) :
    OrbitMostGE G Θ 0 f₁ f₂ := by
  intro θ _
  simp

lemma orbitMostGE_mono_n {Θ : Set α} [DecidablePred (· ∈ Θ)] {m n : ℕ} {f₁ f₂ : α → ℝ}
    (hmn : m ≤ n) (h : OrbitMostGE G Θ n f₁ f₂) :
    OrbitMostGE G Θ m f₁ f₂ := by
  intro θ hθ
  exact le_trans (Nat.mul_le_mul_right _ hmn) (h θ hθ)

lemma orbitMostGE_of_pointwise_le {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ} {f₁ f₂ : α → ℝ}
    (hle : ∀ θ ∈ Θ, f₂ θ ≤ f₁ θ) :
    OrbitMostGE G Θ n f₁ f₂ := by
  intro θ _
  have hempty : orbitGT G Θ f₂ f₁ θ = ∅ := by
    ext x
    simp only [mem_orbitGT, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hx
    exact hle x (mem_orbitIn G |>.mp hx).2
  simp [hempty]

lemma orbitMostGE_comp_strictMono {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f₁ f₂ : α → ℝ} {h : ℝ → ℝ} (hh : StrictMono h)
    (hm : OrbitMostGE G Θ n f₁ f₂) :
    OrbitMostGE G Θ n (h ∘ f₁) (h ∘ f₂) := by
  intro θ hθ
  have h1 : orbitGT G Θ (h ∘ f₁) (h ∘ f₂) θ = orbitGT G Θ f₁ f₂ θ := by
    ext x
    simp [hh.lt_iff_lt]
  have h2 : orbitGT G Θ (h ∘ f₂) (h ∘ f₁) θ = orbitGT G Θ f₂ f₁ θ := by
    ext x
    simp [hh.lt_iff_lt]
  rw [h1, h2]
  exact hm θ hθ

lemma orbitMostGE_const_add {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f₁ f₂ : α → ℝ} (c : ℝ) (hm : OrbitMostGE G Θ n f₁ f₂) :
    OrbitMostGE G Θ n (fun θ => f₁ θ + c) (fun θ => f₂ θ + c) :=
  orbitMostGE_comp_strictMono G (h := fun x => x + c) (fun _ _ h => by linarith) hm

lemma orbitMostGE_const_mul_pos {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f₁ f₂ : α → ℝ} {c : ℝ} (hc : 0 < c) (hm : OrbitMostGE G Θ n f₁ f₂) :
    OrbitMostGE G Θ n (fun θ => c * f₁ θ) (fun θ => c * f₂ θ) :=
  orbitMostGE_comp_strictMono G (fun _ _ h => mul_lt_mul_of_pos_left h hc) hm

/-- **Lemma B.1 (Limited transitivity of `≥_most^n`)** (with corrected proof: the paper's proof
reverses the inequalities `f₀ ≥ f₁` and `f₂ ≥ f₃` in lines 1029–1034). -/
theorem lemma_B1_limited_transitivity {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f₀ f₁ f₂ f₃ : α → ℝ}
    (hm : OrbitMostGE G Θ n f₁ f₂)
    (h01 : ∀ θ ∈ Θ, f₁ θ ≤ f₀ θ)
    (h23 : ∀ θ ∈ Θ, f₃ θ ≤ f₂ θ) :
    OrbitMostGE G Θ n f₀ f₃ := by
  intro θ hθ
  have hsub1 : orbitGT G Θ f₁ f₂ θ ⊆ orbitGT G Θ f₀ f₃ θ := by
    intro x hx
    rw [mem_orbitGT] at hx ⊢
    have hxΘ : x ∈ Θ := (mem_orbitIn G |>.mp hx.1).2
    exact ⟨hx.1, lt_of_le_of_lt (h23 x hxΘ) (lt_of_lt_of_le hx.2 (h01 x hxΘ))⟩
  have hsub2 : orbitGT G Θ f₃ f₀ θ ⊆ orbitGT G Θ f₂ f₁ θ := by
    intro x hx
    rw [mem_orbitGT] at hx ⊢
    have hxΘ : x ∈ Θ := (mem_orbitIn G |>.mp hx.1).2
    exact ⟨hx.1, lt_of_le_of_lt (h01 x hxΘ) (lt_of_lt_of_le hx.2 (h23 x hxΘ))⟩
  calc
    (orbitGT G Θ f₀ f₃ θ).card
        ≥ (orbitGT G Θ f₁ f₂ θ).card := Finset.card_le_card hsub1
    _ ≥ n * (orbitGT G Θ f₂ f₁ θ).card := hm θ hθ
    _ ≥ n * (orbitGT G Θ f₃ f₀ θ).card := Nat.mul_le_mul_left n (Finset.card_le_card hsub2)

/-- **Lemma B.2 (Order inversion for `≥_most^n`)**, strengthened to an exact equivalence. -/
theorem lemma_B2_order_inversion (Θ : Set α) [DecidablePred (· ∈ Θ)] (n : ℕ)
    (f₁ f₂ : α → ℝ) :
    OrbitMostGE G Θ n f₁ f₂ ↔ OrbitMostGE G Θ n (fun θ => -f₂ θ) (fun θ => -f₁ θ) := by
  have h1 : ∀ θ, orbitGT G Θ (fun x => -f₂ x) (fun x => -f₁ x) θ = orbitGT G Θ f₁ f₂ θ := by
    intro θ; ext x; simp [neg_lt_neg_iff]
  have h2 : ∀ θ, orbitGT G Θ (fun x => -f₁ x) (fun x => -f₂ x) θ = orbitGT G Θ f₂ f₁ θ := by
    intro θ; ext x; simp [neg_lt_neg_iff]
  constructor <;> intro h θ hθ
  · rw [h1, h2]; exact h θ hθ
  · have := h θ hθ; rwa [h1, h2] at this

/-- Exact integer form of **Lemma B.3** with the explicit tie-boost term `|Orbit_{=}|`. -/
theorem lemma_B3_tie_boosted_nat {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f₁ f₂ : α → ℝ} (hm : OrbitMostGE G Θ n f₁ f₂) {θ : α} (hθ : θ ∈ Θ) :
    (n + 1) * (orbitGE G Θ f₁ f₂ θ).card ≥
      n * (orbitIn G Θ θ).card + (orbitEQ G Θ f₁ f₂ θ).card := by
  have hpart := orbitIn_card_partition G Θ f₁ f₂ θ
  have hge := orbitGE_card_eq G Θ f₁ f₂ θ
  have hmost := hm θ hθ
  nlinarith

/-- **Lemma B.3 (Orbital fraction agreeing on weak inequality)**:
If `f₁ ≥_most^n f₂`, then at least `n / (n + 1)` of every orbit satisfies `f₁ ≥ f₂`. -/
theorem lemma_B3_orbital_fraction {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f₁ f₂ : α → ℝ} (hm : OrbitMostGE G Θ n f₁ f₂) {θ : α} (hθ : θ ∈ Θ) :
    ((orbitGE G Θ f₁ f₂ θ).card : ℝ) / ((orbitIn G Θ θ).card : ℝ) ≥
      (n : ℝ) / ((n : ℝ) + 1) := by
  have hnat : n * (orbitIn G Θ θ).card ≤ (n + 1) * (orbitGE G Θ f₁ f₂ θ).card := by
    have := lemma_B3_tie_boosted_nat G hm hθ
    omega
  have hpos_orb : (0 : ℝ) < ((orbitIn G Θ θ).card : ℝ) := by
    exact_mod_cast orbitIn_card_pos G hθ
  have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [ge_iff_le, div_le_div_iff₀ hpos_n hpos_orb]
  have hreal : ((n * (orbitIn G Θ θ).card : ℕ) : ℝ) ≤
      (((n + 1) * (orbitGE G Θ f₁ f₂ θ).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

end Orbits

section Retargetability

variable (G : Type*) [Group G] [Fintype G]
variable {α : Type*} [MulAction G α] [DecidableEq α]

/-- **Definition 3.3 (Simply-retargetable function):**
There exists `φ ∈ G` such that whenever `fB θA < fA θA`, we have `fA (φ • θA) < fB (φ • θA)`. -/
def SimplyRetargetable (Θ : Set α) (fA fB : α → ℝ) : Prop :=
  ∃ φ : G, ∀ θA ∈ Θ, fB θA < fA θA → fA (φ • θA) < fB (φ • θA)

/-- **Definition 3.5 (Multiply retargetable function):**
For each `θ ∈ Θ`, there exist `φ : Fin n → G` such that for all `θA ∈ Orbit|_{Θ, A>B}(θ)`:
1. `∀ i, fA (φ i • θA) < fB (φ i • θA)` (retargetable via `n` permutations)
2. `∀ i, φ i • θA ∈ Θ` (parameter permutation allowed by `Θ`)
3. `∀ i ≠ j, ∀ θ' ∈ Orbit|_{Θ, A>B}(θ), φ i • θA ≠ φ j • θ'` (disjoint images). -/
def MultiplyRetargetable (Θ : Set α) [DecidablePred (· ∈ Θ)] (n : ℕ) (fA fB : α → ℝ) : Prop :=
  ∀ θ ∈ Θ, ∃ φ : Fin n → G,
    (∀ θA ∈ orbitGT G Θ fA fB θ, ∀ i : Fin n, fA (φ i • θA) < fB (φ i • θA)) ∧
    (∀ θA ∈ orbitGT G Θ fA fB θ, ∀ i : Fin n, φ i • θA ∈ Θ) ∧
    (∀ θA ∈ orbitGT G Θ fA fB θ, ∀ θ' ∈ orbitGT G Θ fA fB θ,
      ∀ i j : Fin n, i ≠ j → φ i • θA ≠ φ j • θ')

/-- **Theorem 3.6 (Multiply retargetable functions have orbit-level tendencies):**
If `f` is `n`-retargetable from `A` to `B` on `Θ`, then `fB ≥_most^n fA` on `Θ`. -/
theorem theorem_3_6_multiply_retargetable {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {fA fB : α → ℝ} (hret : MultiplyRetargetable G Θ n fA fB) :
    OrbitMostGE G Θ n fB fA := by
  intro θ hθ
  rcases hret θ hθ with ⟨φ, h1, h2, h3⟩
  let S := orbitGT G Θ fA fB θ
  let T := orbitGT G Θ fB fA θ
  -- Define the injective map Fin n × S → T sending (i, θA) ↦ φ i • θA
  let img : Fin n → Finset α := fun i => S.image (fun θA => φ i • θA)
  have hsub : Finset.univ.biUnion img ⊆ T := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hxi⟩
    rw [Finset.mem_image] at hxi
    rcases hxi with ⟨θA, hθA, rfl⟩
    rw [mem_orbitGT]
    have hθA_orb : θA ∈ orbitIn G Θ θ := (mem_orbitGT G |>.mp hθA).1
    exact ⟨smul_mem_orbitIn G hθA_orb (h2 θA hθA i), h1 θA hθA i⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) img := by
    intro i _ j _ hij
    change Disjoint (img i) (img j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_image] at hxi hxj
    rcases hxi with ⟨θA, hθA, rfl⟩
    rcases hxj with ⟨θ', hθ', heq⟩
    exact h3 θA hθA θ' hθ' i j hij heq.symm
  have hcard_img : ∀ i : Fin n, (img i).card = S.card := by
    intro i
    exact Finset.card_image_of_injective S (MulAction.injective (φ i))
  calc
    T.card ≥ (Finset.univ.biUnion img).card := Finset.card_le_card hsub
    _ = ∑ i : Fin n, (img i).card := Finset.card_biUnion hdisj
    _ = ∑ _i : Fin n, S.card := Finset.sum_congr rfl (fun i _ => hcard_img i)
    _ = n * S.card := by simp

/-- **Proposition 3.4 (Simply-retargetable functions have orbit-level tendencies):**
When `Θ` is `G`-invariant, simple retargetability implies `1`-retargetability and hence
`fB ≥_most^1 fA`. -/
theorem prop_3_4_simply_retargetable {Θ : Set α} [DecidablePred (· ∈ Θ)]
    {fA fB : α → ℝ}
    (hclosed : ∀ g : G, ∀ θ ∈ Θ, g • θ ∈ Θ)
    (hsimp : SimplyRetargetable G Θ fA fB) :
    OrbitMostGE G Θ 1 fB fA := by
  apply theorem_3_6_multiply_retargetable G
  rcases hsimp with ⟨φ, hφ⟩
  intro θ _
  refine ⟨fun _ => φ, ?_, ?_, ?_⟩
  · intro θA hθA _
    rw [mem_orbitGT] at hθA
    exact hφ θA (mem_orbitIn G |>.mp hθA.1).2 hθA.2
  · intro θA hθA _
    rw [mem_orbitGT] at hθA
    exact hclosed φ θA (mem_orbitIn G |>.mp hθA.1).2
  · intro _ _ _ _ i j hij
    exact absurd (Subsingleton.elim i j) hij

end Retargetability

section LemmaB7Audit

/-!
## Audit Catch #1: Lemma B.7 (Quantitative General Orbit Lemma)

In arXiv:2206.13477v2 (pp. 18–19), Lemma B.7 states Item 1 with a **strict inequality** guard:
  `f(B | θ*) < f(A | θ*) → ∀ i, f(A | θ*) ≤ f(Bᵢ^? | φᵢ • θ*)`.
However, Eq. (25) in the proof applies Item 1 at `φᵢ • θ*`, which is unjustified when
`f(A | φᵢ • θ*) = f(B | φᵢ • θ*)` (a tie). Below we:
1. Formalize the paper's exact stated hypotheses (`LemmaB7HypAsStated`),
2. Prove an explicit 2-element counterexample (`lemma_B7_false_as_stated`) on `S₂` with `n = 1`,
3. Prove the minimally repaired version (`lemma_B7_repaired`) strengthening Item 1's guard to `≤`.
-/

variable (G : Type*) [Group G] [Fintype G]
variable {α E : Type*} [MulAction G α] [DecidableEq α]

/-- Exact hypotheses of Lemma B.7 as stated in arXiv:2206.13477v2 (with strict `<` in Item 1). -/
def LemmaB7HypAsStated (Θ : Set α) [DecidablePred (· ∈ Θ)] (n : ℕ)
    (f : E → α → ℝ) (A B : E) : Prop :=
  ∀ θ ∈ Θ, ∃ (φ : Fin n → G) (Bi : Fin n → E),
    (∀ i, φ i * φ i = 1) ∧
    (∀ θs ∈ orbitIn G Θ θ, f B θs < f A θs → ∀ i, f A θs ≤ f (Bi i) (φ i • θs)) ∧
    (∀ θs ∈ orbitIn G Θ θ, f B θs < f A θs → ∀ i, φ i • θs ∈ Θ) ∧
    (∀ θs ∈ orbitIn G Θ θ, ∀ i, f (Bi i) θs ≤ f B θs) ∧
    (∀ θs ∈ orbitIn G Θ θ, f A θs < f B θs →
      ∀ i j, i ≠ j → f (Bi j) θs ≤ f (Bi j) (φ i • θs))

/-- **Audit Catch #1 (Counterexample to Lemma B.7 as stated):**
On `G = S₂ = Equiv.Perm (Fin 2)` acting on `Fin 2`, with `Θ = Set.univ` and `n = 1`,
there exists `f : Bool → Fin 2 → ℝ` satisfying all four hypotheses of Lemma B.7 as stated,
yet failing `f true ≥_most^1 f false`. -/
theorem lemma_B7_false_as_stated :
    ∃ (f : Bool → Fin 2 → ℝ),
      LemmaB7HypAsStated (Equiv.Perm (Fin 2)) Set.univ 1 f false true ∧
      ¬ OrbitMostGE (Equiv.Perm (Fin 2)) Set.univ 1 (f true) (f false) := by
  -- A = false, B = true; θ₀ = 0 (A wins: 1 > 0), θ₁ = 1 (tie: 1 = 1)
  let f : Bool → Fin 2 → ℝ := fun e x =>
    match e, x with
    | false, 0 => 1
    | true,  0 => 0
    | false, 1 => 1
    | true,  1 => 1
  refine ⟨f, ?_, ?_⟩
  · -- Verify all 4 conditions of LemmaB7HypAsStated
    intro θ _
    refine ⟨fun _ => Equiv.swap (0 : Fin 2) 1, fun _ => true, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact Equiv.swap_mul_self 0 1
    · intro θs _ hlt _
      fin_cases θs
      · -- θs = 0: f false 0 = 1 ≤ 1 = f true (swap 0 1 • 0) = f true 1
        simp [f]
      · -- θs = 1: f true 1 = 1 < 1 = f false 1 is false
        simp [f] at hlt
    · intro _ _ _ _; trivial
    · intro _ _ _; exact le_rfl
    · intro _ _ _ i j hij; exact absurd (Subsingleton.elim i j) hij
  · -- Show OrbitMostGE fails at θ = 0: |orbitGT B A 0| = 0 < 1 = 1 * |orbitGT A B 0|
    intro hmost
    have h0 := hmost (0 : Fin 2) trivial
    have hgt_BA : orbitGT (Equiv.Perm (Fin 2)) Set.univ (f true) (f false) 0 = ∅ := by
      ext x
      simp only [mem_orbitGT, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _
      fin_cases x <;> simp [f]
    have h0_mem : (0 : Fin 2) ∈ orbitGT (Equiv.Perm (Fin 2)) Set.univ (f false) (f true) 0 := by
      rw [mem_orbitGT]
      exact ⟨self_mem_orbitIn (Equiv.Perm (Fin 2)) trivial, by simp [f]⟩
    have hpos : 0 < (orbitGT (Equiv.Perm (Fin 2)) Set.univ (f false) (f true) 0).card :=
      Finset.card_pos.mpr ⟨0, h0_mem⟩
    rw [hgt_BA, Finset.card_empty, one_mul] at h0
    omega

/-- **Repaired Lemma B.7 (Quantitative General Orbit Lemma):**
Strengthening Item 1's guard from `f B θ* < f A θ*` to `f B θ* ≤ f A θ*` (so it also applies at
ties) is the minimal exact repair. It yields `MultiplyRetargetable` and hence `OrbitMostGE`. -/
theorem lemma_B7_repaired {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {f : E → α → ℝ} {A B : E}
    (hhyp : ∀ θ ∈ Θ, ∃ (φ : Fin n → G) (Bi : Fin n → E),
      (∀ i, φ i * φ i = 1) ∧
      (∀ θs ∈ orbitIn G Θ θ, f B θs ≤ f A θs → ∀ i, f A θs ≤ f (Bi i) (φ i • θs)) ∧
      (∀ θs ∈ orbitIn G Θ θ, f B θs < f A θs → ∀ i, φ i • θs ∈ Θ) ∧
      (∀ θs ∈ orbitIn G Θ θ, ∀ i, f (Bi i) θs ≤ f B θs) ∧
      (∀ θs ∈ orbitIn G Θ θ, f A θs < f B θs →
        ∀ i j, i ≠ j → f (Bi j) θs ≤ f (Bi j) (φ i • θs))) :
    OrbitMostGE G Θ n (f B) (f A) := by
  apply theorem_3_6_multiply_retargetable G
  intro θ hθ
  rcases hhyp θ hθ with ⟨φ, Bi, hinv, h1, h2, h3, h4⟩
  have hinv_smul : ∀ (i : Fin n) (x : α), φ i • (φ i • x) = x := by
    intro i x
    rw [← mul_smul, hinv i, one_smul]
  -- First prove Item 1 of MultiplyRetargetable: φ i • θA ∈ Orbit_{B > A}
  have hret1 : ∀ θA ∈ orbitGT G Θ (f A) (f B) θ, ∀ i : Fin n,
      f A (φ i • θA) < f B (φ i • θA) := by
    intro θA hθA i
    rw [mem_orbitGT] at hθA
    by_contra hnot
    push Not at hnot
    have hφ_in : φ i • θA ∈ orbitIn G Θ θ :=
      smul_mem_orbitIn G hθA.1 (h2 θA hθA.1 hθA.2 i)
    -- Apply repaired Item 1 at φ i • θA (where f B ≤ f A holds!)
    have step1 : f A (φ i • θA) ≤ f (Bi i) (φ i • (φ i • θA)) := h1 (φ i • θA) hφ_in hnot i
    rw [hinv_smul] at step1
    have step2 : f (Bi i) θA ≤ f B θA := h3 θA hθA.1 i
    have step3 : f B θA < f A θA := hθA.2
    have step4 : f A θA ≤ f (Bi i) (φ i • θA) := h1 θA hθA.1 (le_of_lt hθA.2) i
    have step5 : f (Bi i) (φ i • θA) ≤ f B (φ i • θA) := h3 (φ i • θA) hφ_in i
    linarith
  refine ⟨φ, hret1, ?_, ?_⟩
  · -- Item 2 of MultiplyRetargetable
    intro θA hθA i
    rw [mem_orbitGT] at hθA
    exact h2 θA hθA.1 hθA.2 i
  · -- Item 3 of MultiplyRetargetable (Disjointness)
    intro θ' hθ' θ'' hθ'' i j hij heq
    have hθ'_orb : θ' ∈ orbitIn G Θ θ := (mem_orbitGT G |>.mp hθ').1
    have hθ'_lt : f B θ' < f A θ' := (mem_orbitGT G |>.mp hθ').2
    have hθ''_orb : θ'' ∈ orbitIn G Θ θ := (mem_orbitGT G |>.mp hθ'').1
    have hθ''_lt : f B θ'' < f A θ'' := (mem_orbitGT G |>.mp hθ'').2
    have hφi_orb : φ i • θ' ∈ orbitIn G Θ θ :=
      smul_mem_orbitIn G hθ'_orb (h2 θ' hθ'_orb hθ'_lt i)
    have hφj_orb : φ j • θ'' ∈ orbitIn G Θ θ :=
      smul_mem_orbitIn G hθ''_orb (h2 θ'' hθ''_orb hθ''_lt j)
    have hφi_gt : f A (φ i • θ') < f B (φ i • θ') := hret1 θ' hθ' i
    have hφj_gt : f A (φ j • θ'') < f B (φ j • θ'') := hret1 θ'' hθ'' j
    -- Chain (30)–(39)
    have c30 : f A θ'' ≤ f (Bi j) (φ j • θ'') := h1 θ'' hθ''_orb (le_of_lt hθ''_lt) j
    have c31 : f (Bi j) (φ j • θ'') = f (Bi j) (φ i • θ') := by rw [heq]
    have c32 : f (Bi j) (φ i • θ') ≤ f (Bi j) θ' := by
      have := h4 (φ i • θ') hφi_orb hφi_gt i j hij
      rwa [hinv_smul] at this
    have c33 : f (Bi j) θ' ≤ f B θ' := h3 θ' hθ'_orb j
    have c35 : f A θ' ≤ f (Bi i) (φ i • θ') := h1 θ' hθ'_orb (le_of_lt hθ'_lt) i
    have c36 : f (Bi i) (φ i • θ') = f (Bi i) (φ j • θ'') := by rw [heq]
    have c37 : f (Bi i) (φ j • θ'') ≤ f (Bi i) θ'' := by
      have := h4 (φ j • θ'') hφj_orb hφj_gt j i hij.symm
      rwa [hinv_smul] at this
    have c38 : f (Bi i) θ'' ≤ f B θ'' := h3 θ'' hθ''_orb i
    linarith

end LemmaB7Audit

section JointActionAndSupersetCopies

variable (G : Type*) [Group G]
variable {α E : Type*} [MulAction G α] [MulAction G E]

/-- **Definition B.4 (Increasing under joint permutation/action by `P ⊆ G`):** -/
def JointActionIncreasing (P : Set G) (f : E → α → ℝ) : Prop :=
  ∀ φ ∈ P, ∀ X θ, f X θ ≤ f (φ • X) (φ • θ)

/-- **Definition B.4 (Invariant under joint permutation/action by `P ⊆ G`):** -/
def JointActionInvariant (P : Set G) (f : E → α → ℝ) : Prop :=
  ∀ φ ∈ P, ∀ X θ, f X θ = f (φ • X) (φ • θ)

lemma jointActionInvariant_imp_increasing {P : Set G} {f : E → α → ℝ}
    (h : JointActionInvariant G P f) : JointActionIncreasing G P f :=
  fun φ hφ X θ => le_of_eq (h φ hφ X θ)

/-- **Lemma B.6 (Closure under componentwise monotonically increasing functions):** -/
theorem lemma_B6_closure_increasing [Preorder E] {P : Set G} {k : ℕ}
    {fs : Fin k → E → α → ℝ}
    {g : (Fin k → ℝ) → ℝ}
    (hinc : ∀ i, JointActionIncreasing G P (fs i))
    (hmono : ∀ i, ∀ X₁ X₂ θ, X₁ ≤ X₂ → fs i X₁ θ ≤ fs i X₂ θ)
    (hg : Monotone g) :
    JointActionIncreasing G P (fun X θ => g (fun i => fs i X θ)) ∧
    (∀ X₁ X₂ θ, X₁ ≤ X₂ → g (fun i => fs i X₁ θ) ≤ g (fun i => fs i X₂ θ)) := by
  constructor
  · intro φ hφ X θ
    exact hg (fun i => hinc i φ hφ X θ)
  · intro X₁ X₂ θ hX
    exact hg (fun i => hmono i X₁ X₂ θ hX)

/-- **Audit Catch #2 (Counterexample to Lemma B.6 Remark on multiplication):**
The remark after Lemma B.6 claims `g` can multiply two increasing functions `f₁, f₂`.
Without nonnegativity, `(x, y) ↦ x * y` is NOT monotone on `ℝ × ℝ`: multiplying two
order-preserving functions fails to be order-preserving. -/
theorem lemma_B6_mul_counterexample :
    ∃ (f₁ f₂ : Fin 2 → ℝ),
      Monotone f₁ ∧ Monotone f₂ ∧ ¬ Monotone (fun x => f₁ x * f₂ x) := by
  let f : Fin 2 → ℝ := fun x => if x = 0 then -2 else -1
  have hm : Monotone f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine ⟨f, f, hm, hm, ?_⟩
  intro hprod
  have hle := hprod (show (0 : Fin 2) ≤ 1 by decide)
  norm_num [f] at hle

/-- **Repaired Lemma B.6 Remark (Nonnegative product closure):**
When `f₁, f₂ ≥ 0`, their pointwise product preserves both joint-action-increasing and
order-preservation. -/
theorem lemma_B6_mul_nonneg [Preorder E] {P : Set G} {f₁ f₂ : E → α → ℝ}
    (hinc₁ : JointActionIncreasing G P f₁) (hinc₂ : JointActionIncreasing G P f₂)
    (hmono₁ : ∀ X₁ X₂ θ, X₁ ≤ X₂ → f₁ X₁ θ ≤ f₁ X₂ θ)
    (hmono₂ : ∀ X₁ X₂ θ, X₁ ≤ X₂ → f₂ X₁ θ ≤ f₂ X₂ θ)
    (hnn₁ : ∀ X θ, 0 ≤ f₁ X θ) (hnn₂ : ∀ X θ, 0 ≤ f₂ X θ) :
    JointActionIncreasing G P (fun X θ => f₁ X θ * f₂ X θ) ∧
    (∀ X₁ X₂ θ, X₁ ≤ X₂ → f₁ X₁ θ * f₂ X₁ θ ≤ f₁ X₂ θ * f₂ X₂ θ) := by
  constructor
  · intro φ hφ X θ
    exact mul_le_mul (hinc₁ φ hφ X θ) (hinc₂ φ hφ X θ) (hnn₂ X θ) (hnn₁ (φ • X) (φ • θ))
  · intro X₁ X₂ θ hX
    exact mul_le_mul (hmono₁ X₁ X₂ θ hX) (hmono₂ X₁ X₂ θ hX) (hnn₂ X₁ θ) (hnn₁ X₂ θ)

/-- **Definition B.8 (Superset-of-copy containment)** generalized to any poset `E` with a
`G`-action: `B` contains `n` superset-copies `Bi` of `A` via involutions `φ : Fin n → G`. -/
structure SupersetCopies [Preorder E] (n : ℕ) (A B : E) where
  φ : Fin n → G
  Bi : Fin n → E
  inv : ∀ i, φ i * φ i = 1
  copy_le : ∀ i, φ i • A ≤ Bi i
  sub_B : ∀ i, Bi i ≤ B
  fix_other : ∀ i j, i ≠ j → φ i • Bi j = Bi j

/-- **Lemma B.9 (Looser sufficient conditions for orbit-level incentives):**
Proved via `lemma_B7_repaired`. Notice that because `f` is joint-action-increasing for *all*
`θ ∈ Θ`, the repaired `≤` guard of Lemma B.7 is automatically satisfied. -/
theorem lemma_B9_superset_copies [Fintype G] [DecidableEq α] [Preorder E] {Θ : Set α} [DecidablePred (· ∈ Θ)] {n : ℕ}
    {A B : E} {f : E → α → ℝ}
    (hclosed : ∀ g : G, ∀ θ ∈ Θ, g • θ ∈ Θ)
    (hsup : SupersetCopies G n A B)
    (hinc : JointActionIncreasing G (Set.range hsup.φ) f)
    (hmono : ∀ X₁ X₂ θ, X₁ ≤ X₂ → f X₁ θ ≤ f X₂ θ) :
    OrbitMostGE G Θ n (f B) (f A) := by
  apply lemma_B7_repaired G
  intro θ _
  refine ⟨hsup.φ, hsup.Bi, hsup.inv, ?_, ?_, ?_, ?_⟩
  · -- Item 1 (even unconditionally!)
    intro θs _ _ i
    calc
      f A θs ≤ f (hsup.φ i • A) (hsup.φ i • θs) := hinc (hsup.φ i) ⟨i, rfl⟩ A θs
      _ ≤ f (hsup.Bi i) (hsup.φ i • θs) := hmono _ _ _ (hsup.copy_le i)
  · -- Item 2
    intro θs hθs _ i
    exact hclosed (hsup.φ i) θs (mem_orbitIn G |>.mp hθs).2
  · -- Item 3
    intro θs _ i
    exact hmono _ _ _ (hsup.sub_B i)
  · -- Item 4
    intro θs _ _ i j hij
    have hstep := hinc (hsup.φ i) ⟨i, rfl⟩ (hsup.Bi j) θs
    rwa [hsup.fix_other i j hij] at hstep

/-- **Lemma B.10 (Hiding an invariant argument):**
If `C` is fixed by `P ⊆ G` and `h` is joint-action-increasing (or invariant) in `(X, C, θ)`,
then `X, θ ↦ h X C θ` is joint-action-increasing (or invariant) in `(X, θ)`. -/
theorem lemma_B10_hiding_invariant_arg {E₂ : Type*} [MulAction G E₂]
    {P : Set G} {C : E₂} {h : E → E₂ → α → ℝ}
    (hfix : ∀ φ ∈ P, φ • C = C)
    (hinc : ∀ φ ∈ P, ∀ X θ, h X C θ ≤ h (φ • X) (φ • C) (φ • θ)) :
    JointActionIncreasing G P (fun X θ => h X C θ) := by
  intro φ hφ X θ
  have := hinc φ hφ X θ
  rwa [hfix φ hφ] at this

theorem lemma_B10_hiding_invariant_arg_eq {E₂ : Type*} [MulAction G E₂]
    {P : Set G} {C : E₂} {h : E → E₂ → α → ℝ}
    (hfix : ∀ φ ∈ P, φ • C = C)
    (hinv : ∀ φ ∈ P, ∀ X θ, h X C θ = h (φ • X) (φ • C) (φ • θ)) :
    JointActionInvariant G P (fun X θ => h X C θ) := by
  intro φ hφ X θ
  have := hinv φ hφ X θ
  rwa [hfix φ hφ] at this

end JointActionAndSupersetCopies

section SymmetricGroupAction

/-!
## Specialization to `S_d = Equiv.Perm (Fin d)` on Utility Vectors `Fin d → ℝ`

Row-permutation action `(φ • u) i = u (φ⁻¹ i)` (matching Definition A.2's permutation matrix
`(P_φ)_{ij} = 1` iff `i = φ(j)`, so `(P_φ u)_i = u_{φ⁻¹(i)}`), and orthogonality of `P_φ`
(`(P_φ x)ᵀ (P_φ u) = xᵀ u`).
-/

/-- Standard dot product on `Fin d → ℝ`. -/
def dot {d : ℕ} (x u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * u i

/-- Row-representation permutation action of `S_d` on `Fin d → ℝ`: `(φ • u) i = u (φ⁻¹ i)`. -/
def permVec {d : ℕ} (φ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => u (φ⁻¹ i)

lemma permVec_one {d : ℕ} (u : Fin d → ℝ) : permVec (1 : Equiv.Perm (Fin d)) u = u := by
  ext i; simp [permVec]

lemma permVec_mul {d : ℕ} (φ ψ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    permVec (φ * ψ) u = permVec φ (permVec ψ u) := by
  ext i; simp [permVec, mul_inv_rev]

/-- Orthogonality of permutation matrices: `(P_φ x)ᵀ (P_φ u) = xᵀ u`. -/
theorem dot_permVec {d : ℕ} (φ : Equiv.Perm (Fin d)) (x u : Fin d → ℝ) :
    dot (permVec φ x) (permVec φ u) = dot x u := by
  unfold dot permVec
  exact Fintype.sum_equiv φ⁻¹ (fun i => x (φ⁻¹ i) * u (φ⁻¹ i)) (fun j => x j * u j) (fun _ => rfl)

lemma permVec_injective {d : ℕ} (φ : Equiv.Perm (Fin d)) :
    Function.Injective (permVec φ) := by
  intro u v huv
  ext i
  have := congr_fun huv (φ i)
  simpa [permVec] using this

end SymmetricGroupAction

end RetargetablePower
