module

public import SurplusTriangle.Sufficiency

/-!
# Arbitrary real prices

The main development restricts the seller to prices on the valuation grid. Here each label may
post an arbitrary real price `p`; a buyer of type `j` buys iff `p ≤ v j`, and optimality is
against *all* real prices. We show this changes nothing:

* an optimal real price in a positive-mass segment lies on the valuation grid
  (`eq_grid_of_isOptimalReal`);
* a grid price is optimal among real prices iff it is optimal among grid prices;
* hence the set of achievable (consumer surplus, producer surplus) pairs is the same
  (`achievableReal_iff`), and BBM's Theorem 1 holds verbatim for real prices
  (`achievableReal_iff_mem_triangle`).
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} {V : Valuations n} {μ : Market n}

/-- Weak optimality of the real price `p` in market `x`, against all real prices. -/
def IsOptimalReal (V : Valuations n) (x : Fin n → ℝ) (p : ℝ) : Prop :=
  ∀ q : ℝ, revenueAt V x q ≤ revenueAt V x p

/-- Consumer surplus in market `x` at the real price `p`. -/
def consumerSurplusAt (V : Valuations n) (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  ∑ j ∈ univ.filter (fun j => p ≤ V.v j), x j * (V.v j - p)

/-- `(u, π)` is achievable with a finite labelled segmentation and an optimal real price per
label (optimal against all real prices in every positive-mass segment). -/
def AchievableReal (V : Valuations n) (μ : Market n) (u π : ℝ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → ℝ),
    (∀ l, 0 < total (σ.mass l) → IsOptimalReal V (σ.mass l) (p l)) ∧
    ∑ l, consumerSurplusAt V (σ.mass l) (p l) = u ∧ ∑ l, revenueAt V (σ.mass l) (p l) = π

lemma filter_grid_eq_Ici (V : Valuations n) (i : Fin n) :
    univ.filter (fun j => V.v i ≤ V.v j) = Ici i := by
  ext j; simp [V.strictMono.le_iff_le]

lemma revenueAt_grid (x : Fin n → ℝ) (i : Fin n) : revenueAt V x (V.v i) = revenue V x i := by
  simp [revenueAt, revenue, tail, filter_grid_eq_Ici]

lemma consumerSurplusAt_grid (x : Fin n → ℝ) (i : Fin n) :
    consumerSurplusAt V x (V.v i) = consumerSurplus V x i := by
  simp [consumerSurplusAt, consumerSurplus, filter_grid_eq_Ici]

/-- A grid price is optimal against all real prices iff it is optimal against grid prices. -/
lemma isOptimalReal_grid_iff {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) :
    IsOptimalReal V x (V.v i) ↔ IsOptimal V x i := by
  have : Nonempty (Fin n) := ⟨i⟩
  constructor
  · intro h j; rw [← revenueAt_grid, ← revenueAt_grid]; exact h _
  · intro h q
    obtain ⟨k, hk⟩ := revenueAt_le_exists V hx q
    rw [revenueAt_grid]; exact hk.trans (h k)

/-- An optimal real price in a positive-mass segment lies on the valuation grid. -/
lemma eq_grid_of_isOptimalReal {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (hpos : 0 < total x)
    {p : ℝ} (h : IsOptimalReal V x p) : ∃ i, p = V.v i := by
  have hne : x ≠ 0 := (total_pos_iff hx).1 hpos
  obtain ⟨j, hj⟩ := exists_mem_supp_of_ne_zero hx hne
  -- the optimal revenue is strictly positive
  have hRpos : 0 < revenueAt V x p := by
    have h1 := h (V.v j)
    rw [revenueAt_grid] at h1
    exact lt_of_lt_of_le (mul_pos (V.pos j) (lt_of_lt_of_le (mem_supp_iff.1 hj) (le_tail hx j)))
      h1
  set T := univ.filter (fun j => p ≤ V.v j) with hT
  have hTne : T.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    simp [revenueAt, ← hT, hc] at hRpos
  set i := T.min' hTne
  have hiT := T.min'_mem hTne
  have hpi : p ≤ V.v i := (mem_filter.1 hiT).2
  have hTeq : T = Ici i := by
    ext k
    simp only [T, mem_filter, mem_univ, true_and, mem_Ici]
    exact ⟨fun hk => T.min'_le k (mem_filter.2 ⟨mem_univ _, hk⟩),
      fun hk => hpi.trans (V.strictMono.monotone hk)⟩
  have hR : revenueAt V x p = p * tail x i := by
    simp only [revenueAt, tail]; rw [← hT, hTeq]
  refine ⟨i, le_antisymm hpi (not_lt.1 fun hlt => ?_)⟩
  have htail : 0 < tail x i := by
    rcases (tail_nonneg hx i).lt_or_eq with h' | h'
    · exact h'
    · rw [hR, ← h', mul_zero] at hRpos; exact absurd hRpos (lt_irrefl 0)
  have h2 := h (V.v i)
  rw [revenueAt_grid, hR] at h2
  exact absurd h2 (not_le.2 (mul_lt_mul_of_pos_right hlt htail))

/-- Real prices achieve exactly the same surplus pairs as grid prices. -/
theorem achievableReal_iff (u π : ℝ) : AchievableReal V μ u π ↔ Achievable V μ u π := by
  have : Nonempty (Fin n) := μ.nonempty
  constructor
  · rintro ⟨L, _, σ, p, hopt, hu, hπ⟩
    -- pick a grid index for each label: the grid point equal to `p l` when there is one
    classical
    obtain ⟨i₀⟩ := this
    let q : L → Fin n := fun l => if h : ∃ i, p l = V.v i then h.choose else i₀
    have hzero : ∀ l, ¬ 0 < total (σ.mass l) → σ.mass l = 0 := fun l h =>
      eq_zero_of_total_eq_zero (σ.nonneg l)
        (le_antisymm (not_lt.1 h) (total_nonneg (σ.nonneg l)))
    have hq : ∀ l, 0 < total (σ.mass l) → p l = V.v (q l) := by
      intro l hl
      have hex := eq_grid_of_isOptimalReal (σ.nonneg l) hl (hopt l hl)
      simp only [q, dite_eq_left hex]
      exact hex.choose_spec
    refine ⟨L, inferInstance, σ, q, fun l hl => ?_, ?_, ?_⟩
    · have := hopt l hl
      rw [hq l hl] at this
      exact (isOptimalReal_grid_iff (σ.nonneg l) _).1 this
    · rw [← hu, Segmentation.consumerSurplus]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : 0 < total (σ.mass l)
      · rw [hq l hl, consumerSurplusAt_grid]
      · simp [hzero l hl, consumerSurplus, consumerSurplusAt]
    · rw [← hπ, Segmentation.producerSurplus]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : 0 < total (σ.mass l)
      · rw [hq l hl, revenueAt_grid]
      · simp [hzero l hl, revenue, revenueAt, tail]
  · rintro ⟨L, _, σ, p, hopt, hu, hπ⟩
    refine ⟨L, inferInstance, σ, fun l => V.v (p l), fun l hl => ?_, ?_, ?_⟩
    · exact (isOptimalReal_grid_iff (σ.nonneg l) _).2 (hopt l hl)
    · simp only [consumerSurplusAt_grid]; exact hu
    · simp only [revenueAt_grid]; exact hπ

/-- BBM (2015), Theorem 1, with arbitrary real prices. -/
theorem achievableReal_iff_mem_triangle (u π : ℝ) :
    AchievableReal V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ :=
  (achievableReal_iff u π).trans (achievable_iff_mem_triangle u π)

end SurplusTriangle

end
