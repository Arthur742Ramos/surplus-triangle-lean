module

public import SurplusTriangle.Basic

/-!
# Basic lemmas: tails, revenue, optimality, domination of off-support prices
-/

open Finset BigOperators

@[expose] public section

namespace SurplusTriangle

variable {n : ℕ}

/-! ### Tails -/

lemma tail_nonneg {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) : 0 ≤ tail x i :=
  sum_nonneg fun j _ => hx j

lemma tail_add (x y : Fin n → ℝ) (i : Fin n) : tail (x + y) i = tail x i + tail y i := by
  simp [tail, sum_add_distrib]

lemma tail_sub (x y : Fin n → ℝ) (i : Fin n) : tail (x - y) i = tail x i - tail y i := by
  simp [tail, sum_sub_distrib]

lemma tail_smul (c : ℝ) (x : Fin n → ℝ) (i : Fin n) : tail (c • x) i = c * tail x i := by
  simp [tail, mul_sum]

lemma tail_sum {L : Type*} (s : Finset L) (x : L → Fin n → ℝ) (i : Fin n) :
    tail (∑ l ∈ s, x l) i = ∑ l ∈ s, tail (x l) i := by
  simp only [tail, Finset.sum_apply]
  exact sum_comm

lemma tail_zero (i : Fin n) : tail (0 : Fin n → ℝ) i = 0 := by simp [tail]

lemma le_tail {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) : x i ≤ tail x i :=
  single_le_sum (f := x) (fun j _ => hx j) (mem_Ici.2 le_rfl)

lemma tail_le_total {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) : tail x i ≤ total x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hx j

/-- If `x` vanishes on `[i, s)`, then the tails at `i` and `s` agree. -/
lemma tail_eq_of_zero_between {x : Fin n → ℝ} {i s : Fin n} (his : i ≤ s)
    (hz : ∀ j, i ≤ j → j < s → x j = 0) : tail x i = tail x s := by
  unfold tail
  rw [← sum_filter_add_sum_filter_not (Ici i) (· < s)]
  have h1 : ∑ j ∈ (Ici i).filter (· < s), x j = 0 := sum_eq_zero fun j hj => by
    rw [mem_filter, mem_Ici] at hj; exact hz j hj.1 hj.2
  have h2 : (Ici i).filter (fun j => ¬ j < s) = Ici s := by
    ext j; simp only [mem_filter, mem_Ici, not_lt]
    exact ⟨fun h => h.2, fun h => ⟨his.trans h, h⟩⟩
  rw [h1, h2, zero_add]

lemma mem_supp_iff {x : Fin n → ℝ} {j : Fin n} : j ∈ supp x ↔ 0 < x j := by simp [supp]

lemma eq_zero_of_not_mem_supp {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) {j : Fin n}
    (h : j ∉ supp x) : x j = 0 :=
  le_antisymm (not_lt.1 fun h' => h (mem_supp_iff.2 h')) (hx j)

lemma tail_eq_zero_of_supp {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) {i : Fin n}
    (h : ∀ j ∈ supp x, j < i) : tail x i = 0 := by
  refine sum_eq_zero fun j hj => eq_zero_of_not_mem_supp hx fun hs => ?_
  exact absurd (h j hs) (not_lt.2 (mem_Ici.1 hj))

lemma total_nonneg {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) : 0 ≤ total x := sum_nonneg fun j _ => hx j

lemma eq_zero_of_total_eq_zero {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (h : total x = 0) : x = 0 := by
  funext j
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).1 h j (mem_univ j)

lemma total_pos_iff {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) : 0 < total x ↔ x ≠ 0 := by
  constructor
  · rintro h rfl; simp [total] at h
  · intro h
    rcases (total_nonneg hx).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (eq_zero_of_total_eq_zero hx h'.symm) h

lemma exists_mem_supp_of_ne_zero {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (h : x ≠ 0) :
    ∃ j, j ∈ supp x := by
  by_contra hc
  push Not at hc
  exact h (funext fun j => eq_zero_of_not_mem_supp hx (hc j))

/-! ### Revenue -/

variable (V : Valuations n)

lemma revenue_nonneg {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) : 0 ≤ revenue V x i :=
  mul_nonneg (V.pos i).le (tail_nonneg hx i)

lemma revenue_add (x y : Fin n → ℝ) (i : Fin n) :
    revenue V (x + y) i = revenue V x i + revenue V y i := by
  simp [revenue, tail_add, mul_add]

lemma revenue_sub (x y : Fin n → ℝ) (i : Fin n) :
    revenue V (x - y) i = revenue V x i - revenue V y i := by
  simp [revenue, tail_sub, mul_sub]

lemma revenue_smul (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    revenue V (c • x) i = c * revenue V x i := by
  simp only [revenue, tail_smul]; ring

lemma revenue_sum {L : Type*} (s : Finset L) (x : L → Fin n → ℝ) (i : Fin n) :
    revenue V (∑ l ∈ s, x l) i = ∑ l ∈ s, revenue V (x l) i := by
  simp [revenue, tail_sum, mul_sum]

lemma revenue_zero (i : Fin n) : revenue V 0 i = 0 := by simp [revenue, tail_zero]

/-- Optimality is invariant under positive rescaling: optimality for a positive-mass segment is
the same as optimality for its normalised posterior. -/
lemma isOptimal_smul_iff {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) (i : Fin n) :
    IsOptimal V (c • x) i ↔ IsOptimal V x i := by
  simp only [IsOptimal, revenue_smul]
  exact forall_congr' fun j => mul_le_mul_iff_of_pos_left hc

lemma isOptimal_zero (i : Fin n) : IsOptimal V 0 i := fun j => by simp [revenue_zero]

lemma exists_isOptimal [Nonempty (Fin n)] (x : Fin n → ℝ) : ∃ i, IsOptimal V x i := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (revenue V x) univ_nonempty
  exact ⟨i, fun j => hi j (mem_univ j)⟩

lemma revenue_le_monopolyProfit (x : Fin n → ℝ) (i : Fin n) :
    revenue V x i ≤ monopolyProfit V x :=
  le_ciSup (Set.finite_range _).bddAbove i

lemma IsOptimal.revenue_eq {x : Fin n → ℝ} {i : Fin n} (h : IsOptimal V x i) :
    revenue V x i = monopolyProfit V x :=
  haveI : Nonempty (Fin n) := ⟨i⟩
  le_antisymm (revenue_le_monopolyProfit V x i) (ciSup_le h)

lemma IsOptimal.revenue_eq_of_isOptimal {x : Fin n → ℝ} {i j : Fin n} (hi : IsOptimal V x i)
    (hj : IsOptimal V x j) : revenue V x i = revenue V x j :=
  le_antisymm (hj i) (hi j)

lemma Market.nonempty (μ : Market n) : Nonempty (Fin n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := μ.sum_eq_one
  simp [univ_eq_empty] at this

/-! ### Domination of prices off the support -/

/-- Any price index is weakly dominated by the next supported valuation (or has zero revenue). -/
lemma revenue_le_next_supported {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) :
    revenue V x i = 0 ∨ ∃ s ∈ supp x, i ≤ s ∧ revenue V x i ≤ revenue V x s ∧
      (i ∉ supp x → i < s ∧ revenue V x i < revenue V x s) := by
  set T := (supp x).filter (i ≤ ·) with hT
  rcases T.eq_empty_or_nonempty with he | hne
  · left
    have : tail x i = 0 := by
      refine sum_eq_zero fun j hj => eq_zero_of_not_mem_supp hx fun hs => ?_
      have : j ∈ T := mem_filter.2 ⟨hs, mem_Ici.1 hj⟩
      simp [he] at this
    simp [revenue, this]
  · right
    set s := T.min' hne
    have hsT : s ∈ T := T.min'_mem hne
    have hs : s ∈ supp x := (mem_filter.1 hsT).1
    have his : i ≤ s := (mem_filter.1 hsT).2
    have htail : tail x i = tail x s := by
      refine tail_eq_of_zero_between his fun j hij hjs => eq_zero_of_not_mem_supp hx fun hj => ?_
      exact absurd (T.min'_le j (mem_filter.2 ⟨hj, hij⟩)) (not_le.2 hjs)
    have hle : revenue V x i ≤ revenue V x s := by
      unfold revenue; rw [htail]
      exact mul_le_mul_of_nonneg_right (V.strictMono.monotone his) (tail_nonneg hx s)
    refine ⟨s, hs, his, hle, fun hi => ?_⟩
    have hlt : i < s := lt_of_le_of_ne his fun h => hi (h ▸ hs)
    refine ⟨hlt, ?_⟩
    unfold revenue; rw [htail]
    exact mul_lt_mul_of_pos_right (V.strictMono hlt)
      (lt_of_lt_of_le (mem_supp_iff.1 hs) (le_tail hx s))

/-- To check optimality it suffices to compare with supported prices (given nonnegativity). -/
lemma isOptimal_of_supp {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) {i : Fin n}
    (h : ∀ j ∈ supp x, revenue V x j ≤ revenue V x i) : IsOptimal V x i := by
  intro j
  rcases revenue_le_next_supported V hx j with h0 | ⟨s, hs, -, hle, -⟩
  · rw [h0]; exact revenue_nonneg V hx i
  · exact hle.trans (h s hs)

/-- An optimal price in a nonzero nonnegative market lies in its support (strict domination). -/
lemma IsOptimal.mem_supp {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (hne : x ≠ 0) {i : Fin n}
    (h : IsOptimal V x i) : i ∈ supp x := by
  by_contra hi
  rcases revenue_le_next_supported V hx i with h0 | ⟨s, -, -, -, hlt⟩
  · obtain ⟨j, hj⟩ := exists_mem_supp_of_ne_zero hx hne
    have hpos : 0 < revenue V x j :=
      mul_pos (V.pos j) (lt_of_lt_of_le (mem_supp_iff.1 hj) (le_tail hx j))
    linarith [h j]
  · linarith [(hlt hi).2, h s]

/-- Off-grid real prices are weakly dominated by some grid price, so restricting the seller to
grid prices is without loss of generality. -/
lemma revenueAt_le_exists {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) [Nonempty (Fin n)] (p : ℝ) :
    ∃ i, revenueAt V x p ≤ revenue V x i := by
  set T := univ.filter (fun j => p ≤ V.v j)
  rcases T.eq_empty_or_nonempty with he | hne
  · obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    refine ⟨i, ?_⟩
    have : revenueAt V x p = p * ∑ j ∈ T, x j := rfl
    rw [this, he, sum_empty, mul_zero]
    exact revenue_nonneg V hx i
  · set i := T.min' hne
    have hiT := T.min'_mem hne
    have hpi : p ≤ V.v i := (mem_filter.1 hiT).2
    have hTeq : T = Ici i := by
      ext j
      simp only [T, mem_filter, mem_univ, true_and, mem_Ici]
      constructor
      · intro hj; exact T.min'_le j (mem_filter.2 ⟨mem_univ _, hj⟩)
      · intro hj; exact hpi.trans (V.strictMono.monotone hj)
    refine ⟨i, ?_⟩
    simp only [revenueAt, revenue, tail]
    rw [show univ.filter (fun j => p ≤ V.v j) = T from rfl, hTeq]
    exact mul_le_mul_of_nonneg_right hpi (sum_nonneg fun j _ => hx j)

end SurplusTriangle

end
