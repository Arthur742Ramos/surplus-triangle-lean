module

public import SurplusTriangle.Necessary
public import SurplusTriangle.Decomposition

/-!
# Sufficiency and the full characterisation (BBM 2015, Theorem 1)

* Corner `(0, w*)`: full revelation (each type is its own segment, priced at its valuation).
* Corners `(0, π*)` and `(w* - π*, π*)`: decompose the prior by greedy support peeling
  (`exists_decomposition`) with a prior-optimal reference price `i₀`; in every extracted
  submarket price at the maximum (resp. minimum) of its support. Each such price is optimal, and so
  is `i₀`, hence total profit is `∑ revenue(x_l, i₀) = π*`. Pricing at the maximum leaves no
  consumer surplus; pricing at the minimum serves every buyer, so total surplus is `w*`.
* Convex combinations of achievable pairs are achievable (disjoint union of scaled labels), and
  every point of the triangle is a convex combination of the three corners.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} {V : Valuations n} {μ : Market n}

/-! ### Scaling lemmas -/

lemma consumerSurplus_smul (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    consumerSurplus V (c • x) i = c * consumerSurplus V x i := by
  simp only [consumerSurplus, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma total_smul (c : ℝ) (x : Fin n → ℝ) : total (c • x) = c * total x := by
  simp [total, mul_sum]

lemma optimal_smul {c : ℝ} (hc : 0 ≤ c) {x : Fin n → ℝ} {i : Fin n}
    (h : 0 < total x → IsOptimal V x i) (hpos : 0 < total (c • x)) : IsOptimal V (c • x) i := by
  rw [total_smul] at hpos
  have hc' : 0 < c := lt_of_le_of_ne hc fun h0 => by rw [← h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  exact (isOptimal_smul_iff V hc' x i).2 (h (pos_of_mul_pos_right hpos hc))

/-! ### Convex combinations -/

/-- Mixing three achievable pairs with weights `a, b, c` (a convex combination). -/
theorem achievable_mix3 {a b c u₁ u₂ u₃ π₁ π₂ π₃ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) (h₁ : Achievable V μ u₁ π₁) (h₂ : Achievable V μ u₂ π₂)
    (h₃ : Achievable V μ u₃ π₃) :
    Achievable V μ (a * u₁ + b * u₂ + c * u₃) (a * π₁ + b * π₂ + c * π₃) := by
  obtain ⟨L₁, _, σ₁, p₁, ho₁, rfl, rfl⟩ := h₁
  obtain ⟨L₂, _, σ₂, p₂, ho₂, rfl, rfl⟩ := h₂
  obtain ⟨L₃, _, σ₃, p₃, ho₃, rfl, rfl⟩ := h₃
  let σ : Segmentation μ (L₁ ⊕ L₂ ⊕ L₃) :=
    { mass := Sum.elim (fun l => a • σ₁.mass l) (Sum.elim (fun l => b • σ₂.mass l)
        (fun l => c • σ₃.mass l))
      nonneg := by
        rintro (l | l | l) j
        · exact mul_nonneg ha (σ₁.nonneg l j)
        · exact mul_nonneg hb (σ₂.nonneg l j)
        · exact mul_nonneg hc (σ₃.nonneg l j)
      marginal := by
        intro j
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
          ← mul_sum, σ₁.marginal, σ₂.marginal, σ₃.marginal]
        linear_combination (μ.mass j) * habc }
  let p : L₁ ⊕ L₂ ⊕ L₃ → Fin n := Sum.elim p₁ (Sum.elim p₂ p₃)
  refine ⟨L₁ ⊕ L₂ ⊕ L₃, inferInstance, σ, p, ?_, ?_, ?_⟩
  · rintro (l | l | l) hpos
    · exact optimal_smul ha (ho₁ l) hpos
    · exact optimal_smul hb (ho₂ l) hpos
    · exact optimal_smul hc (ho₃ l) hpos
  · simp only [Segmentation.consumerSurplus, Fintype.sum_sum_type, σ, p, Sum.elim_inl,
      Sum.elim_inr, consumerSurplus_smul, ← mul_sum]
    ring
  · simp only [Segmentation.producerSurplus, Fintype.sum_sum_type, σ, p, Sum.elim_inl,
      Sum.elim_inr, revenue_smul, ← mul_sum]
    ring

/-! ### Corner `(0, w*)`: full revelation -/

/-- Full revelation: one segment per valuation type, priced at that valuation. -/
def fullRevelation (μ : Market n) : Segmentation μ (Fin n) where
  mass l := Pi.single l (μ.mass l)
  nonneg l j := by
    by_cases h : j = l
    · subst h; simpa using μ.nonneg j
    · simp [h]
  marginal j := by simp [Pi.single_apply]

theorem achievable_fullRevelation : Achievable V μ 0 (efficientSurplus V μ.mass) := by
  refine ⟨Fin n, inferInstance, fullRevelation μ, id, ?_, ?_, ?_⟩
  · intro l _ k
    simp only [revenue, fullRevelation, tail_single, id]
    by_cases hk : k ≤ l
    · rw [ite_eq_left hk, ite_eq_left le_rfl]
      exact mul_le_mul_of_nonneg_right (V.strictMono.monotone hk) (μ.nonneg l)
    · rw [ite_eq_right hk, ite_eq_left le_rfl, mul_zero]
      exact mul_nonneg (V.pos l).le (μ.nonneg l)
  · refine sum_eq_zero fun l _ => sum_eq_zero fun j _ => ?_
    by_cases h : j = l
    · subst h; simp
    · simp [fullRevelation, h]
  · simp only [Segmentation.producerSurplus, revenue, fullRevelation, tail_single, le_refl,
      ite_true, id, efficientSurplus]
    exact sum_congr rfl fun l _ => mul_comm _ _

/-! ### Corners `(0, π*)` and `(w* - π*, π*)`: greedy decomposition -/

section Decomposed

variable {m : ℕ} {x : Fin m → Fin n → ℝ} {i₀ : Fin n}

/-- The segmentation given by a decomposition of the prior. -/
def decompSeg (μ : Market n) (x : Fin m → Fin n → ℝ) (hx : ∀ l, GoodSegment V i₀ (x l))
    (hsum : ∑ l, x l = μ.mass) : Segmentation μ (Fin m) where
  mass := x
  nonneg l := (hx l).nonneg
  marginal j := by rw [← hsum]; simp [Finset.sum_apply]

/-- Lowest supported price of a segment (`i₀` if the segment is empty). -/
def lowPrice (i₀ : Fin n) (y : Fin n → ℝ) : Fin n :=
  if h : (supp y).Nonempty then (supp y).min' h else i₀

/-- Highest supported price of a segment (`i₀` if the segment is empty). -/
def highPrice (i₀ : Fin n) (y : Fin n → ℝ) : Fin n :=
  if h : (supp y).Nonempty then (supp y).max' h else i₀

lemma GoodSegment.optimal_of_mem {y : Fin n → ℝ} (hy : GoodSegment V i₀ y) {p : Fin n}
    (hp : (supp y).Nonempty → p ∈ supp y) (hpos : 0 < total y) : IsOptimal V y p := by
  have hne : y ≠ 0 := (total_pos_iff hy.nonneg).1 hpos
  exact hy.supp_optimal p (hp ⟨_, (hy.ref_optimal.mem_supp V hy.nonneg hne)⟩)

lemma lowPrice_mem {y : Fin n → ℝ} (h : (supp y).Nonempty) : lowPrice i₀ y ∈ supp y := by
  rw [lowPrice, dite_eq_left h]; exact min'_mem _ _

lemma highPrice_mem {y : Fin n → ℝ} (h : (supp y).Nonempty) : highPrice i₀ y ∈ supp y := by
  rw [highPrice, dite_eq_left h]; exact max'_mem _ _

/-- In a good segment, any optimal price earns the same revenue as `i₀`. -/
lemma GoodSegment.revenue_eq {y : Fin n → ℝ} (hy : GoodSegment V i₀ y) {p : Fin n}
    (hp : (supp y).Nonempty → p ∈ supp y) : revenue V y p = revenue V y i₀ := by
  rcases (total_nonneg hy.nonneg).lt_or_eq with h | h
  · exact (hy.optimal_of_mem hp h).revenue_eq_of_isOptimal V hy.ref_optimal
  · rw [eq_zero_of_total_eq_zero hy.nonneg h.symm, revenue_zero, revenue_zero]

lemma producerSurplus_decomp (hμ : IsOptimal V μ.mass i₀) (hx : ∀ l, GoodSegment V i₀ (x l))
    (hsum : ∑ l, x l = μ.mass) {p : Fin m → Fin n}
    (hp : ∀ l, (supp (x l)).Nonempty → p l ∈ supp (x l)) :
    (decompSeg μ x hx hsum).producerSurplus V p = monopolyProfit V μ.mass := by
  rw [← hμ.revenue_eq, ← hsum, revenue_sum]
  exact sum_congr rfl fun l _ => (hx l).revenue_eq (hp l)

lemma optimal_decomp (hx : ∀ l, GoodSegment V i₀ (x l)) (hsum : ∑ l, x l = μ.mass)
    {p : Fin m → Fin n} (hp : ∀ l, (supp (x l)).Nonempty → p l ∈ supp (x l)) :
    (decompSeg μ x hx hsum).Optimal V p :=
  fun l hpos => (hx l).optimal_of_mem (hp l) hpos

/-- Pricing at the top of the support leaves no consumer surplus. -/
lemma consumerSurplus_highPrice {y : Fin n → ℝ} (hy : ∀ j, 0 ≤ y j) :
    consumerSurplus V y (highPrice i₀ y) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  by_cases hs : (supp y).Nonempty
  · by_cases hjs : j ∈ supp y
    · have h1 : j ≤ highPrice i₀ y := by rw [highPrice, dite_eq_left hs]; exact le_max' _ _ hjs
      have h2 := mem_Ici.1 hj
      rw [le_antisymm h1 h2, sub_self, mul_zero]
    · rw [eq_zero_of_not_mem_supp hy hjs, zero_mul]
  · rw [eq_zero_of_not_mem_supp hy (fun h => hs ⟨j, h⟩), zero_mul]

/-- Pricing at the bottom of the support serves everyone: total surplus is efficient. -/
lemma totalSurplus_lowPrice {y : Fin n → ℝ} (hy : ∀ j, 0 ≤ y j) :
    totalSurplus V y (lowPrice i₀ y) = efficientSurplus V y := by
  unfold totalSurplus efficientSurplus
  rw [← sum_subset (subset_univ (Ici (lowPrice i₀ y)))]
  intro j _ hj
  have hjs : j ∉ supp y := by
    intro hjs
    have : lowPrice i₀ y ≤ j := by
      rw [lowPrice, dite_eq_left ⟨j, hjs⟩]; exact min'_le _ _ hjs
    exact hj (mem_Ici.2 this)
  rw [eq_zero_of_not_mem_supp hy hjs, zero_mul]

end Decomposed

/-- A prior-optimal reference price and a greedy decomposition of the prior. -/
lemma exists_prior_decomposition (μ : Market n) :
    ∃ (i₀ : Fin n) (m : ℕ) (x : Fin m → Fin n → ℝ), IsOptimal V μ.mass i₀ ∧
      (∀ l, GoodSegment V i₀ (x l)) ∧ ∑ l, x l = μ.mass := by
  have := μ.nonempty
  obtain ⟨i₀, hi₀⟩ := exists_isOptimal V μ.mass
  obtain ⟨m, x, hx, hsum⟩ :=
    exists_decomposition V i₀ (supp μ.mass).card μ.mass μ.nonneg le_rfl hi₀
  exact ⟨i₀, m, x, hi₀, hx, hsum⟩

/-- Corner `(0, π*)`: minimum consumer surplus at minimum profit. -/
theorem achievable_minCorner : Achievable V μ 0 (monopolyProfit V μ.mass) := by
  obtain ⟨i₀, m, x, hμ, hx, hsum⟩ := exists_prior_decomposition (V := V) μ
  have hp : ∀ l, (supp (x l)).Nonempty → highPrice i₀ (x l) ∈ supp (x l) :=
    fun l h => highPrice_mem h
  refine ⟨Fin m, inferInstance, decompSeg μ x hx hsum, fun l => highPrice i₀ (x l),
    optimal_decomp hx hsum hp, ?_, producerSurplus_decomp hμ hx hsum hp⟩
  exact sum_eq_zero fun l _ => consumerSurplus_highPrice (hx l).nonneg

/-- Corner `(w* - π*, π*)`: consumer-optimal outcome. -/
theorem achievable_consumerCorner :
    Achievable V μ (efficientSurplus V μ.mass - monopolyProfit V μ.mass)
      (monopolyProfit V μ.mass) := by
  obtain ⟨i₀, m, x, hμ, hx, hsum⟩ := exists_prior_decomposition (V := V) μ
  have hp : ∀ l, (supp (x l)).Nonempty → lowPrice i₀ (x l) ∈ supp (x l) :=
    fun l h => lowPrice_mem h
  set σ := decompSeg μ x hx hsum
  have hPS := producerSurplus_decomp hμ hx hsum hp
  refine ⟨Fin m, inferInstance, σ, fun l => lowPrice i₀ (x l), optimal_decomp hx hsum hp, ?_, hPS⟩
  have htot : σ.consumerSurplus V (fun l => lowPrice i₀ (x l)) +
      σ.producerSurplus V (fun l => lowPrice i₀ (x l)) = efficientSurplus V μ.mass := by
    rw [Segmentation.consumerSurplus, Segmentation.producerSurplus, ← sum_add_distrib,
      ← σ.efficientSurplus_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Segmentation.consumerSurplus_add_revenue]
    exact totalSurplus_lowPrice (hx l).nonneg
  rw [hPS] at htot
  linarith

/-! ### The surplus triangle -/

/-- **Sufficiency** (BBM 2015, Theorem 1, "if"): every point of the triangle is achievable. -/
theorem achievable_of_mem_triangle {u π : ℝ} (h : (u, π) ∈ SurplusTriangleSet V μ) :
    Achievable V μ u π := by
  obtain ⟨hu, hπ, huπ⟩ := h
  dsimp only at hu hπ huπ
  have hA := achievable_minCorner (V := V) (μ := μ)
  have hB := achievable_consumerCorner (V := V) (μ := μ)
  have hC := achievable_fullRevelation (V := V) (μ := μ)
  generalize monopolyProfit V μ.mass = P at hA hB hC hπ
  generalize efficientSurplus V μ.mass = W at hA hB hC huπ
  rcases (show 0 ≤ W - P by linarith).lt_or_eq with hD | hD
  · -- barycentric coordinates w.r.t. the corners (0, π*), (w* - π*, π*), (0, w*)
    have hD' : W - P ≠ 0 := hD.ne'
    have key := achievable_mix3 (a := (W - u - π) / (W - P)) (b := u / (W - P))
      (c := (π - P) / (W - P)) (div_nonneg (by linarith) hD.le) (div_nonneg hu hD.le)
      (div_nonneg (by linarith) hD.le) (by field_simp; ring) hA hB hC
    convert key using 1 <;> field_simp <;> ring
  · -- degenerate triangle: a single point
    have hu0 : u = 0 := by linarith
    have hπ0 : π = P := by linarith
    subst hu0 hπ0
    exact hA

/-- **Theorem 1 of Bergemann, Brooks and Morris (2015)** in the finite labelled model: a pair
`(u, π)` of consumer and producer surplus is achievable by some segmentation with optimal
pricing iff `u ≥ 0`, `π ≥ π*` and `u + π ≤ w*`. -/
theorem achievable_iff_mem_triangle (u π : ℝ) :
    Achievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ :=
  ⟨achievable_mem_triangle, achievable_of_mem_triangle⟩

/-- Set form of Theorem 1. -/
theorem achievableSet_eq_triangle :
    {q : ℝ × ℝ | Achievable V μ q.1 q.2} = SurplusTriangleSet V μ := by
  ext q; exact achievable_iff_mem_triangle q.1 q.2

end SurplusTriangle

end
