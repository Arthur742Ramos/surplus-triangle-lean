module

public import SurplusTriangle.Lemmas

/-!
# Necessity: every achievable pair lies in the surplus triangle

The three inequalities of BBM (2015), Theorem 1:
* consumer surplus is nonnegative;
* producer surplus is at least the uniform monopoly profit `π*` (the uniform optimal price is
  available in every segment);
* total surplus is at most the efficient surplus `w*`.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} {V : Valuations n} {μ : Market n} {L : Type*} [Fintype L]

namespace Segmentation

lemma sum_mass (σ : Segmentation μ L) : ∑ l, σ.mass l = μ.mass := by
  funext j; simp [Finset.sum_apply, σ.marginal j]

/-- Consumer surplus is nonnegative. -/
theorem consumerSurplus_nonneg (σ : Segmentation μ L) (p : L → Fin n) :
    0 ≤ σ.consumerSurplus V p := by
  refine sum_nonneg fun l _ => sum_nonneg fun j hj => mul_nonneg (σ.nonneg l j) ?_
  exact sub_nonneg.2 (V.strictMono.monotone (mem_Ici.1 hj))

/-- Producer surplus is at least the uniform monopoly profit. -/
theorem monopolyProfit_le_producerSurplus (σ : Segmentation μ L) {p : L → Fin n}
    (hp : σ.Optimal V p) : monopolyProfit V μ.mass ≤ σ.producerSurplus V p := by
  have := μ.nonempty
  obtain ⟨i, hi⟩ := exists_isOptimal V μ.mass
  rw [← hi.revenue_eq, ← σ.sum_mass, revenue_sum]
  refine sum_le_sum fun l _ => ?_
  rcases (total_nonneg (σ.nonneg l)).lt_or_eq with h | h
  · exact hp l h i
  · rw [eq_zero_of_total_eq_zero (σ.nonneg l) h.symm, revenue_zero, revenue_zero]

/-- Consumer plus producer surplus of a segment equals its total surplus. -/
lemma consumerSurplus_add_revenue (x : Fin n → ℝ) (i : Fin n) :
    SurplusTriangle.consumerSurplus V x i + revenue V x i = totalSurplus V x i := by
  simp only [SurplusTriangle.consumerSurplus, revenue, tail, totalSurplus, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma totalSurplus_le_efficient {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) :
    totalSurplus V x i ≤ efficientSurplus V x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
    mul_nonneg (hx j) (V.pos j).le

lemma efficientSurplus_sum (σ : Segmentation μ L) :
    ∑ l, efficientSurplus V (σ.mass l) = efficientSurplus V μ.mass := by
  simp only [efficientSurplus, ← σ.marginal, sum_mul]
  exact sum_comm

/-- Total surplus is at most the efficient surplus. -/
theorem surplus_le_efficient (σ : Segmentation μ L) (p : L → Fin n) :
    σ.consumerSurplus V p + σ.producerSurplus V p ≤ efficientSurplus V μ.mass := by
  rw [consumerSurplus, producerSurplus, ← sum_add_distrib, ← σ.efficientSurplus_sum]
  refine sum_le_sum fun l _ => ?_
  rw [consumerSurplus_add_revenue]
  exact totalSurplus_le_efficient (σ.nonneg l) _

end Segmentation

/-- **Necessity** (BBM 2015, Theorem 1, "only if"): every achievable pair lies in the triangle. -/
theorem achievable_mem_triangle {u π : ℝ} (h : Achievable V μ u π) :
    (u, π) ∈ SurplusTriangleSet V μ := by
  obtain ⟨L, _, σ, p, hp, rfl, rfl⟩ := h
  exact ⟨σ.consumerSurplus_nonneg p, σ.monopolyProfit_le_producerSurplus hp,
    σ.surplus_le_efficient p⟩

end SurplusTriangle

end
