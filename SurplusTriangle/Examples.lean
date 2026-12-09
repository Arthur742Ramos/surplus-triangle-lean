module

public import SurplusTriangle.Sufficiency

/-!
# A concrete instance: valuations `1, 2, 3`, uniform prior

Uniform monopoly price is `2` (revenue `2 · 2/3 = 4/3`), so `π* = 4/3`; the efficient surplus is
`w* = (1 + 2 + 3)/3 = 2`. Theorem 1 then says that `(u, π)` is achievable iff
`0 ≤ u`, `4/3 ≤ π` and `u + π ≤ 2`.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

namespace Example123

/-- Valuations `1 < 2 < 3`. -/
def V : Valuations 3 where
  v := ![1, 2, 3]
  pos i := by fin_cases i <;> simp
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num

/-- Uniform prior. -/
def μ : Market 3 where
  mass := ![1/3, 1/3, 1/3]
  nonneg i := by fin_cases i <;> norm_num
  sum_eq_one := by simp [Fin.sum_univ_three]; norm_num

lemma tail_μ (i : Fin 3) : tail μ.mass i = (3 - (i : ℕ)) / 3 := by
  fin_cases i <;>
    simp [tail, μ, show Ici (0 : Fin 3) = {0, 1, 2} by decide, show Ici (1 : Fin 3) = {1, 2} by decide,
      show Ici (2 : Fin 3) = {2} by decide] <;> norm_num

lemma revenue_μ : revenue V μ.mass 0 = 1 ∧ revenue V μ.mass 1 = 4/3 ∧ revenue V μ.mass 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [revenue, tail_μ, V] <;> norm_num

theorem monopolyProfit_eq : monopolyProfit V μ.mass = 4/3 := by
  have hopt : IsOptimal V μ.mass 1 := by
    intro j; obtain ⟨h0, h1, h2⟩ := revenue_μ
    fin_cases j <;> simp [h0, h1, h2] <;> norm_num
  rw [← hopt.revenue_eq, revenue_μ.2.1]

theorem efficientSurplus_eq : efficientSurplus V μ.mass = 2 := by
  simp [efficientSurplus, Fin.sum_univ_three, V, μ]; norm_num

/-- Theorem 1 specialised to the example. -/
theorem achievable_iff (u π : ℝ) :
    Achievable V μ u π ↔ 0 ≤ u ∧ 4/3 ≤ π ∧ u + π ≤ 2 := by
  rw [achievable_iff_mem_triangle]
  simp [SurplusTriangleSet, monopolyProfit_eq, efficientSurplus_eq]

/-- For instance, the consumer-optimal point `(2/3, 4/3)` is achievable, but `(1/2, 1)` is not
(profit below the uniform monopoly profit). -/
example : Achievable V μ (2/3) (4/3) := (achievable_iff _ _).2 ⟨by norm_num, by norm_num, by norm_num⟩
example : ¬ Achievable V μ (1/2) 1 := fun h => by
  have := ((achievable_iff _ _).1 h).2.1; norm_num at this

end Example123

end SurplusTriangle

end
