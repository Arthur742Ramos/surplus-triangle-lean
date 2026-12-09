module

public import SurplusTriangle.Necessary
public import SurplusTriangle.Direct
public import SurplusTriangle.Randomized

/-!
# Kuwahara (arXiv:2601.07452v1), Example 1

Valuations `{1, 2}`, prior `(1/2, 1/2)`. Both prices are optimal in the prior (revenue `1`
each). Randomise the price `1/2`–`1/2` independently of the valuation: the joint law of
(valuation, price) puts mass `1/4` on each of the four cells, and the posterior given either
price is the prior.

We prove:
* `kuwahara_no_posteriorIdentified`: no posterior-identified segmentation of the prior with a
  deterministic optimal price per segment induces this joint law;
* `kuwahara_labelled`: a labelled segmentation with two labels sharing the same posterior,
  priced deterministically at `1` and `2`, induces exactly this joint law.

**This is not a counterexample to the surplus triangle** (BBM 2015, Theorem 1). It concerns the
claim that every segmentation with an optimal (possibly random) pricing rule has a
corresponding *direct* segmentation inducing the same joint law. With labelled segments
(or randomised pricing, see `SurplusTriangle.Randomized`) the joint law is attained, and the
resulting surplus pair `(1/4, 1)` lies in the triangle (`kuwahara_surplus_mem_triangle`).
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

namespace Kuwahara

/-- Valuations `1 < 2`. -/
def V : Valuations 2 where
  v := ![1, 2]
  pos i := by fin_cases i <;> simp
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Equiprobable prior. -/
def μ : Market 2 where
  mass := ![1/2, 1/2]
  nonneg i := by fin_cases i <;> norm_num
  sum_eq_one := by simp [Fin.sum_univ_two]; norm_num

lemma Ici_zero : Ici (0 : Fin 2) = univ := by decide
lemma Ici_one : Ici (1 : Fin 2) = {1} := by decide

lemma tail_zero' (x : Fin 2 → ℝ) : tail x 0 = x 0 + x 1 := by
  simp [tail, Fin.sum_univ_two]

lemma tail_one' (x : Fin 2 → ℝ) : tail x 1 = x 1 := by simp [tail, Ici_one]

lemma revenue_zero' (x : Fin 2 → ℝ) : revenue V x 0 = x 0 + x 1 := by
  simp [revenue, tail_zero', V]

lemma revenue_one' (x : Fin 2 → ℝ) : revenue V x 1 = 2 * x 1 := by
  simp [revenue, tail_one', V]

lemma isOptimal_iff (x : Fin 2 → ℝ) (i : Fin 2) :
    IsOptimal V x i ↔ revenue V x 0 ≤ revenue V x i ∧ revenue V x 1 ≤ revenue V x i := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ j; fin_cases j <;> assumption

/-- The joint law of Example 1: mass `1/4` on every (valuation, price) cell. -/
def targetLaw : Fin 2 → Fin 2 → ℝ := fun _ _ => 1/4

/-- **Kuwahara, Example 1 (impossibility).** No posterior-identified segmentation of the prior
with a deterministic optimal price per segment induces the joint law `targetLaw`. -/
theorem kuwahara_no_posteriorIdentified :
    ¬ ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → Fin 2),
      σ.Optimal V p ∧ σ.PosteriorIdentified ∧ ∀ j i, σ.jointLaw p j i = targetLaw j i := by
  rintro ⟨L, _, σ, p, hopt, hid, hlaw⟩
  -- In every label, optimality pins down the order of the two masses.
  have key : ∀ l, σ.mass l 0 = σ.mass l 1 := by
    -- price-0 labels have `x 1 ≤ x 0`; price-1 labels have `x 0 ≤ x 1`
    have hle0 : ∀ l, p l = 0 → σ.mass l 1 ≤ σ.mass l 0 := by
      intro l hl
      rcases (total_nonneg (σ.nonneg l)).lt_or_eq with h | h
      · have := (hopt l h) 1; rw [hl, revenue_zero', revenue_one'] at this; linarith
      · have := eq_zero_of_total_eq_zero (σ.nonneg l) h.symm; simp [this]
    have hle1 : ∀ l, p l = 1 → σ.mass l 0 ≤ σ.mass l 1 := by
      intro l hl
      rcases (total_nonneg (σ.nonneg l)).lt_or_eq with h | h
      · have := (hopt l h) 0; rw [hl, revenue_zero', revenue_one'] at this; linarith
      · have := eq_zero_of_total_eq_zero (σ.nonneg l) h.symm; simp [this]
    -- the sums over each price class agree, so each nonnegative difference vanishes
    have hs : ∀ i : Fin 2, ∑ l ∈ univ.filter (fun l => p l = i), (σ.mass l 0 - σ.mass l 1) = 0 := by
      intro i
      rw [sum_sub_distrib]
      have h0 := hlaw 0 i; have h1 := hlaw 1 i
      simp only [Segmentation.jointLaw, targetLaw] at h0 h1
      rw [h0, h1, sub_self]
    have hs' : ∀ i : Fin 2, ∑ l ∈ univ.filter (fun l => p l = i), (σ.mass l 1 - σ.mass l 0) = 0 := by
      intro i
      rw [sum_sub_distrib]
      have h0 := hlaw 0 i; have h1 := hlaw 1 i
      simp only [Segmentation.jointLaw, targetLaw] at h0 h1
      rw [h0, h1, sub_self]
    intro l
    have hcases : p l = 0 ∨ p l = 1 := by
      rcases Fin.exists_fin_two.mp ⟨p l, rfl⟩ with h | h <;> simp_all
    rcases hcases with hl | hl
    · have hz := (sum_eq_zero_iff_of_nonneg (fun l' hl' => sub_nonneg.2
        (hle0 l' (mem_filter.1 hl').2))).1 (hs 0) l (mem_filter.2 ⟨mem_univ _, hl⟩)
      linarith
    · have hz := (sum_eq_zero_iff_of_nonneg (fun l' hl' => sub_nonneg.2
        (hle1 l' (mem_filter.1 hl').2))).1 (hs' 1) l (mem_filter.2 ⟨mem_univ _, hl⟩)
      linarith
  -- pick a positive-mass label for each price
  have hex : ∀ i : Fin 2, ∃ l, p l = i ∧ 0 < σ.mass l 0 := by
    intro i
    by_contra hc
    push Not at hc
    have : σ.jointLaw p 0 i ≤ 0 := sum_nonpos fun l hl => hc l (mem_filter.1 hl).2
    rw [hlaw] at this; norm_num [targetLaw] at this
  obtain ⟨l₀, hp₀, hm₀⟩ := hex 0
  obtain ⟨l₁, hp₁, hm₁⟩ := hex 1
  have htot : ∀ l, 0 < σ.mass l 0 → 0 < total (σ.mass l) := fun l h => by
    simp only [total, Fin.sum_univ_two, ← key l]; linarith
  have hpost : σ.posterior l₀ = σ.posterior l₁ := by
    funext j
    have e₀ := key l₀; have e₁ := key l₁
    simp only [Segmentation.posterior, total, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> simp <;> rw [← e₀, ← e₁] <;> field_simp
  have := hid l₀ l₁ (htot l₀ hm₀) (htot l₁ hm₁) hpost
  rw [this, hp₁] at hp₀
  exact absurd hp₀ (by decide)

/-- The labelled segmentation realising Example 1: two labels with the same posterior (the prior),
one priced at `1` (index `0`) and one priced at `2` (index `1`). -/
def labelledSeg : Segmentation μ Bool where
  mass _ := ![1/4, 1/4]
  nonneg _ j := by fin_cases j <;> norm_num
  marginal j := by fin_cases j <;> simp [μ] <;> norm_num

/-- Pricing rule: label `false` posts price `1`, label `true` posts price `2`. -/
def labelledPrice : Bool → Fin 2 := fun b => if b then 1 else 0

theorem labelledSeg_optimal : labelledSeg.Optimal V labelledPrice := by
  intro b _
  rw [isOptimal_iff]
  cases b <;> simp [labelledPrice, revenue_zero', revenue_one', labelledSeg] <;> norm_num

/-- **Kuwahara, Example 1 (labelled realisation).** With labelled segments the joint law is
attained by an optimal deterministic pricing rule; the two labels share the same posterior. -/
theorem kuwahara_labelled :
    labelledSeg.Optimal V labelledPrice ∧
    (∀ j i, labelledSeg.jointLaw labelledPrice j i = targetLaw j i) ∧
    labelledSeg.posterior false = labelledSeg.posterior true ∧ ¬ labelledSeg.PosteriorIdentified := by
  have hpost : labelledSeg.posterior false = labelledSeg.posterior true := rfl
  refine ⟨labelledSeg_optimal, ?_, hpost, fun h => ?_⟩
  · intro j i
    fin_cases j <;> fin_cases i <;>
      simp [Segmentation.jointLaw, labelledPrice, labelledSeg, targetLaw, Finset.filter] <;> decide
  · have hpos : 0 < total (labelledSeg.mass false) := by
      simp [total, labelledSeg, Fin.sum_univ_two]
    exact absurd (h false true hpos hpos hpost) (by decide)

/-- The surplus pair of the labelled realisation is `(1/4, 1)`. -/
theorem labelled_surplus :
    labelledSeg.consumerSurplus V labelledPrice = 1/4 ∧
    labelledSeg.producerSurplus V labelledPrice = 1 := by
  constructor
  · simp [Segmentation.consumerSurplus, consumerSurplus, labelledPrice, labelledSeg, V,
      Ici_one, Fin.sum_univ_two]
    norm_num
  · simp [Segmentation.producerSurplus, labelledPrice, labelledSeg, revenue_zero', revenue_one']
    norm_num

/-- The labelled outcome is consistent with the surplus triangle (it is not a counterexample
to BBM's Theorem 1). -/
theorem kuwahara_surplus_mem_triangle : ((1:ℝ)/4, (1:ℝ)) ∈ SurplusTriangleSet V μ := by
  have h := achievable_mem_triangle (V := V) (μ := μ) (u := 1/4) (π := 1)
    ⟨Bool, inferInstance, labelledSeg, labelledPrice, labelledSeg_optimal, labelled_surplus.1,
      labelled_surplus.2⟩
  exact h

/-! ### Kuwahara's original formulation: one segment, randomised price -/

/-- The trivial segmentation (a single segment equal to the prior). -/
def trivialSeg : Segmentation μ Unit where
  mass _ := μ.mass
  nonneg _ := μ.nonneg
  marginal j := by simp

/-- Price `1` or `2` with probability `1/2` each, independently of the valuation. -/
def halfHalf : RandomizedPricing trivialSeg where
  prob _ := ![1/2, 1/2]
  nonneg _ i := by fin_cases i <;> norm_num
  sum_eq_one _ := by simp [Fin.sum_univ_two]; norm_num

theorem halfHalf_optimal : halfHalf.Optimal V := by
  intro _ i _ _
  rw [isOptimal_iff]
  fin_cases i <;> simp [trivialSeg, μ, revenue_zero', revenue_one'] <;> norm_num

theorem halfHalf_jointLaw (j i : Fin 2) : halfHalf.jointLaw j i = targetLaw j i := by
  fin_cases j <;> fin_cases i <;>
    simp [RandomizedPricing.jointLaw, halfHalf, trivialSeg, μ, targetLaw] <;> norm_num

/-- **Kuwahara, Example 1.** The single-segment market with the half–half randomised price is an
optimal randomised pricing rule with joint law `targetLaw`; splitting it by realised price gives a
labelled segmentation with deterministic optimal prices and the same joint law, whose two
positive-mass labels share the prior as posterior; and no posterior-identified segmentation with
deterministic optimal prices induces that joint law. -/
theorem kuwahara_example1 :
    halfHalf.Optimal V ∧ (∀ j i, halfHalf.jointLaw j i = targetLaw j i) ∧
    halfHalf.split.Optimal V RandomizedPricing.splitPrice ∧
    (∀ j i, halfHalf.split.jointLaw RandomizedPricing.splitPrice j i = targetLaw j i) ∧
    ¬ ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → Fin 2),
      σ.Optimal V p ∧ σ.PosteriorIdentified ∧ ∀ j i, σ.jointLaw p j i = targetLaw j i :=
  ⟨halfHalf_optimal, halfHalf_jointLaw, halfHalf.split_optimal halfHalf_optimal,
    fun j i => (halfHalf.split_jointLaw j i).trans (halfHalf_jointLaw j i),
    kuwahara_no_posteriorIdentified⟩

end Kuwahara

end SurplusTriangle

end
