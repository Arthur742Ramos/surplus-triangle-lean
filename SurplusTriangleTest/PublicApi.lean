/-
Tests that the public results are reachable from the single public entry point
`import SurplusTriangle` and have the advertised statements.
-/
module

import SurplusTriangle

open SurplusTriangle

-- Necessity of the three inequalities.
example {n : ℕ} (V : Valuations n) (μ : Market n) (u π : ℝ) (h : Achievable V μ u π) :
    0 ≤ u ∧ monopolyProfit V μ.mass ≤ π ∧ u + π ≤ efficientSurplus V μ.mass :=
  achievable_mem_triangle h

-- Randomised pricing reduces to labelled deterministic pricing.
example {n : ℕ} (V : Valuations n) (μ : Market n) {L : Type} [Fintype L]
    {σ : Segmentation μ L} (ρ : RandomizedPricing σ) (h : ρ.Optimal V) :
    Achievable V μ (ρ.consumerSurplus V) (ρ.producerSurplus V) :=
  achievable_of_randomized ρ h

-- Kuwahara, Example 1.
example : ¬ ∃ (L : Type) (_ : Fintype L) (σ : Segmentation Kuwahara.μ L) (p : L → Fin 2),
    σ.Optimal Kuwahara.V p ∧ σ.PosteriorIdentified ∧
      ∀ j i, σ.jointLaw p j i = (1 : ℝ) / 4 :=
  Kuwahara.kuwahara_no_posteriorIdentified

example : ((1 : ℝ) / 4, (1 : ℝ)) ∈ SurplusTriangleSet Kuwahara.V Kuwahara.μ :=
  Kuwahara.kuwahara_surplus_mem_triangle

-- BBM (2015), Theorem 1: the full characterisation, for every finite support size.
example {n : ℕ} (V : Valuations n) (μ : Market n) (u π : ℝ) :
    Achievable V μ u π ↔ 0 ≤ u ∧ monopolyProfit V μ.mass ≤ π ∧ u + π ≤ efficientSurplus V μ.mass :=
  achievable_iff_mem_triangle u π

example {n : ℕ} (V : Valuations n) (μ : Market n) :
    {q : ℝ × ℝ | Achievable V μ q.1 q.2} = SurplusTriangleSet V μ :=
  achievableSet_eq_triangle

-- The three corners.
example {n : ℕ} (V : Valuations n) (μ : Market n) :
    Achievable V μ 0 (monopolyProfit V μ.mass) ∧
    Achievable V μ (efficientSurplus V μ.mass - monopolyProfit V μ.mass) (monopolyProfit V μ.mass) ∧
    Achievable V μ 0 (efficientSurplus V μ.mass) :=
  ⟨achievable_minCorner, achievable_consumerCorner, achievable_fullRevelation⟩

-- Greedy decomposition into good segments for a reference optimal price.
example {n : ℕ} (V : Valuations n) (i₀ : Fin n) (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j)
    (h : IsOptimal V r i₀) :
    ∃ (m : ℕ) (x : Fin m → Fin n → ℝ), (∀ l, GoodSegment V i₀ (x l)) ∧ ∑ l, x l = r :=
  exists_decomposition V i₀ _ r hr le_rfl h

-- Degenerate triangle: a single valuation type.
example (V : Valuations 1) (μ : Market 1) (u π : ℝ) :
    Achievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ :=
  achievable_iff_mem_triangle u π

-- Concrete instance: valuations 1, 2, 3 with the uniform prior.
example (u π : ℝ) : Achievable Example123.V Example123.μ u π ↔ 0 ≤ u ∧ 4/3 ≤ π ∧ u + π ≤ 2 :=
  Example123.achievable_iff u π

-- Arbitrary real prices (optimal against all real prices) give the same achievable set.
example {n : ℕ} (V : Valuations n) (μ : Market n) (u π : ℝ) :
    AchievableReal V μ u π ↔ Achievable V μ u π :=
  achievableReal_iff u π

example {n : ℕ} (V : Valuations n) (μ : Market n) (u π : ℝ) :
    AchievableReal V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ :=
  achievableReal_iff_mem_triangle u π

-- Kuwahara, Theorem 2: direct segmentations reach the whole triangle iff the prior is not `x^V`.
example {n : ℕ} (V : Valuations n) (μ : Market n) (hFS : μ.FullSupport) (hn : 2 ≤ n) :
    (∀ u π, DirectAchievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ) ↔
      μ.mass ≠ xV V (by omega) :=
  kuwahara_theorem2 hFS hn

-- Kuwahara, Proposition 1: the direct set at the equal-revenue prior.
example {n : ℕ} (V : Valuations n) (μ : Market n) (hFS : μ.FullSupport) (hn : 0 < n)
    (hV : μ.mass = xV V hn) (u π : ℝ) :
    DirectAchievable V μ u π ↔
      (0 ≤ u ∧ monopolyProfit V μ.mass < π ∧ u + π ≤ efficientSurplus V μ.mass) ∨
      (π = monopolyProfit V μ.mass ∧ ∃ k, u = consumerSurplus V μ.mass k) :=
  kuwahara_prop1 hFS hn hV u π

-- Kuwahara, Lemmas 2 and 8.
example {n : ℕ} (V : Valuations n) (μ : Market n) (hFS : μ.FullSupport) (hn : 2 ≤ n)
    (hnot : ¬ ∀ k, IsOptimal V μ.mass k) (u : ℝ) (hu0 : 0 ≤ u)
    (huD : u ≤ efficientSurplus V μ.mass - monopolyProfit V μ.mass) :
    DirectAchievable V μ u (monopolyProfit V μ.mass) :=
  direct_of_profit_eq hFS hn hnot hu0 huD
