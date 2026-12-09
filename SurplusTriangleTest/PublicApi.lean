/-
Tests that the public results are reachable from the single public entry point
`import SurplusTriangle` and have the advertised statements.
-/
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
