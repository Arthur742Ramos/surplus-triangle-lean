/-
Copyright (c) 2026. Released under the Apache 2.0 license.
-/
module

public import SurplusTriangle

/-!
# Comparator solution

Proofs of the five statements of `Challenge.lean` from the public library. The statement-bearing
definitions come from the library (`SurplusTriangle.Basic`, `SurplusTriangle.Direct`); Comparator
checks that they coincide, value included, with the copies in `Challenge.lean`.
-/

open SurplusTriangle

public section

theorem bbm_theorem1 {n : ℕ} (V : Valuations n) (μ : Market n) (u π : ℝ) :
    Achievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ :=
  achievable_iff_mem_triangle u π

theorem kuwahara_example1_impossible (V : Valuations 2) (hV : V.v = ![1, 2])
    (μ : Market 2) (hμ : μ.mass = ![1/2, 1/2]) :
    ¬ ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → Fin 2),
      σ.Optimal V p ∧ σ.PosteriorIdentified ∧ ∀ j i, σ.jointLaw p j i = 1/4 := by
  have hV' : V = Kuwahara.V := by cases V; cases hV; rfl
  have hμ' : μ = Kuwahara.μ := by cases μ; cases hμ; rfl
  subst hV' hμ'
  exact Kuwahara.kuwahara_no_posteriorIdentified

theorem kuwahara_example1_labelled (V : Valuations 2) (hV : V.v = ![1, 2])
    (μ : Market 2) (hμ : μ.mass = ![1/2, 1/2]) :
    ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → Fin 2),
      σ.Optimal V p ∧ ∀ j i, σ.jointLaw p j i = 1/4 := by
  have hV' : V = Kuwahara.V := by cases V; cases hV; rfl
  have hμ' : μ = Kuwahara.μ := by cases μ; cases hμ; rfl
  subst hV' hμ'
  exact ⟨Bool, inferInstance, Kuwahara.labelledSeg, Kuwahara.labelledPrice,
    Kuwahara.kuwahara_labelled.1, Kuwahara.kuwahara_labelled.2.1⟩

theorem kuwahara_theorem2 {n : ℕ} (V : Valuations n) (μ : Market n) (hFS : μ.FullSupport)
    (hn : 2 ≤ n) :
    (∀ u π, DirectAchievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ) ↔
      μ.mass ≠ xV V (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) :=
  SurplusTriangle.kuwahara_theorem2 hFS hn

theorem kuwahara_prop1 {n : ℕ} (V : Valuations n) (μ : Market n) (hFS : μ.FullSupport)
    (hn : 0 < n) (hV : μ.mass = xV V hn) (u π : ℝ) :
    DirectAchievable V μ u π ↔
      (0 ≤ u ∧ monopolyProfit V μ.mass < π ∧ u + π ≤ efficientSurplus V μ.mass) ∨
      (π = monopolyProfit V μ.mass ∧ ∃ k, u = consumerSurplus V μ.mass k) :=
  SurplusTriangle.kuwahara_prop1 hFS hn hV u π

end
