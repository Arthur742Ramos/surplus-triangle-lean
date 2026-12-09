/-
Comparator solution: proofs of the statements in `Challenge.lean` from the public library.
-/
import SurplusTriangle

open SurplusTriangle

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
