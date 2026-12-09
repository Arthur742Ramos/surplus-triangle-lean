/-
Comparator challenge (trusted statements).

The trusted base is the definitions in `SurplusTriangle.Basic` (model, segmentation, surplus,
triangle) and `SurplusTriangle.Direct` (posterior, posterior identification, joint law), which
contain no theorems. Each statement below is proved in `Solution.lean`; `lake comparator`
checks that the statements agree and that only the standard axioms are used.
The `sorry`s here are intentional placeholders of the challenge format.
-/
import SurplusTriangle.Basic
import SurplusTriangle.Direct

open SurplusTriangle

/-- BBM (2015), Theorem 1, finite labelled model. -/
theorem bbm_theorem1 {n : ℕ} (V : Valuations n) (μ : Market n) (u π : ℝ) :
    Achievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ := sorry

/-- Kuwahara (arXiv:2601.07452v1), Example 1: impossibility with posterior-identified segments. -/
theorem kuwahara_example1_impossible (V : Valuations 2) (hV : V.v = ![1, 2])
    (μ : Market 2) (hμ : μ.mass = ![1/2, 1/2]) :
    ¬ ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → Fin 2),
      σ.Optimal V p ∧ σ.PosteriorIdentified ∧ ∀ j i, σ.jointLaw p j i = 1/4 := sorry

/-- Kuwahara (arXiv:2601.07452v1), Example 1: attainable with labelled segments. -/
theorem kuwahara_example1_labelled (V : Valuations 2) (hV : V.v = ![1, 2])
    (μ : Market 2) (hμ : μ.mass = ![1/2, 1/2]) :
    ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → Fin 2),
      σ.Optimal V p ∧ ∀ j i, σ.jointLaw p j i = 1/4 := sorry
