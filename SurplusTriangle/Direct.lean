module

public import SurplusTriangle.Lemmas

/-!
# Posteriors, induced joint laws, and posterior-identified segmentations

A labelled segmentation may contain several labels with the same posterior (conditional
distribution of valuations). A *posterior-identified* segmentation is one in which distinct
positive-mass labels have distinct posteriors; with a deterministic price per label this means
that the price is a function of the posterior. This is the notion relevant to Kuwahara's
note (arXiv:2601.07452v1) on BBM's "direct segmentation" claim.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} {μ : Market n} {L : Type*} [Fintype L]

namespace Segmentation

/-- The posterior (conditional distribution of valuations) of label `l`. -/
def posterior (σ : Segmentation μ L) (l : L) : Fin n → ℝ := (total (σ.mass l))⁻¹ • σ.mass l

/-- Positive-mass labels with equal posteriors are equal: segments are identified by their
posterior distribution. -/
def PosteriorIdentified (σ : Segmentation μ L) : Prop :=
  ∀ l l', 0 < total (σ.mass l) → 0 < total (σ.mass l') → σ.posterior l = σ.posterior l' → l = l'

/-- The joint law of (valuation type `j`, posted price index `i`) induced by a deterministic
pricing rule `p`. -/
def jointLaw (σ : Segmentation μ L) (p : L → Fin n) (j i : Fin n) : ℝ :=
  ∑ l ∈ univ.filter (fun l => p l = i), σ.mass l j

end Segmentation

end SurplusTriangle

end
