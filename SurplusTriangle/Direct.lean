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

/-- Every valuation type has positive prior mass (Kuwahara's standing assumption). -/
def Market.FullSupport (μ : Market n) : Prop := ∀ j, 0 < μ.mass j

/-- `(u, π)` is achievable by a *direct segmentation* in the original sense of BBM (2015) as
formalized by Kuwahara (arXiv:2601.07452v1): one segment per price `k` (label type `Fin n`),
priced deterministically at `k`, the price optimal in every positive-mass segment, and
distinct positive-mass segments having distinct posteriors (segments are markets, so two
segments cannot share a distribution of valuations). -/
def DirectAchievable (V : Valuations n) (μ : Market n) (u π : ℝ) : Prop :=
  ∃ σ : Segmentation μ (Fin n), σ.Optimal V id ∧ σ.PosteriorIdentified ∧
    σ.consumerSurplus V id = u ∧ σ.producerSurplus V id = π

/-- The market `x^V` at which every price is optimal: its upper tails are `v 0 / v k`, i.e.
`x^V k = v 0 (1 / v k - 1 / v (k+1))`, with `1 / v n := 0`. -/
def xV (V : Valuations n) (h : 0 < n) : Fin n → ℝ := fun k =>
  V.v ⟨0, h⟩ / V.v k - if hk : k.val + 1 < n then V.v ⟨0, h⟩ / V.v ⟨k.val + 1, hk⟩ else 0

end SurplusTriangle

end
