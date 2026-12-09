/-
Copyright (c) 2026. Released under the Apache 2.0 license.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Push
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Comparator challenge (trusted statements)

This module is self-contained: it imports only Mathlib (with exactly the import list of
`SurplusTriangle/Basic.lean`) and no module of this project.

It restates, verbatim and under the same fully qualified names, the statement-bearing
definitions of the library: the finite model, segmentations, surplus and the surplus triangle
(from `SurplusTriangle/Basic.lean`), and posteriors, posterior identification, the induced joint
law, full support, direct achievability and the equal-revenue prior `xV` (from
`SurplusTriangle/Direct.lean`). Library definitions that no statement mentions are omitted.

`comparator.json` deliberately leaves `definition_names` empty. In Comparator a name in
`definition_names` is a *definition hole* whose value the solution may choose, and only its type
is compared. Every definition here is instead reached from the theorem statements and compared
with the solution's (library) constant in full, value included, so any divergence from the
library is rejected.

The five `sorry`s are the intentional placeholders of the challenge format; `Solution.lean`
proves each statement from the library.
-/

open Finset BigOperators

/-! ## Model (verbatim from `SurplusTriangle/Basic.lean`) -/

@[expose] public noncomputable section

namespace SurplusTriangle

/-- A finite, strictly increasing list of strictly positive valuations. -/
structure Valuations (n : ℕ) where
  /-- The valuation of type `i`. -/
  v : Fin n → ℝ
  pos : ∀ i, 0 < v i
  strictMono : StrictMono v

/-- An aggregate market (prior): a probability vector on the valuation types. -/
structure Market (n : ℕ) where
  /-- Mass (probability) of valuation type `i`. -/
  mass : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  sum_eq_one : ∑ i, mass i = 1

variable {n : ℕ}

/-- Upper tail mass `∑_{j ≥ i} x j`: the demand at price index `i`. -/
def tail (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Ici i, x j

/-- Total mass of a (sub)market. -/
def total (x : Fin n → ℝ) : ℝ := ∑ j, x j

variable (V : Valuations n)

/-- Revenue (= profit, zero marginal cost) of posting price `V.v i` in market `x`. -/
def revenue (x : Fin n → ℝ) (i : Fin n) : ℝ := V.v i * tail x i

/-- Weak optimality of price index `i` in market `x` (ties allowed). -/
def IsOptimal (x : Fin n → ℝ) (i : Fin n) : Prop := ∀ j, revenue V x j ≤ revenue V x i

/-- Consumer surplus generated in market `x` when the price index is `i`. -/
def consumerSurplus (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Ici i, x j * (V.v j - V.v i)

/-- Efficient (first-best) total surplus `∑ j x j * v j`. -/
def efficientSurplus (x : Fin n → ℝ) : ℝ := ∑ j, x j * V.v j

/-- Uniform-price monopoly profit `max_i revenue x i` (equal to `0` when `n = 0`). -/
noncomputable def monopolyProfit (x : Fin n → ℝ) : ℝ := ⨆ i, revenue V x i

/-- A finite labelled segmentation of the aggregate market `μ`, with label type `L`.
Each label carries a nonnegative joint mass vector and the label masses add up to the prior.
Labels are *not* identified by their posterior: two labels may have the same conditional
distribution of valuations. -/
structure Segmentation (μ : Market n) (L : Type*) [Fintype L] where
  /-- Joint mass of (label `l`, valuation type `j`). -/
  mass : L → Fin n → ℝ
  nonneg : ∀ l j, 0 ≤ mass l j
  marginal : ∀ j, ∑ l, mass l j = μ.mass j

variable {V}

namespace Segmentation

variable {μ : Market n} {L : Type*} [Fintype L]

/-- A deterministic pricing rule (one price index per label) is *optimal* if in every
positive-mass segment the price is (weakly) revenue maximising. -/
def Optimal (σ : Segmentation μ L) (V : Valuations n) (p : L → Fin n) : Prop :=
  ∀ l, 0 < total (σ.mass l) → IsOptimal V (σ.mass l) (p l)

/-- Consumer surplus of a segmentation with pricing rule `p`. -/
def consumerSurplus (σ : Segmentation μ L) (V : Valuations n) (p : L → Fin n) : ℝ :=
  ∑ l, SurplusTriangle.consumerSurplus V (σ.mass l) (p l)

/-- Producer surplus (profit) of a segmentation with pricing rule `p`. -/
def producerSurplus (σ : Segmentation μ L) (V : Valuations n) (p : L → Fin n) : ℝ :=
  ∑ l, revenue V (σ.mass l) (p l)

end Segmentation

/-- `(u, π)` is an achievable (consumer surplus, producer surplus) pair: there is a finite labelled
segmentation and an optimal deterministic price per label generating it. -/
def Achievable (V : Valuations n) (μ : Market n) (u π : ℝ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (σ : Segmentation μ L) (p : L → Fin n),
    σ.Optimal V p ∧ σ.consumerSurplus V p = u ∧ σ.producerSurplus V p = π

/-- The BBM surplus triangle: `u ≥ 0`, `π ≥ π*`, `u + π ≤ w*`. -/
def SurplusTriangleSet (V : Valuations n) (μ : Market n) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ monopolyProfit V μ.mass ≤ q.2 ∧ q.1 + q.2 ≤ efficientSurplus V μ.mass}

end SurplusTriangle

end

/-! ## Direct segmentations (verbatim from `SurplusTriangle/Direct.lean`) -/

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

/-! ## The five compared statements -/

open SurplusTriangle

public section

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

/-- Kuwahara (arXiv:2601.07452v1), Theorem 2: with full support and at least two valuations,
direct segmentations attain exactly the surplus triangle iff the prior is not `x^V`. -/
theorem kuwahara_theorem2 {n : ℕ} (V : Valuations n) (μ : Market n) (hFS : μ.FullSupport)
    (hn : 2 ≤ n) :
    (∀ u π, DirectAchievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ) ↔
      μ.mass ≠ xV V (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) := sorry

/-- Kuwahara (arXiv:2601.07452v1), Proposition 1: the direct set at the prior `x^V`. -/
theorem kuwahara_prop1 {n : ℕ} (V : Valuations n) (μ : Market n) (hFS : μ.FullSupport)
    (hn : 0 < n) (hV : μ.mass = xV V hn) (u π : ℝ) :
    DirectAchievable V μ u π ↔
      (0 ≤ u ∧ monopolyProfit V μ.mass < π ∧ u + π ≤ efficientSurplus V μ.mass) ∨
      (π = monopolyProfit V μ.mass ∧ ∃ k, u = consumerSurplus V μ.mass k) := sorry

end
