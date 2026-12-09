/-
Copyright (c) 2026. Released under the Apache 2.0 license.

# Finite model of third-degree price discrimination

This file sets up the finite model used by Bergemann, Brooks and Morris,
*The Limits of Price Discrimination*, American Economic Review 105(3) (2015),
DOI 10.1257/aer.20130848.

* There are `n` buyer valuations `v 0 < v 1 < ⋯ < v (n-1)`, all strictly positive.
* Marginal cost is zero.
* A (sub)market is a nonnegative mass vector `x : Fin n → ℝ`; an *aggregate market* (prior)
  additionally has total mass `1`.
* The seller posts a price from the valuation grid, recorded by its index `i : Fin n`.
  A buyer with valuation `v j` buys at price `v i` iff `v i ≤ v j` (purchase at equality),
  i.e. iff `i ≤ j`.
* Revenue of price `i` in market `x` is `v i * ∑_{j ≥ i} x j`.
  Prices off the valuation grid are weakly dominated (`revenueAt_le_exists`), which justifies
  restricting attention to grid prices.
* Optimality is weak: a price is optimal if no other price gives strictly more revenue
  (ties are allowed).

Optimality is stated for unnormalised mass vectors; `isOptimal_smul_iff` shows this is the same
as optimality for the normalised (posterior) distribution of a positive-mass segment.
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

open Finset BigOperators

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

/-- Support of a (sub)market: the types with strictly positive mass. -/
def supp (x : Fin n → ℝ) : Finset (Fin n) := univ.filter fun j => 0 < x j

variable (V : Valuations n)

/-- Revenue (= profit, zero marginal cost) of posting price `V.v i` in market `x`. -/
def revenue (x : Fin n → ℝ) (i : Fin n) : ℝ := V.v i * tail x i

/-- Revenue of an arbitrary real price `p`: buyers with `p ≤ v j` buy. -/
def revenueAt (x : Fin n → ℝ) (p : ℝ) : ℝ := p * ∑ j ∈ univ.filter (fun j => p ≤ V.v j), x j

/-- Weak optimality of price index `i` in market `x` (ties allowed). -/
def IsOptimal (x : Fin n → ℝ) (i : Fin n) : Prop := ∀ j, revenue V x j ≤ revenue V x i

/-- Consumer surplus generated in market `x` when the price index is `i`. -/
def consumerSurplus (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Ici i, x j * (V.v j - V.v i)

/-- Total surplus generated in market `x` when the price index is `i`. -/
def totalSurplus (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Ici i, x j * V.v j

/-- Efficient (first-best) total surplus `∑ j x j * v j`. -/
def efficientSurplus (x : Fin n → ℝ) : ℝ := ∑ j, x j * V.v j

/-- Uniform-price monopoly profit `max_i revenue x i` (equal to `0` when `n = 0`). -/
noncomputable def monopolyProfit (x : Fin n → ℝ) : ℝ := ⨆ i, revenue V x i

/-! ### Segmentations -/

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
