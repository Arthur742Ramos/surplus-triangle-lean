# surplus-triangle-lean

Lean 4 / Mathlib formalization of the finite surplus triangle for third-degree price
discrimination.

**Status: milestone 1 (work in progress).** Necessity, randomized-to-labelled splitting, and
Kuwahara's Example 1 are proved. Sufficiency (the constructive Section II.C argument) is
**not yet formalized**; see "Coverage" below.

## Sources (published mathematics, credited to the original authors)

* Dirk Bergemann, Benjamin Brooks, Stephen Morris, *The Limits of Price Discrimination*,
  American Economic Review 105(3), 921–957 (2015), DOI
  [10.1257/aer.20130848](https://doi.org/10.1257/aer.20130848). Theorem 1 (the surplus
  triangle) and the constructive argument of Section II.C are theirs.
* Keita Kuwahara, *A Note on "The Limits of Price Discrimination" by Bergemann, Brooks, and
  Morris*, arXiv:[2601.07452v1](https://arxiv.org/abs/2601.07452v1). Example 1 is theirs.

This repository only machine-checks these results in one specific finite model.

## Model

* Valuations `0 < v 0 < v 1 < ⋯ < v (n-1)` (`Valuations n`), any `n`.
* Zero marginal cost; prices on the valuation grid, indexed by `Fin n`; a buyer of type `j`
  buys at price index `i` iff `i ≤ j` (purchase at equality). Off-grid prices are weakly
  dominated (`revenueAt_le_exists`).
* Prior: a probability vector `μ : Market n`.
* Segmentation (`Segmentation μ L`): a finite label type `L` with nonnegative joint masses
  `mass l j` whose label-sum is the prior. Labels are **not** identified by their posterior.
* Pricing: one deterministic price index per label; it is optimal if in every
  positive-mass segment it weakly maximizes revenue (ties allowed). Optimality of an
  unnormalized segment equals optimality of its posterior (`isOptimal_smul_iff`).
* Randomized pricing (`RandomizedPricing σ`): a price distribution per label.
* `Achievable V μ u π`: some finite labelled segmentation with an optimal deterministic price per
  label has consumer surplus `u` and producer surplus `π`.
* `SurplusTriangleSet V μ = {(u, π) | 0 ≤ u ∧ π* ≤ π ∧ u + π ≤ w*}` with
  `π* = monopolyProfit V μ.mass`, `w* = efficientSurplus V μ.mass`.

## Coverage

| Result | Lean name | Status |
|---|---|---|
| Necessity: `u ≥ 0`, `π ≥ π*`, `u + π ≤ w*` | `achievable_mem_triangle` | proved |
| Randomized pricing splits by price into labels (same CS, PS, joint law) | `achievable_of_randomized`, `RandomizedPricing.split_*` | proved |
| Kuwahara Ex. 1: no posterior-identified deterministic segmentation induces the joint law | `Kuwahara.kuwahara_no_posteriorIdentified` | proved |
| Kuwahara Ex. 1: realised by labelled segments / randomized pricing | `Kuwahara.kuwahara_labelled`, `Kuwahara.kuwahara_example1` | proved |
| Sufficiency (three corners, convex combination, full iff) | — | **not yet** |

### About Kuwahara's Example 1

Valuations `{1, 2}`, prior `(1/2, 1/2)`, price `1` or `2` with probability `1/2` each,
independently of the valuation; both prices are optimal and the posterior given either price is
the prior. The joint law of (valuation, price) is `1/4` on each cell. We prove no
segmentation in which distinct positive-mass segments have distinct posteriors and each carries
one optimal deterministic price induces this law, whereas two labels with the same posterior do.

**This is not a counterexample to the surplus triangle.** It concerns the claim that every
segmentation with an optimal pricing rule has a corresponding direct segmentation with the same
joint law. Its surplus pair `(1/4, 1)` lies in the triangle (`kuwahara_surplus_mem_triangle`).

## Build and check

```
lake exe cache get
lake build SurplusTriangle SurplusTriangleTest
scripts/check_no_sorry.sh
```

Pinned toolchain: Lean `v4.36.0`, Mathlib tag `v4.36.0`; dependency: Mathlib only.
`SurplusTriangleTest/PublicApi.lean` checks statements through `import SurplusTriangle`;
`SurplusTriangleTest/Axioms.lean` uses `#guard_msgs` to require that the audited theorems depend
only on `propext`, `Classical.choice`, `Quot.sound`.
