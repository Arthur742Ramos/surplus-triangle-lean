# surplus-triangle-lean

Lean 4 / Mathlib formalization of the finite surplus triangle for third-degree price
discrimination, and of Kuwahara's Example 1 on posterior-identified segmentations.

All statements listed under "Coverage" are proved with no `sorry`, no `admit`, and no new axioms.
The only exceptions are the intentional `sorry` placeholders in the Comparator challenge file
`Challenge.lean`, which is not part of the library.

## Sources (published mathematics, credited to the original authors)

* Dirk Bergemann, Benjamin Brooks, Stephen Morris, *The Limits of Price Discrimination*,
  American Economic Review 105(3), 921–957 (2015), DOI
  [10.1257/aer.20130848](https://doi.org/10.1257/aer.20130848). Theorem 1 (the surplus
  triangle) and the constructive argument of Section II.C (equal-revenue segments obtained by
  greedy extraction, then pricing at the lowest or highest supported valuation) are theirs.
* Keita Kuwahara, *A Note on "The Limits of Price Discrimination" by Bergemann, Brooks, and
  Morris*, arXiv:[2601.07452v1](https://arxiv.org/abs/2601.07452v1). Example 1 is theirs.

This repository machine-checks these results in one finite model, described below. The proofs
follow the published arguments. Lean-specific choices, such as labelled segments and the
induction used to build the equal-revenue law, are ours.

## Model

* `Valuations n`: valuations `0 < v 0 < v 1 < ⋯ < v (n-1)`, for any `n`.
* Zero marginal cost. Prices lie on the valuation grid and are indexed by `Fin n`. A buyer of
  type `j` buys at price index `i` iff `i ≤ j` (purchase at equality). Off-grid real prices are
  weakly dominated by a grid price (`revenueAt_le_exists`).
* `Market n`: a prior, i.e. a probability vector on types.
* `Segmentation μ L`: a finite label type `L` and nonnegative joint masses `mass l j` whose sum
  over labels is the prior. Labels are **not** identified by their posterior, so two labels may
  have the same conditional distribution.
* Pricing is one deterministic price index per label. It is optimal (`Segmentation.Optimal`) if
  in every positive-mass segment it weakly maximizes revenue (ties allowed).
  `isOptimal_smul_iff` shows that optimality of an unnormalized segment is the same as optimality
  of its posterior.
* `RandomizedPricing σ`: a price distribution per label. It is optimal if every price used with
  positive probability in a positive-mass segment is optimal there.
* `Achievable V μ u π`: some finite labelled segmentation with an optimal deterministic price per
  label has consumer surplus `u` and producer surplus `π`.
* `SurplusTriangleSet V μ = {(u, π) | 0 ≤ u ∧ π* ≤ π ∧ u + π ≤ w*}`, where
  `π* = monopolyProfit V μ.mass` (uniform-price monopoly profit) and
  `w* = efficientSurplus V μ.mass`.

## Coverage

| Result | Lean name | File |
|---|---|---|
| **BBM Theorem 1**: `Achievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ`, for every `n`, including the degenerate triangle `w* = π*` | `achievable_iff_mem_triangle`, `achievableSet_eq_triangle` | `Sufficiency.lean` |
| Necessity: `u ≥ 0`, `π ≥ π*`, `u + π ≤ w*` | `achievable_mem_triangle` (with `consumerSurplus_nonneg`, `monopolyProfit_le_producerSurplus`, `surplus_le_efficient`) | `Necessary.lean` |
| Off-support prices: weak domination by the next supported valuation, strict when the price is unsupported; an optimal price of a nonzero market lies in its support | `revenue_le_next_supported`, `IsOptimal.mem_supp`, `isOptimal_of_supp` | `Lemmas.lean` |
| Equal-revenue law on any nonempty support (equal revenue at every supported price) | `exists_equalRevenue` | `EqualRevenue.lean` |
| Greedy support peeling: remove the largest multiple of the equal-revenue law; the support strictly shrinks; the prior-optimal price stays optimal in the residual | `peel_step`, `exists_decomposition` | `Decomposition.lean` |
| Corner `(0, π*)`: every extracted segment priced at its maximum supported valuation | `achievable_minCorner` | `Sufficiency.lean` |
| Corner `(w* − π*, π*)`: every extracted segment priced at its minimum supported valuation | `achievable_consumerCorner` | `Sufficiency.lean` |
| Corner `(0, w*)`: full revelation | `achievable_fullRevelation` | `Sufficiency.lean` |
| Convex combinations of achievable pairs are achievable | `achievable_mix3` | `Sufficiency.lean` |
| Randomized pricing splits by realized price into labels, preserving CS, PS and the joint law | `achievable_of_randomized`, `RandomizedPricing.split_*` | `Randomized.lean` |
| Kuwahara Example 1: no posterior-identified segmentation with deterministic optimal prices induces the joint law | `Kuwahara.kuwahara_no_posteriorIdentified` | `Kuwahara.lean` |
| Kuwahara Example 1: realized by Kuwahara's randomized rule and by two labels with the same posterior | `Kuwahara.kuwahara_example1`, `Kuwahara.kuwahara_labelled` | `Kuwahara.lean` |
| Concrete instance: valuations `1, 2, 3` with uniform prior, `π* = 4/3`, `w* = 2` | `Example123.achievable_iff` | `Examples.lean` |

### Proof outline of sufficiency (BBM Section II.C)

Fix a price `i₀` that is optimal for the prior. While the residual market `r` is nonzero:
1. `i₀` lies in the support `S` of `r`. An unsupported price is strictly beaten by the next
   supported valuation, or earns zero while some supported price earns a positive amount.
2. Let `e` be the equal-revenue law on `S`, with tails proportional to `1 / v` at the next
   supported valuation. Extract `λ e` with `λ = min_{j∈S} r j / e j`. The residual is
   nonnegative and loses at least one supported valuation.
3. On the residual's support, revenue differences are unchanged because `e` has equal revenue on
   `S`. Unsupported prices are dominated by the next supported valuation. So `i₀` stays optimal.

Every extracted segment has all of its supported prices and `i₀` optimal, so any supported price
earns that segment the same revenue as `i₀`, and total profit is `π*`. Pricing at the top of
each support gives zero consumer surplus. Pricing at the bottom gives efficient trade, so the
consumer surplus is `w* − π*`. Full revelation gives `(0, w*)`. Barycentric coordinates
`((w* − u − π)/D, u/D, (π − π*)/D)` with `D = w* − π*` express any triangle point as a convex
combination of the three corners. The case `D = 0` is handled separately.

### About Kuwahara's Example 1

Valuations `{1, 2}` with prior `(1/2, 1/2)`. The price is `1` or `2` with probability `1/2`
each, independently of the valuation. Both prices are optimal, and the posterior given either
price is the prior, so the posterior means coincide. The joint law of (valuation, price) is `1/4`
on each cell.

A segmentation is *posterior-identified* (`Segmentation.PosteriorIdentified`) if distinct
positive-mass labels have distinct posteriors. With one deterministic price per label, the price
is then a function of the posterior. We prove that no such segmentation with optimal prices
induces the joint law. Two labels with the same posterior, priced at `1` and `2`, do induce it.
Splitting Kuwahara's randomized rule by realized price produces such a labelled segmentation.

**This is not a counterexample to the surplus triangle.** It concerns BBM's claim that every
segmentation with an optimal pricing rule has a corresponding *direct* segmentation inducing the
same joint law. Kuwahara's note states that the main result, Theorem 1, is unaffected. Here the
example's surplus pair `(1/4, 1)` lies in the triangle (`kuwahara_surplus_mem_triangle`).

## Build, tests and audits

```
lake exe cache get
lake build                        # library (default target)
lake test                         # SurplusTriangleTest: public-API and axiom tests
scripts/check_no_sorry.sh         # no sorry / admit / axiom declarations in library and tests
lake comparator                   # Comparator gate (needs bubblewrap), see below
```

* Pinned toolchain: Lean `v4.36.0` with Mathlib tag `v4.36.0`. The only dependency is Mathlib.
* `SurplusTriangleTest/PublicApi.lean` checks the advertised statements through the single public
  entry point `import SurplusTriangle`.
* `SurplusTriangleTest/Axioms.lean` uses `#guard_msgs` on `#print axioms`, so the test build
  fails unless every audited theorem depends exactly on `propext`, `Classical.choice` and
  `Quot.sound`.

### Comparator gate (separate from the library)

`Challenge.lean` states three theorems with `sorry`: BBM Theorem 1, Kuwahara Example 1
impossibility, and Kuwahara Example 1 labelled realization. The statements use only the
definitions in `SurplusTriangle/Basic.lean` and `SurplusTriangle/Direct.lean`, which contain no
theorems. `Solution.lean` proves them from the library. `comparator.json` permits only `propext`,
`Quot.sound` and `Classical.choice`. `lake comparator` (built into Lake since Lean v4.35)
builds both modules in a bubblewrap sandbox, checks that the statements agree, audits the axioms
and replays the solution through the kernel. The package is not registered anywhere.

## Known limitations

* Prices are restricted to the valuation grid. `revenueAt_le_exists` justifies this, but
  segmentations with off-grid prices are not modeled.
* Segment optimality is stated for unnormalized masses, which is equivalent to optimality for the
  posterior (`isOptimal_smul_iff`).
* `monopolyProfit` is defined as a supremum over grid prices. When `n = 0` it is `0`, but there
  is no prior market in that case.
* Kuwahara's general results (Theorem 2, Proposition 1) are not formalized, only Example 1.
