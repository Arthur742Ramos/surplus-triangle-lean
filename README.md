# surplus-triangle-lean

Lean 4 / Mathlib formalization of the finite surplus triangle for third-degree price
discrimination, and of Kuwahara's results on direct (posterior-identified) segmentations:
Example 1, Proposition 1 and Theorem 2.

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
  Morris*, arXiv:[2601.07452v1](https://arxiv.org/abs/2601.07452v1). Example 1,
  Proposition 1, Theorem 2 and the supporting Lemmas 2, 3 and 8 are theirs.

This repository machine-checks these results in one finite model, described below. The proofs
follow the published arguments where they are given in enough detail. Lean-specific choices,
such as labelled segments and the induction used to build the equal-revenue law, are ours. The
explicit segmentation used in the Lean proof of Kuwahara's Lemma 8 (see below) is our own
construction; it proves the same statement but is not claimed to be the paper's.

## Model

* `Valuations n`: valuations `0 < v 0 < v 1 < ⋯ < v (n-1)`, for any `n`.
* Zero marginal cost. Prices lie on the valuation grid and are indexed by `Fin n`. A buyer of
  type `j` buys at price index `i` iff `i ≤ j` (purchase at equality). Arbitrary real prices are
  treated in `RealPrices.lean` and give the same achievable set (see Coverage).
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
| BBM Theorem 1 with arbitrary real prices: a real price optimal against all real prices in a positive-mass segment lies on the valuation grid, and `AchievableReal` (one real price per label) gives the same set | `achievableReal_iff`, `achievableReal_iff_mem_triangle`, `eq_grid_of_isOptimalReal`, `isOptimalReal_grid_iff` | `RealPrices.lean` |
| Kuwahara Lemma 2: with full support, every triangle point with `π > π*` is attained by a direct segmentation | `direct_of_monopolyProfit_lt` | `KuwaharaDirect.lean` |
| Kuwahara Lemma 3: if every price is optimal at the prior, a direct segmentation with profit `π*` has consumer surplus `CS(μ, k)` for some price `k` | `exists_eq_consumerSurplus_of_direct` | `KuwaharaDirect.lean` |
| Kuwahara Lemma 8: with full support, `n ≥ 2` and prior `≠ x^V`, every `(u, π*)` with `0 ≤ u ≤ w* − π*` is attained by a direct segmentation | `direct_of_profit_eq` (cases `direct_of_profit_eq_extreme`, `direct_of_profit_eq_general`) | `KuwaharaDirect.lean` |
| **Kuwahara Proposition 1**: at the prior `x^V`, `(u, π)` is direct-achievable iff `0 ≤ u`, `π* < π`, `u + π ≤ w*`, or `π = π*` and `u = CS(x^V, k)` for some `k` | `kuwahara_prop1` | `KuwaharaDirect.lean` |
| **Kuwahara Theorem 2**: with full support and `n ≥ 2`, direct segmentations attain exactly the triangle iff the prior is not `x^V` | `kuwahara_theorem2` | `KuwaharaDirect.lean` |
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

### Kuwahara's Theorem 2 and Proposition 1

A *direct* segmentation (`DirectAchievable`) has labels `Fin n`, charges price `k` in segment
`k`, is optimal, and is posterior-identified. `xV V h` is the equal-revenue prior
(`x^V_k = v_0 / v_k − v_0 / v_{k+1}`), the unique prior at which every price is optimal
(`eq_xV_iff`). Both results assume a full-support prior (`Market.FullSupport`).

* Lemma 2 mixes full revelation with a labelled segmentation and merges labels by price.
* Lemma 8, extreme case (lowest and highest valuation both optimal, prior `μ ≠ x^V`;
  `direct_of_profit_eq_extreme`):
  * Let `e > 0` be the full-support equal-revenue law (every price earns the same revenue), let
    `c = min_j μ_j / e_j`, attained at `j₀`, and set `z₁ = c e`, `z₂ = μ − z₁`. Then `z₂ ≥ 0`,
    `z₂ j₀ = 0`, and `z₂ ≠ 0` since otherwise `μ = c e` would make every price optimal, i.e.
    `μ = x^V`. Every price earns revenue `c` on `z₁`, so revenue on `z₂` is revenue on `μ` minus
    the constant `c`; hence both the lowest and the highest price stay optimal on `z₂`.
  * Let `C_i` be the consumer surplus of `z_i` at the lowest price. Both are positive: `z₁` has
    mass at the highest valuation, and so does `z₂`, because the highest price is optimal for the
    nonzero residual `z₂` and therefore lies in its support. Moreover
    `C₁ + C₂ = CS(μ, lowest) = w* − π* =: D`.
  * Weights (`exists_weights`): for `0 < u < D` put `s = u / D`,
    `τ = min((1 − s) / C₂, s / C₁) > 0`, `a = s + τ C₂`, `b = s − τ C₁`. Then `a, b ∈ [0, 1]`,
    `a > b` and `a C₁ + b C₂ = u`. For `u = 0` take `a = b = 0`; for `u = D` take `a = b = 1`.
  * Segments: `A = a z₁ + b z₂` priced at the lowest valuation and
    `B = (1 − a) z₁ + (1 − b) z₂` priced at the highest; `A + B = μ`. Both prices are optimal in
    each segment, total profit is `c + R(z₂) = π*`, and `B` gives zero consumer surplus at the
    highest price, so consumer surplus is `a C₁ + b C₂ = u`.
  * Distinct posteriors: if both have positive mass and equal normalized posteriors, then
    `A = λ B` with `λ > 0`. At `j₀` (where `z₂ = 0`) cancel `z₁ j₀ > 0` to get `a = λ (1 − a)`.
    At a coordinate `j` with `z₂ j > 0`, cancel the `z₁` term using that identity to get
    `b = λ (1 − b)`. Both give `a = b = λ / (1 + λ)`, contradicting `a ≠ b`. At the endpoints
    `a = b = 0` or `a = b = 1`, only `B` or only `A` has positive mass, so no pair of distinct
    positive-mass segments needs comparing.
* Lemma 8, general case (our construction): let `P` be the set of prior-optimal prices,
  `a = min P` and `b = max P`. Peel off small multiples of the equal-revenue laws ("tags") on `P`
  and on `P ∪ {k}` for each `k ∉ P`, decompose the rest greedily while keeping all of `P` optimal
  (`exists_decomposition_on`), randomize each segment between its lowest and highest supported
  price, split by realized price and merge by price. Every component keeps all of `P` optimal, and
  a price outside the support of a positive-weight component is strictly worse than `P` in the
  merged segment (`not_isOptimal_of_component`). Equal posteriors would give equal optimal prices
  (`isOptimal_iff_of_posterior_eq`), so:
  * a segment priced `k ∉ P` contains the tag on `P ∪ {k}`, so no other price outside `P` is
    optimal there; a segment priced in `P` contains the tag on `P`, so no price outside `P` is
    optimal there. This separates every pair of prices except `a` and `b`;
  * only `a` and `b` occur as prices in `P`. When `a < b` and both segments have positive mass,
    each has exactly `P` as its set of optimal prices, so optimal prices do not separate them.
    Since the lowest and highest valuation are not both in `P`, one of them, say the lowest
    (`0 ∉ P`), gets zero mass in the segment priced `a` (all its components have lowest supported
    price `a > 0`) and positive mass in the segment priced `b` (from the tag on `P ∪ {0}`, whose
    highest supported price is `b`). Symmetrically, if the highest valuation is not in `P`, the tag
    on `P ∪ {n - 1}` gives it positive mass only in the segment priced `a`. Normalization keeps
    zero and positive entries apart, so the posteriors differ (`eq_zero_iff_of_posterior_eq`).
* Theorem 2 combines Lemmas 2, 3 and 8. At `x^V` the profit-`π*` edge contains only finitely
  many direct points, while it is a nondegenerate segment of the triangle.

## Build, tests and audits

```
lake exe cache get
lake build                        # library (default target)
lake test                         # SurplusTriangleTest: public-API and axiom tests
scripts/check_no_sorry.sh         # no sorry / admit / axiom declarations in library and tests
lake comparator                   # Comparator gate (needs bubblewrap), see below
```

* Pinned toolchain: Lean `v4.36.0` with Mathlib tag `v4.36.0`. The only dependency is Mathlib.
* Every file is a Lean module (`module` / `public import`) importing only the specific Mathlib
  modules it needs; nothing imports all of `Mathlib`.
* `SurplusTriangleTest/PublicApi.lean` checks the advertised statements through the single public
  entry point `import SurplusTriangle`.
* `SurplusTriangleTest/Axioms.lean` uses `#guard_msgs` on `#print axioms`, so the test build
  fails unless every audited theorem depends exactly on `propext`, `Classical.choice` and
  `Quot.sound`.

### Comparator gate (separate from the library)

`Challenge.lean` states five theorems with `sorry`: BBM Theorem 1, Kuwahara Example 1
impossibility, Kuwahara Example 1 labelled realization, Kuwahara Theorem 2 and Kuwahara
Proposition 1. It is self-contained: it imports only Mathlib (the import list of
`SurplusTriangle/Basic.lean`) and none of this project's modules. It restates verbatim, under the
same names, the statement-bearing definitions of `SurplusTriangle/Basic.lean` and
`SurplusTriangle/Direct.lean`. `Solution.lean` imports the library and proves the five statements.

`comparator.json` permits only `propext`, `Quot.sound` and `Classical.choice`, and leaves
`definition_names` empty on purpose. In Comparator a name in `definition_names` is a *definition
hole*: its value is left to the solution and only its type is compared. With the list empty,
Comparator follows every constant the five statements mention and requires the Challenge copy
and the library constant to be identical, value included. So a Challenge definition that
drifts from the library is rejected (`Const does not match between challenge and target ...`).

`lake comparator` (built into Lake since Lean v4.35) builds both modules in a bubblewrap
sandbox, compares them, audits the axioms and replays the solution through the kernel.

### Palomar packaging

* `formalization.yaml` (schema v0.4) records authorship, sources, AI use, review status and
  the alignment of the five Comparator statements with the cited results.
* `.github/workflows/palomar-preflight.yml` runs the full mechanical preflight of the pinned
  PalomarSubmission pipeline (`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, profile
  `palomar-standard-v1`) on every branch push and on `workflow_dispatch`. It is advisory, holds
  no Palomar credentials, and uploads the report as the artifact `mechanical-report-<request_id>`.
  The package has not been submitted to or registered with Palomar.

## Known limitations

* Only finitely many valuation types and finite label sets are modeled; BBM's continuum results
  are not covered.
* Segment optimality is stated for unnormalized masses, which is equivalent to optimality for the
  posterior (`isOptimal_smul_iff`).
* `monopolyProfit` is defined as a supremum over grid prices. When `n = 0` it is `0`, but there
  is no prior market in that case.
* Kuwahara's Theorem 2 and Proposition 1 are formalized under the full-support assumption, with
  `n ≥ 2` for Theorem 2.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
