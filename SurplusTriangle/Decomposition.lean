module

public import SurplusTriangle.EqualRevenue

/-!
# Profit-preserving decomposition by greedy support peeling (BBM 2015, Section II.C)

Fix a price index `i₀` that is optimal in the current residual market `r`. If `r ≠ 0`, then
`i₀` lies in the support `S` of `r` (strict domination of off-support prices,
`IsOptimal.mem_supp`). Let `e` be the equal-revenue law on `S`, and remove the largest
nonnegative multiple `λ • e` with `r - λ • e ≥ 0`; at least one valuation leaves the support.
On prices still supported in the residual, revenue differences are unchanged (`e` has equal
revenue on `S`), and prices outside the support are dominated by the next supported valuation,
so `i₀` remains optimal in the residual. Iterating (strong induction on the support size)
decomposes `r` into finitely many submarkets, in each of which every supported price and `i₀`
are optimal.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} (V : Valuations n)

/-- A submarket in which every supported price, and the reference price `i₀`, are optimal. -/
structure GoodSegment (i₀ : Fin n) (x : Fin n → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  supp_optimal : ∀ j ∈ supp x, IsOptimal V x j
  ref_optimal : IsOptimal V x i₀

/-- A submarket in which every supported price and every price of `P` is optimal. -/
structure GoodSegmentOn (P : Finset (Fin n)) (x : Fin n → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  supp_optimal : ∀ j ∈ supp x, IsOptimal V x j
  ref_optimal : ∀ p ∈ P, IsOptimal V x p

/-- One peeling step, keeping every price of `P` optimal. -/
theorem peel_step_on {P : Finset (Fin n)} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) (hne : r ≠ 0)
    (hopt : ∀ p ∈ P, IsOptimal V r p) :
    ∃ x r' : Fin n → ℝ, GoodSegmentOn V P x ∧ (∀ j, 0 ≤ r' j) ∧ r = x + r' ∧
      (supp r').card < (supp r).card ∧ ∀ p ∈ P, IsOptimal V r' p := by
  set S := supp r with hSdef
  have hPS : ∀ p ∈ P, p ∈ S := fun p hp => (hopt p hp).mem_supp V hr hne
  have hS : S.Nonempty := exists_mem_supp_of_ne_zero hr hne
  obtain ⟨e, hepos, hezero, herev⟩ := exists_equalRevenue V S hS
  obtain ⟨j₀, hj₀, hmin⟩ := S.exists_min_image (fun j => r j / e j) hS
  set c := r j₀ / e j₀
  have hc : 0 < c := div_pos (mem_supp_iff.1 hj₀) (hepos j₀ hj₀)
  have hle : ∀ j, c * e j ≤ r j := by
    intro j
    by_cases hj : j ∈ S
    · have := hmin j hj
      rwa [le_div_iff₀ (hepos j hj)] at this
    · rw [hezero j hj, mul_zero]; exact hr j
  have he_nonneg : ∀ j, 0 ≤ e j := fun j => by
    by_cases hj : j ∈ S
    · exact (hepos j hj).le
    · exact (hezero j hj).ge
  refine ⟨c • e, r - c • e, ?_, ?_, by abel, ?_, ?_⟩
  · -- the extracted submarket is a scaled equal-revenue law
    have hsupp : supp (c • e) ⊆ S := fun j hj => by
      by_contra hjS
      have := mem_supp_iff.1 hj
      simp [hezero j hjS] at this
    have hconst : ∀ j ∈ supp (c • e), ∀ k ∈ supp (c • e),
        revenue V (c • e) k ≤ revenue V (c • e) j := by
      intro j hj k hk
      rw [revenue_smul, revenue_smul, herev j (hsupp hj), herev k (hsupp hk)]
    have hnn : ∀ j, 0 ≤ (c • e) j := fun j => mul_nonneg hc.le (he_nonneg j)
    refine ⟨hnn, fun j hj => isOptimal_of_supp V hnn (hconst j hj), fun p hp => ?_⟩
    refine isOptimal_of_supp V hnn fun k hk => ?_
    rw [revenue_smul, revenue_smul, herev k (hsupp hk), herev p (hPS p hp)]
  · intro j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hle j]
  · -- `j₀` leaves the support
    have hsub : supp (r - c • e) ⊆ S.erase j₀ := by
      intro j hj
      have hpos := mem_supp_iff.1 hj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpos
      refine mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl
        have : c * e j = r j := by
          simp only [c]; field_simp [(hepos j hj₀).ne']
        linarith
      · by_contra hjS
        rw [eq_zero_of_not_mem_supp hr hjS, hezero j hjS] at hpos
        simp at hpos
    calc (supp (r - c • e)).card ≤ (S.erase j₀).card := card_le_card hsub
      _ < S.card := card_erase_lt_of_mem hj₀
  · -- the reference prices stay optimal in the residual
    intro p hp
    have hnn : ∀ j, 0 ≤ (r - c • e) j := fun j => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hle j]
    refine isOptimal_of_supp V hnn fun k hk => ?_
    have hkS : k ∈ S := by
      by_contra hkS
      have := mem_supp_iff.1 hk
      simp [eq_zero_of_not_mem_supp hr hkS, hezero k hkS] at this
    rw [revenue_sub, revenue_sub, revenue_smul, revenue_smul, herev k hkS, herev p (hPS p hp)]
    linarith [hopt p hp k]

/-- One peeling step. -/
theorem peel_step {i₀ : Fin n} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) (hne : r ≠ 0)
    (hopt : IsOptimal V r i₀) :
    ∃ x r' : Fin n → ℝ, GoodSegment V i₀ x ∧ (∀ j, 0 ≤ r' j) ∧ r = x + r' ∧
      (supp r').card < (supp r).card ∧ IsOptimal V r' i₀ := by
  obtain ⟨x, r', hx, hr', hsum, hlt, hopt'⟩ :=
    peel_step_on V (P := {i₀}) hr hne (by simpa using hopt)
  exact ⟨x, r', ⟨hx.nonneg, hx.supp_optimal, hx.ref_optimal i₀ (mem_singleton_self _)⟩, hr', hsum,
    hlt, hopt' i₀ (mem_singleton_self _)⟩

/-- **Greedy decomposition** keeping a whole set `P` of reference prices optimal. -/
theorem exists_decomposition_on (P : Finset (Fin n)) :
    ∀ (k : ℕ) (r : Fin n → ℝ), (∀ j, 0 ≤ r j) → (supp r).card ≤ k → (∀ p ∈ P, IsOptimal V r p) →
      ∃ (m : ℕ) (x : Fin m → Fin n → ℝ), (∀ l, GoodSegmentOn V P (x l)) ∧ ∑ l, x l = r := by
  intro k
  induction k with
  | zero =>
    intro r hr hcard _
    refine ⟨0, Fin.elim0, fun l => l.elim0, ?_⟩
    have : supp r = ∅ := card_eq_zero.1 (Nat.le_zero.1 hcard)
    funext j
    simp [eq_zero_of_not_mem_supp hr (this ▸ notMem_empty j)]
  | succ k ih =>
    intro r hr hcard hopt
    by_cases hne : r = 0
    · exact ⟨0, Fin.elim0, fun l => l.elim0, by simp [hne]⟩
    obtain ⟨x, r', hx, hr', hsum, hlt, hopt'⟩ := peel_step_on V hr hne hopt
    obtain ⟨m, y, hy, hysum⟩ := ih r' hr' (by omega) hopt'
    refine ⟨m + 1, Fin.cons x y, fun l => ?_, ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hx
      · simpa using hy l
    · rw [Fin.sum_univ_succ]; simp [hysum, hsum]

/-- **Greedy decomposition.** Any nonnegative market in which `i₀` is optimal is a finite sum
of good segments for `i₀`. -/
theorem exists_decomposition (i₀ : Fin n) :
    ∀ (k : ℕ) (r : Fin n → ℝ), (∀ j, 0 ≤ r j) → (supp r).card ≤ k → IsOptimal V r i₀ →
      ∃ (m : ℕ) (x : Fin m → Fin n → ℝ), (∀ l, GoodSegment V i₀ (x l)) ∧ ∑ l, x l = r := by
  intro k
  induction k with
  | zero =>
    intro r hr hcard _
    refine ⟨0, Fin.elim0, fun l => l.elim0, ?_⟩
    have : supp r = ∅ := card_eq_zero.1 (Nat.le_zero.1 hcard)
    funext j
    simp [eq_zero_of_not_mem_supp hr (this ▸ notMem_empty j)]
  | succ k ih =>
    intro r hr hcard hopt
    by_cases hne : r = 0
    · exact ⟨0, Fin.elim0, fun l => l.elim0, by simp [hne]⟩
    obtain ⟨x, r', hx, hr', hsum, hlt, hopt'⟩ := peel_step V hr hne hopt
    obtain ⟨m, y, hy, hysum⟩ := ih r' hr' (by omega) hopt'
    refine ⟨m + 1, Fin.cons x y, fun l => ?_, ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hx
      · simpa using hy l
    · rw [Fin.sum_univ_succ]; simp [hysum, hsum]

end SurplusTriangle

end
