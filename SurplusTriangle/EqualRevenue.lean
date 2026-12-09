module

public import SurplusTriangle.Lemmas

/-!
# Equal-revenue laws

For a nonempty set `S` of valuation types, the *equal-revenue law on `S`* is a nonnegative mass
vector supported exactly on `S` such that every price in `S` yields the same revenue (normalised
to `1`). Its upper tails are `1 / v s(i)` where `s(i)` is the least element of `S` above `i`
(so the normalised law, with total mass one, has tails `min S / v`, as in BBM Section II.C).

We construct it by induction on `S`, inserting a new minimum `a` below `S` and adding mass
`1 / v a - 1 / v (min S)` at `a`.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} (V : Valuations n)

lemma tail_single (a i : Fin n) (c : ℝ) : tail (Pi.single a c) i = if i ≤ a then c else 0 := by
  unfold tail
  rw [Finset.sum_pi_single']
  simp [mem_Ici]

/-- Existence of the equal-revenue law on a nonempty support `S`. -/
theorem exists_equalRevenue (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ e : Fin n → ℝ, (∀ j ∈ S, 0 < e j) ∧ (∀ j ∉ S, e j = 0) ∧ ∀ i ∈ S, revenue V e i = 1 := by
  induction S using Finset.induction_on_min with
  | empty => exact absurd hS (by simp)
  | insert a s has ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (has a h)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨Pi.single a (1 / V.v a), ?_, ?_, ?_⟩
      · intro j hj
        rw [insert_empty_eq, mem_singleton] at hj
        subst hj; simpa using V.pos j
      · intro j hj
        rw [insert_empty_eq, mem_singleton] at hj
        simp [hj]
      · intro i hi
        rw [insert_empty_eq, mem_singleton] at hi
        subst hi
        simp only [revenue, tail_single, le_refl, ite_true]
        field_simp [(V.pos i).ne']
    · obtain ⟨e, hpos, hzero, hrev⟩ := ih hs
      set m := s.min' hs
      have hm : m ∈ s := s.min'_mem hs
      have ham : a < m := has m hm
      set c := 1 / V.v a - 1 / V.v m
      have hc : 0 < c := sub_pos.2 (one_div_lt_one_div_of_lt (V.pos a) (V.strictMono ham))
      refine ⟨e + Pi.single a c, ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.1 hj with rfl | hj
        · simp [hzero j ha, hc]
        · have hja : j ≠ a := fun h => ha (h ▸ hj)
          simp [hja, hpos j hj]
      · intro j hj
        have hja : j ≠ a := fun h => hj (h ▸ mem_insert_self a s)
        have hjs : j ∉ s := fun h => hj (mem_insert_of_mem h)
        simp [hja, hzero j hjs]
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · -- revenue at the new minimum
          have htail : tail e i = tail e m := by
            refine tail_eq_of_zero_between ham.le fun j hij hjm => hzero j fun hj => ?_
            exact absurd (s.min'_le j hj) (not_le.2 hjm)
          have hm1 := hrev m hm
          unfold revenue at hm1
          have htm : tail e m = 1 / V.v m := by
            field_simp [(V.pos m).ne'] at hm1 ⊢; linarith
          simp only [revenue, tail_add, tail_single, le_refl, ite_true, htail, htm, c]
          field_simp [(V.pos i).ne']
          ring
        · have hia : ¬ i ≤ a := not_le.2 (has i hi)
          simp only [revenue, tail_add, tail_single, hia, ite_false, add_zero]
          exact hrev i hi

end SurplusTriangle

end
