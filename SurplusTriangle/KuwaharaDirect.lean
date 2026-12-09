module

public import SurplusTriangle.DirectLemmas
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Direct segmentations: Kuwahara (arXiv:2601.07452v1), Theorem 2 and Proposition 1

Kuwahara shows that BBM's "direct segmentation" claim fails as stated (Example 1, see
`SurplusTriangle.Kuwahara`), and characterises which surplus pairs direct segmentations reach.
With full support and at least two valuations:

* `direct_of_monopolyProfit_lt` (Kuwahara, Lemma 2): every triangle point with `π > π*` is
  attained by a direct segmentation;
* `exists_eq_consumerSurplus_of_direct` (Lemma 3): if every price is optimal at the prior
  (`μ = x^V`), a direct segmentation with profit `π*` is the trivial one-segment segmentation,
  so `u = CS(x*, k)` for some `k`;
* `direct_of_profit_eq` (Lemma 8): if `μ ≠ x^V`, every `u ∈ [0, w* - π*]` is attained with
  profit `π*`;
* `kuwahara_prop1` (Proposition 1) and `kuwahara_theorem2` (Theorem 2).

The proofs of Lemmas 2 and 3 follow Kuwahara. For Lemma 8 we use a different, elementary
construction (no relative-interior or intermediate-value argument): small "tag" equal-revenue
segments on `P` and on `P ∪ {k}` (`P` = prior-optimal prices) make the merged segments
distinguishable by their optimal prices, and the case where both the lowest and the highest
valuation are optimal is handled by an explicit two-segment construction.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} {V : Valuations n} {μ : Market n} {L : Type*} [Fintype L]

/-! ### Small helpers -/

lemma Segmentation.revenue_le_of_optimal (σ : Segmentation μ L) {p : L → Fin n}
    (hp : σ.Optimal V p) (l : L) (i : Fin n) :
    revenue V (σ.mass l) i ≤ revenue V (σ.mass l) (p l) := by
  rcases (total_nonneg (σ.nonneg l)).lt_or_eq with h | h
  · exact hp l h i
  · rw [eq_zero_of_total_eq_zero (σ.nonneg l) h.symm, revenue_zero, revenue_zero]

lemma Segmentation.sum_total (σ : Segmentation μ L) : ∑ l, total (σ.mass l) = 1 := by
  simp only [total]
  rw [sum_comm]
  simp only [σ.marginal]
  exact μ.sum_eq_one

lemma total_smul' (c : ℝ) (x : Fin n → ℝ) : total (c • x) = c * total x := by
  simp [total, mul_sum]

/-- The posterior of a positive-mass label has total mass one. -/
lemma Segmentation.total_posterior (σ : Segmentation μ L) {l : L} (h : 0 < total (σ.mass l)) :
    total (σ.posterior l) = 1 := by
  rw [Segmentation.posterior, total_smul', inv_mul_cancel₀ h.ne']

/-! ### Lemma 2: profit above `π*` -/

/-- **Kuwahara, Lemma 2.** With full support, every triangle point with `π > π*` is attained by a
direct segmentation. Mix full revelation (weight `α > 0`) with a labelled segmentation for
`(u / (1 - α), π*)` and merge labels by price: each merged segment contains a positive multiple of
the point mass at its own price, so that price is its unique optimal price, and segments with
different prices have different posteriors. -/
theorem direct_of_monopolyProfit_lt (hFS : μ.FullSupport) {u π : ℝ} (hu : 0 ≤ u)
    (hπ : monopolyProfit V μ.mass < π) (huπ : u + π ≤ efficientSurplus V μ.mass) :
    DirectAchievable V μ u π := by
  have hD : 0 < efficientSurplus V μ.mass - monopolyProfit V μ.mass := by linarith
  set α := (π - monopolyProfit V μ.mass) / (efficientSurplus V μ.mass - monopolyProfit V μ.mass)
    with hαdef
  have hα0 : 0 < α := div_pos (by linarith) hD
  have hα1 : α ≤ 1 := (div_le_one hD).2 (by linarith)
  set u' := u / (1 - α)
  have hu' : 0 ≤ u' := div_nonneg hu (sub_nonneg.2 hα1)
  have hT : (u', monopolyProfit V μ.mass) ∈ SurplusTriangleSet V μ := by
    refine ⟨hu', le_rfl, ?_⟩
    show u' + monopolyProfit V μ.mass ≤ efficientSurplus V μ.mass
    rcases hα1.lt_or_eq with h | h
    · have h1 : 0 < 1 - α := by linarith
      have : u' ≤ efficientSurplus V μ.mass - monopolyProfit V μ.mass := by
        rw [div_le_iff₀ h1, hαdef]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hD.ne']
        linarith
      linarith
    · simp only [u', h, sub_self, div_zero, zero_add]; linarith
  obtain ⟨L', _, σ', p', hopt', hcs', hps'⟩ := achievable_of_mem_triangle hT
  set τ := Segmentation.mix2 α hα0.le hα1 (fullRevelation μ) σ'
  set q : Fin n ⊕ L' → Fin n := Sum.elim id p'
  have hτopt : τ.Optimal V q := Segmentation.mix2_optimal fullRevelation_optimal hopt'
  refine ⟨τ.merge q, τ.merge_optimal hτopt, ?_, ?_, ?_⟩
  · -- the price of each merged segment is its unique optimal price
    have hstrict : ∀ k k', k' ≠ k →
        revenue V ((τ.merge q).mass k) k' < revenue V ((τ.merge q).mass k) k := by
      intro k k' hne
      rw [Segmentation.merge_mass, revenue_sum, revenue_sum]
      have hmem : (Sum.inl k : Fin n ⊕ L') ∈ univ.filter (fun l => q l = k) := by simp [q]
      refine sum_lt_sum (fun l hl => ?_) ⟨Sum.inl k, hmem, ?_⟩
      · have := τ.revenue_le_of_optimal hτopt l k'
        rwa [(mem_filter.1 hl).2] at this
      · simp only [τ, Segmentation.mix2, Sum.elim_inl, fullRevelation, revenue_smul,
          revenue_single, le_refl, ite_true]
        refine mul_lt_mul_of_pos_left ?_ hα0
        split_ifs with hk
        · exact mul_lt_mul_of_pos_right (V.strictMono (lt_of_le_of_ne hk hne)) (hFS k)
        · exact mul_pos (V.pos k) (hFS k)
    intro k k' hk hk' he
    by_contra hne
    have h1 := ((τ.merge q).isOptimal_iff_of_posterior_eq hk hk' he k').2
      ((τ.merge_optimal hτopt) k' hk')
    exact absurd (h1 k) (not_le.2 (hstrict k k' (Ne.symm hne)))
  · rw [Segmentation.merge_consumerSurplus, Segmentation.mix2_consumerSurplus,
      fullRevelation_consumerSurplus, hcs']
    rcases hα1.lt_or_eq with h | h
    · simp only [u']; field_simp [show (1 - α) ≠ 0 by linarith]; ring
    · have : u = 0 := by
        have : π = efficientSurplus V μ.mass := by
          rw [hαdef, div_eq_one_iff_eq hD.ne'] at h; linarith
        linarith
      simp [h, this]
  · rw [Segmentation.merge_producerSurplus, Segmentation.mix2_producerSurplus,
      fullRevelation_producerSurplus, hps', hαdef]
    field_simp
    ring

/-! ### Lemma 3: the equal-revenue prior -/

/-- **Kuwahara, Lemma 3.** If every price is optimal at the prior, then in a direct segmentation
with profit `π*` every positive-mass segment has every price optimal, hence posterior `x^V`; by
posterior identification there is only one such segment, which is the whole market. -/
theorem exists_eq_consumerSurplus_of_direct (hn : 0 < n) (hall : ∀ k, IsOptimal V μ.mass k)
    {u : ℝ} (h : DirectAchievable V μ u (monopolyProfit V μ.mass)) :
    ∃ k, u = consumerSurplus V μ.mass k := by
  obtain ⟨σ, hopt, hid, hu, hπ⟩ := h
  have hle : ∀ l i, revenue V (σ.mass l) i ≤ revenue V (σ.mass l) l :=
    fun l i => σ.revenue_le_of_optimal hopt l i
  -- every price is optimal in every segment
  have hallseg : ∀ l i, revenue V (σ.mass l) i = revenue V (σ.mass l) l := by
    intro l i
    have hsum : ∑ l', (revenue V (σ.mass l') l' - revenue V (σ.mass l') i) = 0 := by
      rw [sum_sub_distrib]
      have e1 : ∑ l', revenue V (σ.mass l') l' = monopolyProfit V μ.mass := hπ
      have e2 : ∑ l', revenue V (σ.mass l') i = monopolyProfit V μ.mass := by
        rw [← revenue_sum, Segmentation.sum_mass, (hall i).revenue_eq]
      rw [e1, e2, sub_self]
    have := (sum_eq_zero_iff_of_nonneg (fun l' _ => sub_nonneg.2 (hle l' i))).1 hsum l
      (mem_univ _)
    linarith
  have hpost : ∀ l, 0 < total (σ.mass l) → σ.posterior l = xV V hn := by
    intro l hl
    refine eq_xV_of_allOptimal hn (σ.total_posterior hl) fun k => ?_
    rw [σ.isOptimal_posterior_iff hl]
    intro j; rw [hallseg l j, hallseg l k]
  -- a positive-mass segment exists
  obtain ⟨k, hk⟩ : ∃ k, 0 < total (σ.mass k) := by
    by_contra hc
    push Not at hc
    have : ∑ l, total (σ.mass l) ≤ 0 := sum_nonpos fun l _ => hc l
    rw [σ.sum_total] at this; norm_num at this
  have hzero : ∀ l, l ≠ k → σ.mass l = 0 := by
    intro l hl
    by_contra hne
    have hl' : 0 < total (σ.mass l) := (total_pos_iff (σ.nonneg l)).2 hne
    exact hl (hid l k hl' hk ((hpost l hl').trans (hpost k hk).symm))
  have hk_eq : σ.mass k = μ.mass := by
    funext j
    rw [← σ.marginal j, Finset.sum_eq_single k (fun l _ hl => by rw [hzero l hl]; rfl)
      (by simp)]
  refine ⟨k, ?_⟩
  rw [← hu, Segmentation.consumerSurplus, Finset.sum_eq_single k
    (fun l _ hl => by rw [hzero l hl]; simp [consumerSurplus]) (by simp), hk_eq]
  rfl

/-- The one-segment direct segmentation: the whole market priced at `k`. -/
def singleSeg (μ : Market n) (k : Fin n) : Segmentation μ (Fin n) where
  mass l j := if l = k then μ.mass j else 0
  nonneg l j := by split_ifs; exacts [μ.nonneg j, le_rfl]
  marginal j := by simp

lemma singleSeg_mass (k l : Fin n) : (singleSeg μ k).mass l = if l = k then μ.mass else 0 := by
  funext j; simp only [singleSeg]; split_ifs <;> rfl

theorem direct_single (hall : ∀ k, IsOptimal V μ.mass k) (k : Fin n) :
    DirectAchievable V μ (consumerSurplus V μ.mass k) (monopolyProfit V μ.mass) := by
  refine ⟨singleSeg μ k, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [singleSeg_mass] at hl ⊢
    split_ifs at hl ⊢ with h
    · subst h; exact hall l
    · simp [total] at hl
  · intro l l' hl hl' _
    rw [singleSeg_mass] at hl hl'
    split_ifs at hl hl' with h h'
    · rw [h, h']
    all_goals simp [total] at *
  · rw [Segmentation.consumerSurplus, Finset.sum_eq_single k
      (fun l _ hl => by rw [singleSeg_mass, ite_eq_right hl]; simp [consumerSurplus]) (by simp),
      singleSeg_mass, ite_eq_left rfl]
    rfl
  · rw [Segmentation.producerSurplus, Finset.sum_eq_single k
      (fun l _ hl => by rw [singleSeg_mass, ite_eq_right hl]; exact revenue_zero V _) (by simp),
      singleSeg_mass, ite_eq_left rfl]
    exact (hall k).revenue_eq

/-- Direct segmentations are labelled segmentations. -/
theorem achievable_of_direct {u π : ℝ} (h : DirectAchievable V μ u π) : Achievable V μ u π := by
  obtain ⟨σ, hopt, -, hu, hπ⟩ := h
  exact ⟨Fin n, inferInstance, σ, id, hopt, hu, hπ⟩

/-- **Kuwahara, Proposition 1.** If every price is optimal at the (full-support) prior, i.e.
`μ = x^V`, a pair is attained by a direct segmentation iff either `u ≥ 0`, `π > π*`,
`u + π ≤ w*`, or `π = π*` and `u = ∑_{j ≥ k} (v j - v k) μ j` for some `k`. -/
theorem kuwahara_prop1 (hFS : μ.FullSupport) (hn : 0 < n) (hV : μ.mass = xV V hn) (u π : ℝ) :
    DirectAchievable V μ u π ↔
      (0 ≤ u ∧ monopolyProfit V μ.mass < π ∧ u + π ≤ efficientSurplus V μ.mass) ∨
      (π = monopolyProfit V μ.mass ∧ ∃ k, u = consumerSurplus V μ.mass k) := by
  have hall := (eq_xV_iff hn μ).1 hV
  constructor
  · intro h
    obtain ⟨hu, hπ, huπ⟩ := achievable_mem_triangle (achievable_of_direct h)
    rcases (show monopolyProfit V μ.mass ≤ π from hπ).lt_or_eq with h' | h'
    · exact Or.inl ⟨hu, h', huπ⟩
    · subst h'; exact Or.inr ⟨rfl, exists_eq_consumerSurplus_of_direct hn hall h⟩
  · rintro (⟨hu, hπ, huπ⟩ | ⟨rfl, k, rfl⟩)
    · exact direct_of_monopolyProfit_lt hFS hu hπ huπ
    · exact direct_single hall k

/-! ### Lemma 8, extreme case: the lowest and the highest price are both optimal -/

lemma consumerSurplus_add (x y : Fin n → ℝ) (i : Fin n) :
    consumerSurplus V (x + y) i = consumerSurplus V x i + consumerSurplus V y i := by
  simp [consumerSurplus, add_mul, sum_add_distrib]

/-- No consumer surplus at the highest price. -/
lemma consumerSurplus_top (hn : 0 < n) (x : Fin n → ℝ) :
    consumerSurplus V x ⟨n - 1, by omega⟩ = 0 := by
  have : Ici (⟨n - 1, by omega⟩ : Fin n) = {⟨n - 1, by omega⟩} := by
    ext j; have := j.isLt; simp only [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  simp [consumerSurplus, this]

lemma Ici_bot_eq_univ (hn : 0 < n) : Ici (⟨0, hn⟩ : Fin n) = univ := by
  ext j; simp [Fin.le_def]

/-- `CS(μ, k) + R(μ, k)` is the efficient surplus when `k` is the lowest price. -/
lemma consumerSurplus_bot_add (hn : 0 < n) (x : Fin n → ℝ) :
    consumerSurplus V x ⟨0, hn⟩ + revenue V x ⟨0, hn⟩ = efficientSurplus V x := by
  rw [Segmentation.consumerSurplus_add_revenue]
  simp [totalSurplus, efficientSurplus, Ici_bot_eq_univ hn]

/-- Choice of weights for the two-segment construction. -/
lemma exists_weights {C₁ C₂ u : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hu0 : 0 ≤ u)
    (hu1 : u ≤ C₁ + C₂) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ a * C₁ + b * C₂ = u ∧
      (a = b → a = 0 ∨ a = 1) := by
  rcases hu0.lt_or_eq with hu0 | rfl
  · rcases hu1.lt_or_eq with hu1 | rfl
    · set D := C₁ + C₂
      have hD : 0 < D := by positivity
      set s := u / D
      have hs0 : 0 < s := div_pos hu0 hD
      have hs1 : s < 1 := (div_lt_one hD).2 hu1
      set τ := min ((1 - s) / C₂) (s / C₁)
      have hτ : 0 < τ := lt_min (div_pos (by linarith) h₂) (div_pos hs0 h₁)
      have hτ1 : τ * C₂ ≤ 1 - s := by
        have := min_le_left ((1 - s) / C₂) (s / C₁)
        rwa [le_div_iff₀ h₂] at this
      have hτ2 : τ * C₁ ≤ s := by
        have := min_le_right ((1 - s) / C₂) (s / C₁)
        rwa [le_div_iff₀ h₁] at this
      refine ⟨s + τ * C₂, s - τ * C₁, by nlinarith, by linarith, by linarith, by nlinarith, ?_, ?_⟩
      · have : s * D = u := div_mul_cancel₀ u hD.ne'
        simp only [D] at this; nlinarith
      · intro h; exfalso; nlinarith
    · exact ⟨1, 1, by norm_num, le_rfl, by norm_num, le_rfl, by ring, fun _ => Or.inr rfl⟩
  · exact ⟨0, 0, le_rfl, by norm_num, le_rfl, by norm_num, by ring, fun _ => Or.inl rfl⟩

/-- **Lemma 8, extreme case.** If the prior is not `x^V` but both the lowest and the highest
valuation are optimal prices, write `μ = z₁ + z₂` with `z₁` the largest multiple of the
full-support equal-revenue law below `μ`. The segments `a z₁ + b z₂` (priced lowest) and
`(1 - a) z₁ + (1 - b) z₂` (priced highest) have profit `π*` and consumer surplus
`a CS(z₁) + b CS(z₂)`, and different posteriors as soon as `a ≠ b`. -/
theorem direct_of_profit_eq_extreme (hFS : μ.FullSupport) (hn : 2 ≤ n)
    (hnot : ¬ ∀ k, IsOptimal V μ.mass k) (h0 : IsOptimal V μ.mass ⟨0, by omega⟩)
    (hT : IsOptimal V μ.mass ⟨n - 1, by omega⟩) {u : ℝ} (hu0 : 0 ≤ u)
    (huD : u ≤ efficientSurplus V μ.mass - monopolyProfit V μ.mass) :
    DirectAchievable V μ u (monopolyProfit V μ.mass) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set z : Fin n := ⟨0, by omega⟩
  set t : Fin n := ⟨n - 1, by omega⟩
  have hzt : z ≠ t := by simp [z, t, Fin.ext_iff]; omega
  have hzt' : z < t := by simp [z, t, Fin.lt_def]; omega
  obtain ⟨e, hepos, -, herev⟩ := exists_equalRevenue V univ univ_nonempty
  obtain ⟨j₀, -, hmin⟩ := (univ : Finset (Fin n)).exists_min_image
    (fun j => μ.mass j / e j) univ_nonempty
  set c := μ.mass j₀ / e j₀
  have he : ∀ j, 0 < e j := fun j => hepos j (mem_univ j)
  have hc : 0 < c := div_pos (hFS j₀) (he j₀)
  have hle : ∀ j, c * e j ≤ μ.mass j := fun j => by
    have := hmin j (mem_univ j); rwa [le_div_iff₀ (he j)] at this
  set z₁ : Fin n → ℝ := c • e
  set z₂ : Fin n → ℝ := μ.mass - c • e
  have hz₁ : ∀ j, 0 ≤ z₁ j := fun j => mul_nonneg hc.le (he j).le
  have hz₂ : ∀ j, 0 ≤ z₂ j := fun j => by
    simp only [z₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hle j]
  have hz₂j₀ : z₂ j₀ = 0 := by
    simp only [z₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp [(he j₀).ne']; ring
  have hsum : z₁ + z₂ = μ.mass := by simp [z₁, z₂]
  have hR₁ : ∀ i, revenue V z₁ i = c := fun i => by
    simp [z₁, revenue_smul, herev i (mem_univ i)]
  have hR₂ : ∀ i, revenue V z₂ i = revenue V μ.mass i - c := fun i => by
    rw [show z₂ = μ.mass - z₁ from rfl, revenue_sub, hR₁]
  have hz₂ne : z₂ ≠ 0 := by
    intro h; apply hnot; intro k j
    have : μ.mass = z₁ := by rw [← hsum, h, add_zero]
    rw [this, hR₁, hR₁]
  have hz₂z : IsOptimal V z₂ z := fun i => by rw [hR₂, hR₂]; linarith [h0 i]
  have hz₂t : IsOptimal V z₂ t := fun i => by rw [hR₂, hR₂]; linarith [hT i]
  have hπz : revenue V μ.mass z = monopolyProfit V μ.mass := h0.revenue_eq
  have hπt : revenue V μ.mass t = monopolyProfit V μ.mass := hT.revenue_eq
  -- consumer surplus at the lowest price
  set C₁ := consumerSurplus V z₁ z
  set C₂ := consumerSurplus V z₂ z
  have hpos_cs : ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → 0 < x t → 0 < consumerSurplus V x z := by
    intro x hx hxt
    refine lt_of_lt_of_le (mul_pos hxt (sub_pos.2 (V.strictMono hzt'))) ?_
    exact single_le_sum (f := fun j => x j * (V.v j - V.v z))
      (fun j hj => mul_nonneg (hx j) (sub_nonneg.2 (V.strictMono.monotone (mem_Ici.1 hj))))
      (mem_Ici.2 hzt'.le)
  have hC₁ : 0 < C₁ := hpos_cs z₁ hz₁ (mul_pos hc (he t))
  have hC₂ : 0 < C₂ := hpos_cs z₂ hz₂ (mem_supp_iff.1 (hz₂t.mem_supp V hz₂ hz₂ne))
  have hCD : C₁ + C₂ = efficientSurplus V μ.mass - monopolyProfit V μ.mass := by
    rw [← consumerSurplus_add, hsum, ← hπz, ← consumerSurplus_bot_add (V := V) (by omega)]
    ring
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hab, hdist⟩ :=
    exists_weights hC₁ hC₂ hu0 (hCD ▸ huD)
  set A : Fin n → ℝ := a • z₁ + b • z₂
  set B : Fin n → ℝ := (1 - a) • z₁ + (1 - b) • z₂
  have hA : ∀ j, 0 ≤ A j := fun j => by
    simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha0 (hz₁ j)) (mul_nonneg hb0 (hz₂ j))
  have hB : ∀ j, 0 ≤ B j := fun j => by
    simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (hz₁ j)) (mul_nonneg (by linarith) (hz₂ j))
  let σ : Segmentation μ (Fin n) :=
    { mass := fun k j => (if k = z then A j else 0) + (if k = t then B j else 0)
      nonneg := fun k j => add_nonneg (by split_ifs; exacts [hA j, le_rfl])
        (by split_ifs; exacts [hB j, le_rfl])
      marginal := fun j => by
        rw [sum_add_distrib]; simp only [Finset.sum_ite_eq', mem_univ, ite_true]
        have := congrFun hsum j
        simp only [A, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith }
  have hmz : σ.mass z = A := by funext j; simp [σ, hzt]
  have hmt : σ.mass t = B := by funext j; simp [σ, hzt.symm]
  have hmo : ∀ k, k ≠ z → k ≠ t → σ.mass k = 0 := by
    intro k h1 h2; funext j; simp [σ, h1, h2]
  have hRA : ∀ i, revenue V A i = a * c + b * revenue V z₂ i := fun i => by
    simp [A, revenue_add, revenue_smul, hR₁]
  have hRB : ∀ i, revenue V B i = (1 - a) * c + (1 - b) * revenue V z₂ i := fun i => by
    simp [B, revenue_add, revenue_smul, hR₁]
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro k hk i
    by_cases h1 : k = z
    · subst h1; rw [id, hmz, hRA, hRA]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hz₂z i) hb0) _
    by_cases h2 : k = t
    · subst h2; rw [id, hmt, hRB, hRB]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hz₂t i) (by linarith)) _
    · rw [hmo k h1 h2] at hk; simp [total] at hk
  · -- the two segments have different posteriors
    have key : ∀ (s : ℝ), 0 < s → 0 < total A → 0 < total B → A = s • B → False := by
      intro s hs hAp hBp hAB
      have hj := congrFun hAB
      have e₀ := hj j₀
      simp only [A, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz₂j₀, mul_zero,
        add_zero] at e₀
      have hz₁j₀ : 0 < z₁ j₀ := mul_pos hc (he j₀)
      have ha : a = s * (1 - a) :=
        mul_right_cancel₀ hz₁j₀.ne' (show a * z₁ j₀ = (s * (1 - a)) * z₁ j₀ by rw [e₀]; ring)
      obtain ⟨j, hj'⟩ := Function.ne_iff.1 hz₂ne
      have e₁ := hj j
      simp only [A, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e₁
      have hb : b = s * (1 - b) := by
        have : b * z₂ j = (s * (1 - b)) * z₂ j := by
          have : a * z₁ j = s * ((1 - a) * z₁ j) := by rw [← mul_assoc, ← ha]
          linarith
        exact mul_right_cancel₀ hj' this
      have hab' : a = b := by
        have h1 : a * (1 + s) = s := by linarith
        have h2 : b * (1 + s) = s := by linarith
        have : (1 + s) ≠ 0 := by linarith
        exact mul_right_cancel₀ this (h1.trans h2.symm)
      rcases hdist hab' with h | h
      · have : A = 0 := by simp [A, h, ← hab']
        rw [this] at hAp; simp [total] at hAp
      · have : B = 0 := by simp [B, h, ← hab']
        rw [this] at hBp; simp [total] at hBp
    intro k k' hk hk' hpost
    by_contra hne
    have hk_cases : ∀ m, 0 < total (σ.mass m) → m = z ∨ m = t := by
      intro m hm
      by_contra hc; push Not at hc
      rw [hmo m hc.1 hc.2] at hm; simp [total] at hm
    rcases hk_cases k hk with rfl | rfl <;> rcases hk_cases k' hk' with rfl | rfl
    · exact hne rfl
    · have := σ.mass_eq_smul_of_posterior_eq hk hk' hpost
      rw [hmz, hmt] at this; rw [hmz] at hk; rw [hmt] at hk'
      exact key _ (div_pos hk hk') hk hk' this
    · have := σ.mass_eq_smul_of_posterior_eq hk' hk hpost.symm
      rw [hmz, hmt] at this; rw [hmt] at hk; rw [hmz] at hk'
      exact key _ (div_pos hk' hk) hk' hk this
    · exact hne rfl
  · rw [Segmentation.consumerSurplus, Fintype.sum_eq_add z t hzt (fun k hk => by
      rw [hmo k hk.1 hk.2]; simp [consumerSurplus])]
    have hBt : consumerSurplus V B t = 0 := consumerSurplus_top (by omega) B
    simp only [id, hmz, hmt, hBt, add_zero]
    simp only [A, consumerSurplus_add, consumerSurplus_smul]
    rw [← hab]
  · rw [Segmentation.producerSurplus, Fintype.sum_eq_add z t hzt (fun k hk => by
      rw [hmo k hk.1 hk.2]; exact revenue_zero V _)]
    simp only [id, hmz, hmt, hRA, hRB, hR₂, hπz, hπt]
    ring

/-! ### Lemma 8, general case -/

lemma exists_pos_mul_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ ε > 0, ∀ i, ε * a i ≤ b i := by
  set S := ∑ i, |a i| / b i
  have hS : 0 ≤ S := sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hb i).le
  refine ⟨1 / (1 + S), by positivity, fun i => ?_⟩
  have h1 : |a i| / b i ≤ S :=
    single_le_sum (f := fun i => |a i| / b i) (fun j _ => div_nonneg (abs_nonneg _) (hb j).le)
      (mem_univ i)
  have h2 : |a i| ≤ b i * (1 + S) := by
    rw [div_le_iff₀ (hb i)] at h1; nlinarith [hb i]
  calc 1 / (1 + S) * a i ≤ 1 / (1 + S) * |a i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ 1 / (1 + S) * (b i * (1 + S)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = b i := by field_simp

lemma lowPrice_le_of_mem {i₀ : Fin n} {y : Fin n → ℝ} {j : Fin n} (hj : j ∈ supp y) :
    lowPrice i₀ y ≤ j := by
  rw [lowPrice, dite_eq_left ⟨j, hj⟩]; exact min'_le _ _ hj

lemma le_highPrice_of_mem {i₀ : Fin n} {y : Fin n → ℝ} {j : Fin n} (hj : j ∈ supp y) :
    j ≤ highPrice i₀ y := by
  rw [highPrice, dite_eq_left ⟨j, hj⟩]; exact le_max' _ _ hj

lemma lowPrice_of_supp_eq {i₀ : Fin n} {y : Fin n → ℝ} {S : Finset (Fin n)} (h : supp y = S)
    (hS : S.Nonempty) : lowPrice i₀ y = S.min' hS := by
  subst h; rw [lowPrice, dite_eq_left hS]

lemma highPrice_of_supp_eq {i₀ : Fin n} {y : Fin n → ℝ} {S : Finset (Fin n)} (h : supp y = S)
    (hS : S.Nonempty) : highPrice i₀ y = S.max' hS := by
  subst h; rw [highPrice, dite_eq_left hS]

lemma two_point_sum (lam : ℝ) (p q : Fin n) (f : Fin n → ℝ) :
    ∑ k, (lam * (if p = k then 1 else 0) + (1 - lam) * (if q = k then 1 else 0)) * f k =
      lam * f p + (1 - lam) * f q := by
  simp [add_mul, sum_add_distrib, ite_mul, Finset.sum_ite_eq]

lemma efficientSurplus_sum {ι : Type*} (s : Finset ι) (x : ι → Fin n → ℝ) :
    efficientSurplus V (∑ i ∈ s, x i) = ∑ i ∈ s, efficientSurplus V (x i) := by
  simp only [efficientSurplus, Finset.sum_apply, sum_mul]
  exact sum_comm

/-- **Lemma 8, general case.** Assume the prior is not `x^V` and the lowest and highest valuation
are not both optimal. Let `P` be the set of prior-optimal prices, `a = min P`, `b = max P`.
Peel off a small multiple of the equal-revenue laws on `P` and on `P ∪ {k}` (`k ∉ P`) ("tags"),
decompose the rest greedily keeping all of `P` optimal, randomise each segment between its
lowest (probability `λ = u / (w* - π*)`) and highest supported price, split by realised price
and merge by price. The result is direct: a merged segment priced `k ∉ P` contains the tag on
`P ∪ {k}`, so its optimal prices lie in `P ∪ {k}`; segments priced in `P` (only `a` and `b`
occur) contain the tag on `P`; and the segments priced `a` and `b` differ in whether they put
mass on the lowest (if it is not in `P`) or highest (otherwise) valuation. -/
theorem direct_of_profit_eq_general (hFS : μ.FullSupport) (hn : 2 ≤ n)
    (hext : ¬ (IsOptimal V μ.mass ⟨0, by omega⟩ ∧ IsOptimal V μ.mass ⟨n - 1, by omega⟩))
    {u : ℝ} (hu0 : 0 ≤ u) (huD : u ≤ efficientSurplus V μ.mass - monopolyProfit V μ.mass) :
    DirectAchievable V μ u (monopolyProfit V μ.mass) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set π' := monopolyProfit V μ.mass
  set P : Finset (Fin n) := univ.filter (fun k => IsOptimal V μ.mass k) with hPdef
  have hmemP : ∀ k, k ∈ P ↔ IsOptimal V μ.mass k := fun k => by simp [P]
  have hPne : P.Nonempty := by
    obtain ⟨i, hi⟩ := exists_isOptimal V μ.mass; exact ⟨i, (hmemP i).2 hi⟩
  set a := P.min' hPne
  set b := P.max' hPne
  have haP : a ∈ P := P.min'_mem hPne
  have hbP : b ∈ P := P.max'_mem hPne
  have ha_le : ∀ k ∈ P, a ≤ k := fun k hk => P.min'_le k hk
  have hb_ge : ∀ k ∈ P, k ≤ b := fun k hk => P.le_max' k hk
  -- tags
  let S : Option {k : Fin n // k ∉ P} → Finset (Fin n) := fun t => t.elim P (fun k => insert k.1 P)
  have hPS : ∀ t, P ⊆ S t := by
    rintro (_ | k)
    · exact subset_rfl
    · exact subset_insert _ _
  have hSne : ∀ t, (S t).Nonempty := fun t => hPne.mono (hPS t)
  choose e hepos hezero herev using fun t => exists_equalRevenue V (S t) (hSne t)
  have he_nn : ∀ t j, 0 ≤ e t j := fun t j => by
    by_cases h : j ∈ S t
    · exact (hepos t j h).le
    · exact (hezero t j h).ge
  set E : Fin n → ℝ := ∑ t, e t
  have hE_nn : ∀ j, 0 ≤ E j := fun j => by
    simp only [E, Finset.sum_apply]; exact sum_nonneg fun t _ => he_nn t j
  have hREp : ∀ p ∈ P, revenue V E p = Fintype.card (Option {k : Fin n // k ∉ P}) := by
    intro p hp
    simp only [E, revenue_sum]
    rw [sum_congr rfl fun t _ => herev t p (hPS t hp)]
    simp
  have hgap : ∀ i, i ∉ P → revenue V μ.mass i < π' := by
    intro i hi
    have : ¬ IsOptimal V μ.mass i := fun h => hi ((hmemP i).2 h)
    simp only [IsOptimal, not_forall, not_le] at this
    obtain ⟨k, hk⟩ := this
    exact lt_of_lt_of_le hk (revenue_le_monopolyProfit V _ k)
  obtain ⟨ε, hε, hεle⟩ := exists_pos_mul_le (ι := Fin n ⊕ Fin n)
    (Sum.elim E (fun i => if i ∈ P then 0 else (Fintype.card (Option {k : Fin n // k ∉ P}) : ℝ)))
    (Sum.elim μ.mass (fun i => if i ∈ P then 1 else π' - revenue V μ.mass i))
    (by
      rintro (j | i)
      · exact hFS j
      · simp only [Sum.elim_inr]; split_ifs with h
        · norm_num
        · linarith [hgap i h])
  set r : Fin n → ℝ := μ.mass - ε • E
  have hr : ∀ j, 0 ≤ r j := fun j => by
    have := hεle (Sum.inl j)
    simp only [Sum.elim_inl] at this
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hrP : ∀ p ∈ P, IsOptimal V r p := by
    intro p hp i
    simp only [r, revenue_sub, revenue_smul, hREp p hp]
    have hμp : revenue V μ.mass p = π' := ((hmemP p).1 hp).revenue_eq
    by_cases hi : i ∈ P
    · rw [hREp i hi, ((hmemP i).1 hi).revenue_eq, hμp]
    · have h1 := hεle (Sum.inr i)
      simp only [Sum.elim_inr, hi, ite_false] at h1
      have h2 : 0 ≤ revenue V E i := revenue_nonneg V hE_nn i
      nlinarith
  obtain ⟨m, x, hx, hxsum⟩ := exists_decomposition_on V P _ r hr le_rfl hrP
  -- all segments
  let seg : Option {k : Fin n // k ∉ P} ⊕ Fin m → Fin n → ℝ := Sum.elim (fun t => ε • e t) x
  have hseg_sum : ∑ i, seg i = μ.mass := by
    ext j
    have hx := congrFun hxsum j
    simp only [Finset.sum_apply] at hx
    simp only [seg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hx, r, E, Pi.sub_apply, ← mul_sum]
    ring
  have hsupp_tag : ∀ t, supp (seg (Sum.inl t)) = S t := by
    intro t; ext j
    simp only [seg, Sum.elim_inl, mem_supp_iff, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h; by_contra hj; rw [hezero t j hj, mul_zero] at h; exact lt_irrefl 0 h
    · intro hj; exact mul_pos hε (hepos t j hj)
  have hgood : ∀ i, GoodSegmentOn V P (seg i) := by
    rintro (t | l)
    · have hnn : ∀ j, 0 ≤ seg (Sum.inl t) j := fun j => mul_nonneg hε.le (he_nn t j)
      have hrev : ∀ j ∈ S t, revenue V (seg (Sum.inl t)) j = ε := fun j hj => by
        simp [seg, revenue_smul, herev t j hj]
      refine ⟨hnn, fun j hj => isOptimal_of_supp V hnn fun k hk => ?_, fun p hp =>
        isOptimal_of_supp V hnn fun k hk => ?_⟩
      · rw [hsupp_tag] at hj hk; rw [hrev k hk, hrev j hj]
      · rw [hsupp_tag] at hk; rw [hrev k hk, hrev p (hPS t hp)]
    · exact hx l
  have hseg_nn : ∀ i j, 0 ≤ seg i j := fun i => (hgood i).nonneg
  have hseg_ne_tag : ∀ t, seg (Sum.inl t) ≠ 0 := by
    intro t h
    obtain ⟨j, hj⟩ := hSne t
    have := (hsupp_tag t).symm ▸ hj
    rw [h] at this; simp [mem_supp_iff] at this
  have hPsupp : ∀ i, seg i ≠ 0 → ∀ p ∈ P, p ∈ supp (seg i) :=
    fun i hi p hp => ((hgood i).ref_optimal p hp).mem_supp V (hseg_nn i) hi
  let σ₀ : Segmentation μ (Option {k : Fin n // k ∉ P} ⊕ Fin m) :=
    { mass := seg
      nonneg := hseg_nn
      marginal := fun j => by rw [← hseg_sum]; simp [Finset.sum_apply] }
  -- randomisation between lowest and highest supported price
  set D := efficientSurplus V μ.mass - π'
  have hD : 0 < D := sub_pos.2 (monopolyProfit_lt_efficientSurplus hFS hn)
  set lam := u / D
  have hl0 : 0 ≤ lam := div_nonneg hu0 hD.le
  have hl1 : lam ≤ 1 := (div_le_one hD).2 huD
  let lo : Option {k : Fin n // k ∉ P} ⊕ Fin m → Fin n := fun i => lowPrice a (seg i)
  let hi : Option {k : Fin n // k ∉ P} ⊕ Fin m → Fin n := fun i => highPrice a (seg i)
  let w : Option {k : Fin n // k ∉ P} ⊕ Fin m → Fin n → ℝ := fun i k =>
    lam * (if lo i = k then 1 else 0) + (1 - lam) * (if hi i = k then 1 else 0)
  have hw_nn : ∀ i k, 0 ≤ w i k := fun i k => add_nonneg
    (mul_nonneg hl0 (by split_ifs <;> norm_num)) (mul_nonneg (by linarith) (by split_ifs <;> norm_num))
  let ρ : RandomizedPricing σ₀ :=
    { prob := w
      nonneg := hw_nn
      sum_eq_one := fun i => by
        have := two_point_sum lam (lo i) (hi i) (fun _ => 1)
        simp only [mul_one] at this
        rw [this]; ring }
  have hw_pos : ∀ i k, 0 < w i k → (lo i = k ∧ 0 < lam) ∨ (hi i = k ∧ lam < 1) := by
    intro i k h
    by_contra hc
    push Not at hc
    have t1 : lam * (if lo i = k then 1 else 0) ≤ 0 := by
      split_ifs with h1
      · have := hc.1 h1; linarith
      · simp
    have t2 : (1 - lam) * (if hi i = k then 1 else 0) ≤ 0 := by
      split_ifs with h2
      · have := hc.2 h2; linarith
      · simp
    have : w i k ≤ 0 := by simp only [w]; linarith
    linarith
  have hw_lo : ∀ i, w i (lo i) ≥ lam := fun i => by
    have e1 : (if lo i = lo i then (1 : ℝ) else 0) = 1 := by simp
    change lam * _ + _ ≥ lam
    rw [e1, mul_one]
    have : 0 ≤ (1 - lam) * (if hi i = lo i then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> norm_num)
    linarith
  have hw_hi : ∀ i, w i (hi i) ≥ 1 - lam := fun i => by
    have e1 : (if hi i = hi i then (1 : ℝ) else 0) = 1 := by simp
    change _ + (1 - lam) * _ ≥ 1 - lam
    rw [e1, mul_one]
    have : 0 ≤ lam * (if lo i = hi i then (1 : ℝ) else 0) :=
      mul_nonneg hl0 (by split_ifs <;> norm_num)
    linarith
  have hlo_mem : ∀ i, seg i ≠ 0 → lo i ∈ supp (seg i) := fun i h =>
    lowPrice_mem (exists_mem_supp_of_ne_zero (hseg_nn i) h)
  have hhi_mem : ∀ i, seg i ≠ 0 → hi i ∈ supp (seg i) := fun i h =>
    highPrice_mem (exists_mem_supp_of_ne_zero (hseg_nn i) h)
  have hρopt : ρ.Optimal V := by
    intro i k hpos hprob
    have hne : seg i ≠ 0 := (total_pos_iff (hseg_nn i)).1 hpos
    rcases hw_pos i k hprob with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← h]; exact (hgood i).supp_optimal _ (hlo_mem i hne)
    · rw [← h]; exact (hgood i).supp_optimal _ (hhi_mem i hne)
  set σ := ρ.split.merge RandomizedPricing.splitPrice
  have hσopt : σ.Optimal V id := ρ.split.merge_optimal (ρ.split_optimal hρopt)
  have hQ : ∀ k, σ.mass k = ∑ i, w i k • seg i := fun k => ρ.merge_split_mass k
  have hQj : ∀ k j, σ.mass k j = ∑ i, w i k * seg i j := fun k j => by
    rw [hQ k]; simp [Finset.sum_apply]
  -- profit and consumer surplus of the extracted segments
  have hgoodA : ∀ i, GoodSegment V a (seg i) := fun i =>
    ⟨hseg_nn i, (hgood i).supp_optimal, (hgood i).ref_optimal a haP⟩
  have hR_lo : ∀ i, revenue V (seg i) (lo i) = revenue V (seg i) a := fun i =>
    (hgoodA i).revenue_eq fun h => lowPrice_mem h
  have hR_hi : ∀ i, revenue V (seg i) (hi i) = revenue V (seg i) a := fun i =>
    (hgoodA i).revenue_eq fun h => highPrice_mem h
  have hRa : ∑ i, revenue V (seg i) a = π' := by
    rw [← revenue_sum, hseg_sum]; exact ((hmemP a).1 haP).revenue_eq
  have hCS_lo : ∑ i, consumerSurplus V (seg i) (lo i) = D := by
    have h1 : ∀ i, consumerSurplus V (seg i) (lo i) =
        efficientSurplus V (seg i) - revenue V (seg i) a := fun i => by
      rw [← hR_lo, ← totalSurplus_lowPrice (hseg_nn i), ← Segmentation.consumerSurplus_add_revenue]
      ring
    simp only [h1, sum_sub_distrib, hRa, ← efficientSurplus_sum, hseg_sum, D]
  refine ⟨σ, hσopt, ?_, ?_, ?_⟩
  rotate_left
  · -- consumer surplus
    rw [Segmentation.merge_consumerSurplus, RandomizedPricing.split_consumerSurplus]
    simp only [RandomizedPricing.consumerSurplus]
    have : ∀ i, ∑ k, ρ.prob i k * consumerSurplus V (σ₀.mass i) k =
        lam * consumerSurplus V (seg i) (lo i) := fun i => by
      have := two_point_sum lam (lo i) (hi i) (fun k => consumerSurplus V (seg i) k)
      change ∑ k, w i k * consumerSurplus V (seg i) k = _
      rw [this, consumerSurplus_highPrice (hseg_nn i)]; ring
    rw [sum_congr rfl fun i _ => this i, ← mul_sum, hCS_lo]
    simp only [lam]; field_simp
  · -- producer surplus
    rw [Segmentation.merge_producerSurplus, RandomizedPricing.split_producerSurplus]
    simp only [RandomizedPricing.producerSurplus]
    have : ∀ i, ∑ k, ρ.prob i k * revenue V (σ₀.mass i) k = revenue V (seg i) a := fun i => by
      have := two_point_sum lam (lo i) (hi i) (fun k => revenue V (seg i) k)
      change ∑ k, w i k * revenue V (seg i) k = _
      rw [this, hR_lo, hR_hi]; ring
    rw [sum_congr rfl fun i _ => this i, hRa]
  · -- distinct posteriors
    have hpos_exists : ∀ k, 0 < total (σ.mass k) → ∃ i, 0 < w i k ∧ seg i ≠ 0 := by
      intro k hk
      by_contra hc
      push Not at hc
      have : σ.mass k = 0 := by
        rw [hQ k]
        refine sum_eq_zero fun i _ => ?_
        rcases (hw_nn i k).lt_or_eq with h | h
        · rw [hc i h, smul_zero]
        · rw [← h, zero_smul]
      rw [this] at hk; simp [total] at hk
    have hnotopt : ∀ k j i, 0 < w i k → seg i ≠ 0 → j ∉ supp (seg i) →
        ¬ IsOptimal V (σ.mass k) j := by
      intro k j i hw hne hj
      rw [hQ k]
      exact not_isOptimal_of_component univ (fun i => w i k) seg (fun i _ => hw_nn i k)
        (fun i _ => hseg_nn i) (fun i _ => (hgood i).ref_optimal a haP) (mem_univ i) hw hne hj
    -- the tag of a price outside `P`
    have hK1 : ∀ k, 0 < total (σ.mass k) → ∀ hk : k ∉ P,
        0 < w (Sum.inl (some ⟨k, hk⟩)) k := by
      intro k hpos hk
      obtain ⟨i, hw, hne⟩ := hpos_exists k hpos
      have hlo_tag := lowPrice_of_supp_eq (i₀ := a) (hsupp_tag (some ⟨k, hk⟩))
        (hSne (some ⟨k, hk⟩))
      have hhi_tag := highPrice_of_supp_eq (i₀ := a) (hsupp_tag (some ⟨k, hk⟩))
        (hSne (some ⟨k, hk⟩))
      rcases hw_pos i k hw with ⟨h, hl⟩ | ⟨h, hl⟩
      · -- `k` is the lowest supported price of a segment, so `k < a`
        have hka : k < a := lt_of_le_of_ne (h ▸ lowPrice_le_of_mem (hPsupp i hne a haP))
          (fun h' => hk (h' ▸ haP))
        have : lo (Sum.inl (some ⟨k, hk⟩)) = k := by
          simp only [lo, hlo_tag, S, Option.elim_some]
          rw [Finset.min'_insert _ _ hPne]; exact min_eq_left hka.le
        have := hw_lo (Sum.inl (some ⟨k, hk⟩)); rw [‹lo _ = k›] at this; linarith
      · have hkb : b < k := lt_of_le_of_ne (h ▸ le_highPrice_of_mem (hPsupp i hne b hbP))
          (fun h' => hk (h' ▸ hbP))
        have : hi (Sum.inl (some ⟨k, hk⟩)) = k := by
          simp only [hi, hhi_tag, S, Option.elim_some]
          rw [Finset.max'_insert _ _ hPne]; exact max_eq_left hkb.le
        have := hw_hi (Sum.inl (some ⟨k, hk⟩)); rw [‹hi _ = k›] at this; linarith
    have hlo_P : lo (Sum.inl none) = a := by
      simp only [lo]; rw [lowPrice_of_supp_eq (hsupp_tag none) (hSne none)]; rfl
    have hhi_P : hi (Sum.inl none) = b := by
      simp only [hi]; rw [highPrice_of_supp_eq (hsupp_tag none) (hSne none)]; rfl
    -- the tag of `P` in segments priced in `P`
    have hK2 : ∀ k, 0 < total (σ.mass k) → k ∈ P →
        (k = a ∧ 0 < lam ∧ 0 < w (Sum.inl none) k) ∨
        (k = b ∧ lam < 1 ∧ 0 < w (Sum.inl none) k) := by
      intro k hpos hk
      obtain ⟨i, hw, hne⟩ := hpos_exists k hpos
      rcases hw_pos i k hw with ⟨h, hl⟩ | ⟨h, hl⟩
      · have hka : k = a := le_antisymm (h ▸ lowPrice_le_of_mem (hPsupp i hne a haP))
          (ha_le k hk)
        refine Or.inl ⟨hka, hl, ?_⟩
        have := hw_lo (Sum.inl none); rw [hlo_P, ← hka] at this; linarith
      · have hkb : k = b := le_antisymm (hb_ge k hk)
          (h ▸ le_highPrice_of_mem (hPsupp i hne b hbP))
        refine Or.inr ⟨hkb, hl, ?_⟩
        have := hw_hi (Sum.inl none); rw [hhi_P, ← hkb] at this; linarith
    intro k k' hk hk' hpost
    by_contra hne
    have hiff := σ.isOptimal_iff_of_posterior_eq (V := V) hk hk' hpost
    have hok := hσopt k hk
    have hok' := hσopt k' hk'
    simp only [id] at hok hok'
    by_cases hkP : k ∈ P <;> by_cases hk'P : k' ∈ P
    · -- both priced in `P`: they are `a` and `b`
      have hzero := σ.eq_zero_iff_of_posterior_eq hk hk' hpost
      -- a segment priced `a` vs one priced `b`
      have hab_sep : a < b → 0 < lam → lam < 1 →
          ∃ j, (σ.mass a j = 0 ∧ 0 < σ.mass b j) ∨ (0 < σ.mass a j ∧ σ.mass b j = 0) := by
        intro hab hl0' hl1'
        have hz : (⟨0, by omega⟩ : Fin n) ∉ P ∨ (⟨n - 1, by omega⟩ : Fin n) ∉ P := by
          by_contra hc; push Not at hc
          exact hext ⟨(hmemP _).1 hc.1, (hmemP _).1 hc.2⟩
        rcases hz with hz | hz
        · refine ⟨⟨0, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
          · rw [hQj]
            refine sum_eq_zero fun i _ => ?_
            rcases (hw_nn i a).lt_or_eq with hw | hw
            · by_cases hne : seg i = 0
              · rw [hne]; simp
              rcases hw_pos i a hw with ⟨h, -⟩ | ⟨h, -⟩
              · have : (⟨0, by omega⟩ : Fin n) ∉ supp (seg i) := by
                  intro hm
                  have h1 := lowPrice_le_of_mem (i₀ := a) hm
                  change lo i ≤ _ at h1
                  rw [h] at h1
                  have : a = ⟨0, by omega⟩ := le_antisymm h1 (by rw [Fin.le_def]; simp)
                  exact hz (this ▸ haP)
                rw [eq_zero_of_not_mem_supp (hseg_nn i) this, mul_zero]
              · have := le_highPrice_of_mem (i₀ := a) (hPsupp i hne b hbP)
                change b ≤ hi i at this
                rw [h] at this; exact absurd this (not_le.2 hab)
            · rw [← hw, zero_mul]
          · rw [hQj]
            set t : Option {k : Fin n // k ∉ P} ⊕ Fin m := Sum.inl (some ⟨⟨0, by omega⟩, hz⟩)
            have hhi_t : hi t = b := by
              simp only [hi, t]
              rw [highPrice_of_supp_eq (hsupp_tag _) (hSne _)]
              simp only [S, Option.elim_some]
              rw [Finset.max'_insert _ _ hPne]; exact max_eq_right (by rw [Fin.le_def]; simp)
            have hwt : 0 < w t b := by have := hw_hi t; rw [hhi_t] at this; linarith
            have hst : 0 < seg t ⟨0, by omega⟩ := by
              rw [← mem_supp_iff, hsupp_tag]; exact mem_insert_self _ _
            exact lt_of_lt_of_le (mul_pos hwt hst) (single_le_sum
              (f := fun i => w i b * seg i ⟨0, by omega⟩)
              (fun i _ => mul_nonneg (hw_nn i b) (hseg_nn i _)) (mem_univ t))
        · refine ⟨⟨n - 1, by omega⟩, Or.inr ⟨?_, ?_⟩⟩
          · rw [hQj]
            set t : Option {k : Fin n // k ∉ P} ⊕ Fin m := Sum.inl (some ⟨⟨n - 1, by omega⟩, hz⟩)
            have hlo_t : lo t = a := by
              simp only [lo, t]
              rw [lowPrice_of_supp_eq (hsupp_tag _) (hSne _)]
              simp only [S, Option.elim_some]
              rw [Finset.min'_insert _ _ hPne]
              exact min_eq_right (by rw [Fin.le_def]; simp; omega)
            have hwt : 0 < w t a := by have := hw_lo t; rw [hlo_t] at this; linarith
            have hst : 0 < seg t ⟨n - 1, by omega⟩ := by
              rw [← mem_supp_iff, hsupp_tag]; exact mem_insert_self _ _
            exact lt_of_lt_of_le (mul_pos hwt hst) (single_le_sum
              (f := fun i => w i a * seg i ⟨n - 1, by omega⟩)
              (fun i _ => mul_nonneg (hw_nn i a) (hseg_nn i _)) (mem_univ t))
          · rw [hQj]
            refine sum_eq_zero fun i _ => ?_
            rcases (hw_nn i b).lt_or_eq with hw | hw
            · by_cases hne : seg i = 0
              · rw [hne]; simp
              rcases hw_pos i b hw with ⟨h, -⟩ | ⟨h, -⟩
              · have := lowPrice_le_of_mem (i₀ := a) (hPsupp i hne a haP)
                change lo i ≤ a at this
                rw [h] at this; exact absurd this (not_le.2 hab)
              · have : (⟨n - 1, by omega⟩ : Fin n) ∉ supp (seg i) := by
                  intro hm
                  have h1 := le_highPrice_of_mem (i₀ := a) hm
                  change _ ≤ hi i at h1
                  rw [h] at h1
                  have : b = ⟨n - 1, by omega⟩ :=
                    le_antisymm (by rw [Fin.le_def]; simp; omega) h1
                  exact hz (this ▸ hbP)
                rw [eq_zero_of_not_mem_supp (hseg_nn i) this, mul_zero]
            · rw [← hw, zero_mul]
      rcases hK2 k hk hkP with ⟨rfl, hl, -⟩ | ⟨rfl, hl, -⟩ <;>
        rcases hK2 k' hk' hk'P with ⟨rfl, hl', -⟩ | ⟨rfl, hl', -⟩
      · exact hne rfl
      · have hab : a < b := lt_of_le_of_ne (ha_le _ hbP) hne
        obtain ⟨j, hj | hj⟩ := hab_sep hab hl hl'
        · exact absurd ((hzero j).1 hj.1) hj.2.ne'
        · exact absurd ((hzero j).2 hj.2) hj.1.ne'
      · have hab : a < b := lt_of_le_of_ne (ha_le _ hbP) (Ne.symm hne)
        obtain ⟨j, hj | hj⟩ := hab_sep hab hl' hl
        · exact absurd ((hzero j).2 hj.1) hj.2.ne'
        · exact absurd ((hzero j).1 hj.2) hj.1.ne'
      · exact hne rfl
    · -- `k ∈ P`, `k' ∉ P`: the tag of `P` excludes `k'`
      have htag : 0 < w (Sum.inl none) k := by
        rcases hK2 k hk hkP with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact h
      exact hnotopt k k' (Sum.inl none) htag (hseg_ne_tag none)
        (by rw [hsupp_tag]; exact hk'P) ((hiff k').2 hok')
    · -- `k ∉ P`, `k' ∈ P`
      have htag : 0 < w (Sum.inl none) k' := by
        rcases hK2 k' hk' hk'P with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact h
      exact hnotopt k' k (Sum.inl none) htag (hseg_ne_tag none)
        (by rw [hsupp_tag]; exact hkP) ((hiff k).1 hok)
    · -- both outside `P`: the tag of `P ∪ {k}` excludes `k'`
      have htag := hK1 k hk hkP
      refine hnotopt k k' _ htag (hseg_ne_tag _) ?_ ((hiff k').2 hok')
      rw [hsupp_tag]
      simp only [S, Option.elim_some, mem_insert, not_or]
      exact ⟨Ne.symm hne, hk'P⟩

/-- **Kuwahara, Lemma 8.** If the full-support prior is not `x^V`, every
`u ∈ [0, w* - π*]` is attained with profit `π*` by a direct segmentation. -/
theorem direct_of_profit_eq (hFS : μ.FullSupport) (hn : 2 ≤ n)
    (hnot : ¬ ∀ k, IsOptimal V μ.mass k) {u : ℝ} (hu0 : 0 ≤ u)
    (huD : u ≤ efficientSurplus V μ.mass - monopolyProfit V μ.mass) :
    DirectAchievable V μ u (monopolyProfit V μ.mass) := by
  by_cases hext : IsOptimal V μ.mass ⟨0, by omega⟩ ∧ IsOptimal V μ.mass ⟨n - 1, by omega⟩
  · exact direct_of_profit_eq_extreme hFS hn hnot hext.1 hext.2 hu0 huD
  · exact direct_of_profit_eq_general hFS hn hext hu0 huD

/-- **Kuwahara, Theorem 2.** For a full-support prior on at least two valuations, the set of
surplus pairs of direct segmentations equals the surplus triangle if and only if the prior is not
the equal-revenue distribution `x^V`. (When it is `x^V`, `kuwahara_prop1` describes the set.) -/
theorem kuwahara_theorem2 (hFS : μ.FullSupport) (hn : 2 ≤ n) :
    (∀ u π, DirectAchievable V μ u π ↔ (u, π) ∈ SurplusTriangleSet V μ) ↔
      μ.mass ≠ xV V (by omega) := by
  have hn0 : 0 < n := by omega
  have hD := monopolyProfit_lt_efficientSurplus (V := V) hFS hn
  constructor
  · intro h hV
    have hall := (eq_xV_iff hn0 μ).1 hV
    obtain ⟨u, hu, hnot⟩ := (Set.Icc_infinite (sub_pos.2 hD)).exists_notMem_finset
      (univ.image fun k => consumerSurplus V μ.mass k)
    have hdir := (h u (monopolyProfit V μ.mass)).2
      ⟨hu.1, le_rfl, by have := hu.2; dsimp only; linarith⟩
    obtain ⟨k, hk⟩ := exists_eq_consumerSurplus_of_direct hn0 hall hdir
    exact hnot (mem_image.2 ⟨k, mem_univ k, hk.symm⟩)
  · intro hV u π
    have hnot : ¬ ∀ k, IsOptimal V μ.mass k := fun h => hV ((eq_xV_iff hn0 μ).2 h)
    refine ⟨fun h => achievable_mem_triangle (achievable_of_direct h), fun h => ?_⟩
    obtain ⟨hu, hπ, huπ⟩ := h
    dsimp only at hu hπ huπ
    rcases hπ.lt_or_eq with hlt | heq
    · exact direct_of_monopolyProfit_lt hFS hu hlt huπ
    · subst heq
      exact direct_of_profit_eq hFS hn hnot hu (by linarith)

end SurplusTriangle

end
