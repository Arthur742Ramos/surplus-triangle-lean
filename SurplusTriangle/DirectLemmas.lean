module

public import SurplusTriangle.Sufficiency
public import SurplusTriangle.Direct
public import SurplusTriangle.Randomized

/-!
# Tools for direct segmentations

* merging the labels of a segmentation by price (`Segmentation.merge`), which preserves
  optimality, consumer surplus and producer surplus (this is the construction of Kuwahara,
  Section 3: the conditional market given each price);
* mixing two segmentations;
* posteriors: optimality and zero pattern are those of the segment;
* tails and the market `x^V` at which every price is optimal;
* a strict-domination criterion for non-optimality of a price in a sum of segments.
-/

open Finset BigOperators

@[expose] public noncomputable section

namespace SurplusTriangle

variable {n : ℕ} {V : Valuations n} {μ : Market n} {L : Type*} [Fintype L]

/-! ### Linearity of consumer surplus -/

lemma consumerSurplus_sum {ι : Type*} (s : Finset ι) (x : ι → Fin n → ℝ) (i : Fin n) :
    consumerSurplus V (∑ l ∈ s, x l) i = ∑ l ∈ s, consumerSurplus V (x l) i := by
  simp only [consumerSurplus, Finset.sum_apply, sum_mul]
  exact sum_comm

lemma revenue_single (k i : Fin n) (c : ℝ) :
    revenue V (Pi.single k c) i = if i ≤ k then V.v i * c else 0 := by
  simp only [revenue, tail_single]; split_ifs <;> simp

lemma consumerSurplus_single (k : Fin n) (c : ℝ) :
    consumerSurplus V (Pi.single k c) k = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-! ### Posteriors -/

namespace Segmentation

variable (σ : Segmentation μ L)

lemma isOptimal_posterior_iff {l : L} (h : 0 < total (σ.mass l)) (i : Fin n) :
    IsOptimal V (σ.posterior l) i ↔ IsOptimal V (σ.mass l) i :=
  isOptimal_smul_iff V (inv_pos.2 h) _ _

lemma posterior_eq_zero_iff {l : L} (h : 0 < total (σ.mass l)) (j : Fin n) :
    σ.posterior l j = 0 ↔ σ.mass l j = 0 := by
  simp [posterior, h.ne']

/-- Two positive-mass labels with the same posterior have the same optimal prices. -/
lemma isOptimal_iff_of_posterior_eq {l l' : L} (h : 0 < total (σ.mass l))
    (h' : 0 < total (σ.mass l')) (he : σ.posterior l = σ.posterior l') (i : Fin n) :
    IsOptimal V (σ.mass l) i ↔ IsOptimal V (σ.mass l') i := by
  rw [← σ.isOptimal_posterior_iff h, ← σ.isOptimal_posterior_iff h', he]

/-- Two positive-mass labels with the same posterior have the same zero pattern. -/
lemma eq_zero_iff_of_posterior_eq {l l' : L} (h : 0 < total (σ.mass l))
    (h' : 0 < total (σ.mass l')) (he : σ.posterior l = σ.posterior l') (j : Fin n) :
    σ.mass l j = 0 ↔ σ.mass l' j = 0 := by
  rw [← σ.posterior_eq_zero_iff h, ← σ.posterior_eq_zero_iff h', he]

/-- Two positive-mass labels with the same posterior are proportional. -/
lemma mass_eq_smul_of_posterior_eq {l l' : L} (h : 0 < total (σ.mass l))
    (h' : 0 < total (σ.mass l')) (he : σ.posterior l = σ.posterior l') :
    σ.mass l = (total (σ.mass l) / total (σ.mass l')) • σ.mass l' := by
  funext j
  have := congrFun he j
  simp only [posterior, Pi.smul_apply, smul_eq_mul] at this ⊢
  field_simp at this ⊢
  linarith

/-! ### Merging labels by price -/

/-- Merge the labels of `σ` by their price `p`: the new label `k` collects all labels priced at
`k`. -/
def merge (p : L → Fin n) : Segmentation μ (Fin n) where
  mass k j := ∑ l ∈ univ.filter (fun l => p l = k), σ.mass l j
  nonneg k j := sum_nonneg fun l _ => σ.nonneg l j
  marginal j := by
    rw [Finset.sum_fiberwise univ p (fun l => σ.mass l j)]
    exact σ.marginal j

lemma merge_mass (p : L → Fin n) (k : Fin n) :
    (σ.merge p).mass k = ∑ l ∈ univ.filter (fun l => p l = k), σ.mass l := by
  funext j; simp [merge, Finset.sum_apply]

theorem merge_optimal {p : L → Fin n} (hp : σ.Optimal V p) : (σ.merge p).Optimal V id := by
  intro k _ i
  simp only [id, merge_mass, revenue_sum]
  refine sum_le_sum fun l hl => ?_
  rw [← (mem_filter.1 hl).2]
  rcases (total_nonneg (σ.nonneg l)).lt_or_eq with h | h
  · exact hp l h i
  · rw [eq_zero_of_total_eq_zero (σ.nonneg l) h.symm, revenue_zero, revenue_zero]

theorem merge_consumerSurplus (p : L → Fin n) :
    (σ.merge p).consumerSurplus V id = σ.consumerSurplus V p := by
  simp only [Segmentation.consumerSurplus, merge_mass, consumerSurplus_sum, id]
  rw [← Finset.sum_fiberwise univ p (fun l => SurplusTriangle.consumerSurplus V (σ.mass l) (p l))]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]

theorem merge_producerSurplus (p : L → Fin n) :
    (σ.merge p).producerSurplus V id = σ.producerSurplus V p := by
  simp only [Segmentation.producerSurplus, merge_mass, revenue_sum, id]
  rw [← Finset.sum_fiberwise univ p (fun l => revenue V (σ.mass l) (p l))]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]

end Segmentation

/-- Merging the split of a randomised pricing rule: the segment priced `k` is
`∑ l, prob l k • x_l`. -/
lemma RandomizedPricing.merge_split_mass {σ : Segmentation μ L} (ρ : RandomizedPricing σ)
    (k : Fin n) :
    (ρ.split.merge RandomizedPricing.splitPrice).mass k = ∑ l, ρ.prob l k • σ.mass l := by
  rw [Segmentation.merge_mass]
  funext j
  simp only [Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [RandomizedPricing.splitPrice, hb]) (by simp)]
  simp [RandomizedPricing.splitPrice, RandomizedPricing.split]

/-! ### Mixing two segmentations -/

namespace Segmentation

variable {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]

/-- The mixture `α σ₁ + (1 - α) σ₂` on disjoint labels. -/
def mix2 (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (σ₁ : Segmentation μ L₁) (σ₂ : Segmentation μ L₂) :
    Segmentation μ (L₁ ⊕ L₂) where
  mass := Sum.elim (fun l => α • σ₁.mass l) (fun l => (1 - α) • σ₂.mass l)
  nonneg := by
    rintro (l | l) j
    · exact mul_nonneg h0 (σ₁.nonneg l j)
    · exact mul_nonneg (sub_nonneg.2 h1) (σ₂.nonneg l j)
  marginal j := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      ← mul_sum, σ₁.marginal, σ₂.marginal]
    ring

variable {α : ℝ} {h0 : 0 ≤ α} {h1 : α ≤ 1} {σ₁ : Segmentation μ L₁} {σ₂ : Segmentation μ L₂}

theorem mix2_optimal {p₁ : L₁ → Fin n} {p₂ : L₂ → Fin n} (hp₁ : σ₁.Optimal V p₁)
    (hp₂ : σ₂.Optimal V p₂) : (mix2 α h0 h1 σ₁ σ₂).Optimal V (Sum.elim p₁ p₂) := by
  rintro (l | l) hpos
  · exact optimal_smul h0 (hp₁ l) hpos
  · exact optimal_smul (sub_nonneg.2 h1) (hp₂ l) hpos

theorem mix2_consumerSurplus (p₁ : L₁ → Fin n) (p₂ : L₂ → Fin n) :
    (mix2 α h0 h1 σ₁ σ₂).consumerSurplus V (Sum.elim p₁ p₂) =
      α * σ₁.consumerSurplus V p₁ + (1 - α) * σ₂.consumerSurplus V p₂ := by
  simp [Segmentation.consumerSurplus, mix2, Fintype.sum_sum_type, consumerSurplus_smul, mul_sum]

theorem mix2_producerSurplus (p₁ : L₁ → Fin n) (p₂ : L₂ → Fin n) :
    (mix2 α h0 h1 σ₁ σ₂).producerSurplus V (Sum.elim p₁ p₂) =
      α * σ₁.producerSurplus V p₁ + (1 - α) * σ₂.producerSurplus V p₂ := by
  simp [Segmentation.producerSurplus, mix2, Fintype.sum_sum_type, revenue_smul, mul_sum]

end Segmentation

/-! ### Full revelation -/

theorem fullRevelation_optimal : (fullRevelation μ).Optimal V id := by
  intro l _ k
  simp only [revenue, fullRevelation, tail_single, id]
  by_cases hk : k ≤ l
  · rw [ite_eq_left hk, ite_eq_left le_rfl]
    exact mul_le_mul_of_nonneg_right (V.strictMono.monotone hk) (μ.nonneg l)
  · rw [ite_eq_right hk, ite_eq_left le_rfl, mul_zero]
    exact mul_nonneg (V.pos l).le (μ.nonneg l)

theorem fullRevelation_consumerSurplus : (fullRevelation μ).consumerSurplus V id = 0 :=
  sum_eq_zero fun l _ => consumerSurplus_single l _

theorem fullRevelation_producerSurplus :
    (fullRevelation μ).producerSurplus V id = efficientSurplus V μ.mass := by
  simp only [Segmentation.producerSurplus, revenue, fullRevelation, tail_single, le_refl,
    ite_true, id, efficientSurplus]
  exact sum_congr rfl fun l _ => mul_comm _ _

/-! ### Tails and the market `x^V` -/

lemma tail_succ (x : Fin n → ℝ) (k : Fin n) :
    tail x k = x k + (if h : k.val + 1 < n then tail x ⟨k.val + 1, h⟩ else 0) := by
  split_ifs with h
  · have hI : Ici k = insert k (Ici ⟨k.val + 1, h⟩) := by
      ext j; simp only [mem_Ici, mem_insert, Fin.le_def, Fin.ext_iff]; omega
    rw [tail, hI, sum_insert (by simp [Fin.le_def])]; rfl
  · have hI : Ici k = {k} := by
      ext j; have := j.isLt; simp only [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    simp [tail, hI]

/-- A mass vector is determined by its upper tails. -/
lemma eq_of_tail_eq {x y : Fin n → ℝ} (h : ∀ k, tail x k = tail y k) : x = y := by
  funext k
  have hx := tail_succ x k
  have hy := tail_succ y k
  rw [h k] at hx
  split_ifs at hx hy with hk
  · rw [h ⟨_, hk⟩] at hx; linarith
  · linarith

lemma tail_zero_eq_total (h : 0 < n) (x : Fin n → ℝ) : tail x ⟨0, h⟩ = total x := by
  have : Ici (⟨0, h⟩ : Fin n) = univ := by ext j; simp [Fin.le_def]
  simp [tail, total, this]

lemma tail_xV (h : 0 < n) (k : Fin n) : tail (xV V h) k = V.v ⟨0, h⟩ / V.v k := by
  suffices H : ∀ m, ∀ k : Fin n, n - k.val ≤ m → tail (xV V h) k = V.v ⟨0, h⟩ / V.v k from
    H n k (by omega)
  intro m
  induction m with
  | zero => intro k hk; have := k.isLt; omega
  | succ m ih =>
    intro k hk
    rw [tail_succ]
    simp only [xV]
    split_ifs with h'
    · rw [ih _ (by simp only; omega)]; ring
    · ring

/-- At `x^V` every price earns `v 0`. -/
lemma revenue_xV (h : 0 < n) (k : Fin n) : revenue V (xV V h) k = V.v ⟨0, h⟩ := by
  rw [revenue, tail_xV]; field_simp [(V.pos k).ne']

/-- A market equals `x^V` iff every price is optimal in it. -/
theorem eq_xV_iff (h : 0 < n) (μ : Market n) :
    μ.mass = xV V h ↔ ∀ k, IsOptimal V μ.mass k := by
  constructor
  · intro he k j; rw [he, revenue_xV, revenue_xV]
  · intro hall
    refine eq_of_tail_eq fun k => ?_
    have h1 : revenue V μ.mass k = revenue V μ.mass ⟨0, h⟩ :=
      (hall k).revenue_eq_of_isOptimal V (hall _)
    have htot : total μ.mass = 1 := μ.sum_eq_one
    rw [revenue, revenue, tail_zero_eq_total, htot, mul_one] at h1
    rw [tail_xV]; field_simp [(V.pos k).ne']; linarith

/-- A probability vector at which every price is optimal is `x^V`. -/
lemma eq_xV_of_allOptimal (h : 0 < n) {y : Fin n → ℝ} (htot : total y = 1)
    (hall : ∀ k, IsOptimal V y k) : y = xV V h := by
  refine eq_of_tail_eq fun k => ?_
  have h1 : revenue V y k = revenue V y ⟨0, h⟩ := (hall k).revenue_eq_of_isOptimal V (hall _)
  rw [revenue, revenue, tail_zero_eq_total, htot, mul_one] at h1
  rw [tail_xV]; field_simp [(V.pos k).ne']; linarith

/-! ### Efficiency gap -/

lemma revenue_eq_sum (x : Fin n → ℝ) (i : Fin n) :
    revenue V x i = ∑ j ∈ Ici i, x j * V.v i := by
  simp [revenue, tail, sum_mul, mul_comm]

/-- With full support and at least two types, no single price extracts the efficient surplus. -/
lemma revenue_lt_efficientSurplus (hFS : μ.FullSupport) (hn : 2 ≤ n) (i : Fin n) :
    revenue V μ.mass i < efficientSurplus V μ.mass := by
  have hts : revenue V μ.mass i ≤ totalSurplus V μ.mass i := by
    rw [revenue_eq_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (V.strictMono.monotone (mem_Ici.1 hj)) (μ.nonneg j)
  by_cases hi : i.val = 0
  · -- the top type pays strictly less than its value
    set t : Fin n := ⟨n - 1, by omega⟩
    have hit : i < t := by rw [Fin.lt_def]; simp [t]; omega
    calc revenue V μ.mass i = ∑ j ∈ Ici i, μ.mass j * V.v i := revenue_eq_sum _ _
      _ < ∑ j ∈ Ici i, μ.mass j * V.v j :=
          sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left
            (V.strictMono.monotone (mem_Ici.1 hj)) (μ.nonneg j))
            ⟨t, mem_Ici.2 hit.le, mul_lt_mul_of_pos_left (V.strictMono hit) (hFS t)⟩
      _ ≤ efficientSurplus V μ.mass := Segmentation.totalSurplus_le_efficient μ.nonneg i
  · -- the bottom type is excluded
    have h0 : (⟨0, by omega⟩ : Fin n) ∉ Ici i := by simp [Fin.le_def]; omega
    refine lt_of_le_of_lt hts ?_
    exact sum_lt_sum_of_subset (subset_univ _) (mem_univ _) h0
      (mul_pos (hFS _) (V.pos _)) (fun j _ _ => mul_nonneg (μ.nonneg j) (V.pos j).le)

lemma monopolyProfit_lt_efficientSurplus (hFS : μ.FullSupport) (hn : 2 ≤ n) :
    monopolyProfit V μ.mass < efficientSurplus V μ.mass := by
  have := μ.nonempty
  obtain ⟨i, hi⟩ := exists_isOptimal V μ.mass
  rw [← hi.revenue_eq]; exact revenue_lt_efficientSurplus hFS hn i

/-! ### Strict domination in a sum of segments -/

/-- In a nonnegative combination of segments in which `p` is optimal, a price `j` that is
unsupported in some component with positive weight is not optimal. -/
lemma not_isOptimal_of_component {ι : Type*} (s : Finset ι) (w : ι → ℝ) (y : ι → Fin n → ℝ)
    {p j : Fin n} (hw : ∀ i ∈ s, 0 ≤ w i) (hy : ∀ i ∈ s, ∀ t, 0 ≤ y i t)
    (hp : ∀ i ∈ s, IsOptimal V (y i) p) {i₁ : ι} (hi₁ : i₁ ∈ s) (hw₁ : 0 < w i₁)
    (hne : y i₁ ≠ 0) (hj : j ∉ supp (y i₁)) :
    ¬ IsOptimal V (∑ i ∈ s, w i • y i) j := by
  intro h
  have h' := h p
  simp only [revenue_sum, revenue_smul] at h'
  have hstrict : revenue V (y i₁) j < revenue V (y i₁) p := by
    by_contra hc
    push Not at hc
    have hopt : IsOptimal V (y i₁) j := fun k => (hp i₁ hi₁ k).trans hc
    exact hj (hopt.mem_supp V (hy i₁ hi₁) hne)
  have : ∑ i ∈ s, w i * revenue V (y i) j < ∑ i ∈ s, w i * revenue V (y i) p :=
    sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hp i hi j) (hw i hi))
      ⟨i₁, hi₁, mul_lt_mul_of_pos_left hstrict hw₁⟩
  linarith

end SurplusTriangle

end
