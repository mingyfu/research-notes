import ResearchNotes.StopLossOrder
import ResearchNotes.SupportMenu
import ResearchNotes.FloorMinimum

/-! The minimizing nonnegative capped law of Lemma 1(ii) is implementable
by an actual experiment on the bounded value space. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace ResearchNotes.CountervailingPower
noncomputable section

variable {M : ℝ}
local notation "I" => Set.Icc (0 : ℝ) M

/-- Transfer the minimum over floor constraints to all bounded posterior laws. -/
theorem floor_le_convex_order_revenue (hM : 0 ≤ M) (prior q : ProbabilityMeasure I)
    {r : ℝ} (hl : IsLeast (feasibleFloor (prior : Measure I) Subtype.val M) r)
    (hcx : ScalarConvexOrder q prior) :
    r ≤ Pricing.revenueValue M (Pricing.weakTail (q : Measure I) Subtype.val) := by
  let ρ := Pricing.revenueValue M (Pricing.weakTail (q : Measure I) Subtype.val)
  have hρ := Pricing.value_nonneg hM (Pricing.weakTail_le_one (q : Measure I) Subtype.val)
  obtain ⟨hmean, htrunc⟩ := (scalar_convex_order_iff_truncated_mean q prior).mp hcx
  by_cases h : ρ ≤ ∫ x : I, x.1 ∂(prior : Measure I)
  · apply hl.2
    refine ⟨⟨hρ, h⟩, ?_⟩
    intro t ht
    rw [max_eq_left hρ]
    refine (htrunc t).trans (truncatedMean_le_tailArea (q : Measure I) Subtype.val ?_ ?_
      hρ (fun p hp => Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one _ _) ⟨hp.1.le, hp.2.trans ht.2⟩)
      ht.1)
    · exact continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact Filter.Eventually.of_forall fun x => x.2.1
  · exact hl.1.1.2.trans (le_of_not_ge h)

/-- Positive-mean case of Lemma 1(ii): the least floor is attained by a
convex-order contraction, with a genuine reverse signal and full purchase
at the floor. The posterior's complete capped tail is retained. -/
theorem capped_floor_signal (hM : 0 ≤ M) (prior : ProbabilityMeasure I)
    (hm : 0 < ∫ x : I, x.1 ∂(prior : Measure I)) :
    ∃ (r b : ℝ) (q : ProbabilityMeasure I) (K D : Kernel I I),
      IsLeast (feasibleFloor (prior : Measure I) Subtype.val M) r ∧
      0 < r ∧ r ≤ b ∧ b ≤ M ∧ ScalarConvexOrder q prior ∧
      IsMarkovKernel K ∧ IsMarkovKernel D ∧
      ((prior : Measure I) ⊗ₘ K).snd = (q : Measure I) ∧
      (prior : Measure I) ⊗ₘ K = ((q : Measure I) ⊗ₘ D).map Prod.swap ∧
      (∀ᵐ x ∂(q : Measure I), (∫ y, y.1 ∂D x) = x.1) ∧
      (∀ p, Pricing.weakTail (q : Measure I) Subtype.val p = cappedTail r b p) ∧
      Pricing.revenueValue M (Pricing.weakTail (q : Measure I) Subtype.val) = r ∧
      (∀ q' : ProbabilityMeasure I, ScalarConvexOrder q' prior →
        r ≤ Pricing.revenueValue M (Pricing.weakTail (q' : Measure I) Subtype.val)) := by
  have hInt : Integrable (fun x : I => x.1) (prior : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨r, b, hl, hr, hrb, hbM, hmean, htrunc, hrev⟩ :=
    exists_capped_floor_minimum (prior : Measure I) Subtype.val hInt hM
      (Filter.Eventually.of_forall fun x => x.2.1)
      (Filter.Eventually.of_forall fun x => x.2.2) hm
  let Y : ℝ → I := fun u => ⟨max 0 (min M (cappedDraw r b u)),
    ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩⟩
  have hY : Measurable Y := (measurable_const.max
    (measurable_const.min (measurable_cappedDraw r b))).subtype_mk
  have hYae : ∀ᵐ u ∂uniformUnit, (Y u).1 = cappedDraw r b u := by
    filter_upwards [cappedDraw_mem_ae hr.le hrb] with u hu
    change max 0 (min M (cappedDraw r b u)) = cappedDraw r b u
    rw [min_eq_right (hu.2.trans hbM), max_eq_right (hr.le.trans hu.1)]
  let uni : ProbabilityMeasure ℝ := ⟨uniformUnit, inferInstance⟩
  let q := uni.map hY.aemeasurable
  have hq : (q : Measure I) = uniformUnit.map Y := rfl
  have hqmean : (∫ x : I, x.1 ∂(q : Measure I)) = ∫ x : I, x.1 ∂(prior : Measure I) := by
    rw [hq, integral_map hY.aemeasurable continuous_subtype_val.aestronglyMeasurable,
      integral_congr_ae hYae, hmean]
  have hqtrunc (t : ℝ) : (∫ x : I, min x.1 t ∂(prior : Measure I)) ≤
      ∫ x : I, min x.1 t ∂(q : Measure I) := by
    rw [hq, integral_map hY.aemeasurable
      (continuous_subtype_val.min continuous_const).aestronglyMeasurable]
    exact (htrunc t).trans_eq (integral_congr_ae (hYae.mono fun _ he => congrArg (fun x => min x t) he)).symm
  have hcx := scalar_convex_order_of_truncated_mean q prior hqmean hqtrunc
  obtain ⟨K,D,hK,hD,hs,hjoint,hpost⟩ := scalar_signal_of_convex_order hM q prior hcx
  have htail (p : ℝ) : Pricing.weakTail (q : Measure I) Subtype.val p =
      Pricing.weakTail uniformUnit (cappedDraw r b) p := by
    unfold Pricing.weakTail
    rw [hq, Measure.real, Measure.map_apply hY (measurableSet_le measurable_const continuous_subtype_val.measurable)]
    change uniformUnit.real {u | p ≤ (Y u).1} = uniformUnit.real {u | p ≤ cappedDraw r b u}
    apply measureReal_congr
    filter_upwards [hYae] with u hu
    change (p ≤ (Y u).1) = (p ≤ cappedDraw r b u)
    rw [hu]
  refine ⟨r,b,q,K,D,hl,hr,hrb,hbM,hcx,hK,hD,hs,hjoint,hpost,
    fun p => (htail p).trans (weakTail_cappedDraw hr.le hrb p), ?_, ?_⟩
  · rw [funext htail, hrev]
  · exact fun q' hq' => floor_le_convex_order_revenue hM prior q' hl hq'

/-- The menu bound applies to the actual posterior law of the experiment,
not just to the original uniform random variable used to construct it. -/
theorem floor_signal_menu_optimal (hM : 0 ≤ M) (q : ProbabilityMeasure I)
    {r b : ℝ}
    (htail : ∀ p, Pricing.weakTail (q : Measure I) Subtype.val p = cappedTail r b p)
    (hrev : Pricing.revenueValue M (Pricing.weakTail (q : Measure I) Subtype.val) = r)
    {T : Set ℝ} (hTM : T ⊆ Icc 0 M) (hVT : ∀ᵐ x ∂(q : Measure I), x.1 ∈ T)
    {a u : ℝ → ℝ} (hic : SupportIC T a u) (ha : ∀ x ∈ T, a x ∈ Icc (0 : ℝ) 1)
    (hir : ∀ x ∈ T, 0 ≤ u x) :
    (∫ x : I, x.1 * a x.1 - u x.1 ∂(q : Measure I)) ≤ r ∧
      Pricing.weakTail (q : Measure I) Subtype.val r = 1 := by
  constructor
  · rw [← hrev]
    exact support_menu_revenue_le_posted (q : Measure I) continuous_subtype_val.measurable
      hM hTM hVT hic ha hir
  · rw [htail]; simp [cappedTail]

/-- At zero mean, nonnegative values vanish almost surely, and the
uninformative law already attains the zero minimum. -/
theorem zero_mean_floor (hM : 0 ≤ M) (prior : ProbabilityMeasure I)
    (hm : (∫ x : I, x.1 ∂(prior : Measure I)) = 0) :
    ScalarConvexOrder prior prior ∧
    IsLeast (feasibleFloor (prior : Measure I) Subtype.val M) 0 ∧
    Pricing.revenueValue M (Pricing.weakTail (prior : Measure I) Subtype.val) = 0 := by
  have hInt : Integrable (fun x : I => x.1) (prior : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : (fun x : I => x.1) =ᵐ[(prior : Measure I)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x : I => x.2.1) hInt).mp hm
  have hrzero : Pricing.revenueValue M (Pricing.weakTail (prior : Measure I) Subtype.val) = 0 := by
    apply le_antisymm _ (Pricing.value_nonneg hM (Pricing.weakTail_le_one _ _))
    apply Pricing.value_le hM
    intro p hp
    by_cases hh : p = 0
    · simp [hh, Pricing.quoteRevenue]
    · have hp' : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hh)
      have htail : Pricing.weakTail (prior : Measure I) Subtype.val p = 0 := by
        unfold Pricing.weakTail
        have he : {x : I | p ≤ x.1} =ᵐ[(prior : Measure I)] (∅ : Set I) := by
          filter_upwards [hzero] with x hx
          change (p ≤ x.1) = False
          change x.1 = 0 at hx
          simp [hx, not_le_of_gt hp']
        rw [measureReal_congr he, measureReal_empty]
      simp [Pricing.quoteRevenue, htail]
  refine ⟨fun f _ => le_rfl, ?_, hrzero⟩
  obtain ⟨r, hr⟩ := exists_least_feasibleFloor (prior : Measure I) Subtype.val hInt
    (Filter.Eventually.of_forall fun x => x.2.1) M
  have hz : r = 0 := by
    have h := hr.1.1; rw [hm] at h
    exact le_antisymm h.2 h.1
  simpa [hz] using hr

end
end ResearchNotes.CountervailingPower
