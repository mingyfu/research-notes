import ResearchNotes.FloorSignal
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Semicontinuity.Basic

/-! Single-service optimization on bounded intervals allowing negative values.
The signed menu bound and existence of an optimal posterior law are independent
of the particular capped equal-revenue representation. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ResearchNotes.CountervailingPower
noncomputable section

/-- Menus with signed types cannot earn more than their nonnegative posted-price
benchmark. Negative types are permitted to have arbitrary IC/IR allocations. -/
theorem signed_support_menu_revenue_le_posted {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {L M : ℝ} (hM : 0 ≤ M) {T : Set ℝ} (hTM : T ⊆ Icc L M)
    (hXT : ∀ᵐ x ∂μ, X x ∈ T)
    {q u : ℝ → ℝ} (hic : SupportIC T q u)
    (hq : ∀ x ∈ T, q x ∈ Icc (0 : ℝ) 1) (hir : ∀ x ∈ T, 0 ≤ u x) :
    (∫ x, X x * q (X x) - u (X x) ∂μ) ≤
      Pricing.revenueValue M (Pricing.weakTail μ X) := by
  obtain ⟨Q,U,hQ,hU,hs,hQM,hUM,he⟩ := exists_support_menu_extension hic hq hir
  let Y : Ω → ℝ := fun x => max (X x) 0
  let W : ℝ → ℝ := fun x => U x - U 0
  have hY : Measurable Y := hX.max measurable_const
  have hYM : ∀ᵐ x ∂μ, Y x ∈ Icc 0 M := by
    filter_upwards [hXT] with x hx
    exact ⟨le_max_right _ _, max_le (hTM hx).2 hM⟩
  have hpay : (fun x => X x * q (X x) - u (X x)) =ᵐ[μ]
      (fun x => X x * Q (X x) - U (X x)) := by
    filter_upwards [hXT] with x hx
    rw [(he _ hx).1, (he _ hx).2]
  have hInt : Integrable (fun x => X x * Q (X x) - U (X x)) μ := by
    apply (integrable_const (max |L| |M| + U M)).mono'
      ((hX.mul (hQM.measurable.comp hX)).sub (hUM.measurable.comp hX)).aestronglyMeasurable
    filter_upwards [hXT] with x hx
    have hx' := hTM hx
    have hab : |X x| ≤ max |L| |M| := abs_le.mpr
      ⟨by linarith [neg_abs_le L, le_max_left |L| |M|, hx'.1],
       hx'.2.trans ((le_abs_self M).trans (le_max_right _ _))⟩
    change ‖X x * Q (X x) - U (X x)‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hQ (X x)).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hQ (X x)).2).trans hab
    · rw [abs_of_nonneg (hU _)]
      exact hUM hx'.2
  have hIntY : Integrable (fun x => Y x * Q (Y x) - W (Y x)) μ := by
    apply (integrable_const (M + U M)).mono'
      ((hY.mul (hQM.measurable.comp hY)).sub
        ((hUM.measurable.comp hY).sub measurable_const)).aestronglyMeasurable
    filter_upwards [hYM] with x hx
    have h1 := mul_nonneg hx.1 (hQ (Y x)).1
    have h2 := (mul_le_of_le_one_right hx.1 (hQ (Y x)).2).trans hx.2
    have h3 := hUM hx.1
    have h4 := hUM hx.2
    rw [Real.norm_eq_abs]
    dsimp [W]
    exact abs_le.mpr ⟨by linarith [hU 0], by linarith [hU M]⟩
  rw [integral_congr_ae hpay]
  calc
    _ ≤ ∫ x, Y x * Q (Y x) - W (Y x) ∂μ := by
      apply integral_mono hInt hIntY
      intro x
      by_cases hx : 0 ≤ X x
      · simp only [Y, max_eq_left hx, W]
        linarith [hU 0]
      · have hneg : X x ≤ 0 := le_of_not_ge hx
        simp only [Y, max_eq_right hneg, W, zero_mul, sub_self]
        linarith [mul_nonpos_of_nonpos_of_nonneg hneg (hQ (X x)).1, hU (X x)]
    _ ≤ Pricing.revenueValue M (Pricing.weakTail μ Y) := by
      apply single_menu_revenue_le_posted μ hY hM hYM
      · intro x _ y _
        dsimp [W]
        linarith [hs x y]
      · exact fun x _ => hQ x
      · simp [W]
      · exact hIntY
    _ ≤ Pricing.revenueValue M (Pricing.weakTail μ X) := by
      apply Pricing.value_le hM
      intro p hp
      by_cases hz : p = 0
      · simp [hz, Pricing.quoteRevenue, Pricing.value_nonneg hM (Pricing.weakTail_le_one μ X)]
      · have hp' : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hz)
        have ht : Pricing.weakTail μ Y p = Pricing.weakTail μ X p := by
          unfold Pricing.weakTail
          congr 1
          ext x
          change (p ≤ max (X x) 0) ↔ p ≤ X x
          simp [not_le_of_gt hp']
        rw [Pricing.quoteRevenue, ht, ← Pricing.quoteRevenue]
        exact Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one μ X) hp

/-- Replace any bounded nonnegative positive-mean law by a capped
equal-revenue contraction *at its own monopoly revenue*, rather than at the
minimum possible floor. This is the positive-component step in Lemma 1(i). -/
theorem capped_replacement_at_own_revenue {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Integrable X μ) (hXm : Measurable X) {M : ℝ} (hM : 0 ≤ M)
    (hX0 : 0 ≤ᵐ[μ] X) (hXM : ∀ᵐ x ∂μ, X x ≤ M)
    (hm : 0 < ∫ x, X x ∂μ) :
    ∃ r b, r = Pricing.revenueValue M (Pricing.weakTail μ X) ∧
      0 < r ∧ r ≤ b ∧ b ≤ M ∧
      (∫ u, cappedDraw r b u ∂uniformUnit) = (∫ x, X x ∂μ) ∧
      (∀ t : ℝ, (∫ x, min (X x) t ∂μ) ≤ ∫ u, min (cappedDraw r b u) t ∂uniformUnit) ∧
      Pricing.revenueValue M (Pricing.weakTail uniformUnit (cappedDraw r b)) = r := by
  let r := Pricing.revenueValue M (Pricing.weakTail μ X)
  have h0 := Pricing.value_nonneg hM (Pricing.weakTail_le_one μ X)
  have hAt (t : ℝ) (ht : 0 ≤ t) (htM : t ≤ M) :
      (∫ x, min (X x) t ∂μ) ≤ tailArea t r :=
    truncatedMean_le_tailArea μ X hX hX0 h0
      (fun p hp => Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one μ X)
        ⟨hp.1.le, hp.2.trans htM⟩) ht
  have hAtM := hAt M hM le_rfl
  rw [integral_congr_ae (hXM.mono fun _ h => min_eq_left h)] at hAtM
  have hr : 0 < r := by
    by_contra! hn
    have hzero : r = 0 := le_antisymm hn h0
    rw [hzero, tailArea_zero_revenue] at hAtM
    linarith
  have hrm : r ≤ ∫ x, X x ∂μ := by
    apply Pricing.value_le hM
    intro p hp
    let A : Set Ω := {x | p ≤ X x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hXm
    have hpc : Integrable (fun _ : Ω => p) μ := integrable_const p
    have hle : (∫ x, A.indicator (fun _ => p) x ∂μ) ≤ ∫ x, X x ∂μ := by
      apply integral_mono_ae (hpc.indicator hA) hX
      filter_upwards [hX0] with x hx
      by_cases ha : x ∈ A
      · rw [Set.indicator_of_mem ha]; exact ha
      · rw [Set.indicator_of_notMem ha]; exact hx
    rw [integral_indicator hA, integral_const] at hle
    simpa [A, Pricing.quoteRevenue, Pricing.weakTail, smul_eq_mul, mul_comm] using hle
  have hbM := capForMean_le_of_tailArea hr hrm
    (Pricing.value_le_cap hM (Pricing.weakTail_le_one μ X)) hAtM
  have hb := floor_le_capForMean hr hrm
  refine ⟨r, capForMean r (∫ x, X x ∂μ), rfl, hr, hb, hbM,
    cappedDraw_mean_target hr hrm, ?_, cappedDraw_revenueValue_on_interval hr.le hb hbM⟩
  apply (cappedDraw_prior_truncated_comparison_iff μ X hX hX0 hr hrm).2
  intro t ht
  by_cases h : t ≤ M
  · exact hAt t ht h
  · exact (integral_mono_ae (hX.inf (integrable_const t)) hX
      (Filter.Eventually.of_forall fun _ => min_le_left _ _)).trans
      (hAtM.trans (tailArea_mono_threshold hr.le (le_of_not_ge h)))

variable {L H : ℝ}
local notation "I" => Set.Icc L H

def scalarPosted (q : ProbabilityMeasure I) : ℝ :=
  Pricing.revenueValue (max H 0) (Pricing.weakTail (q : Measure I) Subtype.val)

def scalarSurplus (q : ProbabilityMeasure I) : ℝ :=
  (∫ x : I, max x.1 0 ∂(q : Measure I)) - scalarPosted q

/-- The strict demand at a fixed quote is weakly lower semicontinuous.
This requires no density and handles atoms exactly. -/
theorem scalar_strictTail_lsc (p : ℝ) :
    LowerSemicontinuous (fun q : ProbabilityMeasure I =>
      Pricing.strictTail (q : Measure I) Subtype.val p) := by
  let G : Set I := {x | p < x.1}
  have hG : IsOpen G := isOpen_lt continuous_const continuous_subtype_val
  have h : LowerSemicontinuous (fun q : ProbabilityMeasure I => (q : Measure I) G) :=
    lowerSemicontinuous_iff_le_liminf.mpr (fun q =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hG)
  intro q a ha
  change a < ((q : Measure I) G).toReal at ha
  by_cases ha0 : a < 0
  · exact Filter.Eventually.of_forall (fun _ => ha0.trans_le ENNReal.toReal_nonneg)
  · have hpos : ENNReal.ofReal a < (q : Measure I) G := by
      exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ha0) (measure_ne_top _ _)).2 ha
    filter_upwards [h q _ hpos] with q' hq'
    change a < ((q' : Measure I) G).toReal
    exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ha0) (measure_ne_top _ _)).1 hq'

/-- Monopoly posted-price revenue is weakly lower semicontinuous, using its
equivalent representation by strict tails. -/
theorem scalarPosted_lsc : LowerSemicontinuous (scalarPosted (L := L) (H := H)) := by
  intro q a ha
  have hq : a < Pricing.revenueValue (max H 0) (Pricing.strictTail (q : Measure I) Subtype.val) := by
    rw [← Pricing.value_weakTail_eq_strictTail _ _ (le_max_right H 0)]
    exact ha
  have hex : ∃ p ∈ Icc (0 : ℝ) (max H 0), a < Pricing.quoteRevenue
      (Pricing.strictTail (q : Measure I) Subtype.val) p := by
    by_contra! he
    exact (not_le_of_gt hq) (Pricing.value_le (le_max_right H 0) he)
  obtain ⟨p,hp,hap⟩ := hex
  have he : ∀ᶠ q' : ProbabilityMeasure I in 𝓝 q, a < Pricing.quoteRevenue
      (Pricing.strictTail (q' : Measure I) Subtype.val) p := by
    by_cases hz : p = 0
    · filter_upwards [] with q'
      simpa [Pricing.quoteRevenue, hz] using hap
    · have hp' : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hz)
      have hac : a / p < Pricing.strictTail (q : Measure I) Subtype.val p := by
        apply (div_lt_iff₀ hp').2
        simpa [Pricing.quoteRevenue, mul_comm] using hap
      filter_upwards [scalar_strictTail_lsc p q (a / p) hac] with q' h
      simpa [Pricing.quoteRevenue, mul_comm] using (div_lt_iff₀ hp').1 h
  filter_upwards [he] with q' h
  have hh : Pricing.quoteRevenue (Pricing.strictTail (q' : Measure I) Subtype.val) p ≤ scalarPosted q' := by
    unfold scalarPosted
    rw [Pricing.value_weakTail_eq_strictTail _ _ (le_max_right H 0)]
    exact Pricing.quoteRevenue_le_value
      (fun t => (Pricing.strictTail_le_weakTail _ _ t).trans (Pricing.weakTail_le_one _ _ t)) hp
  exact h.trans_le hh

/-- Compactness of the feasible posterior-law set and attainment of the
signed objective in Lemma 1(i). -/
theorem signed_surplus_attained (prior : ProbabilityMeasure I) :
    ∃ q : ProbabilityMeasure I, ScalarConvexOrder q prior ∧
      ∀ q' : ProbabilityMeasure I, ScalarConvexOrder q' prior →
        scalarSurplus q' ≤ scalarSurplus q := by
  let S : Set (ProbabilityMeasure I) := {q | ScalarConvexOrder q prior}
  have hc : IsClosed S := by
    have hS : S = ⋂ (f : ℝ → ℝ) (_ : ConvexOn ℝ Set.univ f),
        {q : ProbabilityMeasure I | (∫ x : I, f x.1 ∂(q : Measure I)) ≤
          ∫ x : I, f x.1 ∂(prior : Measure I)} := by
      ext q
      simp [S, ScalarConvexOrder]
    rw [hS]
    apply isClosed_iInter
    intro f
    apply isClosed_iInter
    intro hf
    have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    exact isClosed_le (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun x : I => f x.1, hfc.comp continuous_subtype_val⟩ : C(I,ℝ))) continuous_const
  have hcomp : IsCompact S := hc.isCompact
  have hne : S.Nonempty := ⟨prior, fun f _ => le_rfl⟩
  have hcont : Continuous (fun q : ProbabilityMeasure I => ∫ x : I, max x.1 0 ∂(q : Measure I)) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun x : I => max x.1 0, continuous_subtype_val.max continuous_const⟩ : C(I,ℝ))
  have hupper : UpperSemicontinuous (scalarSurplus (L := L) (H := H)) :=
    by
      have hn : UpperSemicontinuous (fun q : ProbabilityMeasure I => -scalarPosted q) := by
        intro q a ha
        have hl : -a < scalarPosted q := by linarith
        filter_upwards [scalarPosted_lsc q (-a) hl] with q' h
        linarith
      simpa [scalarSurplus, sub_eq_add_neg] using hcont.upperSemicontinuous.add hn
  obtain ⟨q,hq,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hcomp (hupper.upperSemicontinuousOn S)
  exact ⟨q,hq, fun q' hq' => hmax hq'⟩

end
end ResearchNotes.CountervailingPower
