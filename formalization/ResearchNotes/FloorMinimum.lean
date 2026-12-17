import ResearchNotes.CappedLaw
import Mathlib.Topology.Order.Compact

/-! Existence and sharpness of the posted-price floor at the marginal-law
level. This module does not claim signal implementability or menu optimality. -/

open MeasureTheory Set
namespace ResearchNotes.CountervailingPower

theorem continuous_tailArea_nonneg (t : ℝ) :
    Continuous (fun r : ℝ => tailArea t (max r 0)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  letI : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply, Real.volume_Ioc]⟩
  unfold tailArea
  apply continuous_of_dominated (μ := μ) (bound := fun _ => 1)
  · intro r
    exact (measurable_const.min (measurable_const.div measurable_id)).aestronglyMeasurable
  · intro r
    change ∀ᵐ p ∂volume.restrict (Ioc (0 : ℝ) t), ‖min 1 (max r 0 / p)‖ ≤ 1
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun p hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one
        (div_nonneg (le_max_right _ _) hp.1.le))]
      exact min_le_left _ _
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun p =>
      continuous_const.min ((continuous_id.max continuous_const).div_const p)

/-- The feasible interval in the scalar floor problem. -/
def feasibleFloor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : Ω → ℝ) (M : ℝ) : Set ℝ :=
  Icc 0 (∫ w, V w ∂μ) ∩
    {r | ∀ t ∈ Icc (0 : ℝ) M, (∫ w, min (V w) t ∂μ) ≤ tailArea t (max r 0)}

theorem isClosed_feasibleFloor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℝ) (M : ℝ) : IsClosed (feasibleFloor μ V M) := by
  apply isClosed_Icc.inter
  have h : {r | ∀ t ∈ Icc (0 : ℝ) M, (∫ w, min (V w) t ∂μ) ≤ tailArea t (max r 0)} =
      ⋂ (t : Icc (0 : ℝ) M),
        (fun r => tailArea t.1 (max r 0)) ⁻¹' Ici (∫ w, min (V w) t.1 ∂μ) := by
    ext r
    simp
  rw [h]
  exact isClosed_iInter fun t => isClosed_Ici.preimage (continuous_tailArea_nonneg t)

theorem exists_least_feasibleFloor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : Integrable V μ)
    (hV0 : 0 ≤ᵐ[μ] V) (M : ℝ) :
    ∃ r, IsLeast (feasibleFloor μ V M) r := by
  let m := ∫ w, V w ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae hV0
  have hmem : m ∈ feasibleFloor μ V M := by
    refine ⟨⟨hm, le_rfl⟩, ?_⟩
    intro t ht
    rw [max_eq_left hm]
    by_cases htm : t ≤ m
    · rw [tailArea_of_le ht.1 htm]
      calc
        _ ≤ ∫ _w : Ω, t ∂μ := integral_mono_ae (hV.inf (integrable_const t))
          (integrable_const t) (Filter.Eventually.of_forall fun _ => min_le_right _ _)
        _ = t := by simp
    · calc
        _ ≤ m := integral_mono_ae (hV.inf (integrable_const t)) hV
          (Filter.Eventually.of_forall fun _ => min_le_left _ _)
        _ = tailArea m m := (tailArea_of_le hm le_rfl).symm
        _ ≤ tailArea t m := tailArea_mono_threshold hm (le_of_not_ge htm)
  exact (isCompact_Icc.of_isClosed_subset (isClosed_feasibleFloor μ V M)
    (fun _ h => h.1)).exists_isLeast ⟨m, hmem⟩

theorem least_feasibleFloor_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℝ) {M r : ℝ} (hM : 0 ≤ M)
    (hm : 0 < ∫ w, V w ∂μ) (hVM : ∀ᵐ w ∂μ, V w ≤ M)
    (hr : r ∈ feasibleFloor μ V M) : 0 < r := by
  have hr0 := hr.1.1
  by_contra! hn
  have he := le_antisymm hn hr0
  subst r
  have h := hr.2 M ⟨hM, le_rfl⟩
  rw [max_self, tailArea_zero_revenue, integral_congr_ae (hVM.mono fun _ hw => min_eq_left hw)] at h
  exact (not_le_of_gt hm) h

theorem capForMean_le_of_tailArea {r m M : ℝ} (hr : 0 < r) (hrm : r ≤ m)
    (hrM : r ≤ M) (h : m ≤ tailArea M r) : capForMean r m ≤ M := by
  by_contra! hb
  have hb' := hrM.trans_lt hb
  have hw : Real.log (M / r) < Real.log (capForMean r m / r) :=
    Real.log_lt_log (div_pos (hr.trans_le hrM) hr) (div_lt_div_of_pos_right hb hr)
  have hM : tailArea M r = r + r * Real.log (M / r) := by
    rcases eq_or_lt_of_le hrM with he | he
    · subst M
      rw [tailArea_of_le hr.le le_rfl]
      simp [hr.ne']
    · exact tailArea_of_pos_lt hr he
  have hlt := add_lt_add_right (mul_lt_mul_of_pos_left hw hr) r
  rw [← hM, ← tailArea_of_pos_lt hr hb', tailArea_capForMean hr hrm] at hlt
  exact (not_lt_of_ge h) hlt

theorem cappedDraw_revenueValue_on_interval {r b M : ℝ}
    (hr : 0 ≤ r) (hrb : r ≤ b) (hbM : b ≤ M) :
    Pricing.revenueValue M (Pricing.weakTail uniformUnit (cappedDraw r b)) = r := by
  rw [funext (weakTail_cappedDraw hr hrb)]
  apply le_antisymm
  · exact Pricing.value_le (hr.trans (hrb.trans hbM))
      (fun p _ => revenue_at_most_floor (p := p) hr)
  · have h := Pricing.quoteRevenue_le_value
      (fun p => cappedTail_le_one (b := b) (p := p) hr)
      (show r ∈ Icc (0 : ℝ) M from ⟨hr, hrb.trans hbM⟩)
    change postedRevenue r b r ≤ _ at h
    rwa [revenue_eq_floor_of_mem hr le_rfl hrb] at h

/-- The least scalar floor is attainable by a nonnegative capped marginal law,
with bounded support and the required prior truncated-mean comparisons. -/
theorem exists_capped_floor_minimum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ)
    (hV : Integrable V μ) {M : ℝ} (hM : 0 ≤ M)
    (hV0 : 0 ≤ᵐ[μ] V) (hVM : ∀ᵐ w ∂μ, V w ≤ M)
    (hm : 0 < ∫ w, V w ∂μ) :
    ∃ r b, IsLeast (feasibleFloor μ V M) r ∧ 0 < r ∧ r ≤ b ∧ b ≤ M ∧
      (∫ u, cappedDraw r b u ∂uniformUnit) = (∫ w, V w ∂μ) ∧
      (∀ t : ℝ, (∫ w, min (V w) t ∂μ) ≤
        ∫ u, min (cappedDraw r b u) t ∂uniformUnit) ∧
      Pricing.revenueValue M (Pricing.weakTail uniformUnit (cappedDraw r b)) = r := by
  obtain ⟨r, hl⟩ := exists_least_feasibleFloor μ V hV hV0 M
  have hr := least_feasibleFloor_pos μ V hM hm hVM hl.1
  have hrm := hl.1.1.2
  have hmeanM : (∫ w, V w ∂μ) ≤ M := by
    calc
      _ ≤ ∫ _w : Ω, M ∂μ := integral_mono_ae hV (integrable_const M) hVM
      _ = M := by simp
  have hAtM := hl.1.2 M ⟨hM, le_rfl⟩
  rw [max_eq_left hr.le, integral_congr_ae (hVM.mono fun _ h => min_eq_left h)] at hAtM
  have hbM := capForMean_le_of_tailArea hr hrm (hrm.trans hmeanM) hAtM
  have cert := cappedDraw_target_certificate hr hrm
  have hrb := floor_le_capForMean hr hrm
  refine ⟨r, _, hl, hr, hrb, hbM, cert.1, ?_, cappedDraw_revenueValue_on_interval hr.le hrb hbM⟩
  apply (cappedDraw_prior_truncated_comparison_iff μ V hV hV0 hr hrm).2
  intro t ht
  by_cases h : t ≤ M
  · simpa [max_eq_left hr.le] using hl.1.2 t ⟨ht, h⟩
  · exact (integral_mono_ae (hV.inf (integrable_const t)) hV
      (Filter.Eventually.of_forall fun _ => min_le_left _ _)).trans
      (hAtM.trans (tailArea_mono_threshold hr.le (le_of_not_ge h)))

/-- The least scalar floor lower-bounds posted-price revenue after any
same-space stop-loss contraction of the nonnegative prior. -/
theorem least_floor_le_posterior_revenue {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V X : Ω → ℝ}
    {M r : ℝ} (hM : 0 ≤ M) (hl : IsLeast (feasibleFloor μ V M) r)
    (h : StopLossContraction μ X V) (hX : 0 ≤ᵐ[μ] X) :
    r ≤ Pricing.revenueValue M (Pricing.weakTail μ X) := by
  let ρ := Pricing.revenueValue M (Pricing.weakTail μ X)
  have hρ : 0 ≤ ρ := by
    simpa [ρ, Pricing.quoteRevenue] using Pricing.quoteRevenue_le_value
      (Pricing.weakTail_le_one μ X) (show (0 : ℝ) ∈ Icc 0 M from ⟨le_rfl, hM⟩)
  by_cases hm : ρ ≤ ∫ w, V w ∂μ
  · apply hl.2
    refine ⟨⟨hρ, hm⟩, ?_⟩
    intro t ht
    rw [max_eq_left hρ]
    exact seller_value_satisfies_floor_constraints μ h hX ht.1 ht.2
  · exact hl.1.1.2.trans (le_of_not_ge hm)

end ResearchNotes.CountervailingPower
