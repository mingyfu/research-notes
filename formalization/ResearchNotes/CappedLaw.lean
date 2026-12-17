import ResearchNotes.CountervailingPower
import ResearchNotes.RevenueFloor

/-! A capped equal-revenue random variable on a concrete uniform probability space.
This is a construction of the marginal law, not its coupling with a given prior. -/

open MeasureTheory Set
namespace ResearchNotes.CountervailingPower

noncomputable def uniformUnit : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniformUnit :=
  ⟨by simp [uniformUnit, Measure.restrict_apply, Real.volume_Ioc]⟩

noncomputable def cappedDraw (r b u : ℝ) : ℝ := min b (r / u)

theorem measurable_cappedDraw (r b : ℝ) : Measurable (cappedDraw r b) :=
  measurable_const.min (measurable_const.div measurable_id)

theorem cappedDraw_mem_ae {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) :
    ∀ᵐ u ∂uniformUnit, cappedDraw r b u ∈ Icc r b := by
  rw [uniformUnit, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [] with u hu
  exact ⟨le_min hrb ((le_div_iff₀ hu.1).2
    (by simpa using mul_le_mul_of_nonneg_left hu.2 hr)), min_le_left _ _⟩

theorem integrable_cappedDraw {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) :
    Integrable (cappedDraw r b) uniformUnit := by
  apply Integrable.of_bound (measurable_cappedDraw r b).aestronglyMeasurable b
  filter_upwards [cappedDraw_mem_ae hr hrb] with u hu
  simpa [Real.norm_eq_abs, abs_of_nonneg (hr.trans hu.1)] using hu.2

theorem weakTail_cappedDraw {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) (p : ℝ) :
    Pricing.weakTail uniformUnit (cappedDraw r b) p = cappedTail r b p := by
  have hmeas : MeasurableSet {u | p ≤ cappedDraw r b u} :=
    measurableSet_le measurable_const (measurable_cappedDraw r b)
  have hrestrict : Pricing.weakTail uniformUnit (cappedDraw r b) p =
      volume.real ({u | p ≤ cappedDraw r b u} ∩ Ioc 0 1) := by
    unfold Pricing.weakTail uniformUnit Measure.real
    rw [Measure.restrict_apply hmeas]
  rw [hrestrict]
  unfold cappedTail
  split_ifs with hpr hpb
  · have he : {u | p ≤ cappedDraw r b u} ∩ Ioc 0 1 = Ioc (0 : ℝ) 1 := by
      ext u
      constructor
      · exact fun h => h.2
      · intro hu
        refine ⟨le_min (hpr.trans hrb) (hpr.trans ?_), hu⟩
        exact (le_div_iff₀ hu.1).2 (by simpa using mul_le_mul_of_nonneg_left hu.2 hr)
    rw [he, Real.volume_real_Ioc_of_le zero_le_one]
    simp
  · have hp : 0 < p := hr.trans_lt (lt_of_not_ge hpr)
    have hq : 0 ≤ r / p := div_nonneg hr hp.le
    have hq₁ : r / p ≤ 1 := (div_le_one hp).2 (lt_of_not_ge hpr).le
    have he : {u | p ≤ cappedDraw r b u} ∩ Ioc 0 1 = Ioc 0 (r / p) := by
      ext u
      constructor
      · rintro ⟨hx, hu⟩
        have hx' : p ≤ r / u := le_trans hx (min_le_right _ _)
        exact ⟨hu.1, (le_div_iff₀ hp).2 (by simpa [mul_comm] using (le_div_iff₀ hu.1).1 hx')⟩
      · intro hu
        refine ⟨le_min hpb ?_, ⟨hu.1, hu.2.trans hq₁⟩⟩
        exact (le_div_iff₀ hu.1).2 (by simpa [mul_comm] using (le_div_iff₀ hp).1 hu.2)
    rw [he, Real.volume_real_Ioc_of_le hq, sub_zero]
  · have he : {u | p ≤ cappedDraw r b u} ∩ Ioc 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      exact fun u hu => hpb (hu.1.trans (min_le_left b (r / u)))
    simp [he]

theorem cappedDraw_revenueValue {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) :
    Pricing.revenueValue b (Pricing.weakTail uniformUnit (cappedDraw r b)) = r := by
  rw [funext (weakTail_cappedDraw hr hrb)]
  exact capped_revenueValue_eq_floor hr hrb

theorem cappedDraw_truncatedMean_of_le {r b t : ℝ}
    (hr : 0 ≤ r) (hrb : r ≤ b) (ht : 0 ≤ t) (htb : t ≤ b) :
    (∫ u, min (cappedDraw r b u) t ∂uniformUnit) = tailArea t r := by
  have hX := integrable_cappedDraw hr hrb
  have htr : Integrable (fun u => min (cappedDraw r b u) t) uniformUnit := hX.inf (integrable_const t)
  have hn : 0 ≤ᵐ[uniformUnit] cappedDraw r b :=
    (cappedDraw_mem_ae hr hrb).mono (fun _ hu => hr.trans hu.1)
  rw [htr.integral_eq_integral_Ioc_meas_le
    (hn.mono fun _ h => le_min h ht)
    (Filter.Eventually.of_forall fun _ => min_le_right _ _)]
  unfold tailArea
  apply integral_congr_ae
  change ∀ᵐ p ∂volume.restrict (Ioc (0 : ℝ) t),
    uniformUnit.real {u | p ≤ min (cappedDraw r b u) t} = min 1 (r / p)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [] with p hp
  have he : {u | p ≤ min (cappedDraw r b u) t} = {u | p ≤ cappedDraw r b u} := by
    ext u
    simp [hp.2]
  rw [he]
  change Pricing.weakTail uniformUnit (cappedDraw r b) p = _
  rw [weakTail_cappedDraw hr hrb, cappedTail]
  rcases le_or_gt p r with h | h
  · rw [if_pos h, min_eq_left ((le_div_iff₀ hp.1).2 (by simpa using h))]
  · rw [if_neg h.not_ge, if_pos (hp.2.trans htb),
      min_eq_right ((div_le_one hp.1).2 h.le)]

theorem cappedDraw_mean {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) :
    (∫ u, cappedDraw r b u ∂uniformUnit) = tailArea b r := by
  rw [← cappedDraw_truncatedMean_of_le hr hrb (hr.trans hrb) le_rfl]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
    (min_eq_left (min_le_left b (r / u))).symm)

theorem cappedDraw_truncatedMean {r b t : ℝ}
    (hr : 0 ≤ r) (hrb : r ≤ b) (ht : 0 ≤ t) :
    (∫ u, min (cappedDraw r b u) t ∂uniformUnit) = min (tailArea b r) (tailArea t r) := by
  rcases le_total t b with h | h
  · rw [cappedDraw_truncatedMean_of_le hr hrb ht h,
      min_eq_right (tailArea_mono_threshold hr h)]
  · rw [min_eq_left (tailArea_mono_threshold hr h), ← cappedDraw_mean hr hrb]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
      min_eq_left ((min_le_left b (r / u)).trans h))

theorem cappedDraw_mean_target {r m : ℝ} (hr : 0 < r) (hrm : r ≤ m) :
    (∫ u, cappedDraw r (capForMean r m) u ∂uniformUnit) = m := by
  rw [cappedDraw_mean hr.le (floor_le_capForMean hr hrm), tailArea_capForMean hr hrm]

/-- The constructed marginal law meets the target mean and saturates the
truncated-mean envelope, and its floor price is revenue-maximizing. -/
theorem cappedDraw_target_certificate {r m : ℝ} (hr : 0 < r) (hrm : r ≤ m) :
    (∫ u, cappedDraw r (capForMean r m) u ∂uniformUnit) = m ∧
      (∀ t : ℝ, 0 ≤ t →
        (∫ u, min (cappedDraw r (capForMean r m) u) t ∂uniformUnit) = min m (tailArea t r)) ∧
      Pricing.revenueValue (capForMean r m)
        (Pricing.weakTail uniformUnit (cappedDraw r (capForMean r m))) = r := by
  have hcap := floor_le_capForMean hr hrm
  refine ⟨cappedDraw_mean_target hr hrm, ?_, cappedDraw_revenueValue hr.le hcap⟩
  intro t ht
  rw [cappedDraw_truncatedMean hr.le hcap ht, tailArea_capForMean hr hrm]

/-- The exact comparison against an integrable nonnegative prior, at the level
of the two marginal laws. The prior and the constructed law need not yet
be defined on a common probability space. -/
theorem cappedDraw_prior_truncated_comparison_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Ω → ℝ) (hV : Integrable V μ) (hV0 : 0 ≤ᵐ[μ] V)
    {r : ℝ} (hr : 0 < r) (hrm : r ≤ ∫ w, V w ∂μ) :
    (∀ t : ℝ, (∫ w, min (V w) t ∂μ) ≤
        ∫ u, min (cappedDraw r (capForMean r (∫ w, V w ∂μ)) u) t ∂uniformUnit) ↔
    (∀ t : ℝ, 0 ≤ t → (∫ w, min (V w) t ∂μ) ≤ tailArea t r) := by
  have cert := (cappedDraw_target_certificate hr hrm).2.1
  constructor
  · intro h t ht
    exact (h t).trans ((cert t ht).le.trans (min_le_right _ _))
  · intro h t
    rcases le_or_gt 0 t with ht | ht
    · rw [cert t ht]
      exact le_min (integral_mono_ae (hV.inf (integrable_const t)) hV
        (Filter.Eventually.of_forall fun _ => min_le_left _ _)) (h t ht)
    · have hleft : (∫ w, min (V w) t ∂μ) = t := by
        calc
          _ = ∫ _w : Ω, t ∂μ := integral_congr_ae (hV0.mono fun _ hw =>
            min_eq_right (ht.le.trans hw))
          _ = t := by simp
      have hright : (∫ u, min (cappedDraw r (capForMean r (∫ w, V w ∂μ)) u) t ∂uniformUnit) = t := by
        calc
          _ = ∫ _u : ℝ, t ∂uniformUnit := integral_congr_ae
            ((cappedDraw_mem_ae hr.le (floor_le_capForMean hr hrm)).mono fun _ hu =>
              min_eq_right (ht.le.trans (hr.le.trans hu.1)))
          _ = t := by simp
      rw [hleft, hright]

end ResearchNotes.CountervailingPower
