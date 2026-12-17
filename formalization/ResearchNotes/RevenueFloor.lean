import ResearchNotes.PosteriorMeans
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The necessary revenue-floor inequalities for nonnegative single-service values. -/

open MeasureTheory Set
namespace ResearchNotes.CountervailingPower

/-- Area under the largest feasible tail through threshold `t` when every
posted price earns at most `r`. Values at price zero do not affect the area. -/
noncomputable def tailArea (t r : ℝ) : ℝ :=
  ∫ p in Ioc (0 : ℝ) t, min 1 (r / p)

private theorem integrable_tailCap {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    Integrable (fun p : ℝ => min 1 (r / p)) (volume.restrict (Ioc a b)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩
  apply Integrable.of_bound (measurable_const.min (measurable_const.div measurable_id)).aestronglyMeasurable 1
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [] with p hp
  change ‖min 1 (r / p)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (div_nonneg hr (ha.trans hp.1.le)))]
  exact min_le_left _ _

@[simp] theorem tailArea_zero_revenue (t : ℝ) : tailArea t 0 = 0 := by
  simp [tailArea]

theorem tailArea_of_le {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) : tailArea t r = t := by
  rw [tailArea, ← intervalIntegral.integral_of_le ht]
  calc
    (∫ p in (0 : ℝ)..t, min 1 (r / p)) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_ae'
      · exact Filter.Eventually.of_forall fun p hp =>
          min_eq_left ((le_div_iff₀ hp.1).2 (by simpa using hp.2.trans htr))
      · exact Filter.Eventually.of_forall fun _ hp => (not_lt_of_ge ht (hp.1.trans_le hp.2)).elim
    _ = t := by simp

/-- The closed form in Lemma 1(ii), beyond the constant part of the tail. -/
theorem tailArea_of_pos_lt {t r : ℝ} (hr : 0 < r) (hrt : r < t) :
    tailArea t r = r + r * Real.log (t / r) := by
  have ht := hr.trans hrt
  have h₁ : IntervalIntegrable (fun p : ℝ => min 1 (r / p)) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
      (integrable_tailCap le_rfl hr.le)
  have h₂ : IntervalIntegrable (fun p : ℝ => min 1 (r / p)) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrt.le).2
      (integrable_tailCap hr.le hr.le)
  rw [tailArea, ← intervalIntegral.integral_of_le ht.le,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hl : (∫ p in (0 : ℝ)..r, min 1 (r / p)) = r := by
    rw [intervalIntegral.integral_of_le hr.le]
    exact tailArea_of_le hr.le le_rfl
  rw [hl]
  congr 1
  calc
    (∫ p in r..t, min 1 (r / p)) = ∫ p in r..t, r * p⁻¹ := by
      apply intervalIntegral.integral_congr_ae'
      · exact Filter.Eventually.of_forall fun p hp => by
          rw [min_eq_right ((div_le_iff₀ (hr.trans hp.1)).2 (by simpa using hp.1.le)),
            div_eq_mul_inv]
      · exact Filter.Eventually.of_forall fun _ hp =>
          (not_lt_of_ge hrt.le (hp.1.trans_le hp.2)).elim
    _ = r * Real.log (t / r) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr ht]

/-- The cap that gives a capped equal-revenue law the target mean. -/
noncomputable def capForMean (r m : ℝ) : ℝ :=
  r * Real.exp (m / r - 1)

theorem floor_le_capForMean {r m : ℝ} (hr : 0 < r) (hrm : r ≤ m) :
    r ≤ capForMean r m := by
  have h : 0 ≤ m / r - 1 := sub_nonneg.mpr ((le_div_iff₀ hr).2 (by simpa using hrm))
  simpa [capForMean] using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr h) hr.le

theorem tailArea_capForMean {r m : ℝ} (hr : 0 < r) (hrm : r ≤ m) :
    tailArea (capForMean r m) r = m := by
  rcases eq_or_lt_of_le hrm with he | hlt
  · subst m
    have hcap : capForMean r r = r := by simp [capForMean, hr.ne']
    rw [hcap, tailArea_of_le hr.le le_rfl]
  have h : 0 < m / r - 1 := sub_pos.mpr ((lt_div_iff₀ hr).2 (by simpa using hlt))
  have hcap : r < capForMean r m := by
    simpa [capForMean] using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr h) hr
  rw [tailArea_of_pos_lt hr hcap]
  have he : capForMean r m / r = Real.exp (m / r - 1) := by
    unfold capForMean
    field_simp
  rw [he, Real.log_exp]
  field_simp
  ring

theorem tailArea_mono_threshold {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) :
    tailArea s r ≤ tailArea t r := by
  apply setIntegral_mono_set (integrable_tailCap (a := 0) (b := t) le_rfl hr) _
    (Filter.Eventually.of_forall fun _ hp => ⟨hp.1, hp.2.trans hst⟩)
  change ∀ᵐ p ∂volume.restrict (Ioc (0 : ℝ) t), 0 ≤ min 1 (r / p)
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun _ hp => le_min zero_le_one (div_nonneg hr hp.1.le)

theorem truncatedMean_le_tailArea {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Integrable X μ)
    (hX₀ : 0 ≤ᵐ[μ] X) {t r : ℝ} (hr : 0 ≤ r)
    (hrevenue : ∀ p ∈ Ioc (0 : ℝ) t, Pricing.quoteRevenue (Pricing.weakTail μ X) p ≤ r)
    (ht : 0 ≤ t) :
    (∫ ω, min (X ω) t ∂μ) ≤ tailArea t r := by
  have htr : Integrable (fun ω => min (X ω) t) μ := hX.inf (integrable_const t)
  have heq := htr.integral_eq_integral_Ioc_meas_le
      (hX₀.mono fun _ h => le_min h ht)
      (Filter.Eventually.of_forall fun _ => min_le_right _ _)
  rw [heq]
  have hmono : Antitone (Pricing.weakTail μ X) :=
    fun _ _ h => measureReal_mono (fun _ hw => h.trans hw)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩
  have htail : Integrable (Pricing.weakTail μ X) (volume.restrict (Ioc (0 : ℝ) t)) := by
    apply Integrable.of_bound hmono.measurable.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Pricing.weakTail μ X p from measureReal_nonneg)]
      exact Pricing.weakTail_le_one μ X p
  have hcap := integrable_tailCap (a := 0) (b := t) le_rfl hr
  have htailEq : Pricing.weakTail μ X =ᵐ[volume.restrict (Ioc 0 t)]
      (fun p => μ.real {ω | p ≤ min (X ω) t}) := by
    change ∀ᵐ p ∂volume.restrict (Ioc 0 t), Pricing.weakTail μ X p = μ.real {ω | p ≤ min (X ω) t}
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [] with p hp
    change μ.real {ω | p ≤ X ω} = μ.real {ω | p ≤ min (X ω) t}
    congr 1
    ext ω
    simp [hp.2]
  apply integral_mono_ae (htail.congr htailEq) hcap
  change ∀ᵐ p ∂volume.restrict (Ioc 0 t), μ.real {ω | p ≤ min (X ω) t} ≤ min 1 (r / p)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [] with p hp
  have h := hrevenue p hp
  change p * Pricing.weakTail μ X p ≤ r at h
  have hb := (le_div_iff₀ hp.1).2 (by simpa [mul_comm] using h)
  have he : {ω | p ≤ min (X ω) t} = {ω | p ≤ X ω} := by
    ext ω
    simp [hp.2]
  rw [he]
  exact le_min (Pricing.weakTail_le_one μ X p) hb

/-- Equal means and the excess-payoff ordering imply the reverse ordering
for value truncated above. -/
theorem prior_truncatedMean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X V : Ω → ℝ} (h : StopLossContraction μ X V) (t : ℝ) :
    (∫ ω, min (V ω) t ∂μ) ≤ ∫ ω, min (X ω) t ∂μ := by
  rcases h with ⟨hX, hV, hm, hs⟩
  have hc : Integrable (fun _ : Ω => t) μ := integrable_const t
  have hid (x : ℝ) : min x t = x - stopLoss t x := by
    unfold stopLoss
    rcases le_total x t with h | h
    · rw [min_eq_left h, max_eq_right h, sub_self, sub_zero]
    · rw [min_eq_right h, max_eq_left h]
      ring
  simp_rw [hid]
  have hsX : Integrable (fun ω => stopLoss t (X ω)) μ := (hX.sup hc).sub hc
  have hsV : Integrable (fun ω => stopLoss t (V ω)) μ := (hV.sup hc).sub hc
  rw [integral_sub hX hsX, integral_sub hV hsV, hm]
  exact sub_le_sub_left (hs t) _

/-- Necessity in Countervailing Power, Lemma 1(ii): every posterior pricing
value satisfies every prior truncated-mean inequality. -/
theorem seller_value_satisfies_floor_constraints {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X V : Ω → ℝ}
    (h : StopLossContraction μ X V) (hX₀ : 0 ≤ᵐ[μ] X) {M t : ℝ}
    (ht : 0 ≤ t) (htM : t ≤ M) :
    (∫ ω, min (V ω) t ∂μ) ≤ tailArea t (Pricing.revenueValue M (Pricing.weakTail μ X)) := by
  apply (prior_truncatedMean_le h t).trans
  apply truncatedMean_le_tailArea μ X h.1 hX₀ _ _ ht
  · have h0 := Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one μ X)
      (show (0 : ℝ) ∈ Icc 0 M from ⟨le_rfl, ht.trans htM⟩)
    simpa [Pricing.quoteRevenue] using h0
  · intro p hp
    exact Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one μ X) ⟨hp.1.le, hp.2.trans htM⟩

/-- The same necessary constraints for an explicit information policy,
represented by conditioning on a sub-sigma algebra. -/
theorem posterior_seller_value_satisfies_floor_constraints
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ)
    (hV : Integrable V μ) (hV₀ : 0 ≤ᵐ[μ] V) {M t : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
    (∫ ω, min (V ω) t ∂μ) ≤
      tailArea t (Pricing.revenueValue M (Pricing.weakTail μ (μ[V | m]))) :=
  seller_value_satisfies_floor_constraints μ
    (conditionalMean_stopLossContraction hm μ V hV) (condExp_nonneg hV₀) ht htM

end ResearchNotes.CountervailingPower
