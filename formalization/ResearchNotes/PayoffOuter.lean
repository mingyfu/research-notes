import ResearchNotes.SecureProfit

/-! The buyer-utility and total-welfare inequalities in DP Lemma 1 on
the actual state/quote probability space. The weighted Bayes identity is
E3 tested against acceptance, a bounded measurable function of the
buyer's observation and quoted price. No moment bound on the quote law
is needed: obedience bounds the actual payment. -/
open Set MeasureTheory Filter
namespace ResearchNotes.DistributivePower
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem payoff_outer_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z m p a : Ω → ℝ) (H δ : ℝ) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hmZ : Measurable Z) (hmm : Measurable m) (hmp : Measurable p) (hma : Measurable a)
    (hb : ∀ᵐ x ∂μ, Z x ∈ Icc (0:ℝ) H ∧ m x ∈ Icc (0:ℝ) H ∧
      0 ≤ p x ∧ a x ∈ Icc (0:ℝ) 1 ∧ a x * (p x-m x) ≤ δ)
    (hBayes : (∫ x, a x * Z x ∂μ) = ∫ x, a x * m x ∂μ) :
    Integrable (fun x => p x * a x) μ ∧ Integrable (fun x => a x * (Z x-p x)) μ ∧
    -δ ≤ (∫ x, a x * (Z x-p x) ∂μ) ∧
    (∫ x, a x * (Z x-p x) ∂μ) + (∫ x, p x * a x ∂μ) ≤ ∫ x, Z x ∂μ := by
  have hZ : Integrable Z μ := by
    apply Integrable.of_bound hmZ.aestronglyMeasurable H
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1.1]
    exact hx.1.2
  have hpay : Integrable (fun x => p x*a x) μ := by
    apply Integrable.of_bound (hmp.mul hma).aestronglyMeasurable (H+δ)
    filter_upwards [hb] with x hx
    rcases hx with ⟨hz,hm,hp,ha,hob⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp ha.1)]
    have h := mul_le_of_le_one_right hm.1 ha.2
    nlinarith only [h,hm.2,hob]
  have htrade : Integrable (fun x => a x*Z x) μ := by
    apply Integrable.of_bound (hma.mul hmZ).aestronglyMeasurable H
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.2.2.2.1.1 hx.1.1),mul_comm]
    exact (mul_le_of_le_one_right hx.1.1 hx.2.2.2.1.2).trans hx.1.2
  have hpost : Integrable (fun x => a x*m x) μ := by
    apply Integrable.of_bound (hma.mul hmm).aestronglyMeasurable H
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.2.2.2.1.1 hx.2.1.1),mul_comm]
    exact (mul_le_of_le_one_right hx.2.1.1 hx.2.2.2.1.2).trans hx.2.1.2
  have he : (fun x => a x*(Z x-p x)) = fun x => a x*Z x-p x*a x := by
    funext x; ring
  have hbint : Integrable (fun x => a x*(Z x-p x)) μ := by
    rw [he]; exact htrade.sub hpay
  have hnet : -δ ≤ ∫ x, (a x*m x-p x*a x) ∂μ := by
    have hh := integral_mono_ae (integrable_const (-δ)) (hpost.sub hpay)
      (show ∀ᵐ x ∂μ, -δ ≤ a x*m x-p x*a x by
        filter_upwards [hb] with x hx
        nlinarith only [hx.2.2.2.2])
    simpa using hh
  have hw : (∫ x, a x*Z x ∂μ) ≤ ∫ x, Z x ∂μ := by
    apply integral_mono_ae htrade hZ
    filter_upwards [hb] with x hx
    rw [mul_comm]
    exact mul_le_of_le_one_right hx.1.1 hx.2.2.2.1.2
  refine ⟨hpay,hbint,?_,?_⟩
  · rw [he, integral_sub htrade hpay, hBayes]
    rwa [integral_sub hpost hpay] at hnet
  · rw [he, integral_sub htrade hpay]
    linarith

end
end ResearchNotes.DistributivePower
