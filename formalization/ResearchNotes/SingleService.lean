import ResearchNotes.PosteriorMeans

/-! Welfare accounting for a posted price for one service. -/

open MeasureTheory
namespace ResearchNotes.CountervailingPower

theorem single_service_surplus_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Integrable X μ) (hm : Measurable X) {p : ℝ} :
    (∫ ω, stopLoss p (X ω) ∂μ) + Pricing.quoteRevenue (Pricing.weakTail μ X) p
       ≤ ∫ ω, max (X ω) 0 ∂μ := by
  let A : Set Ω := {ω | p ≤ X ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  have hpc : Integrable (fun _ : Ω => p) μ := integrable_const p
  have hz : Integrable (fun _ : Ω => (0 : ℝ)) μ := integrable_const 0
  have hstop : Integrable (fun ω => stopLoss p (X ω)) μ := (hX.sup hpc).sub hpc
  have hn : (∫ ω, A.indicator (fun _ => p) ω ∂μ) =
      Pricing.quoteRevenue (Pricing.weakTail μ X) p := by
    rw [integral_indicator hA, integral_const]
    simp [A, Pricing.quoteRevenue, Pricing.weakTail, smul_eq_mul, mul_comm]
  rw [← hn, ← integral_add hstop (hpc.indicator hA)]
  apply integral_mono ((hstop.add (hpc.indicator hA))) (hX.sup hz)
  intro ω
  change stopLoss p (X ω) + A.indicator (fun _ => p) ω ≤ max (X ω) 0
  by_cases hw : ω ∈ A
  · rw [Set.indicator_of_mem hw]
    change p ≤ X ω at hw
    simp only [stopLoss, max_eq_left hw, sub_add_cancel]
    exact le_max_left _ _
  · rw [Set.indicator_of_notMem hw]
    have hlt : X ω < p := lt_of_not_ge hw
    simp [stopLoss, max_eq_right hlt.le]

end ResearchNotes.CountervailingPower
