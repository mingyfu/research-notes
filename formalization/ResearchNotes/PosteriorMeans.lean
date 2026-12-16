import ResearchNotes.ConditionalChoice
import ResearchNotes.ProbabilityPricing

/-! Mean preservation and stop-loss contraction under a coarser observation. -/

open MeasureTheory
namespace ResearchNotes

/-- Excess payoff above the threshold, truncated at zero. -/
noncomputable def stopLoss (p x : ℝ) : ℝ := max x p - p

theorem posterior_stopLoss_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ) (p : ℝ) :
    (∫ ω, stopLoss p (μ[X | m] ω) ∂μ) ≤ ∫ ω, stopLoss p (X ω) ∂μ := by
  let Y : Ω → ℝ := fun ω => max (X ω) p
  have hc : Integrable (fun _ : Ω => p) μ := integrable_const p
  have hY : Integrable Y μ := hX.sup hc
  have hpost : Integrable (μ[X | m]) μ := integrable_condExp
  have hpostmax : Integrable (fun ω => max (μ[X | m] ω) p) μ := hpost.sup hc
  have hYpost : Integrable (μ[Y | m]) μ := integrable_condExp
  have hx : μ[X | m] ≤ᵐ[μ] μ[Y | m] :=
    condExp_mono hX hY (Filter.Eventually.of_forall (fun ω => le_max_left (X ω) p))
  have hp : μ[fun _ : Ω => p | m] ≤ᵐ[μ] μ[Y | m] :=
    condExp_mono hc hY (Filter.Eventually.of_forall (fun ω => le_max_right (X ω) p))
  rw [condExp_const hm p] at hp
  have hh : (∫ ω, max (μ[X | m] ω) p ∂μ) ≤ ∫ ω, μ[Y | m] ω ∂μ :=
    integral_mono_ae hpostmax hYpost (by
      filter_upwards [hx, hp] with ω h₁ h₂
      exact max_le h₁ h₂)
  rw [integral_condExp hm] at hh
  unfold stopLoss
  rw [integral_sub hpostmax hc, integral_sub hY hc]
  exact sub_le_sub_right hh _

/-- The integrated stop-loss characterization of convex order for integrable
real laws, written here on a common probability space. -/
def StopLossContraction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) : Prop :=
  Integrable X μ ∧ Integrable Y μ ∧
    (∫ ω, X ω ∂μ) = (∫ ω, Y ω ∂μ) ∧
    ∀ p : ℝ, (∫ ω, stopLoss p (X ω) ∂μ) ≤ ∫ ω, stopLoss p (Y ω) ∂μ

theorem conditionalMean_stopLossContraction {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ) :
    StopLossContraction μ (μ[X | m]) X :=
  ⟨integrable_condExp, hX, integral_condExp hm, posterior_stopLoss_le hm μ X hX⟩

/-- In particular, pooling cannot increase the efficient excess surplus
relative to making the purchase with full knowledge of the value. -/
theorem surplus_at_cost_le_full_information {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ) :
    (∫ ω, max (μ[X | m] ω) 0 ∂μ) ≤ ∫ ω, max (X ω) 0 ∂μ := by
  simpa [stopLoss] using posterior_stopLoss_le hm μ X hX 0

end ResearchNotes
