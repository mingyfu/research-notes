import ResearchNotes.ConditionalChoice
import ResearchNotes.SecureProfit

/-! Connect conditional finite choice with the strict purchase guarantee. -/

open MeasureTheory
namespace ResearchNotes.DistributivePower

noncomputable def safeQuotePayoff {Ω : Type*} (L : Ω → ℝ) (q : ℝ) : Ω → ℝ :=
  {ω | q < L ω}.indicator (fun _ => q)

theorem exists_conditional_safe_quote {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (L : Ω → ℝ) (hL : Measurable[m₀] L)
    (grid : Finset ℝ) (hne : grid.Nonempty) :
    ∃ quote : Ω → ℝ, Measurable[m] quote ∧ (∀ ω, quote ω ∈ grid) ∧
      (∀ p ∈ grid, ∀ ω,
        μ[safeQuotePayoff L p | m] ω ≤ μ[safeQuotePayoff L (quote ω) | m] ω) ∧
      (∫ ω, safeQuotePayoff L (quote ω) ω ∂μ) =
        ∫ ω, μ[safeQuotePayoff L (quote ω) | m] ω ∂μ := by
  apply exists_conditional_maximizer hm μ grid hne
  intro q _
  exact (integrable_const q).indicator (measurableSet_lt measurable_const hL)

/-- The seller gets the expectation of the pointwise maximum of the
conditional safe scores, up to one ex ante deviation tolerance. -/
theorem conditional_safe_quote_bound {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (L : Ω → ℝ) (hL : Measurable[m₀] L)
    (grid : Finset ℝ) (hne : grid.Nonempty) (δ S : ℝ)
    (hdev : ∀ q : Ω → ℝ, Measurable[m] q → (∀ ω, q ω ∈ grid) →
      (∫ ω, safeQuotePayoff L (q ω) ω ∂μ) - δ ≤ S) :
    ∃ quote : Ω → ℝ, Measurable[m] quote ∧ (∀ ω, quote ω ∈ grid) ∧
      (∀ p ∈ grid, ∀ ω,
        μ[safeQuotePayoff L p | m] ω ≤ μ[safeQuotePayoff L (quote ω) | m] ω) ∧
      (∫ ω, μ[safeQuotePayoff L (quote ω) | m] ω ∂μ) - δ ≤ S := by
  obtain ⟨q, hq, hqG, hd, he⟩ := exists_conditional_safe_quote hm μ L hL grid hne
  exact ⟨q, hq, hqG, hd, he ▸ hdev q hq hqG⟩

end ResearchNotes.DistributivePower
