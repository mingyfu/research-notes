import ResearchNotes.ProbabilityPricing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Secure posted-price deviations on a probability space

Here a seller's initial information set is fixed. Buyer posterior values and
acceptance probabilities are indexed by the deviating quote. This interfaces
the local incentive inequalities with the shared supremal-revenue definition.
-/

open MeasureTheory
namespace ResearchNotes.DistributivePower

variable {Ω : Type*} [MeasurableSpace Ω]

theorem threshold_deviation_integral
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L u a : Ω → ℝ) (x η δ S : ℝ)
    (hη : 0 < η) (hx : η ≤ x)
    (hLm : Measurable L) (hInt : Integrable a μ)
    (ha₀ : ∀ᵐ ω ∂μ, 0 ≤ a ω) (ha₁ : ∀ᵐ ω ∂μ, a ω ≤ 1)
    (hu : ∀ᵐ ω ∂μ, L ω ≤ u ω)
    (hbuyer : ∀ᵐ ω ∂μ, (1 - a ω) * (u ω - (x - η)) ≤ δ)
    (hseller : (∫ ω, (x - η) * a ω ∂μ) - δ ≤ S) :
    (x - η) * (1 - δ / η) * Pricing.weakTail μ L x - δ ≤ S := by
  let A : Set Ω := {ω | x ≤ L ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hLm
  let c : ℝ := (x - η) * (1 - δ / η)
  have hpc : 0 ≤ x - η := sub_nonneg.mpr hx
  have hpoint : ∀ᵐ ω ∂μ, A.indicator (fun _ => c) ω ≤ (x - η) * a ω := by
    filter_upwards [ha₀, ha₁, hu, hbuyer] with ω h0 h1 hL hb
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hg : η ≤ u ω - (x - η) := by
        change x ≤ L ω at hω
        linarith
      have hm := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h1)
      have hb' : (1 - a ω) * η ≤ δ := hm.trans hb
      have hacc : 1 - δ / η ≤ a ω := by
        have := (le_div_iff₀ hη).2 hb'
        linarith
      exact mul_le_mul_of_nonneg_left hacc hpc
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg hpc h0
  have hI : Integrable (A.indicator (fun _ => c)) μ :=
    (integrable_const c).indicator hA
  have hle := integral_mono_ae hI (hInt.const_mul (x - η)) hpoint
  rw [integral_indicator hA, integral_const] at hle
  simpa [A, c, Pricing.weakTail, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] using
    (sub_le_sub_right hle δ).trans hseller

theorem secure_value_bound
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → ℝ) (u a : ℝ → Ω → ℝ) (M η δ S : ℝ)
    (hM : 0 ≤ M) (hη : 0 < η) (hδη : δ ≤ η) (hLm : Measurable L)
    (hInt : ∀ p ∈ Set.Icc 0 M, Integrable (a p) μ)
    (ha₀ : ∀ p ∈ Set.Icc 0 M, ∀ᵐ ω ∂μ, 0 ≤ a p ω)
    (ha₁ : ∀ p ∈ Set.Icc 0 M, ∀ᵐ ω ∂μ, a p ω ≤ 1)
    (hu : ∀ p ∈ Set.Icc 0 M, ∀ᵐ ω ∂μ, L ω ≤ u p ω)
    (hbuyer : ∀ p ∈ Set.Icc 0 M,
      ∀ᵐ ω ∂μ, (1 - a p ω) * (u p ω - p) ≤ δ)
    (hseller : ∀ p ∈ Set.Icc 0 M, (∫ ω, p * a p ω ∂μ) - δ ≤ S) :
    (1 - δ / η) * (Pricing.revenueValue M (Pricing.weakTail μ L) - η) - δ ≤ S := by
  let k : ℝ := 1 - δ / η
  have hk : 0 ≤ k := sub_nonneg.mpr ((div_le_one hη).2 hδη)
  have hS : -δ ≤ S := by simpa using hseller 0 ⟨le_rfl, hM⟩
  rcases eq_or_lt_of_le hk with hk0 | hkpos
  · change k * _ - δ ≤ S
    rw [← hk0, zero_mul, zero_sub]
    exact hS
  · have hxbound : ∀ x ∈ Set.Icc (0 : ℝ) M,
        k * (Pricing.quoteRevenue (Pricing.weakTail μ L) x - η) - δ ≤ S := by
      intro x hx
      rcases le_or_gt η x with hxη | hxη
      · have hp : x - η ∈ Set.Icc (0 : ℝ) M :=
          ⟨sub_nonneg.mpr hxη, by linarith [hx.2]⟩
        have hbound := threshold_deviation_integral μ L (u (x - η)) (a (x - η))
          x η δ S hη hxη hLm (hInt _ hp) (ha₀ _ hp) (ha₁ _ hp) (hu _ hp)
          (hbuyer _ hp) (hseller _ hp)
        have ht := Pricing.weakTail_le_one μ L x
        have hq : Pricing.quoteRevenue (Pricing.weakTail μ L) x - η ≤
            (x - η) * Pricing.weakTail μ L x := by
          have hmul := mul_le_mul_of_nonneg_left ht hη.le
          unfold Pricing.quoteRevenue
          nlinarith
        calc
          _ ≤ k * ((x - η) * Pricing.weakTail μ L x) - δ :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left hq hk) δ
          _ ≤ S := by dsimp [k]; convert hbound using 1; ring
      · have hq : Pricing.quoteRevenue (Pricing.weakTail μ L) x ≤ x :=
          mul_le_of_le_one_right hx.1 (Pricing.weakTail_le_one μ L x)
        have ht : Pricing.quoteRevenue (Pricing.weakTail μ L) x - η ≤ 0 := by linarith
        calc
          _ ≤ k * 0 - δ := sub_le_sub_right (mul_le_mul_of_nonneg_left ht hk) δ
          _ ≤ S := by simpa using hS
    have hV : Pricing.revenueValue M (Pricing.weakTail μ L) ≤ (S + δ) / k + η := by
      apply Pricing.value_le hM
      intro x hx
      have h := hxbound x hx
      have h' : (Pricing.quoteRevenue (Pricing.weakTail μ L) x - η) * k ≤ S + δ := by
        rw [mul_comm]
        linarith
      have := (le_div_iff₀ hkpos).2 h'
      linarith
    have h' : (Pricing.revenueValue M (Pricing.weakTail μ L) - η) * k ≤ S + δ :=
      (le_div_iff₀ hkpos).1 (by linarith)
    change k * _ - δ ≤ S
    rw [mul_comm k]
    linarith

/-- The exact local seller lower bound does not require that a maximizing price exists. -/
theorem secure_value_le_of_exact
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → ℝ) (u a : ℝ → Ω → ℝ) (M S : ℝ)
    (hM : 0 ≤ M) (hLm : Measurable L)
    (hInt : ∀ p ∈ Set.Icc 0 M, Integrable (a p) μ)
    (ha₀ : ∀ p ∈ Set.Icc 0 M, ∀ᵐ ω ∂μ, 0 ≤ a p ω)
    (ha₁ : ∀ p ∈ Set.Icc 0 M, ∀ᵐ ω ∂μ, a p ω ≤ 1)
    (hu : ∀ p ∈ Set.Icc 0 M, ∀ᵐ ω ∂μ, L ω ≤ u p ω)
    (hbuyer : ∀ p ∈ Set.Icc 0 M,
      ∀ᵐ ω ∂μ, (1 - a p ω) * (u p ω - p) ≤ 0)
    (hseller : ∀ p ∈ Set.Icc 0 M, (∫ ω, p * a p ω ∂μ) ≤ S) :
    Pricing.revenueValue M (Pricing.weakTail μ L) ≤ S := by
  by_contra! h
  let η := (Pricing.revenueValue M (Pricing.weakTail μ L) - S) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hbound : Pricing.revenueValue M (Pricing.weakTail μ L) - η ≤ S := by
    simpa using secure_value_bound μ L u a M η 0 S hM hη hη.le hLm
      hInt ha₀ ha₁ hu hbuyer (fun p hp => by simpa using hseller p hp)
  dsimp [η] at hbound
  linarith

end ResearchNotes.DistributivePower
