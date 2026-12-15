import ResearchNotes.Pricing
import Mathlib.MeasureTheory.Measure.Real

/-! Probability-space adapters for the abstract posted-pricing proofs. -/

open MeasureTheory
namespace ResearchNotes.Pricing

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def weakTail (μ : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ :=
  μ.real {ω | p ≤ X ω}

noncomputable def strictTail (μ : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ :=
  μ.real {ω | p < X ω}

theorem weakTail_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (p : ℝ) : weakTail μ X p ≤ 1 := by
  unfold weakTail
  calc
    _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := probReal_univ

theorem strictTail_le_weakTail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (p : ℝ) : strictTail μ X p ≤ weakTail μ X p :=
  measureReal_mono (fun ω h => show p ≤ X ω from le_of_lt h)

theorem value_weakTail_eq_strictTail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    revenueValue M (weakTail μ X) = revenueValue M (strictTail μ X) := by
  have hs : ∀ p, strictTail μ X p ≤ 1 := fun p =>
    (strictTail_le_weakTail μ X p).trans (weakTail_le_one μ X p)
  apply le_antisymm
  · by_contra! h
    let d := (revenueValue M (weakTail μ X) - revenueValue M (strictTail μ X)) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    have hh := value_le_of_shift hM hd.le (le_refl (0 : ℝ)) (weakTail_le_one μ X) hs
      (fun p _ _ => by
        rw [add_zero]
        exact measureReal_mono (fun ω hω => show p - d < X ω from
          lt_of_lt_of_le (sub_lt_self p hd) hω))
    dsimp [d] at hh
    linarith
  · apply value_le hM
    intro p hp
    exact (mul_le_mul_of_nonneg_left (strictTail_le_weakTail μ X p) hp.1).trans
      (quoteRevenue_le_value (weakTail_le_one μ X) hp)

theorem abs_value_sub_le_of_ae_dist (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hXY : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ d) :
    |revenueValue M (weakTail μ X) - revenueValue M (weakTail μ Y)| ≤ d := by
  have hshift (A B : Ω → ℝ) (hab : ∀ᵐ ω ∂μ, A ω - B ω ≤ d) (p : ℝ) :
      weakTail μ A p ≤ weakTail μ B (p - d) := by
    unfold weakTail Measure.real
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hab] with ω hw hp
    change p ≤ A ω at hp
    change p - d ≤ B ω
    linarith
  have h₁ : ∀ᵐ ω ∂μ, X ω - Y ω ≤ d := hXY.mono (fun _ hw => (abs_le.mp hw).2)
  have h₂ : ∀ᵐ ω ∂μ, Y ω - X ω ≤ d := hXY.mono (fun _ hw => by
    have hh := (abs_le.mp hw).1
    linarith)
  simpa using abs_value_sub_le_of_shifts hM hd (le_refl (0 : ℝ))
    (weakTail_le_one μ X) (weakTail_le_one μ Y)
    (fun p _ _ => by simpa using hshift X Y h₁ p)
    (fun p _ _ => by simpa using hshift Y X h₂ p)

end ResearchNotes.Pricing
