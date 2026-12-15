import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
# Posted pricing

This file uses a bounded demand curve, without assuming a density or a
particular rule at indifference. A paper can instantiate the curve with the
appropriate tail. Supremal revenue is separate from price attainment.
-/

namespace ResearchNotes.Pricing

noncomputable def quoteRevenue (tail : ℝ → ℝ) (p : ℝ) : ℝ := p * tail p

noncomputable def revenueValue (M : ℝ) (tail : ℝ → ℝ) : ℝ :=
  sSup (quoteRevenue tail '' Set.Icc (0 : ℝ) M)

theorem quoteRevenue_le_value {M p : ℝ} {tail : ℝ → ℝ}
    (h₁ : ∀ x, tail x ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) M) :
    quoteRevenue tail p ≤ revenueValue M tail := by
  apply le_csSup
  · refine ⟨M, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (mul_le_of_le_one_right hq.1 (h₁ q)).trans hq.2
  · exact ⟨p, hp, rfl⟩

theorem value_le {M B : ℝ} {tail : ℝ → ℝ} (hM : 0 ≤ M)
    (hB : ∀ p ∈ Set.Icc (0 : ℝ) M, quoteRevenue tail p ≤ B) :
    revenueValue M tail ≤ B := by
  apply csSup_le
  · exact ⟨quoteRevenue tail 0, 0, ⟨le_rfl, hM⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hB p hp

theorem value_nonneg {M : ℝ} {tail : ℝ → ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ p, tail p ≤ 1) : 0 ≤ revenueValue M tail := by
  simpa [quoteRevenue] using quoteRevenue_le_value h₁
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) M from ⟨le_rfl, hM⟩)

theorem value_le_cap {M : ℝ} {tail : ℝ → ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ p, tail p ≤ 1) : revenueValue M tail ≤ M :=
  value_le hM (fun p hp => (mul_le_of_le_one_right hp.1 (h₁ p)).trans hp.2)

/-- Demand may shift horizontally by d and vertically by e. Neither continuity
nor maximum attainment is needed for the induced bound on revenue values. -/
theorem value_le_of_shift {M d e : ℝ} {X Y : ℝ → ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hX : ∀ p, X p ≤ 1) (hY : ∀ p, Y p ≤ 1)
    (hshift : ∀ p, d ≤ p → p ≤ M → X p ≤ Y (p - d) + e) :
    revenueValue M X ≤ revenueValue M Y + d + M * e := by
  apply value_le hM
  intro p hp
  rcases le_or_gt d p with h | h
  · have hq : p - d ∈ Set.Icc (0 : ℝ) M := ⟨sub_nonneg.mpr h, by linarith [hp.2]⟩
    have hquote := quoteRevenue_le_value hY hq
    calc
      quoteRevenue X p ≤ p * (Y (p - d) + e) :=
        mul_le_mul_of_nonneg_left (hshift p h hp.2) hp.1
      _ = quoteRevenue Y (p - d) + d * Y (p - d) + p * e := by
        unfold quoteRevenue
        ring
      _ ≤ revenueValue M Y + d + M * e :=
        add_le_add (add_le_add hquote (mul_le_of_le_one_right hd (hY _)))
          (mul_le_mul_of_nonneg_right hp.2 he)
  · have hquote : quoteRevenue X p ≤ p := mul_le_of_le_one_right hp.1 (hX p)
    have hn := value_nonneg hM hY
    have hme := mul_nonneg hM he
    linarith

theorem abs_value_sub_le_of_shifts {M d e : ℝ} {X Y : ℝ → ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hX : ∀ p, X p ≤ 1) (hY : ∀ p, Y p ≤ 1)
    (hXY : ∀ p, d ≤ p → p ≤ M → X p ≤ Y (p - d) + e)
    (hYX : ∀ p, d ≤ p → p ≤ M → Y p ≤ X (p - d) + e) :
    |revenueValue M X - revenueValue M Y| ≤ d + M * e := by
  have h₁ := value_le_of_shift hM hd he hX hY hXY
  have h₂ := value_le_of_shift hM hd he hY hX hYX
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ResearchNotes.Pricing
