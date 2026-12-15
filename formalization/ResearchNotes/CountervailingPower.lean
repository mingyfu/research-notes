import Mathlib.Tactic

/-!
# Countervailing Power: the capped equal-revenue building block

The tail here includes the atom at the cap: a buyer accepts at equality.
This file verifies the pricing calculation for the given survival function,
not its implementation as a posterior law.
-/

namespace ResearchNotes.CountervailingPower

noncomputable def cappedTail (r b p : ℝ) : ℝ :=
  if p ≤ r then 1 else if p ≤ b then r / p else 0

noncomputable def postedRevenue (r b p : ℝ) : ℝ := p * cappedTail r b p

theorem revenue_at_most_floor {r b p : ℝ} (hr : 0 ≤ r) :
    postedRevenue r b p ≤ r := by
  unfold postedRevenue cappedTail
  split_ifs with hpr hpb
  · simpa using hpr
  · have hp : p ≠ 0 := ne_of_gt (lt_of_le_of_lt hr (lt_of_not_ge hpr))
    rw [← mul_div_assoc, mul_comm p r, mul_div_cancel_right₀ _ hp]
  · simpa using hr

theorem revenue_eq_floor_of_mem {r b p : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p)
    (hpb : p ≤ b) : postedRevenue r b p = r := by
  rcases eq_or_lt_of_le hrp with heq | hlt
  · subst p
    simp [postedRevenue, cappedTail]
  · have hp : p ≠ 0 := ne_of_gt (lt_of_le_of_lt hr hlt)
    simp only [postedRevenue, cappedTail, if_neg (not_le.mpr hlt), if_pos hpb]
    rw [← mul_div_assoc, mul_comm p r, mul_div_cancel_right₀ _ hp]

theorem floor_price_clears_and_is_optimal {r b : ℝ} (hr : 0 ≤ r) :
    cappedTail r b r = 1 ∧ ∀ p : ℝ, postedRevenue r b p ≤ postedRevenue r b r := by
  have hfloor : postedRevenue r b r = r := by simp [postedRevenue, cappedTail]
  refine ⟨by simp [cappedTail], fun p => ?_⟩
  rw [hfloor]
  exact revenue_at_most_floor hr

end ResearchNotes.CountervailingPower
