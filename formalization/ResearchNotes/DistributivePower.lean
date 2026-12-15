import Mathlib.Tactic

/-!
# The Distributive Power of Platforms: secure-profit deviations

A finite, weighted version of the threshold-deviation step in Appendix C.1.
The weights need not sum to one for the inequality. Each state represents
a buyer information set after the deviation, with a pointwise regret bound.
-/

open scoped BigOperators
namespace ResearchNotes.DistributivePower

private theorem acceptance_lower_bound {a u L x η δ : ℝ}
    (hη : 0 < η) (hL : x ≤ L) (hu : L ≤ u)
    (ha : a ≤ 1) (hregret : (1 - a) * (u - (x - η)) ≤ δ) :
    1 - δ / η ≤ a := by
  have hdiff : η ≤ u - (x - η) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr ha)
  have hbound : (1 - a) * η ≤ δ := hmul.trans hregret
  have hd : 1 - a ≤ δ / η := (le_div_iff₀ hη).2 hbound
  linarith

theorem finite_threshold_deviation {ι : Type*} [Fintype ι]
    (w L u a : ι → ℝ) (x η δ S : ℝ)
    (hη : 0 < η) (hx : η ≤ x)
    (hw : ∀ i, 0 ≤ w i) (ha₀ : ∀ i, 0 ≤ a i) (ha₁ : ∀ i, a i ≤ 1)
    (hu : ∀ i, L i ≤ u i)
    (hbuyer : ∀ i, (1 - a i) * (u i - (x - η)) ≤ δ)
    (hseller : (∑ i, w i * ((x - η) * a i)) - δ ≤ S) :
    (∑ i, if x ≤ L i then w i * ((x - η) * (1 - δ / η)) else 0) - δ ≤ S := by
  classical
  have hp : 0 ≤ x - η := sub_nonneg.mpr hx
  refine (sub_le_sub_right (Finset.sum_le_sum ?_) δ).trans hseller
  intro i _
  split_ifs with hL
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (acceptance_lower_bound hη hL (hu i) (ha₁ i) (hbuyer i)) hp) (hw i)
  · exact mul_nonneg (hw i) (mul_nonneg hp (ha₀ i))

end ResearchNotes.DistributivePower
