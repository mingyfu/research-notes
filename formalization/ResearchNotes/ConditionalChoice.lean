import ResearchNotes.FiniteChoice
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Finite conditional optimization without a measurable continuum argmax. -/

open MeasureTheory
open scoped BigOperators
namespace ResearchNotes

theorem exists_conditional_maximizer {Ω ι : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [SigmaFinite (μ.trim hm)]
    (s : Finset ι) (hs : s.Nonempty) (reward : ι → Ω → ℝ)
    (hi : ∀ i ∈ s, Integrable (reward i) μ) :
    ∃ pick : Ω → ι, Measurable[m] pick ∧ (∀ ω, pick ω ∈ s) ∧
      (∀ i ∈ s, ∀ ω, μ[reward i | m] ω ≤ μ[reward (pick ω) | m] ω) ∧
      (∫ ω, reward (pick ω) ω ∂μ) = ∫ ω, μ[reward (pick ω) | m] ω ∂μ := by
  classical
  let score (i : ι) := μ[reward i | m]
  obtain ⟨pick, hp, _, hps, hmax⟩ :=
    @exists_measurable_finite_maximizer Ω ι m _ s hs score
      (fun _ _ => stronglyMeasurable_condExp.measurable)
  refine ⟨pick, hp, hps, hmax, ?_⟩
  let C (i : ι) := {ω | pick ω = i}
  have hC (i : ι) : MeasurableSet[m] (C i) := hp (measurableSet_singleton i)
  have split (F : ι → Ω → ℝ) :
      (fun ω => F (pick ω) ω) = fun ω => ∑ i ∈ s, (C i).indicator (F i) ω := by
    funext ω
    rw [Finset.sum_eq_single_of_mem (pick ω) (hps ω)]
    · exact (Set.indicator_of_mem (show ω ∈ C (pick ω) by rfl) _).symm
    · intro i _ hne
      exact Set.indicator_of_notMem (show ω ∉ C i from fun h => hne h.symm) _
  change (∫ ω, reward (pick ω) ω ∂μ) = ∫ ω, score (pick ω) ω ∂μ
  rw [split reward, split score,
    integral_finset_sum s (fun i his => (hi i his).indicator (hm _ (hC i))),
    integral_finset_sum s (fun i _ =>
      (integrable_condExp (f := reward i) (m := m)).indicator (hm _ (hC i)))]
  apply Finset.sum_congr rfl
  intro i his
  rw [integral_indicator (hm _ (hC i)), integral_indicator (hm _ (hC i))]
  exact (setIntegral_condExp hm (hi i his) (hC i)).symm

end ResearchNotes
