import ResearchNotes.SortingAttainment

/-! Identify the measure-weighted sorting objective with the paper's
efficient output minus aggregate single-service gap. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W Cat : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [Fintype W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure

def scalarGap (P : ProbabilityMeasure I) : ℝ :=
  (∫ x : I, max x.1 0 ∂(P : Measure I)) - scalarValue P

theorem sorting_value_output_gap (hLH : L ≤ H) (d : W → Cat → ℕ)
    (v : ∀ i, C(Θ i × Z,I)) (base : ∀ i, C(Θ i × Z,ℝ))
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)]
    (hp : SortPrior d v l γ F) :
    SortValue d base l γ F =
      (∑ i, ∫ t : Θ i × Z, base i t + max (v i t).1 0 ∂(γ i : Measure _)) -
      (∑ i, ∫ z, scalarGap (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z)) := by
  unfold SortValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let C := loadMeasure d l i
  let g : C(I × Z,ℝ) := ⟨fun x => max x.1.1 0,
    (continuous_subtype_val.comp continuous_fst).max continuous_const⟩
  let g' : C(I,ℝ) := ⟨fun x => max x.1 0,continuous_subtype_val.max continuous_const⟩
  have he := tagged_disintegrated_integral C (taggedPrior v γ i) (F i) (hp i) g
  have ht : (∫ x, g x ∂(taggedPrior v γ i : Measure (I × Z))) =
      ∫ t : Θ i × Z, max (v i t).1 0 ∂(γ i : Measure _) := by
    change (∫ x : I × Z, max x.1.1 0 ∂((γ i : Measure _).map (fun t => (v i t,t.2)))) = _
    exact integral_map ((v i).continuous.prodMk continuous_snd).measurable.aemeasurable
      g.continuous.aestronglyMeasurable
  rw [ht] at he
  change (∫ t : Θ i × Z, max (v i t).1 0 ∂(γ i : Measure _)) =
    ∫ z, ∫ x, g' x ∂F i z ∂(C : Measure Z) at he
  have hv : Continuous (fun t : Θ i × Z => max (v i t).1 0) := (continuous_subtype_val.comp (v i).continuous).max continuous_const
  rw [integral_add ((base i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold scalarGap
  change _ = _ - ∫ z, ((∫ x, g' x ∂F i z) - scalarValue (rowLaw (F i) z)) ∂(C : Measure Z)
  rw [integral_sub (finite_row_integrable (C : Measure Z) (F i) g')
    (finite_row_value_integrable hLH (C : Measure Z) (F i))]
  rw [← he]
  ring

end
end ResearchNotes.CountervailingPower
