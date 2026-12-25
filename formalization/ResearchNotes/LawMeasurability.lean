import ResearchNotes.ValueSelection
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The weak topology and the evaluation sigma algebra on compact metric
probability laws agree, so the selected posterior laws form actual kernels. -/
open Set MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace ResearchNotes
noncomputable section

variable {X Z : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z]
local notation "P" => ProbabilityMeasure X

/-- A family of probability laws with measurable continuous test integrals
is measurable into the weak Borel space. -/
theorem weak_law_measurable (f : Z → P)
    (hf : ∀ g : X →ᵇ ℝ≥0, Measurable fun z => ∫⁻ x, g x ∂(f z : Measure X)) :
    @Measurable Z P inferInstance (borel P) f := by
  let b : Set (Set P) := {s | ∃ g : X →ᵇ ℝ≥0, ∃ U : Set ℝ≥0∞,
    IsOpen U ∧ s = (fun q : P => ∫⁻ x, g x ∂(q : Measure X)) ⁻¹' U}
  have he : (inferInstance : TopologicalSpace P) = TopologicalSpace.generateFrom b := by
    apply le_antisymm
    · apply le_generateFrom
      rintro s ⟨g,U,hU,rfl⟩
      exact hU.preimage (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction g)
    · have h : @Continuous P P (TopologicalSpace.generateFrom b) inferInstance id := by
        apply (@ProbabilityMeasure.continuous_iff_forall_continuous_lintegral X _ _ _
          P (TopologicalSpace.generateFrom b) id).2
        intro g
        apply continuous_def.2
        intro U hU
        exact TopologicalSpace.GenerateOpen.basic _ ⟨g,U,hU,rfl⟩
      simpa only [continuous_iff_le_induced, induced_id] using h
  letI : MetrizableSpace P := inferInstance
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  rw [borel_eq_generateFrom_of_subbasis he]
  apply measurable_generateFrom
  rintro s ⟨g,U,hU,rfl⟩
  exact hf g hU.measurableSet

omit [CompactSpace X] in
/-- Probability-law evaluation is measurable in the weak Borel topology.
Open-set evaluations are lower semicontinuous by Portmanteau; the pi-system
argument extends to every Borel set. -/
theorem weak_law_toMeasure_measurable :
    @Measurable P (Measure X) (borel P) inferInstance (fun q => (q : Measure X)) := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s : Set X | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  intro q
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hs

/-- A Markov kernel gives a weak-Borel map into its probability laws. -/
theorem kernel_weak_law_measurable (K : Kernel Z X) [IsMarkovKernel K] :
    @Measurable Z P inferInstance (borel P)
      (fun z => (⟨K z,inferInstance⟩ : P)) := by
  apply weak_law_measurable
  intro g
  exact g.continuous.measurable.coe_nnreal_ennreal.lintegral_kernel

/-- Any weak-Borel family of probability laws defines a Markov kernel. -/
def weakLawKernel (f : Z → P) (hf : @Measurable Z P inferInstance (borel P) f) :
    Kernel Z X :=
  ⟨fun z => (f z : Measure X), weak_law_toMeasure_measurable.comp hf⟩

instance (f : Z → P) (hf : @Measurable Z P inferInstance (borel P) f) :
    IsMarkovKernel (weakLawKernel f hf) := ⟨fun z => (f z).2⟩

end
end ResearchNotes
