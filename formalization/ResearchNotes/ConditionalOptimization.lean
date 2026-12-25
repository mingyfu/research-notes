import ResearchNotes.LawMeasurability
import ResearchNotes.ConditionalMartingale

/-! A measurable family of optimal scalar posterior laws, realized by a
joint conditional martingale coupling on public cells. -/
open MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
/-- A Borel selection of an optimum is an actual Markov kernel of posterior
means for any Markov prior family. -/
theorem conditional_optimal_laws (hLH : L ≤ H) (F : Kernel Y I) [IsMarkovKernel F] :
    ∃ Q : Kernel Y I, ∃ hQ : IsMarkovKernel Q,
      ∀ y, ScalarConvexOrder (@rowLaw _ _ _ _ Q hQ y) (rowLaw F y) ∧
        scalarSurplus (@rowLaw _ _ _ _ Q hQ y) = scalarValue (rowLaw F y) := by
  obtain ⟨s,hs,hm⟩ := scalar_optimal_posterior_borel hLH
  have hf : @Measurable Y (ProbabilityMeasure I) inferInstance (borel (ProbabilityMeasure I))
      (fun y => s (rowLaw F y)) := hs.comp (kernel_weak_law_measurable F)
  let Q := weakLawKernel (fun y => s (rowLaw F y)) hf
  letI : IsMarkovKernel Q := inferInstance
  refine ⟨Q,inferInstance,?_⟩
  intro y
  have he : rowLaw Q y = s (rowLaw F y) := ProbabilityMeasure.toMeasure_injective rfl
  rw [he]
  exact hm (rowLaw F y)

/-- Conditional law selection and implementation together, not a pointwise
choice of unrelated experiments. Both the attained objective and convex order
hold in every public row, and the joint posterior-mean identity holds a.e. -/
theorem conditional_optimal_martingale (hLH : L ≤ H) (lam : ProbabilityMeasure Y)
    (F : Kernel Y I) [IsMarkovKernel F] :
    ∃ Q : Kernel Y I, ∃ hQ : IsMarkovKernel Q, ∃ D : Kernel (Y × I) I,
      IsMarkovKernel D ∧
      (∀ y, ScalarConvexOrder (@rowLaw _ _ _ _ Q hQ y) (rowLaw F y) ∧
        scalarSurplus (@rowLaw _ _ _ _ Q hQ y) = scalarValue (rowLaw F y)) ∧
      ((@cellLaw _ _ _ _ lam Q hQ : Measure (Y × I)) ⊗ₘ D).map rightCell =
        (cellLaw lam F : Measure (Y × I)) ∧
      ∀ᵐ x ∂(@cellLaw _ _ _ _ lam Q hQ : Measure (Y × I)),
        (∫ y, y.1 ∂D x) = x.2.1 := by
  obtain ⟨Q,hQ,hm⟩ := conditional_optimal_laws hLH F
  letI : IsMarkovKernel Q := hQ
  obtain ⟨D,hD,hjoint,hmean⟩ := conditional_martingale_kernel hLH lam Q F
    (Filter.Eventually.of_forall fun y => (hm y).1)
  exact ⟨Q,hQ,D,hD,hm,hjoint,hmean⟩

end
end ResearchNotes.CountervailingPower
