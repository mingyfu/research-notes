import ResearchNotes.SignedMixture

/-! Joint prior/posterior compactness for the signed single-service
value. The upper semicontinuity does not assume a continuous choice of
optimal experiments. -/

open MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I

/-- The objective is upper semicontinuous on bounded probability laws. -/
theorem scalarSurplus_usc : UpperSemicontinuous (scalarSurplus (L := L) (H := H)) := by
  have hcont : Continuous (fun q : P => ∫ x : I, max x.1 0 ∂(q : Measure I)) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun x : I => max x.1 0, continuous_subtype_val.max continuous_const⟩ : C(I,ℝ))
  have hn : UpperSemicontinuous (fun q : P => -scalarPosted q) := by
    intro q a ha
    have hl : -a < scalarPosted q := by linarith
    filter_upwards [scalarPosted_lsc q (-a) hl] with q' h
    linarith
  simpa [scalarSurplus, sub_eq_add_neg] using hcont.upperSemicontinuous.add hn

/-- The graph of convex-order feasibility is closed in the two law arguments. -/
theorem scalar_convexOrder_closed :
    IsClosed {p : P × P | ScalarConvexOrder p.2 p.1} := by
  have he : {p : P × P | ScalarConvexOrder p.2 p.1} =
      ⋂ (f : ℝ → ℝ) (_ : ConvexOn ℝ Set.univ f),
        {p : P × P | (∫ x : I, f x.1 ∂(p.2 : Measure I)) ≤
          ∫ x : I, f x.1 ∂(p.1 : Measure I)} := by
    ext p
    simp [ScalarConvexOrder]
  rw [he]
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro hf
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hc : Continuous (fun q : P => ∫ x : I, f x.1 ∂(q : Measure I)) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun x : I => f x.1, hfc.comp continuous_subtype_val⟩ : C(I,ℝ))
  exact isClosed_le (hc.comp continuous_snd) (hc.comp continuous_fst)

/-- The upper level sets of the optimized buyer surplus are closed:
projection of closed joint feasibility intersected with the objective
upper level set, along the compact posterior-law coordinate. -/
theorem scalarValue_usc : UpperSemicontinuous (scalarValue (L := L) (H := H)) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro r
  let S : Set (P × P) := {p | ScalarConvexOrder p.2 p.1 ∧ r ≤ scalarSurplus p.2}
  have hS : IsClosed S := by
    change IsClosed ({p : P × P | ScalarConvexOrder p.2 p.1} ∩
      Prod.snd ⁻¹' (scalarSurplus ⁻¹' Ici r))
    exact scalar_convexOrder_closed.inter
      ((scalarSurplus_usc.isClosed_preimage r).preimage continuous_snd)
  have he : (scalarValue ⁻¹' Ici r : Set P) = Prod.fst '' S := by
    ext prior
    constructor
    · intro hp
      obtain ⟨q, hq, hmax⟩ := signed_surplus_attained prior
      refine ⟨(prior,q), ⟨hq, ?_⟩, rfl⟩
      exact (scalarValue_eq_of_max prior q hq hmax) ▸ hp
    · rintro ⟨p, hp, rfl⟩
      exact hp.2.trans (scalarSurplus_le_value p.1 p.2 hp.1)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hS

/-- Explicit Borel measurability for the weak topology. -/
theorem scalarValue_borel :
    @Measurable P ℝ (borel P) inferInstance scalarValue := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  exact scalarValue_usc.measurable

end
end ResearchNotes.CountervailingPower
