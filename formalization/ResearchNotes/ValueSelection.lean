import ResearchNotes.ValueRegularity
import ResearchNotes.CompactSelection
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Measurable optimal posterior-law selection from the joint compact feasibility
and upper semicontinuous value. The selector applies to the signed scalar problem
used in S2 of Countervailing Power. -/
open MeasureTheory Set
open scoped Topology

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I

/-- The closed threshold graph includes the target surplus as a separate coordinate. -/
theorem scalar_threshold_closed :
    IsClosed {p : (P × ℝ) × P | ScalarConvexOrder p.2 p.1.1 ∧
      p.1.2 ≤ scalarSurplus p.2} := by
  change IsClosed
    ((fun p : (P × ℝ) × P => (p.1.1,p.2)) ⁻¹'
       {q : P × P | ScalarConvexOrder q.2 q.1} ∩
     (fun p : (P × ℝ) × P => (p.2,p.1.2)) ⁻¹'
       {q : P × ℝ | q.2 ≤ scalarSurplus q.1})
  exact (scalar_convexOrder_closed.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
    (scalarSurplus_usc.IsClosed_hypograph.preimage (continuous_snd.prodMk continuous_fst.snd))

/-- All bounded prior laws admit a single weak-Borel choice of an optimizing
posterior law, with both the convex-order restriction and objective attained. -/
theorem scalar_optimal_posterior_borel (hLH : L ≤ H) :
    ∃ s : P → P, @Measurable P P (borel P) (borel P) s ∧
      ∀ prior, ScalarConvexOrder (s prior) prior ∧ scalarSurplus (s prior) = scalarValue prior := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  letI : Nonempty P := ⟨⟨Measure.dirac ⟨L,le_rfl,hLH⟩, by infer_instance⟩⟩
  let F : ClosedFamily (Z := P) (Y := P) :=
    { cells := fun prior => {q | ScalarConvexOrder q prior ∧ scalarValue prior ≤ scalarSurplus q}
      closed := by
        intro prior
        exact scalar_threshold_closed.preimage
          (show Continuous (fun q : P => ((prior,scalarValue prior),q)) from
            continuous_const.prodMk continuous_id)
      inhabited := by
        intro prior
        obtain ⟨q,hq,hm⟩ := signed_surplus_attained prior
        exact ⟨q,hq,(scalarValue_eq_of_max prior q hq hm).le⟩
      hits := by
        intro C hC
        let T : Set ((P × ℝ) × P) :=
          {p | ScalarConvexOrder p.2 p.1.1 ∧ p.1.2 ≤ scalarSurplus p.2} ∩
            Prod.snd ⁻¹' C
        have hT : IsClosed T := scalar_threshold_closed.inter
          (hC.preimage continuous_snd)
        have hproj : IsClosed (Prod.fst '' T) :=
          isClosedMap_fst_of_compactSpace _ hT
        have hEq : {z : P | ({q | ScalarConvexOrder q z ∧ scalarValue z ≤ scalarSurplus q} ∩ C).Nonempty} =
            (fun z : P => (z,scalarValue z)) ⁻¹' (Prod.fst '' T) := by
          ext z
          constructor
          · rintro ⟨q, hq, hc⟩
            exact ⟨((z,scalarValue z),q),⟨hq,hc⟩,rfl⟩
          · rintro ⟨p, hp, he⟩
            have h₁ : p.1.1 = z := congrArg Prod.fst he
            have h₂ : p.1.2 = scalarValue z := congrArg Prod.snd he
            exact ⟨p.2,⟨h₁ ▸ hp.1.1,h₂ ▸ hp.1.2⟩,hp.2⟩
        rw [hEq]
        exact (measurable_id.prodMk scalarValue_borel) hproj.measurableSet }
  obtain ⟨s,hs,hm⟩ := compact_measurable_selection F
  refine ⟨s,hs,fun p => ⟨(hm p).1, ?_⟩⟩
  exact le_antisymm (scalarSurplus_le_value p (s p) (hm p).1) (hm p).2

end
end ResearchNotes.CountervailingPower
