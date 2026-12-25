import ResearchNotes.ShapeRank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Haar rotations for the independent hidden population shifts in S2.
The uniform rank law is preserved for each fixed seed, not merely after
averaging over the seed. -/

open MeasureTheory Set
open scoped ENNReal Topology

namespace ResearchNotes.CountervailingPower
noncomputable section

/-- Choose the (0,1] representative of a circle point. -/
def circleRank (z : UnitAddCircle) : ℝ :=
  (AddCircle.equivIoc (1 : ℝ) 0 z).1

theorem circleRank_preserving :
    MeasurePreserving circleRank volume uniformUnit := by
  change MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0)
    volume uniformUnit
  have h := (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0))
  have hh := (measurePreserving_subtype_coe
    (μa := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) (0+1)) measurableSet_Ioc)
  simpa only [zero_add, uniformUnit] using hh.comp h

theorem circleRank_measurable : Measurable circleRank := circleRank_preserving.measurable

/-- A shift by any fixed hidden seed gives the same real uniform law
across the population. -/
theorem shiftedLabel_rank (seed : UnitAddCircle) :
    MeasurePreserving (fun label : UnitAddCircle => circleRank (label + seed))
      volume uniformUnit := by
  exact circleRank_preserving.comp (measurePreserving_add_right volume seed)

/-- A fixed label receives exactly the same uniform law when the hidden
seed is randomized. -/
theorem shiftedSeed_rank (label : UnitAddCircle) :
    MeasurePreserving (fun seed : UnitAddCircle => circleRank (label + seed))
      volume uniformUnit := by
  exact circleRank_preserving.comp (measurePreserving_add_left volume label)

/-- Every measurable sampling rule has the intended population marginal
for each individual realization of the seed. -/
theorem shiftedLabel_map {T : Type*} [MeasurableSpace T] (f : ℝ → T)
    (hf : Measurable f) (seed : UnitAddCircle) :
    (volume : Measure UnitAddCircle).map (fun label => f (circleRank (label + seed))) =
      uniformUnit.map f := by
  change (volume : Measure UnitAddCircle).map (f ∘ fun label => circleRank (label + seed)) = _
  rw [← Measure.map_map hf (shiftedLabel_rank seed).measurable, (shiftedLabel_rank seed).map_eq]

/-- Symmetrically, the hidden random seed provides the intended law for
each fixed office label. -/
theorem shiftedSeed_map {T : Type*} [MeasurableSpace T] (f : ℝ → T)
    (hf : Measurable f) (label : UnitAddCircle) :
    (volume : Measure UnitAddCircle).map (fun seed => f (circleRank (label + seed))) =
      uniformUnit.map f := by
  change (volume : Measure UnitAddCircle).map (f ∘ fun seed => circleRank (label + seed)) = _
  rw [← Measure.map_map hf (shiftedSeed_rank label).measurable, (shiftedSeed_rank label).map_eq]

end
end ResearchNotes.CountervailingPower
