import ResearchNotes.CompactSelection
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Joint upper semicontinuity on a compact decision space suffices for a
Borel maximizing selection. This reuses the constructive compact selector,
and is intended for the supplier's compact-menu problem. -/
open Set MeasureTheory Filter
open scoped Topology
namespace ResearchNotes
noncomputable section
variable {Z Y : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

theorem compact_restricted_maximum (f : Z × Y → ℝ) (hf : UpperSemicontinuous f)
    (C : Set Y) (hC : IsClosed C) (hne : C.Nonempty) :
    ∃ val : Z → ℝ, UpperSemicontinuous val ∧
      ∀ z, ∃ y ∈ C, f (z,y) = val z ∧ ∀ y' ∈ C, f (z,y') ≤ val z := by
  classical
  have hex (z : Z) : ∃ y ∈ C, IsMaxOn (fun y => f (z,y)) C y := by
    have hrow : UpperSemicontinuous (fun y => f (z,y)) := hf.comp (continuous_const.prodMk continuous_id)
    exact UpperSemicontinuousOn.exists_isMaxOn hne hC.isCompact (hrow.upperSemicontinuousOn C)
  choose y hy hm using hex
  let val : Z → ℝ := fun z => f (z,y z)
  refine ⟨val,?_,fun z => ⟨y z,hy z,rfl,fun y' h => hm z h⟩⟩
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro a
  have he : val ⁻¹' Set.Ici a = Prod.fst '' ((univ ×ˢ C) ∩ f ⁻¹' Ici a) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z,y z),⟨⟨mem_univ _,hy z⟩,hz⟩,rfl⟩
    · rintro ⟨⟨z',t⟩,⟨⟨_,ht⟩,ha⟩,rfl⟩
      change a ≤ f (z',t) at ha
      exact ha.trans (isMaxOn_iff.mp (hm z') t ht)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_univ.prod hC).inter (hf.isClosed_preimage a))

theorem compact_USC_argmax [Nonempty Y] (f : Z × Y → ℝ) (hf : UpperSemicontinuous f) :
    ∃ g : Z → Y, Measurable g ∧ ∀ z y, f (z,y) ≤ f (z,g z) := by
  classical
  obtain ⟨v,hv,hm⟩ := compact_restricted_maximum f hf univ isClosed_univ univ_nonempty
  let F : ClosedFamily (Z := Z) (Y := Y) := {
    cells := fun z => {y | v z ≤ f (z,y)}
    closed := fun z => by
      have hrow : UpperSemicontinuous (fun y => f (z,y)) := hf.comp (continuous_const.prodMk continuous_id)
      exact hrow.isClosed_preimage (v z)
    inhabited := fun z => by
      obtain ⟨y,_,hy,_⟩ := hm z
      exact ⟨y,hy.ge⟩
    hits := fun C hC => by
      by_cases hne : C.Nonempty
      · obtain ⟨u,hu,huMax⟩ := compact_restricted_maximum f hf C hC hne
        have he : {z | ({y | v z ≤ f (z,y)} ∩ C).Nonempty} = {z | v z ≤ u z} := by
          ext z
          constructor
          · rintro ⟨y,hy,hcy⟩
            obtain ⟨t,ht,het,hmax⟩ := huMax z
            exact hy.trans (hmax y hcy)
          · intro hz
            obtain ⟨t,ht,het,_⟩ := huMax z
            refine ⟨t,?_,ht⟩
            change v z ≤ f (z,t)
            rw [het]
            exact hz
        rw [he]
        exact measurableSet_le hv.measurable hu.measurable
      · have he : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [he] }
  obtain ⟨g,hg,hgMax⟩ := compact_measurable_selection F
  refine ⟨g,hg,?_⟩
  intro z y
  obtain ⟨t,_,_,hmax⟩ := hm z
  exact (hmax y (mem_univ y)).trans (hgMax z)

end
end ResearchNotes
