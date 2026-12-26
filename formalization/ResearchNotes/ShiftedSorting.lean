import ResearchNotes.SortingSlots
import ResearchNotes.ShiftedShape

/-! Exact shifted-signal implementation for Theorem 1(iii), at a fixed
feasible sorting with finitely many active slots. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W T : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace T]
local notation "Y" => Z × W
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)

theorem shifted_sorted_regrouping {Cat : Type*}
    [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
    [MetricSpace W] [CompactSpace W] [BorelSpace W]
    [StandardBorelSpace (Y × T)] [Nonempty (Y × T)]
    (hL : L ≤ 0) (hH : 0 ≤ H) (e : Set.Icc (0 : ℝ) 1) (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D]
    (C : Cat → Kernel Z T) (hC : ∀ i, IsMarkovKernel (C i))
    (v : Cat → Z × T → I) (hv : ∀ i, Measurable (v i))
    (n : ℕ) (cat : Fin n → Cat) (A : Fin n → Set Y) :
    ∃ s : Cat → Z → Shape, (∀ i, Measurable (s i)) ∧
      (∀ i z, ScalarConvexOrder (shiftedLaw hL hH e (s i z))
          (@rowLaw L H Z _ (((Kernel.id : Kernel Z Z) ×ₖ C i).map (v i))
            (by letI := hC i; exact Kernel.IsMarkovKernel.map _ (hv i)) z) ∧
        scalarSurplus (shapeLaw hL hH (s i z)) =
          scalarValue (@rowLaw L H Z _ (((Kernel.id : Kernel Z Z) ×ₖ C i).map (v i))
            (by letI := hC i; exact Kernel.IsMarkovKernel.map _ (hv i)) z)) ∧
      ∃ J : Kernel (Y × ℝ) (Fin n → Y × T), IsMarkovKernel J ∧
        (∀ j, J.map (fun t => t j) ∘ₘ
          (((G ⊗ₘ D).prod uniformUnit).restrict (A j ×ˢ univ)) =
            sortedSlot G D (C (cat j)) (A j)) ∧
        (∀ j, ∀ᵐ u ∂(((G ⊗ₘ D).prod uniformUnit).restrict (A j ×ˢ univ)),
          (J u).map (fun t => (t j).1) = Measure.dirac u.1) ∧
        ∀ j, ∀ᵐ u ∂(((G ⊗ₘ D).prod uniformUnit).restrict (A j ×ˢ univ)),
          (∫ t, (v (cat j) ((t j).1.1,(t j).2)).1 ∂J u) =
            (shiftedRank hL hH e (s (cat j) u.1.1) u.2).1 := by
  classical
  let F₀ : Cat → Kernel Z I := fun i => ((Kernel.id : Kernel Z Z) ×ₖ C i).map (v i)
  have hF₀ (i : Cat) : IsMarkovKernel (F₀ i) := by
    letI := hC i
    exact Kernel.IsMarkovKernel.map _ (hv i)
  have hex (i : Cat) := @conditional_optimal_shape L H Z _ hL hH (F₀ i) (hF₀ i)
  choose s hs Q₀ hQ₀ p hp hm using hex
  let s' : Fin n → Y → Shape := fun j y => s (cat j) y.1
  have hs' (j : Fin n) : Measurable (s' j) := (hs (cat j)).comp measurable_fst
  let Q : Fin n → Kernel Y I := fun j => shiftedRankKernel hL hH e (s' j)
  let F : Fin n → Kernel Y I := fun j => sortedValue (C (cat j)) (v (cat j)) (hv (cat j))
  have hQ (j : Fin n) : IsMarkovKernel (Q j) := shiftedRankKernel_markov hL hH e _ (hs' j)
  have hF (j : Fin n) : IsMarkovKernel (F j) := by
    letI := hC (cat j)
    exact sortedValue_markov _ _ _
  let lam : Measure Y := G ⊗ₘ D
  let f : Fin n → Y × T → Y × I := fun j t => (t.1,v (cat j) (t.1.1,t.2))
  have hf (j : Fin n) : Measurable (f j) :=
    measurable_fst.prodMk ((hv (cat j)).comp (measurable_fst.fst.prodMk measurable_snd))
  let tau : Fin n → Measure (Y × T) := fun j => sortedSlot G D (C (cat j)) (A j)
  have htfin (j : Fin n) : IsFiniteMeasure (tau j) := by
    letI := hC (cat j)
    unfold tau sortedSlot
    infer_instance
  have htau (j : Fin n) : (tau j).map (f j) = (lam.restrict (A j)) ⊗ₘ F j := by
    letI := hC (cat j)
    exact sortedSlot_values G D _ _ _ _
  have hmap (j : Fin n) : ((lam.restrict (A j)).prod uniformUnit).map
      (taggedShiftedRank hL hH e (s' j)) = (lam.restrict (A j)) ⊗ₘ Q j :=
    finite_taggedShiftedRank_law hL hH e _ _ (hs' j)
  have hcx (j : Fin n) : ∀ᵐ y ∂(lam.restrict (A j)),
      ScalarConvexOrder (@rowLaw L H Y _ (Q j) (hQ j) y)
        (@rowLaw L H Y _ (F j) (hF j) y) := by
    apply Eventually.of_forall
    intro y
    have heq : @rowLaw L H Y _ (Q j) (hQ j) y = shiftedLaw hL hH e (s' j y) :=
      ProbabilityMeasure.toMeasure_injective (shiftedRankKernel_row hL hH e _ (hs' j) y)
    rw [heq]
    exact fun f hf => (shiftedLaw_contraction hL hH e (s' j y) f hf).trans
      (((hm (cat j) y.1).1 ▸ (hm (cat j) y.1).2.1 :
        ScalarConvexOrder (shapeLaw hL hH (s (cat j) y.1))
          (@rowLaw L H Z _ (F₀ (cat j)) (hF₀ (cat j)) y.1)) f hf)
  obtain ⟨J,hJ,hJlaw,htag,hmean⟩ := variable_conditional_task_regrouping (hL.trans hH)
    lam n A Q F hQ hF hcx (fun j => taggedShiftedRank hL hH e (s' j))
    (fun j => taggedShiftedRank_measurable hL hH e _ (hs' j)) (fun _ _ => rfl) hmap tau htfin f hf htau
  refine ⟨s,hs,?_,J,hJ,hJlaw,htag,?_⟩
  · intro i z
    refine ⟨?_,(hm i z).1 ▸ (hm i z).2.2.1⟩
    exact fun f hf => (shiftedLaw_contraction hL hH e (s i z) f hf).trans
      (((hm i z).1 ▸ (hm i z).2.1 : ScalarConvexOrder (shapeLaw hL hH (s i z))
        (@rowLaw L H Z _ (F₀ i) (hF₀ i) z)) f hf)
  · intro j
    exact hmean j

/-- Fixed sorting: choose optimal scalar shapes once per type/category,
contract the positive component, construct all active slots jointly, then realize them using hidden seeds.
The entire tagged task population is preserved in each realization.
The statement is measure-level (task characteristics), not an injective
bijection of individual physical task copies. -/
theorem shifted_sorted_population {Cat : Type*}
    [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
    [MetricSpace W] [CompactSpace W] [BorelSpace W]
    [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace (Y × T)] [Nonempty (Y × T)]
    (hL : L ≤ 0) (hH : 0 ≤ H) (e : Set.Icc (0 : ℝ) 1) (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D]
    (C : Cat → Kernel Z T) (hC : ∀ i, IsMarkovKernel (C i))
    (v : Cat → Z × T → I) (hv : ∀ i, Measurable (v i))
    (n : ℕ) (cat : Fin n → Cat) (A : Fin n → Set Y) (hA : ∀ j, MeasurableSet (A j)) :
    ∃ s : Cat → Z → Shape, (∀ i, Measurable (s i)) ∧
      (∀ i z, ScalarConvexOrder (shiftedLaw hL hH e (s i z))
          (@rowLaw L H Z _ (((Kernel.id : Kernel Z Z) ×ₖ C i).map (v i))
            (by letI := hC i; exact Kernel.IsMarkovKernel.map _ (hv i)) z) ∧
        scalarSurplus (shapeLaw hL hH (s i z)) =
          scalarValue (@rowLaw L H Z _ (((Kernel.id : Kernel Z Z) ×ₖ C i).map (v i))
            (by letI := hC i; exact Kernel.IsMarkovKernel.map _ (hv i)) z)) ∧
      ∃ J : Kernel (Y × ℝ) (Fin n → Y × T), IsMarkovKernel J ∧
        (∀ j, ∀ᵐ u ∂(((G ⊗ₘ D).prod uniformUnit).restrict (A j ×ˢ univ)),
          (J u).map (fun t => (t j).1) = Measure.dirac u.1) ∧
        (∀ j, ∀ᵐ u ∂(((G ⊗ₘ D).prod uniformUnit).restrict (A j ×ˢ univ)),
          (∫ t, (v (cat j) ((t j).1.1,(t j).2)).1 ∂J u) =
            (shiftedRank hL hH e (s (cat j) u.1.1) u.2).1) ∧
        ∃ assign : Z × (UnitAddCircle × UnitAddCircle) × (UnitAddCircle × UnitAddCircle) →
          W × ℝ × (Fin n → Y × T), Measurable assign ∧
          (∀ z labels, ((volume : Measure UnitAddCircle).prod volume).map
            (fun seeds => assign (z,labels,seeds)) =
              (D ⊗ₖ (Kernel.const Y uniformUnit ⊗ₖ J)) z) ∧
          (∀ seeds, (G.prod ((volume : Measure UnitAddCircle).prod volume)).map
            (fun p => let a := assign (p.1,p.2,seeds); (((p.1,a.1),a.2.1),a.2.2)) =
              ((G ⊗ₘ D).prod uniformUnit) ⊗ₘ J) ∧
          ∀ seeds j, ((G.prod ((volume : Measure UnitAddCircle).prod volume)).restrict
            {p | (p.1,(assign (p.1,p.2,seeds)).1) ∈ A j}).map
            (fun p => (assign (p.1,p.2,seeds)).2.2 j) =
              sortedSlot G D (C (cat j)) (A j) := by
  obtain ⟨s,hs,hsopt,J,hJ,hJlaw,htag,hmean⟩ :=
    shifted_sorted_regrouping hL hH e G D C hC v hv n cat A
  letI := hJ
  exact ⟨s,hs,hsopt,J,hJ,htag,hmean,exact_population_active_slots G D n J A hA _ hJlaw⟩


end
end ResearchNotes.CountervailingPower
