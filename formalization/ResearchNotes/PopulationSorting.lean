import ResearchNotes.ActualPolicyUpper
import ResearchNotes.SortingConditionals

/-! Recover the characteristic sorting and value-tagged prior from actual
finite cell laws of the assigned task characteristics. A slot is counted
once for each actual workload, rather than a padded coordinate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z S : Type*} [MeasurableSpace Z] [MeasurableSpace S]
variable {W Cat : Type*} [Fintype W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MeasurableSpace (Θ i)]
local notation "FM" => FiniteMeasure
-- Use explicit dependent products in the statements.
variable (d : W → Cat → ℕ)
abbrev CharCell (Z S : Type*) (Θ : Cat → Type*) (d : W → Cat → ℕ) (w : W) :=
  (Z × S) × ((j : ActiveSlots d w) → Θ j.1)
local notation "Cell" => CharCell Z S Θ d

def populationWorkload (ν : ∀ w, FM (Cell w)) (w : W) : FM Z :=
  (ν w).map (fun p => p.1.1)

def populationSorting (ν : ∀ w, FM (Cell w)) (i : Cat) : FM (Θ i × Z) :=
  ∑ j : (Σ w : W, Fin (d w i)), (ν j.1).map (fun p => (p.2 ⟨i,j.2⟩,p.1.1))

theorem populationSorting_office_marginal (ν : ∀ w, FM (Cell w)) (i : Cat) :
    (populationSorting d ν i).map Prod.snd = loadMeasure d (populationWorkload d ν) i := by
  classical
  unfold populationSorting loadMeasure
  change (FiniteMeasure.mapHom (f := (Prod.snd : Θ i × Z → Z)) measurable_snd)
    (∑ j : (Σ w : W, Fin (d w i)), (ν j.1).map (fun p => (p.2 ⟨i,j.2⟩,p.1.1))) = _
  rw [map_sum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  have h (k : Fin (d w i)) : (FiniteMeasure.mapHom (f := (Prod.snd : Θ i × Z → Z)) measurable_snd)
      ((ν w).map (fun p => (p.2 ⟨i,k⟩,p.1.1))) = populationWorkload d ν w := by
    apply FiniteMeasure.toMeasure_injective
    simp only [FiniteMeasure.toMeasure_map,FiniteMeasure.mapHom,LinearMap.coe_mk,
      AddHom.coe_mk,populationWorkload]
    have hf : Measurable (fun p : Cell w => (p.2 ⟨i,k⟩,p.1.1)) :=
      ((measurable_pi_apply (⟨i,k⟩ : ActiveSlots d w)).comp measurable_snd).prodMk measurable_fst.fst
    rw [Measure.map_map measurable_snd hf]
    rfl
  simp_rw [h]
  simp [Nat.cast_smul_eq_nsmul]

variable {L H : ℝ}
local notation "I" => Set.Icc L H

def populationValueLaw (ν : ∀ w, FM (Cell w))
    (v : ∀ i, Θ i × Z → I) (w : W) : FM ((Z × S) × (ActiveSlots d w → I)) :=
  (ν w).map (fun p => (p.1,fun j => v j.1 (p.2 j,p.1.1)))

theorem populationValueLaw_measurable (v : ∀ i, Θ i × Z → I)
    (hv : ∀ i, Measurable (v i)) (w : W) :
    Measurable (fun p : Cell w => (p.1,fun j : ActiveSlots d w => v j.1 (p.2 j,p.1.1))) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (hv j.1).comp ((measurable_pi_apply j).comp measurable_snd |>.prodMk measurable_fst.fst))

theorem populationValueLaw_office (ν : ∀ w, FM (Cell w))
    (v : ∀ i, Θ i × Z → I) (hv : ∀ i, Measurable (v i)) (w : W) :
    (populationValueLaw d ν v w : Measure ((Z × S) × (ActiveSlots d w → I))).fst.fst =
      (populationWorkload d ν w : Measure Z) := by
  unfold populationValueLaw populationWorkload Measure.fst
  simp only [FiniteMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst measurable_fst,
    Measure.map_map (measurable_fst.comp measurable_fst) (populationValueLaw_measurable d v hv w)]
  rfl

/-- The tagged value identity comes from the actual characteristic law,
not from independent choices of marginal posterior distributions. -/
theorem population_value_tagged (ν : ∀ w, FM (Cell w))
    (v : ∀ i, Θ i × Z → I) (hv : ∀ i, Measurable (v i)) (i : Cat) :
    (∑ j : (Σ w : W, Fin (d w i)),
      (populationValueLaw d ν v j.1 : Measure ((Z × S) × (ActiveSlots d j.1 → I))).map
        (fun p => (p.1.1,p.2 ⟨i,j.2⟩))) =
      (populationSorting d ν i : Measure (Θ i × Z)).map (fun p => (p.2,v i p)) := by
  classical
  unfold populationSorting
  have hsum : (∑ j : (Σ w : W, Fin (d w i)),
      ((ν j.1).map (fun p => (p.2 ⟨i,j.2⟩,p.1.1)) : FM (Θ i × Z))).map
        (fun p => (p.2,v i p)) =
      ∑ j : (Σ w : W, Fin (d w i)),
        ((ν j.1).map (fun p => (p.2 ⟨i,j.2⟩,p.1.1))).map (fun p => (p.2,v i p)) :=
    map_sum (FiniteMeasure.mapHom (f := fun p : Θ i × Z => (p.2,v i p))
      (measurable_snd.prodMk (hv i))) _ _
  rw [← FiniteMeasure.toMeasure_map,hsum,FiniteMeasure.toMeasure_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [populationValueLaw,FiniteMeasure.toMeasure_map]
  have hf : Measurable (fun p : ((Z × S) × (ActiveSlots d j.1 → I)) => (p.1.1,p.2 ⟨i,j.2⟩)) :=
    measurable_fst.fst.prodMk ((measurable_pi_apply (⟨i,j.2⟩ : ActiveSlots d j.1)).comp measurable_snd)
  have hg : Measurable (fun p : Cell j.1 => (p.2 ⟨i,j.2⟩,p.1.1)) :=
    ((measurable_pi_apply (⟨i,j.2⟩ : ActiveSlots d j.1)).comp measurable_snd).prodMk measurable_fst.fst
  rw [Measure.map_map hf (populationValueLaw_measurable d v hv j.1),
    Measure.map_map (measurable_snd.prodMk (hv i)) hg]
  rfl

variable [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)] [∀ i, BorelSpace (Θ i)]

/-- The feasibility conditions on the population are office conservation,
workload admissibility, and physical task conservation. The fourth
sorting constraint is derived, not separately imposed. -/
theorem population_sort_feasible (ν : ∀ w, FM (Cell w)) (G : FM Z) (Gd : W → FM Z)
    (task : ∀ i, FM (Θ i))
    (hG : (∑ w, populationWorkload d ν w) = G)
    (hmask : ∀ w, (populationWorkload d ν w : Measure Z) ≤ (Gd w : Measure Z))
    (htask : ∀ i, (populationSorting d ν i).map Prod.fst = task i) :
    SortFeasible d G Gd task (populationWorkload d ν) (populationSorting d ν) :=
  ⟨hG,hmask,htask,populationSorting_office_marginal d ν⟩

variable [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Upper bound with both the actual prior and posterior laws of a policy
and the sorting recovered from its characteristic population. The
disintegrated signal/task laws can be obtained by actual_cell_laws;
only measurability and pointwise optimality of the supplier are required
on the response side. -/
theorem population_policy_upper (hLH : L ≤ H) (ν : ∀ w, FM (Cell w))
    (G : FM Z) (hG : (∑ w, populationWorkload d ν w) = G)
    (D : Kernel Z W) [IsMarkovKernel D]
    (hDr : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) =
      (populationWorkload d ν w : Measure Z))
    (hD : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G (populationWorkload d ν) w z)
    (v : ∀ i, C(Θ i × Z,I)) (base : ∀ i, C(Θ i × Z,ℝ))
    (M : W → Kernel Z S) [∀ w, IsMarkovKernel (M w)]
    (K : ∀ w, Kernel (Z × S) (ActiveSlots d w → Set.Icc L H)) [∀ w, IsMarkovKernel (K w)]
    (hν : ∀ w, ((populationWorkload d ν w : Measure Z) ⊗ₘ M w) ⊗ₘ K w =
      (populationValueLaw d ν (fun i => v i) w : Measure ((Z × S) × (ActiveSlots d w → I))))
    (F : Cat → Kernel Z (Set.Icc L H)) [∀ i, IsMarkovKernel (F i)]
    (hF : SortPrior (L := L) (H := H) d v (populationWorkload d ν) (populationSorting d ν) F)
    (m : ∀ w, Z → CellMenu L H (ActiveSlots d w))
    (hme : ∀ w, Measurable (fun p : Z × (ActiveSlots d w → I) => (m w p.1).utility p.2))
    (hSP : ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      (m w z).optimal (cellKernelLaw d w (actualCellPosterior d w (M w) (K w)) z)) :
    (∑ i, ∫ t, base i t ∂(populationSorting d ν i : Measure (Θ i × Z))) +
      (∫ z, ∑ w, (D z {w}).toReal * ∫ x, (m w z).utility x
      ∂(actualCellPosterior d w (M w) (K w) z) ∂(G : Measure Z)) ≤
      SortValue (L := L) (H := H) d base (populationWorkload d ν) (populationSorting d ν) F := by
  have htag (i : Cat) : (∑ j : (Σ w : W, Fin (d w i)),
      (((populationWorkload d ν j.1 : Measure Z) ⊗ₘ M j.1) ⊗ₘ K j.1).map
        (fun p => (p.1.1,p.2 ⟨i,j.2⟩))) =
      (loadMeasure d (populationWorkload d ν) i : Measure Z) ⊗ₘ F i := by
    simp_rw [hν]
    rw [population_value_tagged d ν (fun i => v i) (fun i => (v i).continuous.measurable), hF i]
    simp only [taggedPrior,FiniteMeasure.toMeasure_map]
    rw [Measure.map_map measurable_swap ((v i).continuous.prodMk continuous_snd).measurable]
    rfl
  have hu := actual_policy_upper hLH d G (populationWorkload d ν) hG D hDr hD M K F m
    (∑ i, ∫ t, base i t ∂(populationSorting d ν i : Measure (Θ i × Z))) htag hme hSP
  unfold SortValue
  rwa [Finset.sum_add_distrib]

end
end ResearchNotes.CountervailingPower
