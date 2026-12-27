import ResearchNotes.SortingDensity

/-! Actual conditional task laws from the characteristic measures, and the
exact link to the scalar conditional value laws used by the sorting LP. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z T : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty T]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure

theorem characteristic_disintegrate (C : FM Z) (γ : FM (T × Z))
    (hγ : γ.map Prod.snd = C) :
    ∃ K : Kernel Z T, IsMarkovKernel K ∧
      ((C : Measure Z) ⊗ₘ K) = (γ : Measure (T × Z)).map Prod.swap := by
  let ν := (γ : Measure (T × Z)).map Prod.swap
  have hfst : ν.fst = (C : Measure Z) := by
    unfold ν Measure.fst
    rw [Measure.map_map measurable_fst measurable_swap]
    exact congrArg FiniteMeasure.toMeasure hγ
  let K := ν.condKernel
  exact ⟨K,inferInstance,by rw [← hfst]; exact ν.disintegrate K⟩

def characteristicValueKernel (K : Kernel Z T) (v : C(T × Z,I)) : Kernel Z I :=
  ((Kernel.id : Kernel Z Z) ×ₖ K).map (fun p => v (p.2,p.1))

instance characteristicValue_markov (K : Kernel Z T) [IsMarkovKernel K] (v : C(T × Z,I)) :
    IsMarkovKernel (characteristicValueKernel (L := L) (H := H) K v) := by
  unfold characteristicValueKernel
  exact Kernel.IsMarkovKernel.map _ (v.continuous.comp continuous_swap).measurable

theorem characteristicValue_row (K : Kernel Z T) [IsMarkovKernel K] (v : C(T × Z,I)) (z : Z) :
    characteristicValueKernel (L := L) (H := H) K v z = (K z).map (fun x => v (x,z)) := by
  unfold characteristicValueKernel
  have hv : Measurable (fun p : Z × T => v (p.2,p.1)) :=
    (v.continuous.comp continuous_swap).measurable
  have hz : Measurable (Prod.mk z : T → Z × T) := measurable_const.prodMk measurable_id
  rw [Kernel.map_apply _ hv,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map hv hz]
  rfl

theorem characteristicValue_tagged (C : FM Z) (γ : FM (T × Z))
    (K : Kernel Z T) [IsMarkovKernel K] (hK : (C : Measure Z) ⊗ₘ K = (γ : Measure (T × Z)).map Prod.swap)
    (v : C(T × Z,I)) :
    (C : Measure Z) ⊗ₘ characteristicValueKernel (L := L) (H := H) K v =
      (γ : Measure (T × Z)).map (fun p => (p.2,v p)) := by
  have hm : Measurable (fun p : Z × T => (p.1,v (p.2,p.1))) :=
    measurable_fst.prodMk (v.continuous.comp continuous_swap).measurable
  have he : (C : Measure Z) ⊗ₘ characteristicValueKernel (L := L) (H := H) K v =
      ((C : Measure Z) ⊗ₘ K).map (fun p => (p.1,v (p.2,p.1))) := by
    ext B hB
    rw [Measure.compProd_apply hB,Measure.map_apply hm hB,Measure.compProd_apply (hm hB)]
    apply lintegral_congr
    intro z
    have hz : Measurable (fun x : T => v (x,z)) :=
      (v.continuous.comp (continuous_id.prodMk continuous_const)).measurable
    rw [characteristicValue_row,Measure.map_apply hz (measurable_prodMk_left hB)]
    rfl
  rw [he,hK,Measure.map_map hm measurable_swap]
  rfl

variable {W Cat : Type*} [Fintype W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]

/-- Conditional characteristic laws exist for every feasible sorting;
their value pushforwards are actual sorting priors, not chosen separately. -/
theorem sorting_characteristic_prior (d : W → Cat → ℕ) (G : FM Z) (Gd : W → FM Z)
    (task : ∀ i, FM (Θ i)) (v : ∀ i, C(Θ i × Z,I))
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) (hs : SortFeasible d G Gd task l γ) :
    ∃ K : ∀ i, Kernel Z (Θ i), ∃ hK : ∀ i, IsMarkovKernel (K i),
      (∀ i, (loadMeasure d l i : Measure Z) ⊗ₘ K i = (γ i : Measure (Θ i × Z)).map Prod.swap) ∧
      SortPrior (L := L) (H := H) d v l γ (fun i => characteristicValueKernel (K i) (v i)) := by
  classical
  have he (i : Cat) := characteristic_disintegrate (loadMeasure d l i) (γ i) (hs.2.2.2 i)
  choose K hK hk using he
  letI := hK
  refine ⟨K,hK,hk,?_⟩
  intro i
  rw [characteristicValue_tagged _ _ _ (hk i)]
  simp only [taggedPrior,FiniteMeasure.toMeasure_map]
  rw [Measure.map_map measurable_swap (((v i).continuous.prodMk continuous_snd).measurable)]
  rfl

end
end ResearchNotes.CountervailingPower
