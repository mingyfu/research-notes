import ResearchNotes.CopyLabels
import ResearchNotes.PolicySolutions

/-! Physical-copy implementation for the heterogeneous rank population.
Slot tags distinguish all active inputs, including those of the same
office and characteristic. The spare uniform office label is independent
of the workload and portfolio sampling. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
set_option maxHeartbeats 1200000
variable {Z W Cat : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MeasurableSpace (Θ i)] [∀ i, Nonempty (Θ i)]
variable (d : W → Cat → ℕ)
local notation "U" => (UnitAddCircle × UnitAddCircle)
local notation "O" => (Z × U)
local notation "V" => RankVectors Θ d
local notation "T" => (O × ℕ)
local notation "λU" => populationLabelLaw

/-- All category slots in the population, with an injective natural-number
tag for the workload and its within-category slot. There are no padded
slots: the contribution from a workload uses exactly its occupied offices. -/
def taggedSlotMeasure (G : Measure Z) (a : Z × U × U → W × V) (i : Cat)
    (tag : (Σ w : W, Fin (d w i)) → ℕ) (seed : U) : Measure T :=
  Measure.sum fun j : (Σ w : W, Fin (d w i)) =>
    (((G.prod λU).restrict {p : O | (a (p.1,p.2,seed)).1 = j.1}).map
      (fun p => (p,tag j)))

theorem taggedSlotMeasure_finite (G : Measure Z) [IsFiniteMeasure G]
    (a : Z × U × U → W × V) (i : Cat)
    (tag : (Σ w : W, Fin (d w i)) → ℕ) (seed : U) :
    IsFiniteMeasure (taggedSlotMeasure d G a i tag seed) := by
  letI : IsFiniteMeasure populationLabelLaw := by unfold populationLabelLaw; infer_instance
  unfold taggedSlotMeasure
  infer_instance

def slotShift (seed : U) (p : T) : T :=
  ((p.1.1,(p.1.2.1+seed.1,p.1.2.2+seed.2)),p.2)
def slotUnshift (seed : U) (p : T) : T :=
  ((p.1.1,(p.1.2.1-seed.1,p.1.2.2-seed.2)),p.2)

theorem slotShift_measurable : Measurable (fun p : U × T => slotShift p.1 p.2) := by
  unfold slotShift
  fun_prop
theorem slotUnshift_measurable : Measurable (fun p : U × T => slotUnshift p.1 p.2) := by
  unfold slotUnshift
  fun_prop
theorem slotUnshift_shift (seed : U) (p : T) : slotUnshift seed (slotShift seed p) = p := by
  simp [slotUnshift,slotShift]

theorem taggedSlot_transport (G : Measure Z) [IsFiniteMeasure G]
    (a : Z × U × U → W × V) (ha : Measurable a)
    (hshift : ∀ z l s, a (z,l,s) = a (z,(l.1+s.1,l.2+s.2),(0,0)))
    (i : Cat) (tag : (Σ w : W, Fin (d w i)) → ℕ) (seed : U) :
    (taggedSlotMeasure d G a i tag seed).map (slotShift seed) =
      taggedSlotMeasure d G a i tag (0,0) := by
  letI : IsFiniteMeasure populationLabelLaw := by unfold populationLabelLaw; infer_instance
  let tr : O → O := fun p => (p.1,(p.2.1+seed.1,p.2.2+seed.2))
  have hm : Measurable tr := by unfold tr; fun_prop
  have htr : (G.prod λU).map tr = G.prod λU := by
    exact ((MeasurePreserving.id G).prod
      ((measurePreserving_add_right (volume : Measure UnitAddCircle) seed.1).prod
       (measurePreserving_add_right (volume : Measure UnitAddCircle) seed.2))).map_eq
  have hs : Measurable (slotShift seed : T → T) :=
    slotShift_measurable.comp (measurable_const.prodMk measurable_id)
  unfold taggedSlotMeasure
  rw [Measure.map_sum hs.aemeasurable]
  congr 1
  funext j
  let A : Set O := {p | (a (p.1,p.2,(0,0))).1 = j.1}
  have hA : MeasurableSet A := measurableSet_singleton _ |>.preimage
    (measurable_fst.comp (ha.comp (measurable_fst.prodMk
      (measurable_snd.prodMk measurable_const))))
  have he : tr ⁻¹' A = {p : O | (a (p.1,p.2,seed)).1 = j.1} := by
    ext p; simp [A,tr,hshift p.1 p.2 seed]
  have hp : ((G.prod λU).restrict {p : O | (a (p.1,p.2,seed)).1 = j.1}).map tr =
      (G.prod λU).restrict A := by
    rw [← he,← Measure.restrict_map hm hA,htr]
  have htag : Measurable (fun p : O => (p,tag j)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map hs htag]
  change (((G.prod λU).restrict {p : O | (a (p.1,p.2,seed)).1 = j.1}).map
    ((fun p : O => (p,tag j)) ∘ tr)) = _
  rw [← Measure.map_map htag hm,hp]

/-- The actual characteristic function on the tagged slot population.
The unused natural-number tags are given an arbitrary null-set value. -/
def taggedSlotCharacteristic (a : Z × U × U → W × V) (i : Cat)
    (tag : (Σ w : W, Fin (d w i)) → ℕ) (seed : U) (p : T) : Θ i :=
  if h : ∃ j, tag j = p.2 then
    let j := Classical.choose h
    ((a (p.1.1,p.1.2,seed)).2 j.1).2 ⟨i,j.2⟩
  else Classical.choice (inferInstance : Nonempty (Θ i))

theorem taggedSlotCharacteristic_tag (a : Z × U × U → W × V) (i : Cat)
    (tag : (Σ w : W, Fin (d w i)) → ℕ) (ht : Function.Injective tag)
    (seed : U) (p : O) (j : Σ w : W, Fin (d w i)) :
    taggedSlotCharacteristic d a i tag seed (p,tag j) =
      ((a (p.1,p.2,seed)).2 j.1).2 ⟨i,j.2⟩ := by
  unfold taggedSlotCharacteristic
  let h : ∃ k, tag k = tag j := ⟨j,rfl⟩
  rw [dif_pos h]
  have he : Classical.choose h = j := ht (Classical.choose_spec h)
  rw [he]

theorem taggedSlotCharacteristic_measurable (a : Z × U × U → W × V) (ha : Measurable a)
    (i : Cat) (tag : (Σ w : W, Fin (d w i)) → ℕ) (s : U) :
    Measurable (taggedSlotCharacteristic d a i tag s) := by
  apply measurable_from_prod_countable_left
  intro n
  unfold taggedSlotCharacteristic
  change Measurable (fun p : O =>
    if h : ∃ j, tag j = n then _ else _)
  split
  · rename_i h
    let j := Classical.choose h
    change Measurable (fun p : O => ((a (p.1,p.2,s)).2 j.1).2 ⟨i,j.2⟩)
    have hm : Measurable (fun p : O => a (p.1,p.2,s)) :=
      ha.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact (measurable_pi_apply (⟨i,j.2⟩ : ActiveSlots d j.1)).comp
      ((measurable_pi_apply j.1).comp hm.snd).snd
  · exact measurable_const

theorem taggedSlotCharacteristic_shift (a : Z × U × U → W × V)
    (hshift : ∀ z l s, a (z,l,s) = a (z,(l.1+s.1,l.2+s.2),(0,0)))
    (i : Cat) (tag : (Σ w : W, Fin (d w i)) → ℕ) (s : U) (p : T) :
    taggedSlotCharacteristic d a i tag s p =
      taggedSlotCharacteristic d a i tag (0,0) (slotShift s p) := by
  unfold taggedSlotCharacteristic slotShift
  simp only
  split
  · rw [hshift p.1.1 p.1.2 s]
  · rfl

/-- The complete category marginal of the actual labelled slot measure,
derived by summing the cell laws over occupied slots. -/
theorem taggedSlot_characteristic_law (G : Measure Z) [IsFiniteMeasure G]
    (a : Z × U × U → W × V) (ha : Measurable a)
    (nu : ∀ w, FiniteMeasure (CharCell Z ℝ Θ d w))
    (hex : ∀ seeds w, ((G.prod λU).restrict {p : O | (a (p.1,p.2,seeds)).1 = w}).map
      (fun p => ((p.1,((a (p.1,p.2,seeds)).2 w).1),((a (p.1,p.2,seeds)).2 w).2)) =
      (nu w : Measure (CharCell Z ℝ Θ d w)))
    (i : Cat) (tag : (Σ w : W, Fin (d w i)) → ℕ) (ht : Function.Injective tag)
    (s : U) :
    (taggedSlotMeasure d G a i tag s).map (taggedSlotCharacteristic d a i tag s) =
      ((populationSorting d nu i).map Prod.fst : Measure (Θ i)) := by
  classical
  have hm := taggedSlotCharacteristic_measurable d a ha i tag s
  unfold taggedSlotMeasure
  rw [Measure.map_sum hm.aemeasurable,Measure.sum_fintype]
  have hM : Measurable (fun p : O => a (p.1,p.2,s)) :=
    ha.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  unfold populationSorting
  change _ = (↑(FiniteMeasure.mapHom (f := (Prod.fst : Θ i × Z → Θ i)) measurable_fst
    (∑ j : Σ w : W, Fin (d w i), (nu j.1).map
       (fun p => (p.2 ⟨i,j.2⟩,p.1.1)))) : Measure (Θ i))
  rw [map_sum,FiniteMeasure.toMeasure_sum]
  apply Finset.sum_congr rfl
  intro j _
  have htag : Measurable (fun p : O => (p,tag j)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map hm htag]
  have hcomp : (taggedSlotCharacteristic d a i tag s ∘ fun p : O => (p,tag j)) =
      fun p : O => ((a (p.1,p.2,s)).2 j.1).2 ⟨i,j.2⟩ := by
    funext p
    exact taggedSlotCharacteristic_tag d a i tag ht s p j
  rw [hcomp]
  simp only [FiniteMeasure.mapHom,LinearMap.coe_mk,AddHom.coe_mk,FiniteMeasure.toMeasure_map]
  have hproj : Measurable (fun p : CharCell Z ℝ Θ d j.1 =>
    (p.2 ⟨i,j.2⟩,p.1.1)) :=
    ((measurable_pi_apply _).comp measurable_snd).prodMk measurable_fst.fst
  rw [Measure.map_map measurable_fst hproj,← hex s j.1]
  have hcell : Measurable (fun p : O =>
      ((p.1,((a (p.1,p.2,s)).2 j.1).1),((a (p.1,p.2,s)).2 j.1).2)) :=
    (measurable_fst.prodMk ((measurable_pi_apply j.1).comp hM.snd).fst).prodMk
      ((measurable_pi_apply j.1).comp hM.snd).snd
  rw [Measure.map_map (measurable_fst.comp hproj) hcell]
  rfl

/-- With the same two rotations and an independent third office label, every
category admits a jointly measurable copy assignment with exact target
copy-law and an almost-everywhere inverse, for every fixed hidden seed. -/
theorem slot_copy_policy (G : Measure Z) [IsFiniteMeasure G]
    (a : Z × U × U → W × V) (ha : Measurable a)
    (hshift : ∀ z l s, a (z,l,s) = a (z,(l.1+s.1,l.2+s.2),(0,0)))
    (nu : ∀ w, FiniteMeasure (CharCell Z ℝ Θ d w))
    (hex : ∀ seeds w, ((G.prod λU).restrict {p : O | (a (p.1,p.2,seeds)).1 = w}).map
      (fun p => ((p.1,((a (p.1,p.2,seeds)).2 w).1),((a (p.1,p.2,seeds)).2 w).2)) =
      (nu w : Measure (CharCell Z ℝ Θ d w))) (i : Cat) :
    ∃ tag : (Σ w : W, Fin (d w i)) → ℕ, Function.Injective tag ∧
    ∃ f : U × (T × ℝ) → Θ i × ℝ, ∃ g : U × (Θ i × ℝ) → T × ℝ,
      Measurable f ∧ Measurable g ∧
      (∀ s p, (f (s,p)).1 = taggedSlotCharacteristic d a i tag s p.1) ∧
      ∀ s, ((taggedSlotMeasure d G a i tag s).prod uniformUnit).map (fun p => f (s,p)) =
        (↑((populationSorting d nu i).map Prod.fst) : Measure (Θ i)).prod uniformUnit ∧
        (∀ᵐ p ∂(taggedSlotMeasure d G a i tag s).prod uniformUnit, g (s,f (s,p)) = p) := by
  classical
  obtain ⟨tag,ht⟩ := Countable.exists_injective_nat (Σ w : W, Fin (d w i))
  let mu := taggedSlotMeasure d G a i tag (0,0)
  let muS := taggedSlotMeasure d G a i tag
  letI (s : U) : IsFiniteMeasure (muS s) := taggedSlotMeasure_finite d G a i tag s
  letI : IsFiniteMeasure mu := taggedSlotMeasure_finite d G a i tag (0,0)
  let h := taggedSlotCharacteristic d a i tag (0,0)
  have hh := taggedSlotCharacteristic_measurable d a ha i tag (0,0)
  letI : StandardBorelSpace UnitAddCircle := inferInstance
  letI : StandardBorelSpace U := StandardBorelSpace.prod
  letI : StandardBorelSpace O := StandardBorelSpace.prod
  letI : StandardBorelSpace T := StandardBorelSpace.prod
  obtain ⟨f,g,hf,hg,hfst,hcopy⟩ := transported_copy_map mu muS
    (fun p => slotShift p.1 p.2) (fun p => slotUnshift p.1 p.2)
    slotShift_measurable slotUnshift_measurable
    (fun s => taggedSlot_transport d G a ha hshift i tag s)
    slotUnshift_shift h hh
  refine ⟨tag,ht,f,g,hf,hg,?_,?_⟩
  · intro s p
    rw [hfst]
    exact (taggedSlotCharacteristic_shift d a hshift i tag s p.1).symm
  · intro s
    have hc := hcopy s
    rw [show mu.map h = (↑((populationSorting d nu i).map Prod.fst) : Measure (Θ i)) from
      taggedSlot_characteristic_law d G a ha nu hex i tag ht (0,0)] at hc
    exact hc

section ActualPolicy
variable [MetricSpace Z] [CompactSpace Z] [BorelSpace Z] [Nonempty W]
  [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)] [∀ i, BorelSpace (Θ i)]
variable {L H : ℝ} {G : FiniteMeasure Z} {Gd : W → FiniteMeasure Z}
  {task : ∀ i, FiniteMeasure (Θ i)} {v : ∀ i, C(Θ i × Z,Set.Icc L H)}

/-- The physical-copy bridge attaches to the very same actual policy
witness as the economic optimum. All categories consume their original
task measures, distinguished by spare copy labels, for every fixed seed.
A measurable decoder makes each map injective on a full-measure domain.
No selection from a new policy or changed seller response is required. -/
theorem policy_physical_copy_implementation
    (P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v)
    (hP : policyExactPopulation d P) :
    ∃ Q : Kernel Z V, ∃ hQ : IsMarkovKernel Q,
    ∃ a : Z × U × U → W × V, Measurable a ∧
      (∀ z l s, a (z,l,s) = a (z,(l.1+s.1,l.2+s.2),(0,0))) ∧
      (∀ z labels, λU.map (fun seeds => a (z,labels,seeds)) =
        (P.D ⊗ₖ Q.comap Prod.fst measurable_fst) z) ∧
      (∀ seeds w, (((G : Measure Z).prod λU).restrict
        {p : O | (a (p.1,p.2,seeds)).1 = w}).map
          (fun p => ((p.1,((a (p.1,p.2,seeds)).2 w).1),((a (p.1,p.2,seeds)).2 w).2)) =
        (P.ν w : Measure (CharCell Z ℝ Θ d w))) ∧
      ∀ i, ∃ tag : (Σ w : W, Fin (d w i)) → ℕ, Function.Injective tag ∧
        ∃ f : U × (T × ℝ) → Θ i × ℝ, ∃ g : U × (Θ i × ℝ) → T × ℝ,
          Measurable f ∧ Measurable g ∧
          (∀ s p, (f (s,p)).1 = taggedSlotCharacteristic d a i tag s p.1) ∧
          ∀ s, ((taggedSlotMeasure d (G : Measure Z) a i tag s).prod uniformUnit).map
            (fun p => f (s,p)) = (task i : Measure (Θ i)).prod uniformUnit ∧
            (∀ᵐ p ∂(taggedSlotMeasure d (G : Measure Z) a i tag s).prod uniformUnit,
              g (s,f (s,p)) = p) := by
  obtain ⟨Q,hQ,a,ha,hshift,hlabel,hex⟩ := hP
  refine ⟨Q,hQ,a,ha,hshift,hlabel,hex,?_⟩
  intro i
  obtain ⟨tag,ht,f,g,hf,hg,hfchar,hcopy⟩ :=
    slot_copy_policy d (G : Measure Z) a ha hshift P.ν hex i
  refine ⟨tag,ht,f,g,hf,hg,hfchar,?_⟩
  intro s
  have hc := hcopy s
  rw [P.tasks i] at hc
  exact hc

end ActualPolicy

end
end ResearchNotes.CountervailingPower
