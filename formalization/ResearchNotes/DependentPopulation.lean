import ResearchNotes.RankCellPolicies

/-! Exact random relabeling of the heterogeneous workload-cell laws.
The same two hidden rotations give each office its prescribed law and
preserve the full characteristic/rank population in every realization. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W V : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace V]
  [MeasurableSingletonClass W]

theorem chosen_workload_restrict (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D] (P : Kernel Z V) [IsMarkovKernel P] (w : W) :
    (((G ⊗ₘ D) ⊗ₘ (P.comap Prod.fst measurable_fst)).restrict
        ((univ ×ˢ ({w} : Set W)) ×ˢ univ)) =
      sortedSlot G D P (univ ×ˢ ({w} : Set W)) := by
  let A : Set (Z × W) := univ ×ˢ ({w} : Set W)
  have hA : MeasurableSet A := MeasurableSet.univ.prod (measurableSet_singleton w)
  change (((G ⊗ₘ D) ⊗ₘ (P.comap Prod.fst measurable_fst)).restrict (A ×ˢ univ)) = _
  ext B hB
  rw [Measure.restrict_apply hB,Measure.compProd_apply (hB.inter (hA.prod MeasurableSet.univ)),
    sortedSlot,Measure.compProd_apply hB,← lintegral_indicator hA]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ A
  · have he : Prod.mk y ⁻¹' (B ∩ (A ×ˢ univ)) = Prod.mk y ⁻¹' B := by
      ext v; simp [hy]
    rw [he,Set.indicator_of_mem hy]
  · have he : Prod.mk y ⁻¹' (B ∩ (A ×ˢ univ)) = ∅ := by
      ext v; simp [hy]
    rw [he,measure_empty,Set.indicator_of_notMem hy]

theorem chosen_workload_tagged (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D] (P : Kernel Z V) [IsMarkovKernel P] (w : W) :
    ((((G ⊗ₘ D) ⊗ₘ (P.comap Prod.fst measurable_fst)).restrict
        ((univ ×ˢ ({w} : Set W)) ×ˢ univ))).map (fun p => (p.1.1,p.2)) =
      (G.withDensity (fun z => D z {w})) ⊗ₘ P := by
  rw [chosen_workload_restrict G D P w,sortedSlot_forgetWorkload G D P _
    (MeasurableSet.univ.prod (measurableSet_singleton w))]
  have hh : (fun z => D z (Prod.mk z ⁻¹' (univ ×ˢ ({w} : Set W)))) = fun z => D z {w} := by
    funext z
    congr 1
    ext w'; simp
  rw [hh]

variable {Cat : Type*} [Fintype W] [Fintype Cat] [StandardBorelSpace W] [Nonempty W]
variable {Θ : Cat → Type*} [∀ i, MeasurableSpace (Θ i)] [∀ i, StandardBorelSpace (Θ i)]
  [∀ i, Nonempty (Θ i)]
variable (d : W → Cat → ℕ)
local notation "T" => SlotCharacteristics Θ d
abbrev RankVectors (Θ : Cat → Type*) (d : W → Cat → ℕ) :=
  (w : W) → ℝ × SlotCharacteristics Θ d w
local notation "VEC" => RankVectors Θ d
local notation "Cell" => CharCell Z ℝ Θ d
local notation "U" => (UnitAddCircle × UnitAddCircle)
def populationLabelLaw : Measure U := (volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)
local notation "λU" => populationLabelLaw

/-- Exact joint cell distribution for each hidden seed, and the individual
office law for each fixed label. Workloads contain only their active slots.
The assumption on task-copy divisibility is represented by preservation
of the characteristic measure in each realization. -/
theorem dependent_exact_population_shift (G : Measure Z) [IsFiniteMeasure G]
    (l : W → FiniteMeasure Z) (D : Kernel Z W) [IsMarkovKernel D]
    (hDr : ∀ w, G.withDensity (fun z => D z {w}) = (l w : Measure Z))
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)] :
    ∃ P : Kernel Z VEC, ∃ hP : IsMarkovKernel P,
      (∀ w, P.map (fun p => p w) = Kernel.const Z uniformUnit ⊗ₖ J w) ∧
      ∃ a : Z × U × U → W × VEC, Measurable a ∧
        (∀ z labels seeds, a (z,labels,seeds) =
          a (z,(labels.1+seeds.1,labels.2+seeds.2),(0,0))) ∧
        (∀ z labels, λU.map (fun seeds => a (z,labels,seeds)) =
          (D ⊗ₖ P.comap Prod.fst measurable_fst) z) ∧
        ∀ seeds w, ((G.prod λU).restrict {p | (a (p.1,p.2,seeds)).1 = w}).map
          (fun p => ((p.1,((a (p.1,p.2,seeds)).2 w).1),((a (p.1,p.2,seeds)).2 w).2)) =
          ((l w : Measure Z).prod uniformUnit) ⊗ₘ J w := by
  classical
  let R : ∀ w, Kernel Z (ℝ × T w) := fun w => Kernel.const Z uniformUnit ⊗ₖ J w
  letI (w : W) : IsMarkovKernel (R w) := by unfold R; infer_instance
  obtain ⟨P,hP,hproj⟩ := dependent_slot_kernel R
  letI := hP
  let P' : Kernel (Z × W) VEC := P.comap Prod.fst measurable_fst
  letI : IsFiniteMeasure populationLabelLaw := by unfold populationLabelLaw; infer_instance
  obtain ⟨a,ha,hshift,hpop,hlabel⟩ := twoStage_population_shift D P'
  refine ⟨P,hP,hproj,a,ha,hshift,hlabel,?_⟩
  intro seeds w
  let g := fun p : Z × U => ((p.1,(a (p.1,p.2,seeds)).1),(a (p.1,p.2,seeds)).2)
  have hm : Measurable (fun p : Z × U => a (p.1,p.2,seeds)) :=
    ha.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hg : Measurable g := (measurable_fst.prodMk (measurable_fst.comp hm)).prodMk
    (measurable_snd.comp hm)
  have htotal : (G.prod λU).map g = (G ⊗ₘ D) ⊗ₘ P' := by
    have hh := tagged_sampler_law G λU (D ⊗ₖ P') (fun p => a (p.1,p.2,seeds)) hm
      (fun z => hpop z seeds)
    change (G.prod λU).map (MeasurableEquiv.prodAssoc.symm ∘ fun p => (p.1,a (p.1,p.2,seeds))) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _) (measurable_fst.prodMk hm),hh,
      Measure.compProd_assoc]
  let A : Set ((Z × W) × VEC) := (univ ×ˢ ({w} : Set W)) ×ˢ univ
  have hA : MeasurableSet A := (MeasurableSet.univ.prod (measurableSet_singleton w)).prod MeasurableSet.univ
  have hpre : g ⁻¹' A = {p | (a (p.1,p.2,seeds)).1 = w} := by
    ext p
    simp [g,A]
  have h := chosen_workload_tagged G D P w
  change ((((G ⊗ₘ D) ⊗ₘ P').restrict A).map (fun p => (p.1.1,p.2))) = _ at h
  rw [← htotal,Measure.restrict_map hg hA,hpre,
    Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hg,hDr w] at h
  have hf : Measurable (fun p : Z × VEC => ((p.1,(p.2 w).1),(p.2 w).2)) :=
    (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply w).comp measurable_snd))).prodMk
      (measurable_snd.comp ((measurable_pi_apply w).comp measurable_snd))
  have he : ((l w : Measure Z) ⊗ₘ P).map (fun p => ((p.1,(p.2 w).1),(p.2 w).2)) =
      ((l w : Measure Z).prod uniformUnit) ⊗ₘ J w := by
    change ((l w : Measure Z) ⊗ₘ P).map
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (fun p : VEC => p w)) = _
    have hm : Measurable (Prod.map id (fun p : VEC => p w) : Z × VEC → Z × ℝ × T w) :=
      measurable_id.prodMap (measurable_pi_apply w)
    have ha' : Measurable (MeasurableEquiv.prodAssoc.symm : Z × ℝ × T w ≃ᵐ Cell w) :=
      MeasurableEquiv.measurable _
    rw [← Measure.map_map ha' hm, ← Measure.compProd_map (measurable_pi_apply w),hproj w]
    exact portfolio_joint_law (l w : Measure Z) (J w)
  change (((G.prod λU).restrict {p | (a (p.1,p.2,seeds)).1 = w}).map
      ((fun p => ((p.1,(p.2 w).1),(p.2 w).2)) ∘ (fun p => (p.1.1,p.2)) ∘ g)) = _
  rw [← Measure.map_map hf ((measurable_fst.fst.prodMk measurable_snd).comp hg),h,he]

/-- Forgetting the shift factorization recovers the original witness. -/
theorem dependent_exact_population (G : Measure Z) [IsFiniteMeasure G]
    (l : W → FiniteMeasure Z) (D : Kernel Z W) [IsMarkovKernel D]
    (hDr : ∀ w, G.withDensity (fun z => D z {w}) = (l w : Measure Z))
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)] :
    ∃ P : Kernel Z VEC, ∃ hP : IsMarkovKernel P,
      (∀ w, P.map (fun p => p w) = Kernel.const Z uniformUnit ⊗ₖ J w) ∧
      ∃ a : Z × U × U → W × VEC, Measurable a ∧
        (∀ z labels, λU.map (fun seeds => a (z,labels,seeds)) =
          (D ⊗ₖ P.comap Prod.fst measurable_fst) z) ∧
        ∀ seeds w, ((G.prod λU).restrict {p | (a (p.1,p.2,seeds)).1 = w}).map
          (fun p => ((p.1,((a (p.1,p.2,seeds)).2 w).1),((a (p.1,p.2,seeds)).2 w).2)) =
          ((l w : Measure Z).prod uniformUnit) ⊗ₘ J w := by
  obtain ⟨P,hP,hproj,a,ha,_,hlabel,hpop⟩ := dependent_exact_population_shift d G l D hDr J
  exact ⟨P,hP,hproj,a,ha,hlabel,hpop⟩


end
end ResearchNotes.CountervailingPower
