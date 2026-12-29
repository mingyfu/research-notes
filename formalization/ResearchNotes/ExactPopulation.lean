import ResearchNotes.VariableRegrouping
import ResearchNotes.KernelSampler
import ResearchNotes.PopulationShift

/-! Exact population realization by two hidden independent Haar shifts.
These statements prove the joint laws of workload, portfolio and message,
both for every fixed seed and for every fixed office label. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section

variable {Z W V : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace V]

/-- Two-stage independent uniform sampling of a composed workload/portfolio
kernel. This is an equality of the entire joint distribution, not merely of
the separate marginals. -/
theorem twoStage_uniform_law (D : Kernel Z W) [IsMarkovKernel D]
    (P : Kernel (Z × W) V) [IsMarkovKernel P]
    (d : Z × ℝ → W) (hd : Measurable d)
    (t : (Z × W) × ℝ → V) (ht : Measurable t)
    (hD : ∀ z, uniformUnit.map (fun u => d (z,u)) = D z)
    (hP : ∀ y, uniformUnit.map (fun u => t (y,u)) = P y) (z : Z) :
    (uniformUnit.prod uniformUnit).map
      (fun u : ℝ × ℝ => (d (z,u.1), t ((z,d (z,u.1)),u.2))) = (D ⊗ₖ P) z := by
  have hd' : Measurable (fun u : ℝ => d (z,u)) :=
    hd.comp (measurable_const.prodMk measurable_id)
  have hme : Measurable (fun u : ℝ × ℝ => (d (z,u.1), t ((z,d (z,u.1)),u.2))) :=
    (hd'.comp measurable_fst).prodMk
      (ht.comp ((measurable_const.prodMk (hd'.comp measurable_fst)).prodMk measurable_snd))
  ext B hB
  rw [Measure.map_apply hme hB,Measure.prod_apply (hme hB),Kernel.compProd_apply hB,
    ← hD z,lintegral_map (Kernel.measurable_kernel_prodMk_left' hB z) hd']
  apply lintegral_congr
  intro u
  have htrow : Measurable (fun v : ℝ => t ((z,d (z,u)),v)) :=
    ht.comp (measurable_const.prodMk measurable_id)
  rw [← hP (z,d (z,u)),Measure.map_apply htrow (measurable_prodMk_left hB)]
  rfl

/-- The two shifts are jointly measurable; for fixed seeds, labels in
the circle product reproduce the exact workload/portfolio row measure. -/
theorem twoStage_population_shift (D : Kernel Z W) [IsMarkovKernel D]
    (P : Kernel (Z × W) V) [IsMarkovKernel P]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace V] [Nonempty V] :
    ∃ assign : Z × (UnitAddCircle × UnitAddCircle) ×
        (UnitAddCircle × UnitAddCircle) → W × V, Measurable assign ∧
      (∀ z labels seeds, assign (z,labels,seeds) =
        assign (z,(labels.1+seeds.1,labels.2+seeds.2),(0,0))) ∧
      (∀ z seeds, ((volume : Measure UnitAddCircle).prod volume).map
        (fun labels => assign (z,labels,seeds)) = (D ⊗ₖ P) z) ∧
      (∀ z labels, ((volume : Measure UnitAddCircle).prod volume).map
        (fun seeds => assign (z,labels,seeds)) = (D ⊗ₖ P) z) := by
  obtain ⟨d,hd,hD⟩ := standardBorel_kernel_sampler D
  obtain ⟨t,ht,hP⟩ := standardBorel_kernel_sampler P
  let assign : Z × (UnitAddCircle × UnitAddCircle) × (UnitAddCircle × UnitAddCircle) → W × V :=
    fun a =>
      let w := d (a.1,circleRank (a.2.1.1 + a.2.2.1))
      (w,t ((a.1,w),circleRank (a.2.1.2 + a.2.2.2)))
  have hd0 : Measurable (fun a : Z × (UnitAddCircle × UnitAddCircle) × (UnitAddCircle × UnitAddCircle) =>
      d (a.1,circleRank (a.2.1.1 + a.2.2.1))) :=
    hd.comp (measurable_fst.prodMk (circleRank_measurable.comp
      (measurable_fst.comp measurable_snd.fst |>.add (measurable_fst.comp measurable_snd.snd))))
  have hme : Measurable assign := by
    apply hd0.prodMk
    exact ht.comp ((measurable_fst.prodMk hd0).prodMk
      (circleRank_measurable.comp
        ((measurable_snd.comp measurable_snd.fst).add (measurable_snd.comp measurable_snd.snd))))
  refine ⟨assign,hme,?_,?_,?_⟩
  · intro z labels seeds
    simp [assign]
  · intro z seeds
    let g₀ := fun l : UnitAddCircle => circleRank (l + seeds.1)
    let g₁ := fun l : UnitAddCircle => circleRank (l + seeds.2)
    let a := fun u : ℝ × ℝ => (d (z,u.1), t ((z,d (z,u.1)),u.2))
    have ha : Measurable a := by
      apply (hd.comp (measurable_const.prodMk measurable_fst)).prodMk
      exact ht.comp ((measurable_const.prodMk
        (hd.comp (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)
    change ((volume : Measure UnitAddCircle).prod volume).map (a ∘ Prod.map g₀ g₁) = _
    rw [← Measure.map_map ha ((shiftedLabel_rank seeds.1).measurable.prodMap
      (shiftedLabel_rank seeds.2).measurable), ← Measure.map_prod_map _ _
      (shiftedLabel_rank seeds.1).measurable (shiftedLabel_rank seeds.2).measurable,
      (shiftedLabel_rank seeds.1).map_eq, (shiftedLabel_rank seeds.2).map_eq]
    exact twoStage_uniform_law D P d hd t ht hD hP z
  · intro z labels
    let g₀ := fun s : UnitAddCircle => circleRank (labels.1 + s)
    let g₁ := fun s : UnitAddCircle => circleRank (labels.2 + s)
    let a := fun u : ℝ × ℝ => (d (z,u.1), t ((z,d (z,u.1)),u.2))
    have ha : Measurable a := by
      apply (hd.comp (measurable_const.prodMk measurable_fst)).prodMk
      exact ht.comp ((measurable_const.prodMk
        (hd.comp (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)
    change ((volume : Measure UnitAddCircle).prod volume).map (a ∘ Prod.map g₀ g₁) = _
    rw [← Measure.map_map ha ((shiftedSeed_rank labels.1).measurable.prodMap
      (shiftedSeed_rank labels.2).measurable), ← Measure.map_prod_map _ _
      (shiftedSeed_rank labels.1).measurable (shiftedSeed_rank labels.2).measurable,
      (shiftedSeed_rank labels.1).map_eq, (shiftedSeed_rank labels.2).map_eq]
    exact twoStage_uniform_law D P d hd t ht hD hP z

/-- The original population statement follows by forgetting the shift
factorization; the strengthened version retains it for task-copy transport. -/
theorem twoStage_population (D : Kernel Z W) [IsMarkovKernel D]
    (P : Kernel (Z × W) V) [IsMarkovKernel P]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace V] [Nonempty V] :
    ∃ assign : Z × (UnitAddCircle × UnitAddCircle) ×
        (UnitAddCircle × UnitAddCircle) → W × V, Measurable assign ∧
      (∀ z seeds, ((volume : Measure UnitAddCircle).prod volume).map
        (fun labels => assign (z,labels,seeds)) = (D ⊗ₖ P) z) ∧
      (∀ z labels, ((volume : Measure UnitAddCircle).prod volume).map
        (fun seeds => assign (z,labels,seeds)) = (D ⊗ₖ P) z) := by
  obtain ⟨a,ha,_,hpop,hlabel⟩ := twoStage_population_shift D P
  exact ⟨a,ha,hpop,hlabel⟩

/-- Attaching the public cell to the rank and portfolio preserves the full
joint law used by the active-slot regrouping theorem. -/
theorem portfolio_joint_law {Y T : Type*} [MeasurableSpace Y] [MeasurableSpace T]
    (lam : Measure Y) [IsFiniteMeasure lam] (J : Kernel (Y × ℝ) T)
    [IsMarkovKernel J] :
    (lam ⊗ₘ (Kernel.const Y uniformUnit ⊗ₖ J)).map MeasurableEquiv.prodAssoc.symm =
      (lam.prod uniformUnit) ⊗ₘ J := by
  rw [Measure.compProd_assoc, Measure.compProd_const]

/-- A row-wise sampler realizes the full public-state/conditional law
over an arbitrary finite population. -/
theorem tagged_sampler_law {U : Type*} [MeasurableSpace U]
    (G : Measure Z) [IsFiniteMeasure G] (nu : Measure U) [IsFiniteMeasure nu]
    (K : Kernel Z V) [IsMarkovKernel K] (f : Z × U → V) (hf : Measurable f)
    (hK : ∀ z, nu.map (fun u => f (z,u)) = K z) :
    (G.prod nu).map (fun p : Z × U => (p.1,f p)) = G ⊗ₘ K := by
  have htag := measurable_fst.prodMk hf
  ext B hB
  rw [Measure.map_apply htag hB,Measure.prod_apply (htag hB),Measure.compProd_apply hB]
  apply lintegral_congr
  intro z
  have hz : Measurable (fun u => f (z,u)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [← hK z,Measure.map_apply hz (measurable_prodMk_left hB)]
  rfl

/-- The exact active-task marginal, expressed as the pushforward of the
joint population law restricted to rows in which this slot exists. -/
theorem active_joint_task_law {Y T : Type*} [MeasurableSpace Y] [MeasurableSpace T]
    (lam : Measure Y) [IsFiniteMeasure lam] (J : Kernel (Y × ℝ) T)
    [IsMarkovKernel J] (A : Set Y) (hA : MeasurableSet A)
    {X : Type*} [MeasurableSpace X] (g : T → X) (hg : Measurable g) :
    (((lam.prod uniformUnit) ⊗ₘ J).restrict ((A ×ˢ univ) ×ˢ univ)).map (g ∘ Prod.snd) =
      J.map g ∘ₘ ((lam.prod uniformUnit).restrict (A ×ˢ univ)) := by
  ext B hB
  have hS : MeasurableSet (A ×ˢ (univ : Set ℝ)) := hA.prod MeasurableSet.univ
  have hE : (g ∘ Prod.snd : (Y × ℝ) × T → X) ⁻¹' B ∩ ((A ×ˢ univ) ×ˢ univ) =
      (A ×ˢ univ) ×ˢ (g ⁻¹' B) := by
    ext p
    simp [and_comm]
  rw [Measure.map_apply (hg.comp measurable_snd) hB, Measure.restrict_apply ((hg.comp measurable_snd) hB),
    hE, Measure.compProd_apply_prod hS (hg hB), Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp_rw [Kernel.map_apply' _ hg _ hB]

/-- The two-stage construction consumes exactly the specified active-slot
task measures for every fixed pair of hidden seeds. The same sampler has
the specified joint conditional law for every fixed office label. -/
theorem exact_population_active_slots {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    [Nonempty T] [StandardBorelSpace W] [Nonempty W]
    (G : Measure Z) [IsFiniteMeasure G] (D : Kernel Z W) [IsMarkovKernel D]
    (n : ℕ) (J : Kernel ((Z × W) × ℝ) (Fin n → T)) [IsMarkovKernel J]
    (A : Fin n → Set (Z × W)) (hA : ∀ j, MeasurableSet (A j))
    (tau : Fin n → Measure T)
    (htau : ∀ j, J.map (fun t => t j) ∘ₘ
      (((G ⊗ₘ D).prod uniformUnit).restrict (A j ×ˢ univ)) = tau j) :
    ∃ assign : Z × (UnitAddCircle × UnitAddCircle) × (UnitAddCircle × UnitAddCircle) →
        W × ℝ × (Fin n → T), Measurable assign ∧
      (∀ z labels, ((volume : Measure UnitAddCircle).prod volume).map
        (fun seeds => assign (z,labels,seeds)) =
        (D ⊗ₖ (Kernel.const (Z × W) uniformUnit ⊗ₖ J)) z) ∧
      (∀ seeds, (G.prod ((volume : Measure UnitAddCircle).prod volume)).map
        (fun p => let a := assign (p.1,p.2,seeds); (((p.1,a.1),a.2.1),a.2.2)) =
        ((G ⊗ₘ D).prod uniformUnit) ⊗ₘ J) ∧
      ∀ seeds j, ((G.prod ((volume : Measure UnitAddCircle).prod volume)).restrict
        {p | (p.1,(assign (p.1,p.2,seeds)).1) ∈ A j}).map
        (fun p => (assign (p.1,p.2,seeds)).2.2 j) = tau j := by
  let P : Kernel (Z × W) (ℝ × (Fin n → T)) := Kernel.const (Z × W) uniformUnit ⊗ₖ J
  obtain ⟨assign,ha,hpop,hlabel⟩ := twoStage_population D P
  have hm (seeds : UnitAddCircle × UnitAddCircle) :
      Measurable (fun p : Z × (UnitAddCircle × UnitAddCircle) => assign (p.1,p.2,seeds)) :=
    ha.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let U := (volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)
  let b := fun p : Z × W × ℝ × (Fin n → T) => (((p.1,p.2.1),p.2.2.1),p.2.2.2)
  have hb : Measurable b := by fun_prop
  have hjoint (seeds : UnitAddCircle × UnitAddCircle) :
      (G.prod U).map (fun p => let a := assign (p.1,p.2,seeds); b (p.1,a)) =
        ((G ⊗ₘ D).prod uniformUnit) ⊗ₘ J := by
    have hh := tagged_sampler_law G U (D ⊗ₖ P)
      (fun p => assign (p.1,p.2,seeds)) (hm seeds) (fun z => hpop z seeds)
    change (G.prod U).map (b ∘ fun p => (p.1,assign (p.1,p.2,seeds))) = _
    rw [← Measure.map_map hb (measurable_fst.prodMk (hm seeds)),hh]
    change (G ⊗ₘ (D ⊗ₖ P)).map
      (MeasurableEquiv.prodAssoc.symm ∘ MeasurableEquiv.prodAssoc.symm) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
      Measure.compProd_assoc,show P = Kernel.const (Z × W) uniformUnit ⊗ₖ J from rfl,
      portfolio_joint_law]
  refine ⟨assign,ha,hlabel,hjoint,?_⟩
  intro seeds j
  let g := fun p : Z × (UnitAddCircle × UnitAddCircle) =>
    let a := assign (p.1,p.2,seeds); b (p.1,a)
  have hg : Measurable g := hb.comp (measurable_fst.prodMk (hm seeds))
  have hS : MeasurableSet ((A j ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (Fin n → T))) :=
    ((hA j).prod MeasurableSet.univ).prod MeasurableSet.univ
  have hr := active_joint_task_law (G ⊗ₘ D) J (A j) (hA j)
    (fun t => t j) (measurable_pi_apply j)
  rw [← hjoint seeds,Measure.restrict_map hg hS, Measure.map_map
    ((measurable_pi_apply j).comp measurable_snd) hg,htau j] at hr
  change ((G.prod U).restrict {p | (p.1,(assign (p.1,p.2,seeds)).1) ∈ A j}).map
    (fun p => (assign (p.1,p.2,seeds)).2.2 j) = tau j
  have he : g ⁻¹' ((A j ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (Fin n → T))) =
      {p | (p.1,(assign (p.1,p.2,seeds)).1) ∈ A j} := by
    ext p
    simp [g,b]
  rw [he] at hr
  exact hr

end
end ResearchNotes.CountervailingPower
