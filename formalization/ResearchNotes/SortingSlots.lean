import ResearchNotes.ExactPopulation
import ResearchNotes.WorkloadSelection

/-! Construct actual slot submeasures from a sorting and workload lottery,
and recover the type-task sorting by forgetting workload labels. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W T : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace T]
local notation "Y" => Z × W

/-- Task law of an active slot, preserving its public cell. -/
def sortedSlot (G : Measure Z) (D : Kernel Z W) (C : Kernel Z T) (A : Set Y) :
    Measure (Y × T) :=
  ((G ⊗ₘ D).restrict A) ⊗ₘ (C.comap Prod.fst measurable_fst)

variable {L H : ℝ}
local notation "I" => Set.Icc L H

/-- The value kernel of a slot whose prior depends on the office type,
not its randomly selected workload. -/
def sortedValue (C : Kernel Z T) (v : Z × T → I) (_hv : Measurable v) : Kernel Y I :=
  (((Kernel.id : Kernel Z Z) ×ₖ C).map v).comap Prod.fst measurable_fst

instance sortedValue_markov (C : Kernel Z T) [IsMarkovKernel C] (v : Z × T → I)
    (hv : Measurable v) : IsMarkovKernel (sortedValue (W := W) C v hv) := by
  unfold sortedValue
  letI : IsMarkovKernel (((Kernel.id : Kernel Z Z) ×ₖ C).map v) := Kernel.IsMarkovKernel.map _ hv
  infer_instance

theorem sortedValue_row (C : Kernel Z T) [IsMarkovKernel C] (v : Z × T → I)
    (hv : Measurable v) (y : Y) :
    sortedValue C v hv y = (C y.1).map (fun t => v (y.1,t)) := by
  change (((Kernel.id : Kernel Z Z) ×ₖ C).map v) y.1 = _
  have hm : Measurable (Prod.mk y.1 : T → Z × T) := measurable_const.prodMk measurable_id
  rw [Kernel.map_apply _ hv,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map hv hm]
  rfl

/-- Exact tagged prior for a slot, constructed from the workload lottery and
the sorting conditional task law, rather than supplied as an assumption. -/
theorem sortedSlot_values (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D] (C : Kernel Z T) [IsMarkovKernel C]
    (A : Set Y) (v : Z × T → I) (hv : Measurable v) :
    (sortedSlot G D C A).map (fun p => (p.1,v (p.1.1,p.2))) =
      ((G ⊗ₘ D).restrict A) ⊗ₘ (sortedValue C v hv) := by
  have hf : Measurable (fun p : Y × T => (p.1,v (p.1.1,p.2))) :=
    measurable_fst.prodMk (hv.comp (measurable_fst.fst.prodMk measurable_snd))
  ext B hB
  rw [sortedSlot,Measure.map_apply hf hB,Measure.compProd_apply (hf hB),
    Measure.compProd_apply hB]
  apply lintegral_congr
  intro y
  rw [sortedValue_row C v hv y]
  have hrow : Measurable (fun t => v (y.1,t)) := hv.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hrow (measurable_prodMk_left hB)]
  rfl

/-- Forget a public workload label: the resulting type-task measure is
the sorting task law weighted by the probability that this slot is active. -/
theorem sortedSlot_forgetWorkload (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D] (C : Kernel Z T) [IsMarkovKernel C]
    (A : Set Y) (hA : MeasurableSet A) :
    (sortedSlot G D C A).map (fun p => (p.1.1,p.2)) =
      (G.withDensity (fun z => D z (Prod.mk z ⁻¹' A))) ⊗ₘ C := by
  have hact := Kernel.measurable_kernel_prodMk_left (κ := D) hA
  have hbound : ∫⁻ z, D z (Prod.mk z ⁻¹' A) ∂G ≠ ∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top G Set.univ)
    calc
      (∫⁻ z, D z (Prod.mk z ⁻¹' A) ∂G) ≤ ∫⁻ _ : Z, 1 ∂G :=
        lintegral_mono (fun z => by simpa only [measure_univ] using
          (measure_mono (subset_univ (Prod.mk z ⁻¹' A)) : D z (Prod.mk z ⁻¹' A) ≤ D z univ))
      _ = G univ := by simp
  letI : IsFiniteMeasure (G.withDensity (fun z => D z (Prod.mk z ⁻¹' A))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]; exact hbound.lt_top⟩
  have hf : Measurable (fun p : Y × T => (p.1.1,p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  ext B hB
  rw [sortedSlot,Measure.map_apply hf hB,Measure.compProd_apply (hf hB),Measure.compProd_apply hB]
  have hsec := Kernel.measurable_kernel_prodMk_left (κ := C) hB
  change (∫⁻ y : Y in A, C y.1 (Prod.mk y.1 ⁻¹' B) ∂(G ⊗ₘ D)) = _
  have hme : Measurable (fun y : Y => C y.1 (Prod.mk y.1 ⁻¹' B)) := hsec.comp measurable_fst
  rw [lintegral_withDensity_eq_lintegral_mul _ hact hsec, ← lintegral_indicator hA,
    Measure.lintegral_compProd (hme.indicator hA)]
  apply lintegral_congr
  intro z
  have he : (fun w => A.indicator (fun y : Y => C y.1 (Prod.mk y.1 ⁻¹' B)) (z,w)) =
      (Prod.mk z ⁻¹' A).indicator (fun _ : W => C z (Prod.mk z ⁻¹' B)) := by
    funext w
    by_cases hw : (z,w) ∈ A <;> simp [hw]
  change (∫⁻ w, A.indicator (fun y : Y => C y.1 (Prod.mk y.1 ⁻¹' B)) (z,w) ∂D z) = _
  rw [he,lintegral_indicator_const (measurable_prodMk_left hA),mul_comm]
  rfl

/-- A whole category's slot submeasures use exactly the type-task sorting
weighted by total expected workload, by finite additivity. -/
theorem sorting_slot_sum (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D] (C : Kernel Z T) [IsMarkovKernel C]
    (n : ℕ) (A : Fin n → Set Y) (hA : ∀ j, MeasurableSet (A j)) :
    (∑ j, (sortedSlot G D C (A j)).map (fun p => (p.1.1,p.2))) =
      (G.withDensity (fun z => ∑ j, D z (Prod.mk z ⁻¹' A j))) ⊗ₘ C := by
  have hm (j : Fin n) : Measurable (fun z => D z (Prod.mk z ⁻¹' A j)) :=
    Kernel.measurable_kernel_prodMk_left (κ := D) (hA j)
  have hs : Measurable (fun z => ∑ j, D z (Prod.mk z ⁻¹' A j)) :=
    Finset.measurable_sum _ (fun j _ => hm j)
  have hbound (j : Fin n) (z : Z) : D z (Prod.mk z ⁻¹' A j) ≤ 1 := by
    simpa only [measure_univ] using
      (measure_mono (subset_univ (Prod.mk z ⁻¹' A j)) : D z (Prod.mk z ⁻¹' A j) ≤ D z univ)
  letI : IsFiniteMeasure (G.withDensity (fun z => ∑ j, D z (Prod.mk z ⁻¹' A j))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lt_of_le_of_lt (lintegral_mono (g := fun _ : Z => (n : ℝ≥0∞)) (fun z => ?_))
    · simp [ENNReal.mul_lt_top (by simp : (n : ℝ≥0∞) < ∞) (measure_lt_top G univ)]
    · calc
        (∑ j, D z (Prod.mk z ⁻¹' A j)) ≤ ∑ _ : Fin n, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum (fun j _ => hbound j z)
        _ = n := by simp
  letI (j : Fin n) : IsFiniteMeasure (G.withDensity (fun z => D z (Prod.mk z ⁻¹' A j))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono (g := fun _ : Z => 1) (hbound j)) (by simp)
  ext B hB
  rw [Measure.finset_sum_apply]
  simp_rw [sortedSlot_forgetWorkload G D C _ (hA _),Measure.compProd_apply hB,
    lintegral_withDensity_eq_lintegral_mul _ (hm _) (Kernel.measurable_kernel_prodMk_left (κ := C) hB)]
  rw [lintegral_withDensity_eq_lintegral_mul _ hs (Kernel.measurable_kernel_prodMk_left (κ := C) hB)]
  change (∑ j, ∫⁻ z, D z (Prod.mk z ⁻¹' A j) * C z (Prod.mk z ⁻¹' B) ∂G) =
    ∫⁻ z, (∑ j, D z (Prod.mk z ⁻¹' A j)) * C z (Prod.mk z ⁻¹' B) ∂G
  rw [← lintegral_finset_sum _ (fun j _ => (hm j).mul (Kernel.measurable_kernel_prodMk_left (κ := C) hB))]
  apply lintegral_congr
  intro z
  rw [Finset.sum_mul]

local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)

/-- Optimal scalar experiments are selected by category and office type,
not by workload or slot. This is the fixed-sorting implementation step
of Theorem 1(ii), at the portfolio-kernel level. -/
theorem optimal_sorted_regrouping {Cat : Type*}
    [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
    [MetricSpace W] [CompactSpace W] [BorelSpace W]
    [StandardBorelSpace (Y × T)] [Nonempty (Y × T)]
    (hL : L ≤ 0) (hH : 0 ≤ H) (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D]
    (C : Cat → Kernel Z T) (hC : ∀ i, IsMarkovKernel (C i))
    (v : Cat → Z × T → I) (hv : ∀ i, Measurable (v i))
    (n : ℕ) (cat : Fin n → Cat) (A : Fin n → Set Y) :
    ∃ s : Cat → Z → Shape, (∀ i, Measurable (s i)) ∧
      (∀ i z, ScalarConvexOrder (shapeLaw hL hH (s i z))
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
            shapeRankValue (s (cat j) u.1.1) u.2 := by
  classical
  let F₀ : Cat → Kernel Z I := fun i => ((Kernel.id : Kernel Z Z) ×ₖ C i).map (v i)
  have hF₀ (i : Cat) : IsMarkovKernel (F₀ i) := by
    letI := hC i
    exact Kernel.IsMarkovKernel.map _ (hv i)
  have hex (i : Cat) := @conditional_optimal_shape L H Z _ hL hH (F₀ i) (hF₀ i)
  choose s hs Q₀ hQ₀ p hp hm using hex
  let Q : Fin n → Kernel Y I := fun j => (Q₀ (cat j)).comap Prod.fst measurable_fst
  let F : Fin n → Kernel Y I := fun j => sortedValue (C (cat j)) (v (cat j)) (hv (cat j))
  have hQ (j : Fin n) : IsMarkovKernel (Q j) := by
    letI := hQ₀ (cat j)
    change IsMarkovKernel ((Q₀ (cat j)).comap Prod.fst measurable_fst)
    infer_instance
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
  let s' : Fin n → Y → Shape := fun j y => s (cat j) y.1
  have hs' (j : Fin n) : Measurable (s' j) := (hs (cat j)).comp measurable_fst
  have hmap (j : Fin n) : ((lam.restrict (A j)).prod uniformUnit).map
      (taggedShapeRank hL hH (s' j)) = (lam.restrict (A j)) ⊗ₘ Q j := by
    letI := hQ j
    exact finite_taggedShapeRank_law hL hH _ _ (hs' j) (Q j)
      (fun y => congrArg ProbabilityMeasure.toMeasure (hm (cat j) y.1).1)
  have hcx (j : Fin n) : ∀ᵐ y ∂(lam.restrict (A j)),
      ScalarConvexOrder (@rowLaw L H Y _ (Q j) (hQ j) y)
        (@rowLaw L H Y _ (F j) (hF j) y) := by
    apply Eventually.of_forall
    intro y
    exact (hm (cat j) y.1).2.1
  obtain ⟨J,hJ,hJlaw,htag,hmean⟩ := variable_conditional_task_regrouping (hL.trans hH)
    lam n A Q F hQ hF hcx (fun j => taggedShapeRank hL hH (s' j))
    (fun j => taggedShapeRank_measurable hL hH _ (hs' j)) (fun _ _ => rfl) hmap tau htfin f hf htau
  refine ⟨s,hs,?_,J,hJ,hJlaw,htag,?_⟩
  · intro i z
    exact ⟨(hm i z).1 ▸ (hm i z).2.1,(hm i z).1 ▸ (hm i z).2.2.1⟩
  · intro j
    filter_upwards [hmean j] with u hu
    exact hu.trans (shapeRank_eq hL hH (s' j u.1) u.2)

/-- Fixed sorting: choose optimal scalar laws once per type/category,
construct all active slots jointly, then realize them using hidden seeds.
The entire tagged task population is preserved in each realization.
The statement is measure-level (task characteristics), not an injective
bijection of individual physical task copies. -/
theorem optimal_sorted_population {Cat : Type*}
    [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
    [MetricSpace W] [CompactSpace W] [BorelSpace W]
    [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace (Y × T)] [Nonempty (Y × T)]
    (hL : L ≤ 0) (hH : 0 ≤ H) (G : Measure Z) [IsFiniteMeasure G]
    (D : Kernel Z W) [IsMarkovKernel D]
    (C : Cat → Kernel Z T) (hC : ∀ i, IsMarkovKernel (C i))
    (v : Cat → Z × T → I) (hv : ∀ i, Measurable (v i))
    (n : ℕ) (cat : Fin n → Cat) (A : Fin n → Set Y) (hA : ∀ j, MeasurableSet (A j)) :
    ∃ s : Cat → Z → Shape, (∀ i, Measurable (s i)) ∧
      (∀ i z, ScalarConvexOrder (shapeLaw hL hH (s i z))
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
            shapeRankValue (s (cat j) u.1.1) u.2) ∧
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
    optimal_sorted_regrouping hL hH G D C hC v hv n cat A
  letI := hJ
  exact ⟨s,hs,hsopt,J,hJ,htag,hmean,exact_population_active_slots G D n J A hA _ hJlaw⟩

open Classical in
/-- For a finite workload set the sum of probabilities of active slots
equals the expected count of active slots. -/
theorem active_slot_mass_eq_mean [Fintype W] [MeasurableSingletonClass W]
    (mu : Measure W) [IsProbabilityMeasure mu] (n : ℕ)
    (A : Fin n → Set W) (count : W → ℕ)
    (hc : ∀ w, (Finset.univ.filter (fun j => w ∈ A j)).card = count w) :
    (∑ j, mu (A j)) = ENNReal.ofReal (∑ w, (mu {w}).toReal * (count w : ℝ)) := by
  classical
  have he (j : Fin n) : A j = ⋃ w ∈ Finset.univ.filter (fun w => w ∈ A j), ({w} : Set W) := by
    ext w
    simp
  have hmu (j : Fin n) : mu (A j) = ∑ w, if w ∈ A j then mu {w} else 0 := by
    conv_lhs => rw [he j]
    rw [measure_biUnion_finset]
    · rw [Finset.sum_filter]
    · intro x hx y hy hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro w hw
      exact measurableSet_singleton w
  simp_rw [hmu]
  rw [Finset.sum_comm]
  have hcount (w : W) : (∑ j : Fin n, if w ∈ A j then mu {w} else 0) =
      mu {w} * (count w : ℝ≥0∞) := by
    rw [← Finset.sum_filter,Finset.sum_const,hc w,nsmul_eq_mul,mul_comm]
  simp_rw [hcount]
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))]
  apply Finset.sum_congr rfl
  intro w hw
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_natCast]

open Classical in
/-- Given a workload lottery with the prescribed mean load, the sum of
its active-slot task populations is precisely the prescribed sorting. -/
theorem sorting_slot_sum_given_mean [Fintype W] [MeasurableSingletonClass W]
    (G : Measure Z) [IsFiniteMeasure G] (D : Kernel Z W) [IsMarkovKernel D]
    (C : Kernel Z T) [IsMarkovKernel C] (n : ℕ) (A : Fin n → Set Y)
    (hA : ∀ j, MeasurableSet (A j)) (count : W → ℕ) (m : Z → ℝ)
    (hc : ∀ z w, (Finset.univ.filter (fun j => (z,w) ∈ A j)).card = count w)
    (hm : ∀ z, (∑ w, (D z {w}).toReal * (count w : ℝ)) = m z) :
    (∑ j, (sortedSlot G D C (A j)).map (fun p => (p.1.1,p.2))) =
      (G.withDensity (fun z => ENNReal.ofReal (m z))) ⊗ₘ C := by
  classical
  rw [sorting_slot_sum G D C n A hA]
  have he : (fun z => ∑ j, D z (Prod.mk z ⁻¹' A j)) = fun z => ENNReal.ofReal (m z) := by
    funext z
    rw [← hm z]
    exact active_slot_mass_eq_mean (D z) n (fun j => Prod.mk z ⁻¹' A j) count (hc z)
  rw [he]

end
end ResearchNotes.CountervailingPower
