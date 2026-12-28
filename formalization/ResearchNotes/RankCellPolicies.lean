import ResearchNotes.DependentSorting
import ResearchNotes.FixedSortingEconomics

/-! Actual value and posterior laws of the heterogeneous rank policy.
All means refer to the physical characteristic vector and actual type. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W Cat : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [Fintype W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MetricSpace (Θ i)] [∀ i, MeasurableSpace (Θ i)]
  [∀ i, BorelSpace (Θ i)]
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "FM" => FiniteMeasure
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)
local notation "E" => Set.Icc (0 : ℝ) 1
variable (d : W → Cat → ℕ)
local notation "T" => SlotCharacteristics Θ d
local notation "Cell" => CharCell Z ℝ Θ d

def rankCellValue (w : W) (v : ∀ i, C(Θ i × Z,I)) (p : Cell w) :
    ActiveSlots d w → I := fun j => v j.1 (p.2 j,p.1.1)

theorem rankCellValue_measurable (w : W) (v : ∀ i, C(Θ i × Z,I)) :
    Measurable (rankCellValue d w v) :=
  measurable_pi_lambda _ fun j =>
    (v j.1).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd |>.prodMk measurable_fst.fst)

def rankCellValueKernel (w : W) (v : ∀ i, C(Θ i × Z,I))
    (J : Kernel (Z × ℝ) (T w)) : Kernel (Z × ℝ) (ActiveSlots d w → I) :=
  ((Kernel.id : Kernel (Z × ℝ) (Z × ℝ)) ×ₖ J).map (rankCellValue d w v)

instance rankCellValueKernel_markov (w : W) (v : ∀ i, C(Θ i × Z,I))
    (J : Kernel (Z × ℝ) (T w)) [IsMarkovKernel J] :
    IsMarkovKernel (rankCellValueKernel d w v J) :=
  Kernel.IsMarkovKernel.map _ (rankCellValue_measurable d w v)

theorem rankCellValueKernel_row (w : W) (v : ∀ i, C(Θ i × Z,I))
    (J : Kernel (Z × ℝ) (T w)) [IsMarkovKernel J] (u : Z × ℝ) :
    rankCellValueKernel d w v J u = (J u).map (fun t => rankCellValue d w v (u,t)) := by
  have hm : Measurable (Prod.mk u : T w → Cell w) := measurable_const.prodMk measurable_id
  unfold rankCellValueKernel
  rw [Kernel.map_apply _ (rankCellValue_measurable d w v),Kernel.prod_apply,Kernel.id_apply,
    Measure.dirac_prod,Measure.map_map (rankCellValue_measurable d w v) hm]
  rfl

theorem rankCellValueLaw_of_kernel (l : W → FM Z) (v : ∀ i, C(Θ i × Z,I))
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)] (w : W) :
    (populationValueLaw d (rankCellPopulation d l J) (fun i => v i) w :
        Measure ((Z × ℝ) × (ActiveSlots d w → I))) =
      ((l w : Measure Z).prod uniformUnit) ⊗ₘ rankCellValueKernel d w v (J w) := by
  change (((l w : Measure Z).prod uniformUnit) ⊗ₘ J w).map
    (fun p => (p.1,rankCellValue d w v p)) = _
  have hf : Measurable (fun p : Cell w => (p.1,rankCellValue d w v p)) :=
    measurable_fst.prodMk (rankCellValue_measurable d w v)
  ext B hB
  rw [Measure.map_apply hf hB,Measure.compProd_apply (hf hB),Measure.compProd_apply hB]
  apply lintegral_congr
  intro u
  have hm : Measurable (fun t : T w => rankCellValue d w v (u,t)) :=
    (rankCellValue_measurable d w v).comp (measurable_const.prodMk measurable_id)
  rw [rankCellValueKernel_row,Measure.map_apply hm (measurable_prodMk_left hB)]
  rfl

/-- The actual conditional mean is the entire common-rank vector, almost
everywhere under the cell's population law. -/
theorem rankCellConditionalMean_eq (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (l : W → FM Z) (v : ∀ i, C(Θ i × Z,I)) (s : Cat → Z → Shape)
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)]
    (hmean : ∀ w, ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j : ActiveSlots d w,
        (∫ t, (v j.1 (t j,u.1)).1 ∂J w u) = (shiftedRank hL hH e (s j.1 u.1) u.2).1)
    (w : W) :
    ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit),
      cellConditionalMean (rankCellValueKernel d w v (J w)) u =
        rankVector hL hH e (categoryShape d (fun i => s i u.1) w) u.2 := by
  filter_upwards [hmean w] with u hu
  funext j
  apply Subtype.ext
  change (∫ x, (x j).1 ∂rankCellValueKernel d w v (J w) u) = _
  have hm : Measurable (fun t : T w => rankCellValue d w v (u,t)) :=
    (rankCellValue_measurable d w v).comp (measurable_const.prodMk measurable_id)
  have hv : Continuous (fun x : ActiveSlots d w → I => (x j).1) :=
    continuous_subtype_val.comp (continuous_apply j)
  rw [rankCellValueKernel_row,integral_map hm.aemeasurable hv.aestronglyMeasurable]
  exact hu j

theorem rankCellPosteriorLaw_eq (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (l : W → FM Z) (v : ∀ i, C(Θ i × Z,I)) (s : Cat → Z → Shape)
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)]
    (hmean : ∀ w, ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j : ActiveSlots d w,
        (∫ t, (v j.1 (t j,u.1)).1 ∂J w u) = (shiftedRank hL hH e (s j.1 u.1) u.2).1)
    (w : W) :
    ∀ᵐ z ∂(l w : Measure Z),
      cellKernelLaw d w (actualCellPosterior d w (Kernel.const Z uniformUnit)
        (rankCellValueKernel d w v (J w))) z =
        sortingRankLaw hL hH e d (fun i => s i z) w := by
  filter_upwards [Measure.ae_ae_of_ae_prod (rankCellConditionalMean_eq d hL hH e l v s J hmean w)] with z hz
  apply ProbabilityMeasure.toMeasure_injective
  unfold cellKernelLaw actualCellPosterior sortingRankLaw rankVectorLaw
  change forgetSignalKernel (Kernel.const Z uniformUnit) (Kernel.deterministic
    (cellConditionalMean (rankCellValueKernel d w v (J w))) (cellConditionalMean_measurable _)) z =
      uniformUnit.map (rankVector hL hH e (categoryShape d (fun i => s i z) w))
  rw [forgetSignal_deterministic_row,Kernel.const_apply]
  exact Measure.map_congr hz


variable [Nonempty Z] [∀ i, CompactSpace (Θ i)] [∀ i, Nonempty (Θ i)]

/-- Every feasible sorting has a joint rank implementation in its actual
heterogeneous workload cells, with category-optimal shapes chosen once
per public type and category. -/
theorem feasible_sort_rank_cells (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (G : FM Z) (Gd : W → FM Z) (task : ∀ i, FM (Θ i))
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (v : ∀ i, C(Θ i × Z,I)) (hf : SortFeasible d G Gd task l γ) :
    ∃ C : ∀ i, Kernel Z (Θ i), ∃ hC : ∀ i, IsMarkovKernel (C i),
    letI := hC
    ∃ s : Cat → Z → Shape, (∀ i, Measurable (s i)) ∧
      (∀ i z, scalarSurplus (shapeLaw hL hH (s i z)) =
        scalarValue (rowLaw (characteristicValueKernel (C i) (v i)) z)) ∧
      SortPrior (L := L) (H := H) d v l γ (fun i => characteristicValueKernel (C i) (v i)) ∧
      ∃ J : ∀ w, Kernel (Z × ℝ) (T w), ∃ hJ : ∀ w, IsMarkovKernel (J w),
      letI := hJ
      populationWorkload d (rankCellPopulation d l J) = l ∧
      populationSorting d (rankCellPopulation d l J) = γ ∧
      (∀ w, ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j : ActiveSlots d w,
        (∫ t, (v j.1 (t j,u.1)).1 ∂J w u) = (shiftedRank hL hH e (s j.1 u.1) u.2).1) := by
  classical
  obtain ⟨C,hC,hCtag,hF⟩ := sorting_characteristic_prior d G Gd task v l γ hf
  letI := hC
  have hex (i : Cat) := conditional_optimal_shape hL hH (characteristicValueKernel (C i) (v i))
  choose s hs Q hQ p hp hm using hex
  have hcx (i : Cat) (z : Z) : ScalarConvexOrder (shiftedLaw hL hH e (s i z))
      (rowLaw (characteristicValueKernel (C i) (v i)) z) :=
    fun f hf => (shiftedLaw_contraction hL hH e (s i z) f hf).trans
      (((hm i z).1 ▸ (hm i z).2.1 : ScalarConvexOrder (shapeLaw hL hH (s i z))
        (rowLaw (characteristicValueKernel (C i) (v i)) z)) f hf)
  obtain ⟨J,hJ,hJtag,hJmean⟩ := shifted_dependent_cells d hL hH e l C v s hs hcx
  letI := hJ
  refine ⟨C,hC,s,hs,?_,hF,J,hJ,rankCellPopulation_office d l J,
    rankCellPopulation_sorting d l γ C J hCtag hJtag,hJmean⟩
  intro i z
  exact (hm i z).1 ▸ (hm i z).2.2.1

variable [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Transfer actual rank-law equality from the workload cell measure
to the office population on precisely the occupied cells. -/
theorem rankCellPosterior_occupied (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (G : FM Z) (l : W → FM Z) (D : Kernel Z W)
    (hDr : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (l w : Measure Z))
    (v : ∀ i, C(Θ i × Z,I)) (s : Cat → Z → Shape)
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)]
    (hmean : ∀ w, ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j : ActiveSlots d w,
        (∫ t, (v j.1 (t j,u.1)).1 ∂J w u) = (shiftedRank hL hH e (s j.1 u.1) u.2).1) :
    ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      cellKernelLaw d w (actualCellPosterior d w (Kernel.const Z uniformUnit)
        (rankCellValueKernel d w v (J w))) z =
        sortingRankLaw hL hH e d (fun i => s i z) w := by
  apply ae_all_iff.mpr
  intro w
  have h := rankCellPosteriorLaw_eq d hL hH e l v s J hmean w
  rw [← hDr w,ae_withDensity_iff (D.measurable_coe (measurableSet_singleton w))] at h
  filter_upwards [h] with z hz hp
  apply hz
  intro he
  rw [he,ENNReal.toReal_zero] at hp
  exact (lt_irrefl 0 hp)

/-- All maximizing supplier responses to the actual characteristic-cell
policy at a positive shift give the paper's exact perturbed surplus.
This uses the actual posterior, not a postulated rank law. -/
theorem actual_rank_guarantee (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (he : 0 < e.1)
    (G : FM Z) (l : W → FM Z) (D : Kernel Z W)
    (hDr : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (l w : Measure Z))
    (v : ∀ i, C(Θ i × Z,I)) (s : Cat → Z → Shape)
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)]
    (hmean : ∀ w, ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j : ActiveSlots d w,
        (∫ t, (v j.1 (t j,u.1)).1 ∂J w u) = (shiftedRank hL hH e (s j.1 u.1) u.2).1)
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)]
    (hs : ∀ i z, scalarSurplus (shapeLaw hL hH (s i z)) = scalarValue (rowLaw (F i) z))
    (m : ∀ w, Z → CellMenu L H (ActiveSlots d w)) (B : ℝ)
    (hSP : ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      (m w z).optimal (cellKernelLaw d w (actualCellPosterior d w (Kernel.const Z uniformUnit)
        (rankCellValueKernel d w v (J w))) z)) :
    B + (∫ z, ∑ w, (D z {w}).toReal * ∫ x, (m w z).utility x
      ∂(actualCellPosterior d w (Kernel.const Z uniformUnit) (rankCellValueKernel d w v (J w)) z)
        ∂(G : Measure Z)) =
      B + (1-e.1)*(∫ z, ∑ i, meanLoad d (fun w => (D z {w}).toReal) i *
        scalarValue (rowLaw (F i) z) ∂(G : Measure Z)) := by
  have hq := rankCellPosterior_occupied d hL hH e G l D hDr v s J hmean
  have hSP' : ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      (m w z).optimal (sortingRankLaw hL hH e d (fun i => s i z) w) := by
    filter_upwards [hq,hSP] with z hz hm w hp
    rw [← hz w hp]
    exact hm w hp
  have hi := sorting_guaranteed_integrated hL hH e he (G : Measure Z) d
    (fun z w => (D z {w}).toReal) (fun z i => s i z) (fun z i => rowLaw (F i) z) B m (by
      filter_upwards [hSP'] with z hz
      exact ⟨fun _ => ENNReal.toReal_nonneg,fun i => hs i z,hz⟩)
  rw [← hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [hq] with z hz
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : (D z {w}).toReal = 0
  · simp [h]
  · have hp : 0 < (D z {w}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
    congr 1
    have hh := congrArg ProbabilityMeasure.toMeasure (hz w hp)
    exact congrArg (fun μ : Measure (ActiveSlots d w → I) => ∫ x, (m w z).utility x ∂μ) hh


theorem sortingFloorMenu_joint_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (s : Cat → Z → Shape) (hs : ∀ i, Measurable (s i)) (w : W) :
    Measurable (fun p : Z × (ActiveSlots d w → I) =>
      (sortingFloorMenu hL hH e d (fun i => s i p.1) w).utility p.2) := by
  have hprice (j : ActiveSlots d w) : Measurable (fun z => shiftedFloor hL hH e (s j.1 z)) := by
    unfold shiftedFloor
    exact (measurable_const.mul (shapeFloor_continuous.measurable.comp (hs j.1))).add
      (measurable_const.mul ((shapeMean_continuous hL hH).measurable.comp (hs j.1)))
  have heq : (fun p : Z × (ActiveSlots d w → I) =>
      (sortingFloorMenu hL hH e d (fun i => s i p.1) w).utility p.2) =
      fun p => ∑ j, max ((p.2 j).1 - shiftedFloor hL hH e (s j.1 p.1)) 0 := by
    funext p
    let a : ActiveSlots d w → ℝ := fun j => shiftedFloor hL hH e (s j.1 p.1)
    change (∑ j, (p.2 j).1 * cellPostedAlloc a j p.2) -
      (∑ j, a j * cellPostedAlloc a j p.2) = ∑ j, max ((p.2 j).1-a j) 0
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul,cellPosted_term]
  rw [heq]
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)).sub
      ((hprice j).comp measurable_fst)).max measurable_const

/-- The posted-floor mechanism is also jointly measurable in allocation
and payment, not merely in its indirect utility. -/
theorem sortingFloorMenu_joint_contracts (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (s : Cat → Z → Shape) (hs : ∀ i, Measurable (s i)) (w : W) :
    (∀ j, Measurable (fun p : Z × (ActiveSlots d w → I) =>
      (sortingFloorMenu hL hH e d (fun i => s i p.1) w).q j p.2)) ∧
    Measurable (fun p : Z × (ActiveSlots d w → I) =>
      (sortingFloorMenu hL hH e d (fun i => s i p.1) w).p p.2) := by
  have hprice (j : ActiveSlots d w) : Measurable (fun z => shiftedFloor hL hH e (s j.1 z)) := by
    unfold shiftedFloor
    exact (measurable_const.mul (shapeFloor_continuous.measurable.comp (hs j.1))).add
      (measurable_const.mul ((shapeMean_continuous hL hH).measurable.comp (hs j.1)))
  have hq (j : ActiveSlots d w) : Measurable (fun p : Z × (ActiveSlots d w → I) =>
      (sortingFloorMenu hL hH e d (fun i => s i p.1) w).q j p.2) := by
    change Measurable (fun p : Z × (ActiveSlots d w → I) =>
      if shiftedFloor hL hH e (s j.1 p.1) ≤ (p.2 j).1 then (1:ℝ) else 0)
    exact Measurable.ite (measurableSet_le ((hprice j).comp measurable_fst)
      (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)))
      measurable_const measurable_const
  refine ⟨hq,?_⟩
  change Measurable (fun p : Z × (ActiveSlots d w → I) =>
    ∑ j, shiftedFloor hL hH e (s j.1 p.1) *
      (sortingFloorMenu hL hH e d (fun i => s i p.1) w).q j p.2)
  exact Finset.measurable_sum _ fun j _ => ((hprice j).comp measurable_fst).mul (hq j)

/-- The chosen separate floors constitute a jointly measurable maximizing
response on the actual occupied cells and attain the prescribed perturbed
value for every shift, including the unshifted optimum. -/
theorem actual_rank_floor (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (G : FM Z) (l : W → FM Z) (D : Kernel Z W)
    (hDr : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (l w : Measure Z))
    (v : ∀ i, C(Θ i × Z,I)) (s : Cat → Z → Shape) (hsm : ∀ i, Measurable (s i))
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)]
    (hmean : ∀ w, ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j : ActiveSlots d w,
        (∫ t, (v j.1 (t j,u.1)).1 ∂J w u) = (shiftedRank hL hH e (s j.1 u.1) u.2).1)
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)]
    (hs : ∀ i z, scalarSurplus (shapeLaw hL hH (s i z)) = scalarValue (rowLaw (F i) z))
    (B : ℝ) :
    (∀ w, Measurable (fun p : Z × (ActiveSlots d w → I) =>
      (sortingFloorMenu hL hH e d (fun i => s i p.1) w).utility p.2)) ∧
    (∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      (sortingFloorMenu hL hH e d (fun i => s i z) w).optimal
        (cellKernelLaw d w (actualCellPosterior d w (Kernel.const Z uniformUnit)
        (rankCellValueKernel d w v (J w))) z)) ∧
    B + (∫ z, ∑ w, (D z {w}).toReal * ∫ x,
      (sortingFloorMenu hL hH e d (fun i => s i z) w).utility x
      ∂(actualCellPosterior d w (Kernel.const Z uniformUnit) (rankCellValueKernel d w v (J w)) z)
        ∂(G : Measure Z)) =
      B + (1-e.1)*(∫ z, ∑ i, meanLoad d (fun w => (D z {w}).toReal) i *
        scalarValue (rowLaw (F i) z) ∂(G : Measure Z)) := by
  have hq := rankCellPosterior_occupied d hL hH e G l D hDr v s J hmean
  refine ⟨sortingFloorMenu_joint_measurable d hL hH e s hsm,?_,?_⟩
  · filter_upwards [hq] with z hz w hp
    rw [hz w hp]
    exact sorting_floor_optimal hL hH e d (fun i => s i z) w
  · have hi := sorting_floor_integrated hL hH e (G : Measure Z) d
      (fun z w => (D z {w}).toReal) (fun z i => s i z) (fun z i => rowLaw (F i) z) B
      (Eventually.of_forall (fun z i => hs i z))
    rw [← hi]
    congr 1
    apply integral_congr_ae
    filter_upwards [hq] with z hz
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : (D z {w}).toReal = 0
    · simp [h]
    · have hp : 0 < (D z {w}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
      congr 1
      have hh := congrArg ProbabilityMeasure.toMeasure (hz w hp)
      exact congrArg (fun μ : Measure (ActiveSlots d w → I) =>
        ∫ x, (sortingFloorMenu hL hH e d (fun i => s i z) w).utility x ∂μ) hh


/-- Exact conversion of the rank-policy's procurement term into the
measure-valued sorting objective. -/
theorem rank_weighted_value (hLH : L ≤ H)
    (G : FM Z) (l : W → FM Z) (hl : (∑ w,l w) = G)
    (D : Kernel Z W) [IsMarkovKernel D]
    (hD : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G l w z)
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)] :
    (∫ z, ∑ i, meanLoad d (fun w => (D z {w}).toReal) i *
      scalarValue (rowLaw (F i) z) ∂(G : Measure Z)) =
      ∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z) := by
  classical
  let α : Z → W → ℝ := fun z w => (D z {w}).toReal
  have hm (i : Cat) : Measurable (fun z => meanLoad d (α z) i) :=
    Finset.measurable_sum _ fun w _ => ((D.measurable_coe (measurableSet_singleton w)).ennreal_toReal).mul measurable_const
  have ha (z : Z) (w : W) : α z w ≤ 1 := by
    have hh : D z {w} ≤ 1 := by
      simpa only [measure_univ] using (measure_mono (subset_univ ({w} : Set W)) (μ := D z))
    simpa [α] using ENNReal.toReal_mono ENNReal.one_ne_top hh
  have hab (i : Cat) (z : Z) : ‖meanLoad d (α z) i‖ ≤ ∑ w, (d w i : ℝ) := by
    unfold meanLoad
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun w _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)))]
    exact Finset.sum_le_sum (fun w _ => by simpa using mul_le_mul_of_nonneg_right (ha z w) (Nat.cast_nonneg (d w i) : (0 : ℝ) ≤ _))
  have hi (i : Cat) : Integrable (fun z => meanLoad d (α z) i * scalarValue (rowLaw (F i) z)) (G : Measure Z) :=
    (finite_row_value_integrable hLH (G : Measure Z) (F i)).bdd_mul
      (hm i).aestronglyMeasurable (Eventually.of_forall (hab i))
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [loadMeasure_integral_mean d G l hl i]
  apply integral_congr_ae
  filter_upwards [hD] with z hz
  simp only [α,hz]

end
end ResearchNotes.CountervailingPower
