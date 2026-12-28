import ResearchNotes.DependentSlots

/-! Implement a feasible sorting as exact heterogeneous workload-cell laws.
Each occupied slot has its actual characteristic and joint rank conditionals;
the sorting recovered from these joint laws is the given sorting. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W Cat : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
  [MeasurableSpace Z] [BorelSpace Z] [Fintype W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "FM" => FiniteMeasure
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)
local notation "E" => Set.Icc (0 : ℝ) 1
variable (d : W → Cat → ℕ)
abbrev SlotCharacteristics (Θ : Cat → Type*) (d : W → Cat → ℕ) (w : W) :=
  (j : ActiveSlots d w) → Θ j.1
local notation "T" => SlotCharacteristics Θ d
local notation "Cell" => CharCell Z ℝ Θ d

def rankCellPopulation (l : W → FM Z)
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)] (w : W) : FM (Cell w) :=
  ⟨((l w : Measure Z).prod uniformUnit) ⊗ₘ J w,inferInstance⟩

theorem rankCellPopulation_office (l : W → FM Z)
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)] :
    populationWorkload d (rankCellPopulation d l J) = l := by
  funext w
  apply FiniteMeasure.toMeasure_injective
  unfold populationWorkload rankCellPopulation
  change (((l w : Measure Z).prod uniformUnit) ⊗ₘ J w).map (fun p => p.1.1) = (l w : Measure Z)
  rw [← show (Prod.fst ∘ Prod.fst : Cell w → Z) = (fun p => p.1.1) from rfl,
    ← Measure.map_map measurable_fst measurable_fst]
  change ((((l w : Measure Z).prod uniformUnit) ⊗ₘ J w).fst).fst = _
  rw [Measure.fst_compProd,Measure.fst_prod]

theorem compProd_category_sum (l : W → FM Z) (i : Cat)
    (C : Kernel Z (Θ i)) [IsMarkovKernel C] :
    (∑ j : (Σ w : W, Fin (d w i)), (l j.1 : Measure Z) ⊗ₘ C) =
      (loadMeasure d l i : Measure Z) ⊗ₘ C := by
  classical
  have he : (∑ j : (Σ w : W, Fin (d w i)), (l j.1 : Measure Z)) = (loadMeasure d l i : Measure Z) := by
    rw [← FiniteMeasure.toMeasure_sum]
    congr 1
    unfold loadMeasure
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro w _
    simp [Nat.cast_smul_eq_nsmul]
  ext B hB
  rw [← he,Measure.finset_sum_apply,Measure.compProd_apply hB,
    lintegral_finset_sum_measure]
  simp_rw [Measure.compProd_apply hB]

/-- The heterogeneous kernel family consumes exactly the category
characteristic/type measure of the sorting. -/
theorem rankCellPopulation_sorting (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (C : ∀ i, Kernel Z (Θ i)) [∀ i, IsMarkovKernel (C i)]
    (J : ∀ w, Kernel (Z × ℝ) (T w)) [∀ w, IsMarkovKernel (J w)]
    (hC : ∀ i, (loadMeasure d l i : Measure Z) ⊗ₘ C i = (γ i : Measure (Θ i × Z)).map Prod.swap)
    (htag : ∀ w (j : ActiveSlots d w),
      ((((l w : Measure Z).prod uniformUnit) ⊗ₘ J w).map (fun p => (p.1.1,p.2 j))) =
        (l w : Measure Z) ⊗ₘ C j.1) :
    populationSorting d (rankCellPopulation d l J) = γ := by
  classical
  funext i
  apply FiniteMeasure.toMeasure_injective
  have hsum : (populationSorting d (rankCellPopulation d l J) i : Measure (Θ i × Z)).map Prod.swap =
      (∑ j : (Σ w : W, Fin (d w i)), (l j.1 : Measure Z) ⊗ₘ C i) := by
    have h := map_sum (FiniteMeasure.mapHom (f := (Prod.swap : Θ i × Z → Z × Θ i)) measurable_swap)
      (fun j : (Σ w : W, Fin (d w i)) => (rankCellPopulation d l J j.1).map
        (fun p => (p.2 ⟨i,j.2⟩,p.1.1))) Finset.univ
    unfold populationSorting
    change ((∑ j : (Σ w : W, Fin (d w i)), (rankCellPopulation d l J j.1).map
      (fun p => (p.2 ⟨i,j.2⟩,p.1.1)) : FM (Θ i × Z)).map Prod.swap : Measure (Z × Θ i)) = _
    -- rewrite the finite-measure sum, then compose the slot map with swap
    rw [show ((∑ j : (Σ w : W, Fin (d w i)), (rankCellPopulation d l J j.1).map
      (fun p => (p.2 ⟨i,j.2⟩,p.1.1)) : FM (Θ i × Z)).map Prod.swap) =
      ∑ j : (Σ w : W, Fin (d w i)), ((rankCellPopulation d l J j.1).map
      (fun p => (p.2 ⟨i,j.2⟩,p.1.1))).map Prod.swap from h, FiniteMeasure.toMeasure_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [rankCellPopulation,FiniteMeasure.toMeasure_map]
    have hm : Measurable (fun p : Cell j.1 => (p.2 ⟨i,j.2⟩,p.1.1)) :=
      ((measurable_pi_apply (⟨i,j.2⟩ : ActiveSlots d j.1)).comp measurable_snd).prodMk measurable_fst.fst
    rw [Measure.map_map measurable_swap hm]
    exact htag j.1 ⟨i,j.2⟩
  rw [compProd_category_sum d l i,hC i] at hsum
  exact (MeasurableEquiv.prodComm : Θ i × Z ≃ᵐ Z × Θ i).measurableEmbedding.map_injective hsum

/-- With specified optimal category shapes, implement every workload cell
jointly. All active slots have exactly their intended conditional mean
and category/type marginal, including zero-mass cells. -/
theorem shifted_dependent_cells (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (l : W → FM Z) (C : ∀ i, Kernel Z (Θ i)) [∀ i, IsMarkovKernel (C i)]
    (v : ∀ i, C(Θ i × Z,I)) (s : Cat → Z → Shape) (hs : ∀ i, Measurable (s i))
    (hcx : ∀ i z, ScalarConvexOrder (shiftedLaw hL hH e (s i z))
      (rowLaw (characteristicValueKernel (C i) (v i)) z)) :
    ∃ J : ∀ w, Kernel (Z × ℝ) (T w), ∃ hJ : ∀ w, IsMarkovKernel (J w),
      (∀ w (j : ActiveSlots d w), ((((l w : Measure Z).prod uniformUnit) ⊗ₘ J w).map
        (fun p => (p.1.1,p.2 j))) = (l w : Measure Z) ⊗ₘ C j.1) ∧
      ∀ w, ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j : ActiveSlots d w,
        (∫ t, (v j.1 (t j,u.1)).1 ∂J w u) = (shiftedRank hL hH e (s j.1 u.1) u.2).1 := by
  classical
  have hex (w : W) (j : ActiveSlots d w) := shifted_characteristic_slot hL hH e
    (l w : Measure Z) (C j.1) (v j.1) (s j.1) (hs j.1) (hcx j.1)
  choose A hA hAlaw hAmean using hex
  letI (w : W) (j : ActiveSlots d w) : IsMarkovKernel (A w j) := hA w j
  have hex' (w : W) := dependent_slot_kernel (A w)
  choose J hJ hJproj using hex'
  letI := hJ
  refine ⟨J,hJ,?_,?_⟩
  · intro w j
    have h := hAlaw w j
    have hf : Measurable (Prod.map id (fun t : T w => t j) : (Z × ℝ) × T w → (Z × ℝ) × Θ j.1) :=
      measurable_id.prodMap (measurable_pi_apply j)
    rw [← hJproj w j,Measure.compProd_map (measurable_pi_apply j),
      Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hf] at h
    exact h
  · intro w
    have hm : ∀ᵐ u ∂((l w : Measure Z).prod uniformUnit), ∀ j, _ :=
      ae_all_iff.mpr (hAmean w)
    filter_upwards [hm] with u hu j
    have hrow : (J w u).map (fun t => t j) = A w j u := by
      rw [← Kernel.map_apply _ (measurable_pi_apply j),hJproj w j]
    have hc : Continuous (fun t : Θ j.1 => (v j.1 (t,u.1)).1) :=
      continuous_subtype_val.comp ((v j.1).continuous.comp (continuous_id.prodMk continuous_const))
    rw [← hu j,← hrow,integral_map (measurable_pi_apply j).aemeasurable hc.aestronglyMeasurable]

end
end ResearchNotes.CountervailingPower
