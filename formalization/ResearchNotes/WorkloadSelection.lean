import ResearchNotes.CompactSelection
import ResearchNotes.KernelSampler
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex

/-! Measurable workload shares from membership in the pointwise convex hull
of a finite set of permitted workload vectors. -/
open Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W I : Type*} [MeasurableSpace Z] [Fintype W] [Fintype I]
local notation "Cube" => (W → Set.Icc (0 : ℝ) 1)

omit [Fintype I] in
/-- Regroup finite convex combinations onto the given workload labels. -/
theorem workload_weights_exists (d : W → I → ℝ) (A : Set W) (n : I → ℝ)
    (hn : n ∈ convexHull ℝ (d '' A)) :
    ∃ a : Cube, (∑ j, (a j).1) = 1 ∧
      (∀ j ∉ A, (a j).1 = 0) ∧ (∑ j, (a j).1 • d j) = n := by
  classical
  obtain ⟨ι, hι, w, v, hw0, hw1, hv, hvsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hn
  letI := hι
  choose k hkA hk using hv
  let a : W → ℝ := fun j => ∑ i ∈ Finset.univ.filter (fun i => k i = j), w i
  have ha0 (j : W) : 0 ≤ a j := Finset.sum_nonneg (fun i _ => hw0 i)
  have ha1 : ∑ j, a j = 1 := by
    change (∑ j, ∑ i ∈ Finset.univ.filter (fun i => k i = j), w i) = 1
    rw [Finset.sum_fiberwise Finset.univ k w,hw1]
  have hau (j : W) : a j ≤ 1 := by
    rw [← ha1]
    exact Finset.single_le_sum (fun j _ => ha0 j) (Finset.mem_univ j)
  refine ⟨fun j => ⟨a j,ha0 j,hau j⟩,ha1,?_,?_⟩
  · intro j hj
    change a j = 0
    apply Finset.sum_eq_zero
    intro i hi
    exact False.elim (hj ((Finset.mem_filter.mp hi).2 ▸ hkA i))
  · change (∑ j, a j • d j) = n
    rw [← hvsum]
    unfold a
    simp_rw [Finset.sum_smul]
    have he (j : W) : (∑ i ∈ Finset.univ.filter (fun i => k i = j), w i • d j) =
        ∑ i ∈ Finset.univ.filter (fun i => k i = j), w i • v i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hk i,(Finset.mem_filter.mp hi).2]
    simp_rw [he]
    exact Finset.sum_fiberwise Finset.univ k (fun i => w i • v i)

/-- A continuous graph in the mean-workload and admissibility-mask
parameters, with compact weight-vector fibers. -/
def workloadGraph (d : W → I → ℝ) : Set (((W → ℝ) × (I → ℝ)) × Cube) :=
  {p | (∑ j, (p.2 j).1) = 1 ∧
    (∀ j, (p.2 j).1 * (1 - p.1.1 j) = 0) ∧
    (∑ j, (p.2 j).1 • d j) = p.1.2}

omit [Fintype I] in
theorem workloadGraph_closed (d : W → I → ℝ) : IsClosed (workloadGraph d) := by
  have hsum : Continuous (fun p : ((W → ℝ) × (I → ℝ)) × Cube => ∑ j, (p.2 j).1) :=
    continuous_finset_sum _ (fun j _ => continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))
  have hmask (j : W) : Continuous (fun p : ((W → ℝ) × (I → ℝ)) × Cube =>
      (p.2 j).1 * (1 - p.1.1 j)) :=
    (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)).mul
      (continuous_const.sub ((continuous_apply j).comp continuous_fst.fst))
  have hmean : Continuous (fun p : ((W → ℝ) × (I → ℝ)) × Cube => ∑ j, (p.2 j).1 • d j) :=
    continuous_finset_sum _ (fun j _ => (continuous_subtype_val.comp
      ((continuous_apply j).comp continuous_snd)).smul continuous_const)
  have hM : IsClosed {p : ((W → ℝ) × (I → ℝ)) × Cube | ∀ j, (p.2 j).1 * (1-p.1.1 j)=0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter (fun j => isClosed_eq (hmask j) continuous_const)
  exact (isClosed_eq hsum continuous_const).inter (hM.inter (isClosed_eq hmean continuous_fst.snd))

/-- Measurable workload distribution for every measurable feasible target
mean and finite measurable collection of admissibility sets.
No continuity of admissibility in public type is required. -/
theorem measurable_workload_weights (d : W → I → ℝ) (A : W → Set Z)
    (hA : ∀ j, MeasurableSet (A j)) (n : Z → I → ℝ) (hn : Measurable n)
    (hfeas : ∀ z, n z ∈ convexHull ℝ (d '' {j | z ∈ A j})) :
    ∃ a : Z → Cube, Measurable a ∧ ∀ z, (∑ j, (a z j).1) = 1 ∧
      (∀ j, z ∉ A j → (a z j).1 = 0) ∧ (∑ j, (a z j).1 • d j) = n z := by
  classical
  let mask : Z → W → ℝ := fun z j => if z ∈ A j then 1 else 0
  have hm : Measurable mask := measurable_pi_lambda _ (fun j =>
    measurable_const.piecewise (hA j) measurable_const)
  let q : Z → (W → ℝ) × (I → ℝ) := fun z => (mask z,n z)
  have hq : Measurable q := hm.prodMk hn
  let C : ClosedFamily (Z := Z) (Y := Cube) :=
    { cells := fun z => {a | (q z,a) ∈ workloadGraph d}
      closed := fun z => (workloadGraph_closed d).preimage (continuous_const.prodMk continuous_id)
      inhabited := by
        intro z
        obtain ⟨a,hs,hzero,hmean⟩ := workload_weights_exists d {j | z ∈ A j} (n z) (hfeas z)
        refine ⟨a,hs,?_,hmean⟩
        intro j
        change (a j).1 * (1 - mask z j) = 0
        by_cases hj : z ∈ A j
        · simp [mask,hj]
        · rw [hzero j hj,zero_mul]
      hits := by
        intro B hB
        let T := workloadGraph d ∩ Prod.snd ⁻¹' B
        have hT : IsClosed T := (workloadGraph_closed d).inter (hB.preimage continuous_snd)
        have hp : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace _ hT
        have he : {z | ({a : Cube | (q z,a) ∈ workloadGraph d} ∩ B).Nonempty} =
            q ⁻¹' (Prod.fst '' T) := by
          ext z
          constructor
          · rintro ⟨a,ha,hba⟩
            exact ⟨(q z,a),⟨ha,hba⟩,rfl⟩
          · rintro ⟨p,hp,he⟩
            exact ⟨p.2,by simpa only [← he,Prod.mk.eta] using hp.1,hp.2⟩
        rw [he]
        exact hq hp.measurableSet }
  obtain ⟨a,ha,hmem⟩ := compact_measurable_selection C
  refine ⟨a,ha,fun z => ⟨(hmem z).1,?_,(hmem z).2.2⟩⟩
  intro j hj
  have hh := (hmem z).2.1 j
  change (a z j).1 * (1 - mask z j) = 0 at hh
  simpa [mask,hj] using hh

/-- A finite measurable mixture of workload labels is a genuine Markov kernel. -/
def workloadKernel [MeasurableSpace W] (a : Z → Cube) (ha : Measurable a) : Kernel Z W where
  toFun := fun z => ∑ j, ENNReal.ofReal (a z j).1 • Measure.dirac j
  measurable' := by
    rw [Measure.measurable_measure]
    intro B hB
    simp_rw [Measure.finset_sum_apply _ _ _,Measure.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ (fun j _ =>
      ((continuous_subtype_val.measurable.comp ((measurable_pi_apply j).comp ha)).ennreal_ofReal).mul measurable_const)

theorem workloadKernel_markov [MeasurableSpace W] (a : Z → Cube) (ha : Measurable a)
    (hs : ∀ z, ∑ j, (a z j).1 = 1) : IsMarkovKernel (workloadKernel a ha) := by
  constructor
  intro z
  constructor
  change (∑ j, ENNReal.ofReal (a z j).1 • Measure.dirac j) univ = 1
  simp_rw [Measure.finset_sum_apply _ _ _,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (a z j).2.1),hs z,ENNReal.ofReal_one]

/-- The kernel assigns exactly its selected shares, including zero
probability to inadmissible labels. -/
theorem workloadKernel_singleton [MeasurableSpace W] [MeasurableSingletonClass W]
    (a : Z → Cube) (ha : Measurable a) (z : Z) (j : W) :
    workloadKernel a ha z {j} = ENNReal.ofReal (a z j).1 := by
  classical
  change (∑ k, ENNReal.ofReal (a z k).1 • Measure.dirac k) {j} = _
  rw [Measure.finset_sum_apply _ _ _]
  simp [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton j),Pi.single_apply,mul_ite,eq_comm]

/-- An actual measurable workload lottery with the given mean vector and
support in the permitted workload set, for every public type. -/
theorem measurable_workload_kernel [MeasurableSpace W] [MeasurableSingletonClass W]
    (d : W → I → ℝ) (A : W → Set Z) (hA : ∀ j, MeasurableSet (A j))
    (n : Z → I → ℝ) (hn : Measurable n)
    (hfeas : ∀ z, n z ∈ convexHull ℝ (d '' {j | z ∈ A j})) :
    ∃ D : Kernel Z W, IsMarkovKernel D ∧
      ∀ z, (∀ j, z ∉ A j → D z {j} = 0) ∧
        (∑ j, (D z {j}).toReal • d j) = n z := by
  obtain ⟨a,ha,hm⟩ := measurable_workload_weights d A hA n hn hfeas
  refine ⟨workloadKernel a ha,workloadKernel_markov a ha (fun z => (hm z).1),?_⟩
  intro z
  constructor
  · intro j hj
    rw [workloadKernel_singleton,(hm z).2.1 j hj,ENNReal.ofReal_zero]
  · have he (j : W) : (workloadKernel a ha z {j}).toReal = (a z j).1 := by
      rw [workloadKernel_singleton,ENNReal.toReal_ofReal (a z j).2.1]
    simp_rw [he]
    exact (hm z).2.2

end
end ResearchNotes.CountervailingPower
