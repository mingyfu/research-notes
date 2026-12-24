import ResearchNotes.ScalarMartingale

/-! Joint conditional martingale coupling on compact public cells, via
finite-dimensional separation. All tests keep the public coordinate. -/

open MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => Y × I
local notation "P" => X × I

def rightCell (p : P) : X := (p.1.1, p.2)
omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem continuous_rightCell : Continuous (rightCell : P → X) :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

def cellLaw (C : ProbabilityMeasure Y) (Q : Kernel Y I) [IsMarkovKernel Q] :
    ProbabilityMeasure X := ⟨(C : Measure Y) ⊗ₘ Q, inferInstance⟩

def rowLaw (Q : Kernel Y I) [IsMarkovKernel Q] (y : Y) :
    ProbabilityMeasure I := ⟨Q y, inferInstance⟩

theorem conditional_dual_nonnegative (hH : L ≤ H) (C : ProbabilityMeasure Y)
    (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(C : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y))
    (A B D : C(X, ℝ))
    (h : ∀ p : P, 0 ≤ A p.1 + B (rightCell p) + D p.1 * (p.2.1 - p.1.2.1)) :
    0 ≤ (∫ x, A x ∂(cellLaw C Q : Measure X)) + ∫ x, B x ∂(cellLaw C F : Measure X) := by
  have hiA : Integrable A ((C : Measure Y) ⊗ₘ Q) :=
    A.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace A)
  have hiB : Integrable B ((C : Measure Y) ⊗ₘ F) :=
    B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace B)
  change 0 ≤ (∫ x, A x ∂((C : Measure Y) ⊗ₘ Q)) + ∫ x, B x ∂((C : Measure Y) ⊗ₘ F)
  rw [Measure.integral_compProd hiA, Measure.integral_compProd hiB]
  have hrow : ∀ᵐ y ∂(C : Measure Y), 0 ≤ (∫ x, A (y,x) ∂Q y) + ∫ x, B (y,x) ∂F y := by
    filter_upwards [hcx] with y hy
    let a : C(I, ℝ) := ⟨fun x => A (y,x), A.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let b : C(I, ℝ) := ⟨fun x => B (y,x), B.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let d : C(I, ℝ) := ⟨fun x => D (y,x), D.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact scalar_dual_nonnegative hH (rowLaw Q y) (rowLaw F y) hy a b d
      (fun x v => h ((y,x),v))
  have hiRow (K : Kernel Y I) [IsMarkovKernel K] (g : C(X, ℝ))
      (hi : Integrable g ((C : Measure Y) ⊗ₘ K)) :
      Integrable (fun y => ∫ x, g (y,x) ∂K y) (C : Measure Y) := by
    apply Integrable.mono ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
      (g.continuous.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => (norm_integral_le_integral_norm _).trans_eq
      (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).symm
  rw [← integral_add (hiRow Q A hiA) (hiRow F B hiB)]
  exact integral_nonneg_of_ae hrow

theorem conditional_finite_moments (hH : L ≤ H)
    (lam : ProbabilityMeasure Y) (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(lam : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y))
    {ι : Type*} [Fintype ι]
    (A B C : ι → C(X, ℝ)) :
    ∃ γ : ProbabilityMeasure (P), ∀ i,
      (∫ p, A i p.1 + B i (rightCell p) + C i p.1 * (p.2.1 - p.1.2.1) ∂(γ : Measure (P))) =
        (∫ x, A i x ∂(cellLaw lam Q : Measure X)) + ∫ y, B i y ∂(cellLaw lam F : Measure X) := by
  classical
  let E := ι → ℝ
  let a : C(X, E) := ⟨fun x i => A i x, continuous_pi fun i => (A i).continuous⟩
  let b : C(X, E) := ⟨fun x i => B i x, continuous_pi fun i => (B i).continuous⟩
  let c : C(X, E) := ⟨fun x i => C i x, continuous_pi fun i => (C i).continuous⟩
  let v : C(P, E) := ⟨fun p => a p.1 + b (rightCell p) + (p.2.1-p.1.2.1) • c p.1,
    ((a.continuous.comp continuous_fst).add (b.continuous.comp continuous_rightCell)).add
      (((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).smul (c.continuous.comp continuous_fst))⟩
  let M : ProbabilityMeasure (P) → E := fun γ => ∫ p, v p ∂(γ : Measure (P))
  let target : E := (∫ x, a x ∂(cellLaw lam Q : Measure X)) + ∫ x, b x ∂(cellLaw lam F : Measure X)
  have hiV (ρ : Measure (P)) [IsFiniteMeasure ρ] : Integrable v ρ :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hiA : Integrable a (cellLaw lam Q : Measure X) :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)
  have hiB : Integrable b (cellLaw lam F : Measure X) :=
    b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace b)
  have hM : Continuous M := by
    apply continuous_pi
    intro i
    let pr : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have heq : (fun γ => M γ i) = fun γ : ProbabilityMeasure (P) =>
        ∫ x, pr (v x) ∂(γ : Measure (P)) := by
      funext γ
      exact (pr.integral_comp_comm (hiV (γ : Measure (P)))).symm
    rw [heq]
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun p => pr (v p), pr.continuous.comp v.continuous⟩ : C(P, ℝ))
  let S : Set E := range M
  have hS : IsCompact S := isCompact_range hM
  have hcv : Convex ℝ S := by
    rintro _ ⟨γ, rfl⟩ _ ⟨δ, rfl⟩ t s ht hs hts
    let m : Measure (P) := ENNReal.ofReal t • (γ : Measure (P)) + ENNReal.ofReal s • (δ : Measure (P))
    have hm : IsProbabilityMeasure m := by
      constructor
      simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ht hs, hts, ENNReal.ofReal_one]
    let ρ : ProbabilityMeasure (P) := ⟨m, hm⟩
    refine ⟨ρ, ?_⟩
    change (∫ p, v p ∂m) = _
    rw [show m = ENNReal.ofReal t • (γ : Measure (P)) + ENNReal.ofReal s • (δ : Measure (P)) from rfl,
      integral_add_measure ((hiV (γ : Measure (P))).smul_measure ENNReal.ofReal_ne_top)
        ((hiV (δ : Measure (P))).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hs]
  have htarget : target ∈ S := by
    by_contra hn
    obtain ⟨f, z, hz, hf⟩ := geometric_hahn_banach_point_closed hcv hS.isClosed hn
    let aa : C(X, ℝ) := ⟨fun x => f (a x)-z, (f.continuous.comp a.continuous).sub continuous_const⟩
    let bb : C(X, ℝ) := ⟨fun x => f (b x), f.continuous.comp b.continuous⟩
    let cc : C(X, ℝ) := ⟨fun x => f (c x), f.continuous.comp c.continuous⟩
    have hp (p : P) : 0 ≤ aa p.1 + bb (rightCell p) + cc p.1 * (p.2.1-p.1.2.1) := by
      let d : ProbabilityMeasure (P) := ⟨Measure.dirac p, inferInstance⟩
      have hd : M d ∈ S := mem_range_self d
      have he : M d = v p := by simp [M, d, integral_dirac]
      rw [he] at hd
      have hv := hf _ hd
      change z < f (a p.1 + b (rightCell p) + (p.2.1-p.1.2.1) • c p.1) at hv
      simp only [map_add, map_smul, smul_eq_mul] at hv
      dsimp [aa, bb, cc]
      nlinarith
    have hnonneg := conditional_dual_nonnegative hH lam Q F hcx aa bb cc hp
    have hea : (∫ x, aa x ∂(cellLaw lam Q : Measure X)) = f (∫ x, a x ∂(cellLaw lam Q : Measure X)) - z := by
      change (∫ x, f (a x) - z ∂(cellLaw lam Q : Measure X)) = _
      rw [integral_sub (f.integrable_comp hiA) (integrable_const _),
        f.integral_comp_comm hiA]
      simp
    have heb : (∫ x, bb x ∂(cellLaw lam F : Measure X)) = f (∫ x, b x ∂(cellLaw lam F : Measure X)) :=
      f.integral_comp_comm hiB
    rw [hea, heb] at hnonneg
    dsimp [target] at hz
    rw [map_add] at hz
    exact (not_lt_of_ge (by linarith only [hnonneg])) hz
  obtain ⟨γ, hγ⟩ := htarget
  refine ⟨γ, fun i => ?_⟩
  let pr : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := congrArg pr hγ
  change pr (∫ p, v p ∂(γ : Measure (P))) = pr ((∫ x, a x ∂(cellLaw lam Q : Measure X)) + ∫ x, b x ∂(cellLaw lam F : Measure X)) at he
  rw [map_add, ← pr.integral_comp_comm (hiV (γ : Measure (P))), ← pr.integral_comp_comm hiA,
    ← pr.integral_comp_comm hiB] at he
  simpa [pr, v, a, b, c, mul_comm] using he

/-- Existence of a probability coupling satisfying every continuous marginal
and martingale test, by compactness and the finite intersection property.
This is a weak-test formulation of the sufficient direction of Lemma S2.1;
the disintegration step is separate. -/
theorem conditional_martingale_continuous_tests (hH : L ≤ H)
    (lam : ProbabilityMeasure Y) (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(lam : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y)) :
    ∃ γ : ProbabilityMeasure (P), ∀ A B C : C(X, ℝ),
      (∫ p, A p.1 + B (rightCell p) + C p.1 * (p.2.1 - p.1.2.1) ∂(γ : Measure (P))) =
        (∫ x, A x ∂(cellLaw lam Q : Measure X)) + ∫ y, B y ∂(cellLaw lam F : Measure X) := by
  classical
  let T := C(X, ℝ) × C(X, ℝ) × C(X, ℝ)
  let S : T → Set (ProbabilityMeasure (P)) := fun t =>
    {γ | (∫ p, t.1 p.1 + t.2.1 (rightCell p) + t.2.2 p.1 * (p.2.1 - p.1.2.1) ∂(γ : Measure (P))) =
          (∫ x, t.1 x ∂(cellLaw lam Q : Measure X)) + ∫ y, t.2.1 y ∂(cellLaw lam F : Measure X)}
  have hc (t : T) : IsClosed (S t) := by
    apply isClosed_eq _ continuous_const
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, ((t.1.continuous.comp continuous_fst).add
        (t.2.1.continuous.comp continuous_rightCell)).add
        ((t.2.2.continuous.comp continuous_fst).mul
          ((continuous_subtype_val.comp continuous_snd).sub
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))⟩ : C(P, ℝ))
  have hfin (s : Finset T) : (⋂ t ∈ s, S t).Nonempty := by
    obtain ⟨γ, hγ⟩ := conditional_finite_moments hH lam Q F hcx
      (ι := s) (fun t => t.val.1) (fun t => t.val.2.1) (fun t => t.val.2.2)
    refine ⟨γ, ?_⟩
    simp only [mem_iInter]
    exact fun t ht => hγ ⟨t, ht⟩
  obtain ⟨γ, hγ⟩ := CompactSpace.iInter_nonempty hc hfin
  exact ⟨γ, fun A B C => mem_iInter.mp hγ (A,B,C)⟩


/-- Conditional Strassen law with both joint public-cell marginals. -/
theorem conditional_coupling_of_convex_order (hH : L ≤ H)
    (lam : ProbabilityMeasure Y) (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(lam : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y)) :
    ∃ γ : ProbabilityMeasure P, (γ : Measure P).fst = (cellLaw lam Q : Measure X) ∧
      (γ : Measure P).map rightCell = (cellLaw lam F : Measure X) ∧
      ∀ D : C(X, ℝ), (∫ p, D p.1 * (p.2.1-p.1.2.1) ∂(γ : Measure P)) = 0 := by
  obtain ⟨γ, hγ⟩ := conditional_martingale_continuous_tests hH lam Q F hcx
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [Measure.fst, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using hγ f.toContinuousMap 0 0
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map continuous_rightCell.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using hγ 0 f.toContinuousMap 0
  · intro D
    simpa using hγ 0 0 D

theorem conditional_martingale_kernel (hH : L ≤ H)
    (lam : ProbabilityMeasure Y) (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(lam : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y)) :
    ∃ D : Kernel X I, IsMarkovKernel D ∧
      ((cellLaw lam Q : Measure X) ⊗ₘ D).map rightCell = (cellLaw lam F : Measure X) ∧
      ∀ᵐ x ∂(cellLaw lam Q : Measure X), (∫ y, y.1 ∂D x) = x.2.1 := by
  letI : Nonempty I := ⟨⟨L, ⟨le_rfl, hH⟩⟩⟩
  obtain ⟨γ, hfst, hsnd, hm⟩ := conditional_coupling_of_convex_order hH lam Q F hcx
  let D := (γ : Measure (P)).condKernel
  have hg : (cellLaw lam Q : Measure X) ⊗ₘ D = (γ : Measure (P)) := by
    rw [← hfst]
    exact (γ : Measure (P)).disintegrate D
  let v : I → ℝ := fun y => y.1 - L
  have hv : Continuous v := continuous_subtype_val.sub continuous_const
  let m : X → ℝ := fun x => ∫ y, v y ∂D x
  have hme : Measurable m := (hv.stronglyMeasurable.integral_kernel (κ := D)).measurable
  have hvi (x : X) : Integrable v (D x) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm0 (x : X) : 0 ≤ m x := integral_nonneg (fun y => sub_nonneg.mpr y.property.1)
  have hmb (x : X) : m x ≤ H-L := by
    calc
      m x ≤ ∫ _ : I, H-L ∂D x :=
        integral_mono (hvi x) (integrable_const _) (fun y => sub_le_sub_right y.property.2 _)
      _ = H-L := by simp
  have hmi : Integrable m (cellLaw lam Q : Measure X) :=
    Integrable.of_bound hme.aestronglyMeasurable (H-L)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hm0 x)]; exact hmb x)
  have hvμ : Integrable (fun x : X => v x.2) (cellLaw lam Q : Measure X) :=
    (hv.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htest (C : C(X, ℝ)) :
      (∫ x, C x * m x ∂(cellLaw lam Q : Measure X)) = ∫ x, C x * v x.2 ∂(cellLaw lam Q : Measure X) := by
    have h := hm C
    rw [← hg] at h
    have hcont : Continuous (fun p : P => C p.1 * (p.2.1-p.1.2.1)) :=
      (C.continuous.comp continuous_fst).mul
        ((continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    have hi : Integrable (fun p : P => C p.1 * (p.2.1-p.1.2.1)) ((cellLaw lam Q : Measure X) ⊗ₘ D) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.integral_compProd hi] at h
    have hrow (x : X) : (∫ y : I, C x * (y.1-x.2.1) ∂D x) = C x * (m x-v x.2) := by
      rw [integral_const_mul]
      congr 1
      have he : (fun y : I => y.1-x.2.1) = fun y => v y - v x.2 := by funext y; dsimp [v]; ring
      rw [he, integral_sub (hvi x) (integrable_const _)]
      simp [m]
    simp_rw [hrow, mul_sub] at h
    have hi1 : Integrable (fun x => C x * m x) (cellLaw lam Q : Measure X) := by
      obtain ⟨r, hr⟩ := (isCompact_range C.continuous.norm).bddAbove
      exact hmi.bdd_mul C.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hr (mem_range_self x))
    have hi2 : Integrable (fun x => C x * v x.2) (cellLaw lam Q : Measure X) :=
      (C.continuous.mul (hv.comp continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2] at h
    exact sub_eq_zero.mp h
  have hae := ae_eq_of_continuous_tests (cellLaw lam Q : Measure X) hme (hv.comp continuous_snd).measurable hmi hvμ hm0
    (fun x => sub_nonneg.mpr x.2.property.1) htest
  refine ⟨D, inferInstance, by rw [hg, hsnd], ?_⟩
  filter_upwards [hae] with x hx
  have hix : Integrable (fun y : I => y.1) (D x) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ y, y.1 - L ∂D x) = x.2.1-L at hx
  rw [integral_sub hix (integrable_const _)] at hx
  simp at hx
  linarith



/-- Lemma S2.1 for a finite public-cell measure, including zero mass.
The conditional kernel is jointly measurable in the public label and mean. -/
theorem finite_conditional_martingale_kernel (hH : L ≤ H)
    (lam : Measure Y) [IsFiniteMeasure lam]
    (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂lam, ScalarConvexOrder (rowLaw Q y) (rowLaw F y)) :
    ∃ D : Kernel X I, IsMarkovKernel D ∧
      ((lam ⊗ₘ Q) ⊗ₘ D).map rightCell = lam ⊗ₘ F ∧
      ∀ᵐ x ∂(lam ⊗ₘ Q), (∫ y, y.1 ∂D x) = x.2.1 := by
  letI : Nonempty I := ⟨⟨L, ⟨le_rfl, hH⟩⟩⟩
  by_cases hz : lam = 0
  · subst lam
    refine ⟨Kernel.deterministic Prod.snd measurable_snd, inferInstance, ?_, ?_⟩
    · simp
    · simp
  have hn : lam Set.univ ≠ 0 := by
    intro h
    exact hz (Measure.measure_univ_eq_zero.mp h)
  have htop : lam Set.univ ≠ ∞ := measure_ne_top _ _
  let ρ : ProbabilityMeasure Y := ⟨(lam Set.univ)⁻¹ • lam, by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn htop]⟩
  have hscale : lam = lam Set.univ • (ρ : Measure Y) := by
    change lam = lam Set.univ • ((lam Set.univ)⁻¹ • lam)
    rw [smul_smul, ENNReal.mul_inv_cancel hn htop, one_smul]
  have hc : ∀ᵐ y ∂(ρ : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y) :=
    Measure.ae_smul_measure hcx _
  obtain ⟨D, hD, hmap, hm⟩ := conditional_martingale_kernel hH ρ Q F hc
  letI := hD
  have hQ : lam ⊗ₘ Q = lam Set.univ • (cellLaw ρ Q : Measure X) := by
    conv_lhs => rw [hscale]
    exact Measure.compProd_smul_left _
  have hF : lam ⊗ₘ F = lam Set.univ • (cellLaw ρ F : Measure X) := by
    conv_lhs => rw [hscale]
    exact Measure.compProd_smul_left _
  refine ⟨D, hD, ?_, ?_⟩
  · rw [hQ, hF, Measure.compProd_smul_left, Measure.map_smul, hmap]
  · rw [hQ]
    exact Measure.ae_smul_measure hm _


end
end ResearchNotes.CountervailingPower
