import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Scalar compact-support martingale duality. The economic application is
posterior-mean realization. We separate the compact-law feasibility step
from the stop-loss characterization of convex order. -/

open MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section

variable {L H : ℝ}
local notation "I" => Set.Icc L H

/-- Convex-test order on probability laws carried by a compact interval. -/
def ScalarConvexOrder (μ ν : ProbabilityMeasure I) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
    (∫ x : I, f x.1 ∂(μ : Measure I)) ≤ ∫ x : I, f x.1 ∂(ν : Measure I)

/-- If a sum of a posterior test, a prior test and a martingale test is
pointwise nonnegative, its prescribed expectation is nonnegative under
convex order. The convex envelope is the supremum of affine minorants of B. -/
theorem scalar_dual_nonnegative (hH : L ≤ H)
    (μ ν : ProbabilityMeasure I) (hcx : ScalarConvexOrder μ ν)
    (A B C : C(I, ℝ))
    (h : ∀ x y : I, 0 ≤ A x + B y + C x * (y.1 - x.1)) :
    0 ≤ (∫ x, A x ∂(μ : Measure I)) + ∫ y, B y ∂(ν : Measure I) := by
  letI : Nonempty I := ⟨⟨L, ⟨le_rfl, hH⟩⟩⟩
  let l : I → ℝ → ℝ := fun x t => -A x - C x * (t - x.1)
  let F : ℝ → ℝ := fun t => sSup (range (fun x : I => l x t))
  have hb (t : ℝ) : BddAbove (range (fun x : I => l x t)) := by
    apply (isCompact_range _).bddAbove
    exact A.continuous.neg.sub (C.continuous.mul (continuous_const.sub continuous_subtype_val))
  have hl (x : I) (t : ℝ) : l x t ≤ F t :=
    le_csSup (hb t) (mem_range_self x)
  have hF : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb' hab
    simp only [smul_eq_mul]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x, rfl⟩
    have he : l x (a*s+b*t) = a*l x s + b*l x t := by
      dsimp [l]
      linear_combination (A x - C x * x.1) * hab
    change l x (a*s+b*t) ≤ _
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left (hl x s) ha)
      (mul_le_mul_of_nonneg_left (hl x t) hb')
  have hcF : Continuous F := continuousOn_univ.mp (hF.continuousOn isOpen_univ)
  have hiA : Integrable A (μ : Measure I) := A.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace A)
  have hiB : Integrable B (ν : Measure I) := B.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace B)
  have hi (ρ : ProbabilityMeasure I) : Integrable (fun x : I => F x.1) (ρ : Measure I) :=
    (hcF.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ x, -A x ∂(μ : Measure I)) ≤ ∫ x : I, F x.1 ∂(μ : Measure I) := by
    apply integral_mono hiA.neg (hi μ)
    intro x
    simpa [l] using hl x x.1
  have h2 : (∫ x : I, F x.1 ∂(ν : Measure I)) ≤ ∫ x, B x ∂(ν : Measure I) := by
    apply integral_mono (hi ν) hiB
    intro x
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    dsimp [l]
    linarith [h y x]
  rw [integral_neg] at h1
  linarith [hcx F hF]

/-- Every finite list of continuous marginal and martingale moment equations
has a simultaneous solution. The separation argument works in a finite
dimensional vector space of test integrals, not in the space of measures. -/
theorem scalar_finite_moments (hH : L ≤ H)
    (μ ν : ProbabilityMeasure I) (hcx : ScalarConvexOrder μ ν)
    {ι : Type*} [Fintype ι]
    (A B C : ι → C(I, ℝ)) :
    ∃ γ : ProbabilityMeasure (I × I), ∀ i,
      (∫ p, A i p.1 + B i p.2 + C i p.1 * (p.2.1 - p.1.1) ∂(γ : Measure (I × I))) =
        (∫ x, A i x ∂(μ : Measure I)) + ∫ y, B i y ∂(ν : Measure I) := by
  classical
  let E := ι → ℝ
  let a : C(I, E) := ⟨fun x i => A i x, continuous_pi fun i => (A i).continuous⟩
  let b : C(I, E) := ⟨fun x i => B i x, continuous_pi fun i => (B i).continuous⟩
  let c : C(I, E) := ⟨fun x i => C i x, continuous_pi fun i => (C i).continuous⟩
  let v : C(I × I, E) := ⟨fun p => a p.1 + b p.2 + (p.2.1-p.1.1) • c p.1,
    ((a.continuous.comp continuous_fst).add (b.continuous.comp continuous_snd)).add
      (((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst)).smul (c.continuous.comp continuous_fst))⟩
  let M : ProbabilityMeasure (I × I) → E := fun γ => ∫ p, v p ∂(γ : Measure (I × I))
  let target : E := (∫ x, a x ∂(μ : Measure I)) + ∫ x, b x ∂(ν : Measure I)
  have hiV (ρ : Measure (I × I)) [IsFiniteMeasure ρ] : Integrable v ρ :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hiA : Integrable a (μ : Measure I) :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)
  have hiB : Integrable b (ν : Measure I) :=
    b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace b)
  have hM : Continuous M := by
    apply continuous_pi
    intro i
    let pr : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have heq : (fun γ => M γ i) = fun γ : ProbabilityMeasure (I × I) =>
        ∫ x, pr (v x) ∂(γ : Measure (I × I)) := by
      funext γ
      exact (pr.integral_comp_comm (hiV (γ : Measure (I × I)))).symm
    rw [heq]
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun p => pr (v p), pr.continuous.comp v.continuous⟩ : C(I × I, ℝ))
  let S : Set E := range M
  have hS : IsCompact S := isCompact_range hM
  have hcv : Convex ℝ S := by
    rintro _ ⟨γ, rfl⟩ _ ⟨δ, rfl⟩ t s ht hs hts
    let m : Measure (I × I) := ENNReal.ofReal t • (γ : Measure (I × I)) + ENNReal.ofReal s • (δ : Measure (I × I))
    have hm : IsProbabilityMeasure m := by
      constructor
      simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ht hs, hts, ENNReal.ofReal_one]
    let ρ : ProbabilityMeasure (I × I) := ⟨m, hm⟩
    refine ⟨ρ, ?_⟩
    change (∫ p, v p ∂m) = _
    rw [show m = ENNReal.ofReal t • (γ : Measure (I × I)) + ENNReal.ofReal s • (δ : Measure (I × I)) from rfl,
      integral_add_measure ((hiV (γ : Measure (I × I))).smul_measure ENNReal.ofReal_ne_top)
        ((hiV (δ : Measure (I × I))).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hs]
  have htarget : target ∈ S := by
    by_contra hn
    obtain ⟨f, z, hz, hf⟩ := geometric_hahn_banach_point_closed hcv hS.isClosed hn
    let aa : C(I, ℝ) := ⟨fun x => f (a x)-z, (f.continuous.comp a.continuous).sub continuous_const⟩
    let bb : C(I, ℝ) := ⟨fun x => f (b x), f.continuous.comp b.continuous⟩
    let cc : C(I, ℝ) := ⟨fun x => f (c x), f.continuous.comp c.continuous⟩
    have hp (x y : I) : 0 ≤ aa x + bb y + cc x * (y.1-x.1) := by
      let d : ProbabilityMeasure (I × I) := ⟨Measure.dirac (x,y), inferInstance⟩
      have hd : M d ∈ S := mem_range_self d
      have he : M d = v (x,y) := by simp [M, d, integral_dirac]
      rw [he] at hd
      have hv := hf _ hd
      change z < f (a x + b y + (y.1-x.1) • c x) at hv
      simp only [map_add, map_smul, smul_eq_mul] at hv
      dsimp [aa, bb, cc]
      nlinarith
    have hnonneg := scalar_dual_nonnegative hH μ ν hcx aa bb cc hp
    have hea : (∫ x, aa x ∂(μ : Measure I)) = f (∫ x, a x ∂(μ : Measure I)) - z := by
      change (∫ x, f (a x) - z ∂(μ : Measure I)) = _
      rw [integral_sub (f.integrable_comp hiA) (integrable_const _),
        f.integral_comp_comm hiA]
      simp
    have heb : (∫ x, bb x ∂(ν : Measure I)) = f (∫ x, b x ∂(ν : Measure I)) :=
      f.integral_comp_comm hiB
    rw [hea, heb] at hnonneg
    dsimp [target] at hz
    rw [map_add] at hz
    exact (not_lt_of_ge (by linarith only [hnonneg])) hz
  obtain ⟨γ, hγ⟩ := htarget
  refine ⟨γ, fun i => ?_⟩
  let pr : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := congrArg pr hγ
  change pr (∫ p, v p ∂(γ : Measure (I × I))) = pr ((∫ x, a x ∂(μ : Measure I)) + ∫ x, b x ∂(ν : Measure I)) at he
  rw [map_add, ← pr.integral_comp_comm (hiV (γ : Measure (I × I))), ← pr.integral_comp_comm hiA,
    ← pr.integral_comp_comm hiB] at he
  simpa [pr, v, a, b, c, mul_comm] using he

/-- Existence of a probability coupling satisfying every continuous marginal
and martingale test, by compactness and the finite intersection property.
This is a weak-test formulation of the sufficient direction of Lemma A.1;
the disintegration step is separate. -/
theorem scalar_martingale_continuous_tests (hH : L ≤ H)
    (μ ν : ProbabilityMeasure I) (hcx : ScalarConvexOrder μ ν) :
    ∃ γ : ProbabilityMeasure (I × I), ∀ A B C : C(I, ℝ),
      (∫ p, A p.1 + B p.2 + C p.1 * (p.2.1 - p.1.1) ∂(γ : Measure (I × I))) =
        (∫ x, A x ∂(μ : Measure I)) + ∫ y, B y ∂(ν : Measure I) := by
  classical
  let T := C(I, ℝ) × C(I, ℝ) × C(I, ℝ)
  let S : T → Set (ProbabilityMeasure (I × I)) := fun t =>
    {γ | (∫ p, t.1 p.1 + t.2.1 p.2 + t.2.2 p.1 * (p.2.1 - p.1.1) ∂(γ : Measure (I × I))) =
          (∫ x, t.1 x ∂(μ : Measure I)) + ∫ y, t.2.1 y ∂(ν : Measure I)}
  have hc (t : T) : IsClosed (S t) := by
    apply isClosed_eq _ continuous_const
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, ((t.1.continuous.comp continuous_fst).add
        (t.2.1.continuous.comp continuous_snd)).add
        ((t.2.2.continuous.comp continuous_fst).mul
          ((continuous_subtype_val.comp continuous_snd).sub
            (continuous_subtype_val.comp continuous_fst)))⟩ : C(I × I, ℝ))
  have hfin (s : Finset T) : (⋂ t ∈ s, S t).Nonempty := by
    obtain ⟨γ, hγ⟩ := scalar_finite_moments hH μ ν hcx
      (ι := s) (fun t => t.val.1) (fun t => t.val.2.1) (fun t => t.val.2.2)
    refine ⟨γ, ?_⟩
    simp only [mem_iInter]
    exact fun t ht => hγ ⟨t, ht⟩
  obtain ⟨γ, hγ⟩ := CompactSpace.iInter_nonempty hc hfin
  exact ⟨γ, fun A B C => mem_iInter.mp hγ (A,B,C)⟩


/-- The compact feasibility result identifies both actual law marginals, not
just selected statistics, and satisfies the continuous martingale tests. -/
theorem scalar_coupling_of_convex_order (hH : L ≤ H)
    (μ ν : ProbabilityMeasure I) (hcx : ScalarConvexOrder μ ν) :
    ∃ γ : ProbabilityMeasure (I × I), (γ : Measure (I × I)).fst = (μ : Measure I) ∧ (γ : Measure (I × I)).snd = (ν : Measure I) ∧
      ∀ C : C(I, ℝ),
        (∫ p, C p.1 * (p.2.1-p.1.1) ∂(γ : Measure (I × I))) = 0 := by
  obtain ⟨γ, hγ⟩ := scalar_martingale_continuous_tests hH μ ν hcx
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [Measure.fst, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using hγ f.toContinuousMap 0 0
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [Measure.snd, integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using hγ 0 f.toContinuousMap 0
  · intro C
    simpa using hγ 0 0 C


/-- Equality of nonnegative densities from continuous test integrals. -/
theorem ae_eq_of_continuous_tests {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hif : Integrable f μ) (hig : Integrable g μ)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x)
    (ht : ∀ C : C(Z, ℝ), (∫ x, C x * f x ∂μ) = ∫ x, C x * g x ∂μ) :
    f =ᵐ[μ] g := by
  let a : Z → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let b : Z → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  letI : IsFiniteMeasure (μ.withDensity a) := isFiniteMeasure_withDensity_ofReal hif.2
  letI : IsFiniteMeasure (μ.withDensity b) := isFiniteMeasure_withDensity_ofReal hig.2
  have ha : Measurable a := hf.ennreal_ofReal
  have hb : Measurable b := hg.ennreal_ofReal
  have ha' : ∀ᵐ x ∂μ, a x < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hb' : ∀ᵐ x ∂μ, b x < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hd : μ.withDensity a = μ.withDensity b := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro C
    rw [integral_withDensity_eq_integral_toReal_smul ha ha',
      integral_withDensity_eq_integral_toReal_smul hb hb']
    simp only [a, b, ENNReal.toReal_ofReal (hnf _), ENNReal.toReal_ofReal (hng _),
      smul_eq_mul]
    simpa [mul_comm] using ht C.toContinuousMap
  have he := (withDensity_eq_iff_of_sigmaFinite ha.aemeasurable hb.aemeasurable).mp hd
  filter_upwards [he] with x hx
  have hh := congrArg ENNReal.toReal hx
  simpa [a, b, ENNReal.toReal_ofReal (hnf x), ENNReal.toReal_ofReal (hng x)] using hh

/-- A genuine Markov kernel from posterior value to prior value, with the
prescribed marginal and a.e. martingale row mean. This is the sufficient
direction of the bounded-interval Strassen lemma used in Lemma A.1. -/
theorem scalar_martingale_kernel (hH : L ≤ H)
    (μ ν : ProbabilityMeasure I) (hcx : ScalarConvexOrder μ ν) :
    ∃ D : Kernel I I, IsMarkovKernel D ∧
      ((μ : Measure I) ⊗ₘ D).snd = (ν : Measure I) ∧
      ∀ᵐ x ∂(μ : Measure I), (∫ y, y.1 ∂D x) = x.1 := by
  letI : Nonempty I := ⟨⟨L, ⟨le_rfl, hH⟩⟩⟩
  obtain ⟨γ, hfst, hsnd, hm⟩ := scalar_coupling_of_convex_order hH μ ν hcx
  let D := (γ : Measure (I × I)).condKernel
  have hg : (μ : Measure I) ⊗ₘ D = (γ : Measure (I × I)) := by
    rw [← hfst]
    exact (γ : Measure (I × I)).disintegrate D
  let v : I → ℝ := fun y => y.1 - L
  have hv : Continuous v := continuous_subtype_val.sub continuous_const
  let m : I → ℝ := fun x => ∫ y, v y ∂D x
  have hme : Measurable m := (hv.stronglyMeasurable.integral_kernel (κ := D)).measurable
  have hvi (x : I) : Integrable v (D x) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm0 (x : I) : 0 ≤ m x := integral_nonneg (fun y => sub_nonneg.mpr y.property.1)
  have hmb (x : I) : m x ≤ H-L := by
    calc
      m x ≤ ∫ _ : I, H-L ∂D x :=
        integral_mono (hvi x) (integrable_const _) (fun y => sub_le_sub_right y.property.2 _)
      _ = H-L := by simp
  have hmi : Integrable m (μ : Measure I) :=
    Integrable.of_bound hme.aestronglyMeasurable (H-L)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hm0 x)]; exact hmb x)
  have hvμ : Integrable v (μ : Measure I) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htest (C : C(I, ℝ)) :
      (∫ x, C x * m x ∂(μ : Measure I)) = ∫ x, C x * v x ∂(μ : Measure I) := by
    have h := hm C
    rw [← hg] at h
    have hcont : Continuous (fun p : I × I => C p.1 * (p.2.1-p.1.1)) :=
      (C.continuous.comp continuous_fst).mul
        ((continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst))
    have hi : Integrable (fun p : I × I => C p.1 * (p.2.1-p.1.1)) ((μ : Measure I) ⊗ₘ D) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.integral_compProd hi] at h
    have hrow (x : I) : (∫ y : I, C x * (y.1-x.1) ∂D x) = C x * (m x-v x) := by
      rw [integral_const_mul]
      congr 1
      have he : (fun y : I => y.1-x.1) = fun y => v y - v x := by funext y; dsimp [v]; ring
      rw [he, integral_sub (hvi x) (integrable_const _)]
      simp [m]
    simp_rw [hrow, mul_sub] at h
    have hi1 : Integrable (fun x => C x * m x) (μ : Measure I) := by
      obtain ⟨r, hr⟩ := (isCompact_range C.continuous.norm).bddAbove
      exact hmi.bdd_mul C.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hr (mem_range_self x))
    have hi2 : Integrable (fun x => C x * v x) (μ : Measure I) :=
      (C.continuous.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2] at h
    exact sub_eq_zero.mp h
  have hae := ae_eq_of_continuous_tests (μ : Measure I) hme hv.measurable hmi hvμ hm0
    (fun x => sub_nonneg.mpr x.property.1) htest
  refine ⟨D, inferInstance, by rw [hg, hsnd], ?_⟩
  filter_upwards [hae] with x hx
  have hix : Integrable (fun y : I => y.1) (D x) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ y, y.1 - L ∂D x) = x.1-L at hx
  rw [integral_sub hix (integrable_const _)] at hx
  simp at hx
  linarith


/-- Reverse the martingale law into an experiment from true value to signal.
The signal has the requested law, and the reverse conditional kernel has the
desired posterior mean almost surely. -/
theorem scalar_signal_of_convex_order (hH : L ≤ H)
    (μ ν : ProbabilityMeasure I) (hcx : ScalarConvexOrder μ ν) :
    ∃ K D : Kernel I I, IsMarkovKernel K ∧ IsMarkovKernel D ∧
      ((ν : Measure I) ⊗ₘ K).snd = (μ : Measure I) ∧
      (ν : Measure I) ⊗ₘ K = ((μ : Measure I) ⊗ₘ D).map Prod.swap ∧
      ∀ᵐ x ∂(μ : Measure I), (∫ y, y.1 ∂D x) = x.1 := by
  letI : Nonempty I := ⟨⟨L, ⟨le_rfl, hH⟩⟩⟩
  obtain ⟨D, hD, hsnd, hm⟩ := scalar_martingale_kernel hH μ ν hcx
  letI := hD
  let ρ := ((μ : Measure I) ⊗ₘ D).map Prod.swap
  let K := ρ.condKernel
  have hfst : ρ.fst = (ν : Measure I) := by dsimp [ρ]; rw [Measure.fst_map_swap, hsnd]
  have hK : (ν : Measure I) ⊗ₘ K = ρ := by
    rw [← hfst]
    exact ρ.disintegrate K
  refine ⟨K, D, inferInstance, hD, ?_, hK, hm⟩
  rw [hK]; dsimp [ρ]; rw [Measure.snd_map_swap, Measure.fst_compProd]


/-- Necessity of convex order follows by Jensen's inequality in each
posterior row and integration against the two marginals. -/
theorem scalar_convex_order_of_martingale_kernel
    (μ ν : ProbabilityMeasure I) (D : Kernel I I) [IsMarkovKernel D]
    (hsnd : ((μ : Measure I) ⊗ₘ D).snd = (ν : Measure I))
    (hm : ∀ᵐ x ∂(μ : Measure I), (∫ y, y.1 ∂D x) = x.1) :
    ScalarConvexOrder μ ν := by
  intro f hf
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hc : Continuous (fun x : I => f x.1) := hfc.comp continuous_subtype_val
  have hiμ : Integrable (fun x : I => f x.1) (μ : Measure I) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiν : Integrable (fun x : I => f x.1) (ν : Measure I) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hij : Integrable (fun p : I × I => f p.2.1) ((μ : Measure I) ⊗ₘ D) :=
    (hc.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w : I → ℝ := fun x => ∫ y, f y.1 ∂D x
  have hw : Measurable w := (hc.stronglyMeasurable.integral_kernel (κ := D)).measurable
  have hrow (x : I) : Integrable (fun y : I => f y.1) (D x) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨r, hr⟩ := (isCompact_range hc.norm).bddAbove
  have hwi : Integrable w (μ : Measure I) := by
    apply Integrable.of_bound hw.aestronglyMeasurable r
    exact Filter.Eventually.of_forall fun x => (norm_integral_le_integral_norm _).trans
      (by
        calc
          (∫ y : I, ‖f y.1‖ ∂D x) ≤ ∫ _ : I, r ∂D x :=
            integral_mono (hrow x).norm (integrable_const _) (fun y => hr (mem_range_self y))
          _ = r := by simp)
  have hle : (fun x : I => f x.1) ≤ᵐ[(μ : Measure I)] w := by
    filter_upwards [hm] with x hx
    have hv : Integrable (fun y : I => y.1) (D x) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← hx]
    exact hf.map_integral_le hfc.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hv (hrow x)
  calc
    (∫ x : I, f x.1 ∂(μ : Measure I)) ≤ ∫ x, w x ∂(μ : Measure I) :=
      integral_mono_ae hiμ hwi hle
    _ = ∫ p : I × I, f p.2.1 ∂((μ : Measure I) ⊗ₘ D) :=
      (Measure.integral_compProd hij).symm
    _ = ∫ x : I, f x.1 ∂(ν : Measure I) := by
      rw [← hsnd, Measure.snd, integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]

/-- Lemma A.1 (bounded interval Strassen theorem), in Markov-kernel form.
The corresponding experiment in the reverse direction is
`scalar_signal_of_convex_order`. No finite-support assumption. -/
theorem scalar_martingale_iff_convex_order (hH : L ≤ H)
    (μ ν : ProbabilityMeasure I) :
    ScalarConvexOrder μ ν ↔
      ∃ D : Kernel I I, IsMarkovKernel D ∧
        ((μ : Measure I) ⊗ₘ D).snd = (ν : Measure I) ∧
        ∀ᵐ x ∂(μ : Measure I), (∫ y, y.1 ∂D x) = x.1 := by
  constructor
  · exact scalar_martingale_kernel hH μ ν
  · rintro ⟨D, hD, hsnd, hm⟩
    letI := hD
    exact scalar_convex_order_of_martingale_kernel μ ν D hsnd hm


/-- Pull the scalar martingale row back along a measurable signal curve.
Only its law matters: atoms and flat parts of the curve require no inverse. -/
theorem scalar_rank_kernel {Ω : Type*} [MeasurableSpace Ω]
    (hH : L ≤ H) (lam : ProbabilityMeasure Ω)
    (Q : Ω → I) (hQ : Measurable Q)
    (μ ν : ProbabilityMeasure I) (hmap : (lam : Measure Ω).map Q = (μ : Measure I))
    (hcx : ScalarConvexOrder μ ν) :
    ∃ K : Kernel Ω I, IsMarkovKernel K ∧
      K ∘ₘ (lam : Measure Ω) = (ν : Measure I) ∧
      ∀ᵐ u ∂(lam : Measure Ω), (∫ y, y.1 ∂K u) = (Q u).1 := by
  obtain ⟨D, hD, hsnd, hm⟩ := scalar_martingale_kernel hH μ ν hcx
  letI := hD
  let K := D.comap Q hQ
  refine ⟨K, inferInstance, ?_, ?_⟩
  · rw [Measure.snd_compProd] at hsnd
    rw [← hsnd, ← hmap]
    ext t ht
    rw [Measure.bind_apply ht (K.aemeasurable), Measure.bind_apply ht D.aemeasurable,
      lintegral_map (D.measurable_coe ht) hQ]
    simp [K, Kernel.comap_apply]
  · rw [← hmap] at hm
    filter_upwards [ae_of_ae_map hQ.aemeasurable hm] with u hu
    simpa [K, Kernel.comap_apply] using hu

/-- Two-slot value regrouping, preserving each marginal and both conditional
means given a common signal. The joint task-value law is constructed here;
the statement does not constrain it to an exogenously fixed joint prior. -/
theorem two_slot_value_regrouping {Ω : Type*} [MeasurableSpace Ω]
    (hH : L ≤ H) (lam : ProbabilityMeasure Ω)
    (Q₁ Q₂ : Ω → I) (hQ₁ : Measurable Q₁) (hQ₂ : Measurable Q₂)
    (μ₁ μ₂ ν₁ ν₂ : ProbabilityMeasure I)
    (hmap₁ : (lam : Measure Ω).map Q₁ = (μ₁ : Measure I))
    (hmap₂ : (lam : Measure Ω).map Q₂ = (μ₂ : Measure I))
    (hcx₁ : ScalarConvexOrder μ₁ ν₁) (hcx₂ : ScalarConvexOrder μ₂ ν₂) :
    ∃ K : Kernel Ω (I × I), IsMarkovKernel K ∧
      K.fst ∘ₘ (lam : Measure Ω) = (ν₁ : Measure I) ∧
      K.snd ∘ₘ (lam : Measure Ω) = (ν₂ : Measure I) ∧
      (∀ᵐ u ∂(lam : Measure Ω), (∫ y, y.1.1 ∂K u) = (Q₁ u).1) ∧
      (∀ᵐ u ∂(lam : Measure Ω), (∫ y, y.2.1 ∂K u) = (Q₂ u).1) := by
  obtain ⟨K₁, hK₁, hν₁, hm₁⟩ := scalar_rank_kernel hH lam Q₁ hQ₁ μ₁ ν₁ hmap₁ hcx₁
  obtain ⟨K₂, hK₂, hν₂, hm₂⟩ := scalar_rank_kernel hH lam Q₂ hQ₂ μ₂ ν₂ hmap₂ hcx₂
  letI := hK₁
  letI := hK₂
  let K := K₁ ×ₖ K₂
  have hfst : K.fst = K₁ := Kernel.fst_prod _ _
  have hsnd : K.snd = K₂ := Kernel.snd_prod _ _
  refine ⟨K, inferInstance, by rw [hfst, hν₁], by rw [hsnd, hν₂], ?_, ?_⟩
  · filter_upwards [hm₁] with u hu
    have he : (K u).map Prod.fst = K₁ u :=
      congrArg (fun κ : Kernel Ω I => κ u) hfst
    rw [← hu, ← he, integral_map measurable_fst.aemeasurable
      continuous_subtype_val.aestronglyMeasurable]
  · filter_upwards [hm₂] with u hu
    have he : (K u).map Prod.snd = K₂ u :=
      congrArg (fun κ : Kernel Ω I => κ u) hsnd
    rw [← hu, ← he, integral_map measurable_snd.aemeasurable
      continuous_subtype_val.aestronglyMeasurable]

end
end ResearchNotes.CountervailingPower
