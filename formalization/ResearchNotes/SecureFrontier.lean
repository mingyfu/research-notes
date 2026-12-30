import ResearchNotes.ContinuousSecure
import ResearchNotes.AtomlessRank
import ResearchNotes.SilentMatchingCompact
import ResearchNotes.DistributiveRegions
import Mathlib.Analysis.Convex.Continuous

/-!
# Secure-profit frontier on the space of actual matchings

The continuous test representation permits taking mixtures of joint laws
directly. In particular, no continuity of their disintegrations is
assumed. This file applies the weak lower semicontinuity to the
fixed-marginal feasible set in Appendix B.1.
-/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace ResearchNotes.DistributivePower
noncomputable section
variable {I Ω : Type*} [MetricSpace I] [CompactSpace I] [MeasurableSpace I] [BorelSpace I]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [BorelSpace (I × Ω)] [StandardBorelSpace Ω] [Nonempty Ω]

def probabilityMix {X : Type*} [MeasurableSpace X]
    (π ρ : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ProbabilityMeasure X := by
  refine ⟨ENNReal.ofReal a • (π : Measure X) + ENNReal.ofReal b • (ρ : Measure X),?_⟩
  constructor
  simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]

theorem probabilityMix_integral {X : Type*} [MeasurableSpace X]
    (π ρ : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {f : X → ℝ} (hπ : Integrable f (π : Measure X)) (hρ : Integrable f (ρ : Measure X)) :
    (∫ x, f x ∂(probabilityMix π ρ ha hb hab : Measure X)) =
      a*(∫ x, f x ∂(π : Measure X)) + b*(∫ x, f x ∂(ρ : Measure X)) := by
  change (∫ x, f x ∂(ENNReal.ofReal a • (π : Measure X) + ENNReal.ofReal b • (ρ : Measure X))) = _
  rw [integral_add_measure (hπ.smul_measure ENNReal.ofReal_ne_top)
    (hρ.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

/-- Convexity of conditional secure profit in the actual joint law.
Disintegrations of a mixture need not be a mixture of disintegrations. -/
theorem jointSecure_mix (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (π ρ : ProbabilityMeasure (I × Ω)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    jointSecure H L (probabilityMix π ρ ha hb hab) ≤
      a*jointSecure H L π + b*jointSecure H L ρ := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨p,hp,happ⟩ := jointSecure_test_approx H hH L (probabilityMix π ρ ha hb hab) ε he
  have hi (θ : ProbabilityMeasure (I × Ω)) : Integrable (strictTrade L p) (θ : Measure (I × Ω)) :=
    Integrable.of_bound
      (strictTrade_measurable L L.continuous.measurable p p.continuous.measurable).aestronglyMeasurable H
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (strictTrade_bounds L hH p hp x).1]
        exact (strictTrade_bounds L hH p hp x).2)
  rw [probabilityMix_integral π ρ ha hb hab (hi π) (hi ρ)] at happ
  exact happ.trans (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left (jointSecure_test_le H hH L π p hp) ha)
    (mul_le_mul_of_nonneg_left (jointSecure_test_le H hH L ρ p hp) hb)) _)

theorem matching_mix (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω)
    (π ρ : ProbabilityMeasure (I × Ω))
    (hπ : π ∈ SilentUninformed.marginalFiber G F)
    (hρ : ρ ∈ SilentUninformed.marginalFiber G F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    probabilityMix π ρ ha hb hab ∈ SilentUninformed.marginalFiber G F := by
  have hπ' := (SilentUninformed.fiber_mem_iff G F π).1 hπ
  have hρ' := (SilentUninformed.fiber_mem_iff G F ρ).1 hρ
  apply (SilentUninformed.fiber_mem_iff G F _).2
  have h : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
  constructor
  · change (ENNReal.ofReal a • (π : Measure (I × Ω)) + ENNReal.ofReal b • (ρ : Measure (I × Ω))).map Prod.fst = _
    rw [Measure.map_add _ _ measurable_fst,Measure.map_smul,Measure.map_smul,hπ'.1,hρ'.1,← add_smul,h,one_smul]
  · change (ENNReal.ofReal a • (π : Measure (I × Ω)) + ENNReal.ofReal b • (ρ : Measure (I × Ω))).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd,Measure.map_smul,Measure.map_smul,hπ'.2,hρ'.2,← add_smul,h,one_smul]

def independent (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω) :
    ProbabilityMeasure (I × Ω) :=
  ⟨(G : Measure I).prod (F : Measure Ω),inferInstance⟩

theorem independent_mem (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω) :
    independent G F ∈ SilentUninformed.marginalFiber G F := by
  apply (SilentUninformed.fiber_mem_iff G F _).2
  exact ⟨Measure.fst_prod,Measure.snd_prod⟩

def independentFloor (H : ℝ) (L : Ω → ℝ) (F : ProbabilityMeasure Ω) : ℝ :=
  Pricing.revenueValue H (Pricing.weakTail (F : Measure Ω) L)

theorem independent_secure (H : ℝ) (L : Ω → ℝ) (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω) :
    jointSecure H L (independent G F) = independentFloor H L F := by
  have h := jointSecure_compProd H L (G : Measure I) (Kernel.const I (F : Measure Ω))
  have he : (⟨(G : Measure I) ⊗ₘ Kernel.const I (F : Measure Ω),inferInstance⟩ : ProbabilityMeasure (I × Ω)) = independent G F :=
    ProbabilityMeasure.toMeasure_injective Measure.compProd_const
  rw [he] at h
  rw [h]
  simp [conditionalSecure,independentFloor,Kernel.const_apply]

theorem jointSecure_ge_floor (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω) (π : ProbabilityMeasure (I × Ω))
    (hπ : π ∈ SilentUninformed.marginalFiber G F) :
    independentFloor H L F ≤ jointSecure H L π := by
  unfold independentFloor
  rw [Pricing.value_weakTail_eq_strictTail _ _ hH]
  apply Pricing.value_le hH
  intro p hp
  let c : C(I,ℝ) := ⟨fun _ => p,continuous_const⟩
  have ht := jointSecure_test_le H hH L π c (fun _ => hp)
  have hfun : strictTrade L c = (fun y : Ω => if p < L y then p else 0) ∘ Prod.snd := by
    funext x; rfl
  rw [hfun] at ht
  change (∫ x : I × Ω, (if p < L x.2 then p else 0) ∂(π : Measure (I × Ω))) ≤ _ at ht
  rw [← integral_map (φ := Prod.snd) (f := fun y : Ω => if p < L y then p else 0) measurable_snd.aemeasurable
    ((Measurable.ite (measurableSet_lt measurable_const L.continuous.measurable)
      measurable_const measurable_const).aestronglyMeasurable),
    (SilentUninformed.fiber_mem_iff G F π).1 hπ |>.2] at ht
  have he : (fun y : Ω => if p < L y then p else 0) = {y | p < L y}.indicator (fun _ => p) := by
    funext y; simp [Set.indicator]
  rw [he,integral_indicator_const _ (measurableSet_lt measurable_const L.continuous.measurable)] at ht
  simpa [Pricing.quoteRevenue,Pricing.strictTail,smul_eq_mul,mul_comm] using ht

def matchingWelfare (Z : C(I × Ω,ℝ)) (π : ProbabilityMeasure (I × Ω)) : ℝ :=
  ∫ x, Z x ∂(π : Measure (I × Ω))

/-- The attained surplus frontier and its concavity/monotonicity for all
actual fixed-marginal joint laws. The seller profit floor is the
conditional revenue of their genuine disintegrations. -/
theorem actual_frontier (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ)) (Z : C(I × Ω,ℝ))
    (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω) :
    ∃ frontier : ℝ → ℝ,
      (∀ s, independentFloor H L F ≤ s →
        IsGreatest {w | ∃ π ∈ SilentUninformed.marginalFiber G F,
          jointSecure H L π ≤ s ∧ matchingWelfare Z π = w} (frontier s)) ∧
      MonotoneOn frontier (Ici (independentFloor H L F)) ∧
      ConcaveOn ℝ (Ici (independentFloor H L F)) frontier := by
  let M := SilentUninformed.marginalFiber G F
  let K := fun π : M => jointSecure H L π.val
  let W := fun π : M => matchingWelfare Z π.val
  let least : M := ⟨independent G F,independent_mem G F⟩
  have hleast : K least ≤ independentFloor H L F := le_of_eq (independent_secure H L G F)
  have hW : Continuous W := (ProbabilityMeasure.continuous_integral_continuousMap Z).comp continuous_subtype_val
  letI : CompactSpace M := isCompact_iff_compactSpace.mp (SilentUninformed.fiber_isCompact G F)
  have hclosed (s : ℝ) : IsClosed {π : M | K π ≤ s} :=
    ((jointSecure_lsc H hH L).comp continuous_subtype_val).isClosed_preimage s
  obtain ⟨fr,hfr⟩ := exists_attained_frontier hleast hW (fun s => (hclosed s).isCompact)
  have hmix (x y : M) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      ∃ m : M, W m = a*W x + b*W y ∧ K m ≤ a*K x+b*K y := by
    refine ⟨⟨probabilityMix x.val y.val ha hb hab,matching_mix G F x.val y.val x.property y.property ha hb hab⟩,?_,?_⟩
    · apply probabilityMix_integral x.val y.val ha hb hab
      · exact Z.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact Z.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact jointSecure_mix H hH L x.val y.val ha hb hab
  obtain ⟨hm,hc⟩ := frontier_mono_concave hfr hmix
  refine ⟨fr,fun s hs => ?_,hm,hc⟩
  convert hfr s hs using 1
  ext w
  constructor
  · rintro ⟨π,hπ,hK,hW⟩
    exact ⟨⟨π,hπ⟩,hK,hW⟩
  · rintro ⟨π,hK,hW⟩
    exact ⟨π.val,π.property,hK,hW⟩

/-- Compactness supplies upper semicontinuity of the value at the
minimum feasible budget, where concavity alone does not give continuity. -/
theorem frontier_continuous {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {K W : M → ℝ} {k : ℝ} {fr : ℝ → ℝ}
    (hK : LowerSemicontinuous K) (hW : Continuous W)
    (hfr : ∀ s, k ≤ s → IsGreatest {w | ∃ m, K m ≤ s ∧ W m = w} (fr s))
    (hm : MonotoneOn fr (Ici k)) (hc : ConcaveOn ℝ (Ici k) fr) :
    ContinuousOn fr (Ici k) := by
  have hclosed (a : ℝ) : IsClosed {s | ∃ m : M, K m ≤ s ∧ a ≤ W m} := by
    have hC : IsClosed {x : M × ℝ | K x.1 ≤ x.2 ∧ a ≤ W x.1} :=
      hK.isClosed_epigraph.inter (isClosed_le continuous_const (hW.comp continuous_fst))
    have he : {s | ∃ m : M, K m ≤ s ∧ a ≤ W m} =
        Prod.snd '' {x : M × ℝ | K x.1 ≤ x.2 ∧ a ≤ W x.1} := by
      ext s
      constructor
      · rintro ⟨m,hm1,hm2⟩
        exact ⟨(m,s),⟨hm1,hm2⟩,rfl⟩
      · rintro ⟨⟨m,t⟩,⟨hm1,hm2⟩,rfl⟩
        exact ⟨m,hm1,hm2⟩
    rw [he]
    exact isClosedMap_snd_of_compactSpace _ hC
  intro s hs
  by_cases h : s = k
  · subst s
    apply continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ha.trans_le (hm (mem_Ici.mpr le_rfl) ht ht)
    · intro a ha
      have hk : k ∉ {s | ∃ m : M, K m ≤ s ∧ a ≤ W m} := by
        rintro ⟨m,hm',hw⟩
        exact (not_le_of_gt ha) (hw.trans ((hfr k le_rfl).2 ⟨m,hm',rfl⟩))
      have hn := (hclosed a).isOpen_compl.mem_nhds hk
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with t ht ht'
      by_contra! hbad
      obtain ⟨m,hm',hw⟩ := (hfr t ht').1
      exact ht ⟨m,hm',hw.symm ▸ hbad⟩
  · have hlt : k < s := lt_of_le_of_ne hs (Ne.symm h)
    have hi := hc.continuousOn_interior
    rw [interior_Ici] at hi
    exact (hi s hlt).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt))

/-- Upper bound by the mean of the buyer's initially known lower value,
with its actual marginal. -/
theorem jointSecure_le_mean (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (hL : ∀ v, 0 ≤ L v) (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω)
    (π : ProbabilityMeasure (I × Ω)) (hπ : π ∈ SilentUninformed.marginalFiber G F) :
    jointSecure H L π ≤ ∫ v, L v ∂(F : Measure Ω) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨p,hp,ha⟩ := jointSecure_test_approx H hH L π ε he
  have hh : (∫ x, strictTrade L p x ∂(π : Measure (I × Ω))) ≤
      ∫ x, L x.2 ∂(π : Measure (I × Ω)) := by
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun x => (strictTrade_bounds L hH p hp x).1)
    · exact (L.continuous.comp continuous_snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact Eventually.of_forall fun x => by
        unfold strictTrade
        split_ifs with h
        · exact h.le
        · exact hL _
  rw [← integral_map (φ := Prod.snd) (f := L) measurable_snd.aemeasurable
      L.continuous.measurable.aestronglyMeasurable,
      (SilentUninformed.fiber_mem_iff G F π).1 hπ |>.2] at hh
  exact ha.trans (add_le_add_left hh ε)

/-- The compact matching frontier is continuous on its entire feasible
budget domain, and reaches the unrestricted welfare maximum as soon as
the budget is at least the lower-value mean. -/
theorem actual_frontier_continuous (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (hL : ∀ v, 0 ≤ L v) (Z : C(I × Ω,ℝ))
    (hZ : ∀ x, L x.2 ≤ Z x)
    (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω) :
    ∃ frontier : ℝ → ℝ,
      (∀ s, independentFloor H L F ≤ s →
        IsGreatest {w | ∃ π ∈ SilentUninformed.marginalFiber G F,
          jointSecure H L π ≤ s ∧ matchingWelfare Z π = w} (frontier s)) ∧
      MonotoneOn frontier (Ici (independentFloor H L F)) ∧
      ConcaveOn ℝ (Ici (independentFloor H L F)) frontier ∧
      ContinuousOn frontier (Ici (independentFloor H L F)) ∧
      (∀ s, independentFloor H L F ≤ s → (∫ v, L v ∂(F : Measure Ω)) ≤ frontier s) ∧
      (∀ s, (∫ v, L v ∂(F : Measure Ω)) ≤ s →
        IsGreatest {w | ∃ π ∈ SilentUninformed.marginalFiber G F,matchingWelfare Z π = w} (frontier s)) := by
  obtain ⟨fr,hfr,hm,hc⟩ := actual_frontier H hH L Z G F
  let M := SilentUninformed.marginalFiber G F
  let K := fun π : M => jointSecure H L π.val
  let W := fun π : M => matchingWelfare Z π.val
  letI : CompactSpace M := isCompact_iff_compactSpace.mp (SilentUninformed.fiber_isCompact G F)
  have hK : LowerSemicontinuous K := (jointSecure_lsc H hH L).comp continuous_subtype_val
  have hW : Continuous W := (ProbabilityMeasure.continuous_integral_continuousMap Z).comp continuous_subtype_val
  have hfr' (s : ℝ) (hs : independentFloor H L F ≤ s) :
      IsGreatest {w | ∃ m : M, K m ≤ s ∧ W m = w} (fr s) := by
    convert hfr s hs using 1
    ext w
    constructor
    · rintro ⟨m,hm',hw⟩
      exact ⟨m.val,m.property,hm',hw⟩
    · rintro ⟨π,hπ,hK',hW'⟩
      exact ⟨⟨π,hπ⟩,hK',hW'⟩
  have hlow : (∫ v, L v ∂(F : Measure Ω)) ≤ matchingWelfare Z (independent G F) := by
    unfold matchingWelfare
    have hh := integral_mono ((L.continuous.comp continuous_snd).integrable_of_hasCompactSupport
        (μ := (independent G F : Measure (I × Ω))) (HasCompactSupport.of_compactSpace _))
      (Z.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hZ
    change (∫ x : I × Ω, L x.2 ∂(independent G F : Measure (I × Ω))) ≤ _ at hh
    rw [← integral_map (φ := Prod.snd) (f := L) measurable_snd.aemeasurable
      L.continuous.measurable.aestronglyMeasurable,
      (SilentUninformed.fiber_mem_iff G F _).1 (independent_mem G F) |>.2] at hh
    exact hh
  have hfloor : independentFloor H L F ≤ ∫ v, L v ∂(F : Measure Ω) := by
    rw [← independent_secure H L G F]
    exact jointSecure_le_mean H hH L hL G F _ (independent_mem G F)
  refine ⟨fr,hfr,hm,hc,frontier_continuous hK hW hfr' hm hc,?_,?_⟩
  · intro s hs
    apply hlow.trans ((hfr s hs).2 ⟨independent G F,independent_mem G F,?_,rfl⟩)
    rw [independent_secure]; exact hs
  · intro s hs
    have hs' := hfloor.trans hs
    obtain ⟨π,hπ,_,hw⟩ := (hfr s hs').1
    refine ⟨⟨π,hπ,hw⟩,?_⟩
    rintro w ⟨ρ,hρ,rfl⟩
    exact (hfr s hs').2 ⟨ρ,hρ,(jointSecure_le_mean H hH L hL G F ρ hρ).trans hs,rfl⟩


/-- The maximum secure-profit bound is attained by any deterministic
matching that reveals the buyer type to the seller. This includes a
comonotone quantile matching when the seller marginal is atomless.
The existence of that quantile matching is separate from this result. -/
theorem revealing_matching_secure (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (hL : ∀ v, L v ∈ Icc (0 : ℝ) H)
    (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω)
    (f : I → Ω) (hf : Measurable f)
    (π : ProbabilityMeasure (I × Ω)) (hπ : π ∈ SilentUninformed.marginalFiber G F)
    (hdet : (π : Measure (I × Ω)) = (G : Measure I) ⊗ₘ Kernel.deterministic f hf) :
    jointSecure H L π = ∫ v, L v ∂(F : Measure Ω) := by
  apply le_antisymm (jointSecure_le_mean H hH L (fun v => (hL v).1) G F π hπ)
  have he : π = (⟨(G : Measure I) ⊗ₘ Kernel.deterministic f hf,inferInstance⟩ :
      ProbabilityMeasure (I × Ω)) := ProbabilityMeasure.toMeasure_injective hdet
  rw [he,jointSecure_compProd]
  have hmap : (G : Measure I).map f = (F : Measure Ω) := by
    have h := (SilentUninformed.fiber_mem_iff G F π).1 hπ |>.2
    change (π : Measure (I × Ω)).snd = _ at h
    rw [hdet,Measure.snd_compProd,Measure.deterministic_comp_eq_map hf] at h
    exact h
  rw [← hmap,integral_map hf.aemeasurable L.continuous.measurable.aestronglyMeasurable]
  apply integral_mono
  · apply Integrable.of_bound (L.continuous.measurable.comp hf).aestronglyMeasurable H
    exact Eventually.of_forall (fun i => by
      change ‖L (f i)‖ ≤ H
      rw [Real.norm_eq_abs,abs_of_nonneg (hL (f i)).1]; exact (hL (f i)).2)
  · apply Integrable.of_bound (conditionalSecure_measurable H hH _ L L.continuous.measurable).aestronglyMeasurable H
    exact Eventually.of_forall (fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH _ L i).1]
      exact (conditionalSecure_bounds H hH _ L i).2)
  · intro i
    have hq := Pricing.quoteRevenue_le_value
      (Pricing.weakTail_le_one ((Kernel.deterministic f hf) i) L) (hL (f i))
    have hx : Pricing.weakTail ((Kernel.deterministic f hf) i) L (L (f i)) = 1 := by
      unfold Pricing.weakTail Measure.real
      rw [Kernel.deterministic_apply,show (Measure.dirac (f i)) {v | L (f i) ≤ L v} = 1 from
        Measure.dirac_apply_of_mem (show f i ∈ {v | L (f i) ≤ L v} from by simp)]
      rfl
    simpa [conditionalSecure,Pricing.quoteRevenue,hx] using hq

/-- Atomless seller types admit a deterministic matching to any buyer
marginal on a nonempty standard Borel space, attaining the maximal
conditional secure profit (the lower-value mean). -/
theorem secure_max_attained [StandardBorelSpace I] [Nonempty I]
    (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ)) (hL : ∀ v, L v ∈ Icc (0 : ℝ) H)
    (G : ProbabilityMeasure I) (F : ProbabilityMeasure Ω)
    (ha : ∀ i : I, (G : Measure I) {i} = 0) :
    IsGreatest {k | ∃ π ∈ SilentUninformed.marginalFiber G F, jointSecure H L π = k}
      (∫ v, L v ∂(F : Measure Ω)) := by
  obtain ⟨r,_,hr,_,hrlaw⟩ :=
    CountervailingPower.standardBorel_atomless_rank (Kernel.const Unit (G : Measure I))
  obtain ⟨decode,hd,hdecode⟩ :=
    CountervailingPower.standardBorel_kernel_sampler (Kernel.const Unit (F : Measure Ω))
  let f : I → Ω := fun i => decode ((),r ((),i))
  have hR : (G : Measure I).map (fun i => r ((),i)) = CountervailingPower.uniformUnit :=
    (hrlaw () ha).1
  have hrd : Measurable (fun i => r ((),i)) := hr.comp (measurable_const.prodMk measurable_id)
  have hdd : Measurable (fun u => decode ((),u)) := hd.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f := hdd.comp hrd
  have hmap : (G : Measure I).map f = (F : Measure Ω) := by
    change (G : Measure I).map ((fun u => decode ((),u)) ∘ (fun i => r ((),i))) = _
    rw [← Measure.map_map hdd hrd,hR,hdecode (),Kernel.const_apply]
  let π : ProbabilityMeasure (I × Ω) := ⟨(G : Measure I) ⊗ₘ Kernel.deterministic f hf,inferInstance⟩
  have hπ : π ∈ SilentUninformed.marginalFiber G F := by
    apply (SilentUninformed.fiber_mem_iff G F π).2
    constructor
    · change ((G : Measure I) ⊗ₘ Kernel.deterministic f hf).fst = _
      rw [Measure.fst_compProd]
    · change ((G : Measure I) ⊗ₘ Kernel.deterministic f hf).snd = _
      rw [Measure.snd_compProd,Measure.deterministic_comp_eq_map hf,hmap]
  refine ⟨⟨π,hπ,revealing_matching_secure H hH L hL G F f hf π hπ rfl⟩,?_⟩
  rintro _ ⟨ρ,hρ,rfl⟩
  exact jointSecure_le_mean H hH L (fun v => (hL v).1) G F ρ hρ

end
end ResearchNotes.DistributivePower
