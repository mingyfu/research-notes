import ResearchNotes.ConditionalOptimization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact parameterization of the signed capped equal-revenue experiments
used in the paper's S2 measurability argument. -/
open MeasureTheory Set ProbabilityTheory Filter TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I
local notation "S" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)

def shapeFloor (s : S) : ℝ := min s.2.2.1.1 s.2.2.2.1
def shapeCap (s : S) : ℝ := s.2.2.2.1

theorem shapeFloor_nonneg (s : S) : 0 ≤ shapeFloor s := le_min s.2.2.1.2.1 s.2.2.2.2.1
theorem shapeFloor_le_cap (s : S) : shapeFloor s ≤ shapeCap s := min_le_right _ _
theorem shapeCap_le (s : S) : shapeCap s ≤ H := s.2.2.2.2.2

def shapeDraw (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) (u : ℝ) : I :=
  ⟨max L (min H (cappedDraw (shapeFloor s) (shapeCap s) u)),
    le_max_left _ _, max_le (hL.trans hH) (min_le_left _ _)⟩

theorem shapeDraw_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    Measurable (shapeDraw hL hH s) :=
  (measurable_const.max (measurable_const.min (measurable_cappedDraw _ _))).subtype_mk

theorem shapeDraw_ae (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    ∀ᵐ u ∂uniformUnit, (shapeDraw hL hH s u).1 =
      cappedDraw (shapeFloor s) (shapeCap s) u := by
  filter_upwards [cappedDraw_mem_ae (shapeFloor_nonneg s) (shapeFloor_le_cap s)] with u hu
  change max L (min H _) = _
  rw [min_eq_right (hu.2.trans (shapeCap_le s)),
    max_eq_right (hL.trans ((shapeFloor_nonneg s).trans hu.1))]

def shapePositive (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) : P :=
  ⟨uniformUnit.map (shapeDraw hL hH s),
    Measure.isProbabilityMeasure_map (shapeDraw_measurable hL hH s).aemeasurable⟩

def shapeNegative (_hL : L ≤ 0) (hH : 0 ≤ H) (s : S) : I :=
  ⟨s.2.1.1, s.2.1.2.1, s.2.1.2.2.trans hH⟩

def shapeLaw (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) : P :=
  mixProb s.1.1 s.1.2 (shapePositive hL hH s)
    ⟨Measure.dirac (shapeNegative hL hH s), inferInstance⟩

theorem shapeDraw_continuous (hL : L ≤ 0) (hH : 0 ≤ H) (u : ℝ) :
    Continuous (fun s : S => shapeDraw hL hH s u) := by
  apply Continuous.subtype_mk
  unfold cappedDraw shapeFloor shapeCap
  fun_prop

theorem shapePositive_continuous (hL : L ≤ 0) (hH : 0 ≤ H) :
    Continuous (shapePositive hL hH : S → P) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.2
  intro g
  change Continuous (fun s : S => ∫ x : I, g x ∂(uniformUnit.map (shapeDraw hL hH s)))
  have he (s : S) : (∫ x : I, g x ∂(uniformUnit.map (shapeDraw hL hH s))) =
      ∫ u, g (shapeDraw hL hH s u) ∂uniformUnit :=
    integral_map (shapeDraw_measurable hL hH s).aemeasurable g.continuous.aestronglyMeasurable
  simp only [he]
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
  · exact Eventually.of_forall fun _ =>
      (g.continuous.measurable.comp (shapeDraw_measurable hL hH _)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => g.norm_coe_le_norm _
  · exact integrable_const _
  · exact Eventually.of_forall fun u => (g.continuous.comp (shapeDraw_continuous hL hH u)).continuousAt

theorem shapeNegative_continuous (hL : L ≤ 0) (hH : 0 ≤ H) :
    Continuous (shapeNegative hL hH : S → I) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_snd.fst

theorem shapeLaw_continuous (hL : L ≤ 0) (hH : 0 ≤ H) :
    Continuous (shapeLaw hL hH : S → P) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.2
  intro g
  have he (s : S) : (∫ x : I, g x ∂(shapeLaw hL hH s : Measure I)) =
      s.1.1 * (∫ x : I, g x ∂(shapePositive hL hH s : Measure I)) +
        (1-s.1.1) * g (shapeNegative hL hH s) := by
    rw [shapeLaw, integral_mixProb _ _ _ _ _ g.continuous]
    simp
  simp only [he]
  exact (continuous_subtype_val.comp continuous_fst).mul
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
      (shapePositive_continuous hL hH)) |>.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (g.continuous.comp (shapeNegative_continuous hL hH)))

theorem shapePositive_tail (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) (p : ℝ) :
    Pricing.weakTail (shapePositive hL hH s : Measure I) Subtype.val p =
      cappedTail (shapeFloor s) (shapeCap s) p := by
  rw [← weakTail_cappedDraw (shapeFloor_nonneg s) (shapeFloor_le_cap s)]
  unfold Pricing.weakTail shapePositive
  change (uniformUnit.map (shapeDraw hL hH s)).real _ = _
  rw [Measure.real, Measure.map_apply (shapeDraw_measurable hL hH s)
    (measurableSet_le measurable_const continuous_subtype_val.measurable)]
  apply measureReal_congr
  filter_upwards [shapeDraw_ae hL hH s] with u hu
  change (p ≤ (shapeDraw hL hH s u).1) = (p ≤ cappedDraw _ _ u)
  rw [hu]

theorem law_eq_of_weakTail (q q' : P)
    (h : ∀ p, Pricing.weakTail (q : Measure I) Subtype.val p =
      Pricing.weakTail (q' : Measure I) Subtype.val p) : q = q' := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_Ici
  intro x
  have he := h x.1
  change (q : Measure I).real (Ici x) = (q' : Measure I).real (Ici x) at he
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp he


theorem shape_law_representation (hL : L ≤ 0) (hH : 0 ≤ H) (prior : P) :
    ∃ s : S, ScalarConvexOrder (shapeLaw hL hH s) prior ∧
      scalarSurplus (shapeLaw hL hH s) = scalarValue prior := by
  obtain ⟨q,hq,hm⟩ := signed_surplus_attained prior
  obtain ⟨Q,hcx,hs,hshape⟩ := signed_mixture_replacement hL hH q
  have hcx' : ScalarConvexOrder Q prior := fun f hf => (hcx f hf).trans (hq f hf)
  have hs' : scalarSurplus Q = scalarValue prior :=
    hs.trans (scalarValue_eq_of_max prior q hq hm).symm
  obtain ⟨n,hn,hQ,_⟩ | ⟨a,r,b,ha,n,qpos,_,hn,hr,hrb,hbH,hQ,htail,_,_⟩ := hshape
  · let s : S := (⟨0,le_rfl,zero_le_one⟩, ⟨n.1,n.2.1,hn⟩,
        ⟨0,le_rfl,hH⟩, ⟨0,le_rfl,hH⟩)
    have he : shapeLaw hL hH s = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [shapeLaw,mixProb,s,shapeNegative,hQ]
    exact ⟨s,he.symm ▸ hcx',he.symm ▸ hs'⟩
  · let s : S := (⟨a,ha⟩, ⟨n.1,n.2.1,hn⟩, ⟨r,hr.le,hrb.trans hbH⟩,
        ⟨b,hr.le.trans hrb,hbH⟩)
    have heP : shapePositive hL hH s = qpos := by
      apply law_eq_of_weakTail
      intro p
      rw [shapePositive_tail,htail]
      simp [shapeFloor, shapeCap,s,min_eq_left hrb]
    have heN : shapeNegative hL hH s = n := Subtype.ext rfl
    have he : shapeLaw hL hH s = Q := by
      rw [hQ,shapeLaw,heP]
      apply ProbabilityMeasure.toMeasure_injective
      change ENNReal.ofReal a • (qpos : Measure I) + ENNReal.ofReal (1-a) • Measure.dirac (shapeNegative hL hH s) = _
      rw [heN]
      rfl
    exact ⟨s,he.symm ▸ hcx',he.symm ▸ hs'⟩

theorem shapePositive_revenue (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    scalarPosted (shapePositive hL hH s) = shapeFloor s := by
  unfold scalarPosted
  rw [max_eq_left hH, funext (shapePositive_tail hL hH s),
    ← funext (weakTail_cappedDraw (shapeFloor_nonneg s) (shapeFloor_le_cap s))]
  exact cappedDraw_revenueValue_on_interval (shapeFloor_nonneg s)
    (shapeFloor_le_cap s) (shapeCap_le s)

theorem shapeNegative_ae (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    ∀ᵐ x ∂(Measure.dirac (shapeNegative hL hH s) : Measure I), x.1 ≤ 0 :=
  (ae_dirac_iff (p := fun x : I => x.1 ≤ 0)
    (measurableSet_le continuous_subtype_val.measurable measurable_const)).2 s.2.1.2.2

theorem shapeLaw_revenue (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    scalarPosted (shapeLaw hL hH s) = s.1.1 * shapeFloor s := by
  rw [shapeLaw,scalarPosted_mix_nonpositive _ _ _ _
    (fun _ => shapeNegative_ae hL hH s), shapePositive_revenue]

theorem shapeFloor_best_quote (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    Pricing.quoteRevenue (Pricing.weakTail (shapeLaw hL hH s : Measure I)
      Subtype.val) (shapeFloor s) = scalarPosted (shapeLaw hL hH s) ∧
      (∫ x : I, max (x.1-shapeFloor s) 0 ∂(shapeLaw hL hH s : Measure I)) =
        scalarSurplus (shapeLaw hL hH s) := by
  by_cases hz : shapeFloor s = 0
  · rw [shapeLaw_revenue,hz]
    simp [Pricing.quoteRevenue,scalarSurplus,shapeLaw_revenue,hz]
  have hr : 0 < shapeFloor s := lt_of_le_of_ne (shapeFloor_nonneg s) (Ne.symm hz)
  have hPr : ∀ᵐ x ∂(shapePositive hL hH s : Measure I), shapeFloor s ≤ x.1 := by
    change ∀ᵐ x ∂uniformUnit.map (shapeDraw hL hH s), shapeFloor s ≤ x.1
    rw [ae_map_iff (shapeDraw_measurable hL hH s).aemeasurable
      (measurableSet_le measurable_const continuous_subtype_val.measurable)]
    filter_upwards [shapeDraw_ae hL hH s,
      cappedDraw_mem_ae (shapeFloor_nonneg s) (shapeFloor_le_cap s)] with u hu hu'
    change shapeFloor s ≤ (shapeDraw hL hH s u).1
    rw [hu]
    exact hu'.1
  have h := signed_mixture_price_optimal hH s.1.1 (shapeFloor s) (shapeCap s)
    s.1.2 (shapeNegative hL hH s) (shapePositive hL hH s) s.2.1.2.2 hr
    (shapePositive_tail hL hH s) hPr (shapeLaw_revenue hL hH s)
  change Pricing.weakTail (shapeLaw hL hH s : Measure I) Subtype.val (shapeFloor s) = s.1.1 ∧
    (∫ x : I, max (x.1-shapeFloor s) 0 ∂(shapeLaw hL hH s : Measure I)) =
        scalarSurplus (shapeLaw hL hH s) ∧ _ at h
  refine ⟨?_,h.2.1⟩
  rw [Pricing.quoteRevenue,h.1,shapeLaw_revenue,mul_comm]


theorem shapeFloor_continuous : Continuous (shapeFloor (L := L) (H := H)) := by
  unfold shapeFloor
  fun_prop

/-- The compact shape parameters in S2 can be selected measurably, including
zero weights and zero floors. Not just an abstract optimizer of the law. -/
theorem scalar_optimal_shape_borel (hL : L ≤ 0) (hH : 0 ≤ H) :
    ∃ s : P → S, @Measurable P S (borel P) inferInstance s ∧
      ∀ prior, ScalarConvexOrder (shapeLaw hL hH (s prior)) prior ∧
        scalarSurplus (shapeLaw hL hH (s prior)) = scalarValue prior := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : Nonempty S := ⟨(⟨0,le_rfl,zero_le_one⟩,⟨0,hL,le_rfl⟩,
    ⟨0,le_rfl,hH⟩,⟨0,le_rfl,hH⟩)⟩
  let E : Set ((P × ℝ) × S) :=
    {p | ScalarConvexOrder (shapeLaw hL hH p.2) p.1.1 ∧
      p.1.2 ≤ scalarSurplus (shapeLaw hL hH p.2)}
  have hE : IsClosed E :=
    scalar_threshold_closed.preimage
      (continuous_fst.prodMk ((shapeLaw_continuous hL hH).comp continuous_snd))
  let F : ClosedFamily (Z := P) (Y := S) :=
    { cells := fun prior => {s | ScalarConvexOrder (shapeLaw hL hH s) prior ∧
        scalarValue prior ≤ scalarSurplus (shapeLaw hL hH s)}
      closed := by
        intro prior
        exact hE.preimage
          (show Continuous (fun s : S => ((prior,scalarValue prior),s)) from
            continuous_const.prodMk continuous_id)
      inhabited := by
        intro prior
        obtain ⟨s,hcx,hs⟩ := shape_law_representation hL hH prior
        exact ⟨s,hcx,hs.ge⟩
      hits := by
        intro C hC
        let T := E ∩ Prod.snd ⁻¹' C
        have hT : IsClosed T := hE.inter (hC.preimage continuous_snd)
        have hproj : IsClosed (Prod.fst '' T) :=
          isClosedMap_fst_of_compactSpace _ hT
        have hEq : {z : P | ({s | ScalarConvexOrder (shapeLaw hL hH s) z ∧
            scalarValue z ≤ scalarSurplus (shapeLaw hL hH s)} ∩ C).Nonempty} =
            (fun z : P => (z,scalarValue z)) ⁻¹' (Prod.fst '' T) := by
          ext z
          constructor
          · rintro ⟨s, hs, hc⟩
            exact ⟨((z,scalarValue z),s),⟨hs,hc⟩,rfl⟩
          · rintro ⟨p, hp, he⟩
            have h₁ : p.1.1 = z := congrArg Prod.fst he
            have h₂ : p.1.2 = scalarValue z := congrArg Prod.snd he
            exact ⟨p.2,⟨h₁ ▸ hp.1.1,h₂ ▸ hp.1.2⟩,hp.2⟩
        rw [hEq]
        exact (measurable_id.prodMk scalarValue_borel) hproj.measurableSet }
  obtain ⟨s,hs,hm⟩ := compact_measurable_selection F
  exact ⟨s,hs,fun p => ⟨(hm p).1, le_antisymm
    (scalarSurplus_le_value p (shapeLaw hL hH (s p)) (hm p).1) (hm p).2⟩⟩

/-- In an arbitrary measurable public cell, choose all shape parameters,
posterior laws and an efficient optimal floor quote jointly measurably. -/
theorem conditional_optimal_shape {Y : Type*} [MeasurableSpace Y]
    (hL : L ≤ 0) (hH : 0 ≤ H) (F : Kernel Y I) [IsMarkovKernel F] :
    ∃ s : Y → S, Measurable s ∧
      ∃ Q : Kernel Y I, ∃ hQ : IsMarkovKernel Q, ∃ p : Y → ℝ, Measurable p ∧
        (∀ y, @rowLaw _ _ _ _ Q hQ y = shapeLaw hL hH (s y) ∧
          ScalarConvexOrder (@rowLaw _ _ _ _ Q hQ y) (rowLaw F y) ∧
          scalarSurplus (@rowLaw _ _ _ _ Q hQ y) = scalarValue (rowLaw F y) ∧
          p y = shapeFloor (s y) ∧ 0 ≤ p y ∧
          Pricing.quoteRevenue (Pricing.weakTail (Q y) Subtype.val) (p y) =
            scalarPosted (@rowLaw _ _ _ _ Q hQ y) ∧
          (∫ x : I, max (x.1-p y) 0 ∂Q y) = scalarValue (rowLaw F y)) := by
  obtain ⟨s,hs,hm⟩ := scalar_optimal_shape_borel hL hH
  let t : Y → S := fun y => s (rowLaw F y)
  have ht : Measurable t := hs.comp (kernel_weak_law_measurable F)
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  have hf : Measurable (fun y => shapeLaw hL hH (t y)) :=
    (shapeLaw_continuous hL hH).measurable.comp ht
  let Q := weakLawKernel (fun y => shapeLaw hL hH (t y)) hf
  letI : IsMarkovKernel Q := inferInstance
  refine ⟨t,ht,Q,inferInstance,fun y => shapeFloor (t y),shapeFloor_continuous.measurable.comp ht,?_⟩
  intro y
  have he : rowLaw Q y = shapeLaw hL hH (t y) := ProbabilityMeasure.toMeasure_injective rfl
  have hc := hm (rowLaw F y)
  have hq := shapeFloor_best_quote hL hH (t y)
  refine ⟨he,he.symm ▸ hc.1,he.symm ▸ hc.2,rfl,shapeFloor_nonneg _,?_,?_⟩
  · change Pricing.quoteRevenue (Pricing.weakTail (shapeLaw hL hH (t y) : Measure I)
        Subtype.val) (shapeFloor (t y)) = scalarPosted (rowLaw Q y)
    rw [he]
    exact hq.1
  · exact hq.2.trans hc.2

end
end ResearchNotes.CountervailingPower
