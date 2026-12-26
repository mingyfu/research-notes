import ResearchNotes.ShapeRank
import ResearchNotes.VariableRegrouping

/-! Perturb only the positive capped component, leaving the nonpositive
atom unchanged. The contraction and the jointly measurable common-rank
law are valid also at zero probability and zero floor. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology ENNReal
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I
local notation "S" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)
local notation "E" => Set.Icc (0 : ℝ) 1

def shapeMean (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) : ℝ :=
  ∫ x : I, x.1 ∂(shapePositive hL hH s : Measure I)

theorem shapeMean_continuous (hL : L ≤ 0) (hH : 0 ≤ H) :
    Continuous (shapeMean hL hH : S → ℝ) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨Subtype.val,continuous_subtype_val⟩ : C(I,ℝ))).comp (shapePositive_continuous hL hH)

theorem shapePositive_support (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    ∀ᵐ x ∂(shapePositive hL hH s : Measure I), x.1 ∈ Icc (shapeFloor s) (shapeCap s) := by
  change ∀ᵐ x ∂uniformUnit.map (shapeDraw hL hH s), x.1 ∈ Icc _ _
  rw [ae_map_iff (shapeDraw_measurable hL hH s).aemeasurable
    (continuous_subtype_val.measurable measurableSet_Icc)]
  filter_upwards [shapeDraw_ae hL hH s,cappedDraw_mem_ae (shapeFloor_nonneg s) (shapeFloor_le_cap s)]
    with u hu hm
  rw [hu]
  exact hm

theorem shapeMean_mem (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    shapeMean hL hH s ∈ Icc (shapeFloor s) (shapeCap s) := by
  have hi : Integrable (fun x : I => x.1) (shapePositive hL hH s : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := shapePositive_support hL hH s
  refine ⟨?_,?_⟩
  · simpa [shapeMean] using integral_mono_ae (integrable_const (shapeFloor s)) hi (h.mono fun _ hx => hx.1)
  · simpa [shapeMean] using integral_mono_ae hi (integrable_const (shapeCap s)) (h.mono fun _ hx => hx.2)

theorem shapeMean_zero (hL : L ≤ 0) (hH : 0 ≤ H) (s : S)
    (hr : shapeFloor s = 0) : shapeMean hL hH s = 0 := by
  unfold shapeMean shapePositive
  change (∫ x : I, x.1 ∂uniformUnit.map (shapeDraw hL hH s)) = 0
  rw [integral_map (shapeDraw_measurable hL hH s).aemeasurable continuous_subtype_val.aestronglyMeasurable]
  rw [integral_congr_ae ((shapeDraw_ae hL hH s).mono fun _ hu => by
    rw [hu,cappedDraw,hr,zero_div,min_eq_right ((shapeFloor_nonneg s).trans (shapeFloor_le_cap s))])]
  simp

def shapeMeanPoint (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) : I :=
  ⟨shapeMean hL hH s,hL.trans ((shapeFloor_nonneg s).trans (shapeMean_mem hL hH s).1),
    (shapeMean_mem hL hH s).2.trans (shapeCap_le s)⟩

def shiftPositiveMap (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) (x : I) : I :=
  ⟨(1-e.1)*x.1+e.1*shapeMean hL hH s, by
    have hm : shapeMean hL hH s ∈ I := (shapeMeanPoint hL hH s).2
    constructor
    · have hx := add_le_add (mul_le_mul_of_nonneg_left x.2.1 (sub_nonneg.mpr e.2.2))
          (mul_le_mul_of_nonneg_left hm.1 e.2.1)
      linarith
    · have hx := add_le_add (mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.mpr e.2.2))
          (mul_le_mul_of_nonneg_left hm.2 e.2.1)
      linarith⟩

theorem shiftPositiveMap_continuous (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) :
    Continuous (fun p : S × I => shiftPositiveMap hL hH e p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
    (continuous_const.mul ((shapeMean_continuous hL hH).comp continuous_fst))

def shiftMap (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) (x : I) : I :=
  if 0 < x.1 then shiftPositiveMap hL hH e s x else x

theorem shiftMap_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) :
    Measurable (fun p : S × I => shiftMap hL hH e p.1 p.2) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (continuous_subtype_val.measurable.comp measurable_snd)
  · exact (shiftPositiveMap_continuous hL hH e).measurable
  · exact measurable_snd

theorem shiftMap_eq_positive_ae (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    (shiftMap hL hH e s) =ᵐ[(shapePositive hL hH s : Measure I)]
      (shiftPositiveMap hL hH e s) := by
  filter_upwards [shapePositive_support hL hH s] with x hx
  by_cases h : 0 < x.1
  · simp [shiftMap,h]
  · have hz : x.1 = 0 := le_antisymm (le_of_not_gt h) ((shapeFloor_nonneg s).trans hx.1)
    have hr : shapeFloor s = 0 := le_antisymm (hx.1.trans (le_of_eq hz)) (shapeFloor_nonneg s)
    apply Subtype.ext
    simp [shiftMap,shiftPositiveMap,hz,shapeMean_zero hL hH s hr]

def shiftedPositive (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) : P :=
  ⟨(shapePositive hL hH s : Measure I).map (shiftPositiveMap hL hH e s),
    Measure.isProbabilityMeasure_map ((shiftPositiveMap_continuous hL hH e).measurable.comp
      (measurable_const.prodMk measurable_id)).aemeasurable⟩

theorem shiftedPositive_contraction (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    ScalarConvexOrder (shiftedPositive hL hH e s) (shapePositive hL hH s) := by
  intro f hf
  let Q := shapePositive hL hH s
  have hc : Continuous (fun x : I => f x.1) :=
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)).comp continuous_subtype_val
  have hmap : Continuous (shiftPositiveMap hL hH e s) :=
    (shiftPositiveMap_continuous hL hH e).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun x : I => f x.1) (Q : Measure I) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨n,hn,hcx⟩ := mean_dirac_contraction Q
  have hnm : n.1 = shapeMean hL hH s := hn
  have hJ := hcx f hf
  change (∫ x : I, f x.1 ∂Measure.dirac n) ≤ ∫ x : I, f x.1 ∂(Q : Measure I) at hJ
  rw [integral_dirac,hnm] at hJ
  change (∫ x : I, f x.1 ∂(Q : Measure I).map (shiftPositiveMap hL hH e s)) ≤ _
  rw [integral_map hmap.measurable.aemeasurable hc.aestronglyMeasurable]
  calc
    _ ≤ ∫ x : I, (1-e.1)*f x.1+e.1*f (shapeMean hL hH s) ∂(Q : Measure I) := by
      apply integral_mono ((hc.comp hmap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hi.const_mul _).add (integrable_const _))
      intro x
      exact hf.2 (mem_univ x.1) (mem_univ (shapeMean hL hH s))
        (sub_nonneg.mpr e.2.2) e.2.1 (by ring)
    _ = (1-e.1)*(∫ x : I, f x.1 ∂(Q : Measure I))+e.1*f (shapeMean hL hH s) := by
      rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const]
      simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hJ e.2.1
      change _ ≤ ∫ x : I, f x.1 ∂(Q : Measure I)
      linarith [h]

def shiftedLaw (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) : P :=
  ⟨(shapeLaw hL hH s : Measure I).map (shiftMap hL hH e s),
    Measure.isProbabilityMeasure_map ((shiftMap_measurable hL hH e).comp
      (measurable_const.prodMk measurable_id)).aemeasurable⟩

theorem shiftedLaw_mix (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    shiftedLaw hL hH e s = mixProb s.1.1 s.1.2 (shiftedPositive hL hH e s)
      ⟨Measure.dirac (shapeNegative hL hH s),inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  let g := shiftMap hL hH e s
  have hg : Measurable g := (shiftMap_measurable hL hH e).comp (measurable_const.prodMk measurable_id)
  change Measure.map g (ENNReal.ofReal s.1.1 • (shapePositive hL hH s : Measure I) +
      ENNReal.ofReal (1-s.1.1) • Measure.dirac (shapeNegative hL hH s)) = _
  rw [Measure.map_add _ _ hg,Measure.map_smul,Measure.map_smul,
    Measure.map_congr (shiftMap_eq_positive_ae hL hH e s),Measure.map_dirac hg]
  have he : g (shapeNegative hL hH s) = shapeNegative hL hH s := by
    simp [g,shiftMap,shapeNegative,not_lt.mpr s.2.1.2.2]
  rw [he]
  rfl

theorem shiftedLaw_contraction (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    ScalarConvexOrder (shiftedLaw hL hH e s) (shapeLaw hL hH s) := by
  rw [shiftedLaw_mix,shapeLaw]
  exact convexOrder_mixProb _ _ (shiftedPositive_contraction hL hH e s) (fun _ _ => le_rfl)

def shiftedRank (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) (h : ℝ) : I :=
  shiftMap hL hH e s (shapeRank hL hH s h)

theorem shiftedRank_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) :
    Measurable (fun p : S × ℝ => shiftedRank hL hH e p.1 p.2) :=
  (shiftMap_measurable hL hH e).comp (measurable_fst.prodMk (shapeRank_measurable hL hH))

theorem shiftedRank_law (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    uniformUnit.map (shiftedRank hL hH e s) = (shiftedLaw hL hH e s : Measure I) := by
  have hg : Measurable (shiftMap hL hH e s) :=
    (shiftMap_measurable hL hH e).comp (measurable_const.prodMk measurable_id)
  have hr : Measurable (shapeRank hL hH s) :=
    (shapeRank_measurable hL hH).comp (measurable_const.prodMk measurable_id)
  change uniformUnit.map (shiftMap hL hH e s ∘ shapeRank hL hH s) = _
  rw [← Measure.map_map hg hr,shapeRank_law]
  rfl

/-- The only discrepancy from the algebraic common-rank formula may be
at the zero rank, which has no mass. -/
theorem shiftedRank_eq_ae (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    ∀ᵐ h ∂uniformUnit, (shiftedRank hL hH e s h).1 =
      blocValue s.1.1 (shapeCap s) (s.1.1*shapeFloor s) (1-e.1)
        (e.1*shapeMean hL hH s) s.2.1.1 h := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc (s := Ioc (0:ℝ) 1)] with h hh
  have hpos : 0 < h := hh.1
  have hv := shapeRank_eq hL hH s h
  change (shiftMap hL hH e s (shapeRank hL hH s h)).1 = _
  by_cases ha : h ≤ s.1.1
  · have hx : (shapeRank hL hH s h).1 = min (shapeCap s) (s.1.1*shapeFloor s/h) := by
      rw [hv,shapeRankValue,blocValue,if_pos ha,if_neg (not_le.mpr hpos),one_mul,add_zero]
    by_cases hr : 0 < shapeFloor s
    · have hv' : 0 < (shapeRank hL hH s h).1 := by
        rw [hx,lt_min_iff]
        exact ⟨hr.trans_le (shapeFloor_le_cap s),div_pos (mul_pos (hpos.trans_le ha) hr) hpos⟩
      rw [shiftMap,if_pos hv']
      simp [shiftPositiveMap,hx,blocValue,ha,not_le.mpr hpos]
    · have hz : shapeFloor s = 0 := le_antisymm (le_of_not_gt hr) (shapeFloor_nonneg s)
      have hzero : (shapeRank hL hH s h).1 = 0 := by
        rw [hx,hz,mul_zero,zero_div,min_eq_right ((shapeFloor_nonneg s).trans (shapeFloor_le_cap s))]
      simp [shiftMap,hzero,blocValue,ha,not_le.mpr hpos,hz,shapeMean_zero hL hH s hz,
        min_eq_right ((shapeFloor_nonneg s).trans (shapeFloor_le_cap s))]
  · have hx : (shapeRank hL hH s h).1 = s.2.1.1 := by
      rw [hv,shapeRankValue,blocValue,if_neg ha]
    simp [shiftMap,hx,blocValue,ha,not_lt.mpr s.2.1.2.2]

variable {Y : Type*} [MeasurableSpace Y]

def taggedShiftedRank (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Y → S)
    (x : Y × ℝ) : Y × I := (x.1,shiftedRank hL hH e (s x.1) x.2)

theorem taggedShiftedRank_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (s : Y → S) (hs : Measurable s) : Measurable (taggedShiftedRank hL hH e s) :=
  measurable_fst.prodMk ((shiftedRank_measurable hL hH e).comp
    ((hs.comp measurable_fst).prodMk measurable_snd))

def shiftedRankKernel (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Y → S) : Kernel Y I :=
  ((Kernel.id : Kernel Y Y) ×ₖ Kernel.const Y uniformUnit).map
    (fun x => (taggedShiftedRank hL hH e s x).2)

theorem shiftedRankKernel_markov (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Y → S)
    (hs : Measurable s) : IsMarkovKernel (shiftedRankKernel hL hH e s) :=
  Kernel.IsMarkovKernel.map _ (measurable_snd.comp (taggedShiftedRank_measurable hL hH e s hs))

theorem shiftedRankKernel_row (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Y → S)
    (hs : Measurable s) (y : Y) :
    shiftedRankKernel hL hH e s y = (shiftedLaw hL hH e (s y) : Measure I) := by
  unfold shiftedRankKernel
  have hm : Measurable (Prod.mk y : ℝ → Y × ℝ) := measurable_const.prodMk measurable_id
  have hg : Measurable (fun x : Y × ℝ => (taggedShiftedRank hL hH e s x).2) :=
    measurable_snd.comp (taggedShiftedRank_measurable hL hH e s hs)
  rw [Kernel.map_apply _ hg,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map hg hm]
  exact shiftedRank_law hL hH e (s y)

/-- The exact joint tagged law, on finite public subpopulations of any mass. -/
theorem finite_taggedShiftedRank_law (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (lam : Measure Y) [IsFiniteMeasure lam] (s : Y → S) (hs : Measurable s) :
    (lam.prod uniformUnit).map (taggedShiftedRank hL hH e s) =
      lam ⊗ₘ shiftedRankKernel hL hH e s := by
  letI := shiftedRankKernel_markov hL hH e s hs
  have hg := taggedShiftedRank_measurable hL hH e s hs
  ext A hA
  rw [Measure.map_apply hg hA,Measure.prod_apply (hg hA),Measure.compProd_apply hA]
  apply lintegral_congr
  intro y
  rw [shiftedRankKernel_row hL hH e s hs y,← shiftedRank_law]
  have hmy : Measurable (shiftedRank hL hH e (s y)) := (shiftedRank_measurable hL hH e).comp
    (measurable_const.prodMk (measurable_id : Measurable (fun h : ℝ => h)))
  rw [Measure.map_apply hmy (measurable_prodMk_left hA)]
  rfl

/-- The unshifted optimum's surplus is its positive mass times mean less
floor. This includes the degenerate all-nonpositive case. -/
theorem shape_surplus_formula (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    scalarSurplus (shapeLaw hL hH s) = s.1.1 * (shapeMean hL hH s-shapeFloor s) := by
  have he : (∫ x : I, max x.1 0 ∂(shapePositive hL hH s : Measure I)) =
      shapeMean hL hH s := by
    apply integral_congr_ae
    filter_upwards [shapePositive_support hL hH s] with x hx
    exact max_eq_left ((shapeFloor_nonneg s).trans hx.1)
  rw [scalarSurplus,shapeLaw_revenue,shapeLaw,positive_mean_mix_nonpositive _ _ _ _
    (fun _ => shapeNegative_ae hL hH s),he]
  ring

theorem shiftedPositive_mean (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    (∫ x : I, x.1 ∂(shiftedPositive hL hH e s : Measure I)) = shapeMean hL hH s := by
  let Q := shapePositive hL hH s
  have hi : Integrable (fun x : I => x.1) (Q : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x : I, x.1 ∂(Q : Measure I).map (shiftPositiveMap hL hH e s)) = _
  have hm : Measurable (shiftPositiveMap hL hH e s) :=
    (shiftPositiveMap_continuous hL hH e).measurable.comp (measurable_const.prodMk measurable_id)
  rw [integral_map hm.aemeasurable continuous_subtype_val.aestronglyMeasurable]
  change (∫ x : I, (1-e.1)*x.1+e.1*shapeMean hL hH s ∂(Q : Measure I)) = _
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const]
  change (1-e.1)*shapeMean hL hH s + _ = _
  simp only [probReal_univ,one_smul]
  ring

theorem shiftedLaw_positive_welfare (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    (∫ x : I, max x.1 0 ∂(shiftedLaw hL hH e s : Measure I)) =
      s.1.1*shapeMean hL hH s := by
  rw [shiftedLaw_mix,positive_mean_mix_nonpositive _ _ _ _ (fun _ => shapeNegative_ae hL hH s)]
  congr 1
  rw [← shiftedPositive_mean hL hH e s]
  apply integral_congr_ae
  change ∀ᵐ x ∂(shapePositive hL hH s : Measure I).map (shiftPositiveMap hL hH e s),
    max x.1 0 = x.1
  have hm : Measurable (shiftPositiveMap hL hH e s) :=
    (shiftPositiveMap_continuous hL hH e).measurable.comp (measurable_const.prodMk measurable_id)
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (continuous_subtype_val.max continuous_const).measurable
    continuous_subtype_val.measurable)]
  filter_upwards [shapePositive_support hL hH s] with x hx
  apply max_eq_left
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr e.2.2) ((shapeFloor_nonneg s).trans hx.1))
    (mul_nonneg e.2.1 ((shapeFloor_nonneg s).trans (shapeMean_mem hL hH s).1))

/-- Full efficient surplus minus the shifted separate-price revenue
is exactly the original optimal surplus times one minus epsilon. -/
theorem shifted_surplus_identity (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : S) :
    (∫ x : I, max x.1 0 ∂(shiftedLaw hL hH e s : Measure I)) -
      s.1.1*((1-e.1)*shapeFloor s+e.1*shapeMean hL hH s) =
        (1-e.1)*scalarSurplus (shapeLaw hL hH s) := by
  rw [shiftedLaw_positive_welfare,shape_surplus_formula]
  ring

end
end ResearchNotes.CountervailingPower
