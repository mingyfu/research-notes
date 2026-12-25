import ResearchNotes.ShapeSelection
import ResearchNotes.CommonRank
import ResearchNotes.ConditionalRegrouping

/-! The measurable optimizing shapes can be realized by the same uniform
rank across all service slots. This identifies the actual marginal law of
the common-rank curve in Lemma A.2, with no independent ranks required. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I
local notation "S" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)

def shapeRankValue (s : S) (h : ℝ) : ℝ :=
  blocValue s.1.1 (shapeCap s) (s.1.1 * shapeFloor s) 1 0 s.2.1.1 h

def shapeRank (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) (h : ℝ) : I :=
  ⟨max L (min H (shapeRankValue s h)), le_max_left _ _,
    max_le (hL.trans hH) (min_le_left _ _)⟩

theorem shapeRankValue_measurable : Measurable (fun p : S × ℝ => shapeRankValue p.1 p.2) := by
  unfold shapeRankValue blocValue shapeCap shapeFloor
  apply Measurable.ite
  · exact measurableSet_le measurable_snd
      (continuous_subtype_val.comp continuous_fst.fst).measurable
  · apply Measurable.add
    · apply Measurable.mul measurable_const
      apply Measurable.ite
      · exact measurableSet_le measurable_snd measurable_const
      · fun_prop
      · fun_prop
    · exact measurable_const
  · fun_prop

theorem shapeRank_measurable (hL : L ≤ 0) (hH : 0 ≤ H) :
    Measurable (fun p : S × ℝ => shapeRank hL hH p.1 p.2) :=
  (measurable_const.max (measurable_const.min shapeRankValue_measurable)).subtype_mk

theorem shapeRank_mem (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) (h : ℝ) :
    shapeRankValue s h ∈ I := by
  unfold shapeRankValue blocValue
  split
  · simp only [one_mul,add_zero]
    split
    · exact ⟨hL.trans s.2.2.2.2.1,shapeCap_le s⟩
    · exact ⟨hL.trans (le_min s.2.2.2.2.1
        (div_nonneg (mul_nonneg s.1.2.1 (shapeFloor_nonneg s))
          (le_of_not_ge ‹¬ h ≤ 0›))), (min_le_left _ _).trans (shapeCap_le s)⟩
  · exact ⟨s.2.1.2.1,s.2.1.2.2.trans hH⟩

theorem shapeRank_eq (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) (h : ℝ) :
    (shapeRank hL hH s h).1 = shapeRankValue s h := by
  have hm := shapeRank_mem hL hH s h
  change max L (min H _) = _
  rw [min_eq_right hm.2,max_eq_right hm.1]

theorem shapeRankValue_tail (s : S) (p : ℝ) :
    Pricing.weakTail uniformUnit (shapeRankValue s) p =
      s.1.1 * cappedTail (shapeFloor s) (shapeCap s) p +
        (1-s.1.1) * (if p ≤ s.2.1.1 then 1 else 0) := by
  let a := s.1.1
  let r := shapeFloor s
  let b := shapeCap s
  let n := s.2.1.1
  have ha : a ∈ Icc (0 : ℝ) 1 := s.1.2
  have hr : 0 ≤ r := shapeFloor_nonneg s
  have hrb : r ≤ b := shapeFloor_le_cap s
  have hn : n ≤ 0 := s.2.1.2.2
  have hme : MeasurableSet {u : ℝ | p ≤ shapeRankValue s u} :=
    measurableSet_le measurable_const
      (shapeRankValue_measurable.comp (measurable_const.prodMk measurable_id))
  change uniformUnit.real {u : ℝ | p ≤ shapeRankValue s u} =
    a*cappedTail r b p+(1-a)*(if p ≤ n then 1 else 0)
  rw [uniformUnit,Measure.real,Measure.restrict_apply hme]
  change volume.real ({u : ℝ | p ≤ shapeRankValue s u} ∩ Ioc 0 1) = _
  have hv (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      shapeRankValue s u = if u ≤ a then min b (a*r/u) else n := by
    simp [shapeRankValue,blocValue,a,b,r,n,not_le_of_gt hu.1]
  by_cases hp : p ≤ n
  · have hset : {u : ℝ | p ≤ shapeRankValue s u} ∩ Ioc 0 1 = Ioc 0 1 := by
      ext u
      refine ⟨fun hu => hu.2,fun hu => ⟨?_,hu⟩⟩
      change p ≤ shapeRankValue s u
      rw [hv u hu]
      split
      · exact hp.trans (hn.trans (le_min (hr.trans hrb)
          (div_nonneg (mul_nonneg ha.1 hr) hu.1.le)))
      · exact hp
    rw [hset,Real.volume_real_Ioc_of_le zero_le_one,cappedTail,if_pos (hp.trans (hn.trans hr)),if_pos hp]
    ring
  · rw [if_neg hp,mul_zero,add_zero]
    by_cases hpr : p ≤ r
    · have hset : {u : ℝ | p ≤ shapeRankValue s u} ∩ Ioc 0 1 = Ioc 0 a := by
        ext u
        constructor
        · rintro ⟨hu,hU⟩
          change p ≤ shapeRankValue s u at hu
          rw [hv u hU] at hu
          split_ifs at hu with h
          · exact ⟨hU.1,h⟩
          · exact False.elim (hp hu)
        · intro hu
          have hU : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1,hu.2.trans ha.2⟩
          refine ⟨?_,hU⟩
          change p ≤ shapeRankValue s u
          rw [hv u hU,if_pos hu.2]
          exact le_min (hpr.trans hrb) (hpr.trans ((le_div_iff₀ hu.1).2
            (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hu.2 hr)))
      rw [hset,Real.volume_real_Ioc_of_le ha.1,cappedTail,if_pos hpr]
      ring
    · have hpp : 0 < p := hr.trans_lt (lt_of_not_ge hpr)
      by_cases hpb : p ≤ b
      · have hp0 : 0 ≤ a*r/p := div_nonneg (mul_nonneg ha.1 hr) hpp.le
        have hpa : a*r/p ≤ a := (div_le_iff₀ hpp).2
          (mul_le_mul_of_nonneg_left (le_of_not_ge hpr) ha.1)
        have hset : {u : ℝ | p ≤ shapeRankValue s u} ∩ Ioc 0 1 = Ioc 0 (a*r/p) := by
          ext u
          constructor
          · rintro ⟨hu,hU⟩
            change p ≤ shapeRankValue s u at hu
            rw [hv u hU] at hu
            split_ifs at hu with h
            · have hval := hu.trans (min_le_right _ _)
              exact ⟨hU.1, (le_div_iff₀ hpp).2
                (by simpa [mul_comm] using (le_div_iff₀ hU.1).1 hval)⟩
            · exact False.elim (hp hu)
          · intro hu
            have hua := hu.2.trans hpa
            have hU : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1,hua.trans ha.2⟩
            refine ⟨?_,hU⟩
            change p ≤ shapeRankValue s u
            rw [hv u hU,if_pos hua]
            exact le_min hpb ((le_div_iff₀ hu.1).2
              (by simpa [mul_comm] using (le_div_iff₀ hpp).1 hu.2))
        rw [hset,Real.volume_real_Ioc_of_le hp0,cappedTail,if_neg hpr,if_pos hpb]
        ring
      · have hset : {u : ℝ | p ≤ shapeRankValue s u} ∩ Ioc 0 1 = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro u hu
          have huv := hu.1
          change p ≤ shapeRankValue s u at huv
          rw [hv u hu.2] at huv
          split_ifs at huv
          · exact hpb (huv.trans (min_le_left _ _))
          · exact hp huv
        rw [hset,measureReal_empty,cappedTail,if_neg hpr,if_neg hpb,mul_zero]

/-- The common-rank variable has exactly the optimizing shape's law. -/
theorem shapeRank_law (hL : L ≤ 0) (hH : 0 ≤ H) (s : S) :
    uniformUnit.map (shapeRank hL hH s) = (shapeLaw hL hH s : Measure I) := by
  have hm : Measurable (shapeRank hL hH s) :=
    (shapeRank_measurable hL hH).comp (measurable_const.prodMk measurable_id)
  let q : P := ⟨uniformUnit.map (shapeRank hL hH s),
    Measure.isProbabilityMeasure_map hm.aemeasurable⟩
  change (q : Measure I) = _
  congr 1
  apply law_eq_of_weakTail
  intro p
  rw [shapeLaw,weakTail_mixProb,shapePositive_tail]
  have hd : Pricing.weakTail (Measure.dirac (shapeNegative hL hH s)) Subtype.val p =
      (if p ≤ s.2.1.1 then 1 else 0) := by
    unfold Pricing.weakTail Measure.real
    rw [Measure.dirac_apply' _ (measurableSet_le measurable_const continuous_subtype_val.measurable)]
    change (if p ≤ s.2.1.1 then (1 : ℝ≥0∞) else 0).toReal = _
    split <;> simp
  change Pricing.weakTail (q : Measure I) Subtype.val p = s.1.1 * cappedTail (shapeFloor s) (shapeCap s) p + (1-s.1.1) * Pricing.weakTail (Measure.dirac (shapeNegative hL hH s)) Subtype.val p
  rw [hd,← shapeRankValue_tail]
  unfold Pricing.weakTail
  change (uniformUnit.map (shapeRank hL hH s)).real _ = _
  rw [Measure.real,Measure.map_apply hm (measurableSet_le measurable_const continuous_subtype_val.measurable)]
  apply measureReal_congr
  exact Eventually.of_forall fun u => by
    change (p ≤ (shapeRank hL hH s u).1) = (p ≤ shapeRankValue s u)
    rw [shapeRank_eq]


variable {Y : Type*} [MeasurableSpace Y]

def publicRank (lam : ProbabilityMeasure Y) : ProbabilityMeasure (Y × ℝ) :=
  ⟨(lam : Measure Y).prod uniformUnit, inferInstance⟩

def taggedShapeRank (hL : L ≤ 0) (hH : 0 ≤ H) (s : Y → S) (x : Y × ℝ) : Y × I :=
  (x.1, shapeRank hL hH (s x.1) x.2)

theorem taggedShapeRank_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (s : Y → S)
    (hs : Measurable s) : Measurable (taggedShapeRank hL hH s) :=
  measurable_fst.prodMk ((shapeRank_measurable hL hH).comp
    ((hs.comp measurable_fst).prodMk measurable_snd))

/-- The same independent common rank works across the public cells, with
exact equality of the joint tagged law, not only unconditional marginals. -/
theorem taggedShapeRank_law (hL : L ≤ 0) (hH : 0 ≤ H) (lam : ProbabilityMeasure Y)
    (s : Y → S) (hs : Measurable s) (Q : Kernel Y I) [IsMarkovKernel Q]
    (hQ : ∀ y, Q y = (shapeLaw hL hH (s y) : Measure I)) :
    (publicRank lam : Measure (Y × ℝ)).map (taggedShapeRank hL hH s) =
      (cellLaw lam Q : Measure (Y × I)) := by
  have hg := taggedShapeRank_measurable hL hH s hs
  ext A hA
  change ((lam : Measure Y).prod uniformUnit).map (taggedShapeRank hL hH s) A =
    ((lam : Measure Y) ⊗ₘ Q) A
  rw [Measure.map_apply hg hA,Measure.prod_apply (hg hA),Measure.compProd_apply hA]
  apply lintegral_congr
  intro y
  rw [hQ y,← shapeRank_law hL hH (s y)]
  have hmy : Measurable (shapeRank hL hH (s y)) :=
    (shapeRank_measurable hL hH).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hmy (measurable_prodMk_left hA)]
  rfl

/-- A family of optimizers, each with a measurable price and exact conditional
rank law, implemented jointly over the same public tag and uniform rank. -/
theorem conditional_optimal_rank (hL : L ≤ 0) (hH : 0 ≤ H) (lam : ProbabilityMeasure Y)
    (F : Kernel Y I) [IsMarkovKernel F] :
    ∃ s : Y → S, Measurable s ∧
      ∃ Q : Kernel Y I, ∃ hQ : IsMarkovKernel Q,
      ∃ p : Y → ℝ, Measurable p ∧
        (publicRank lam : Measure (Y × ℝ)).map (taggedShapeRank hL hH s) =
          (@cellLaw _ _ _ _ lam Q hQ : Measure (Y × I)) ∧
        ∀ y, ScalarConvexOrder (@rowLaw _ _ _ _ Q hQ y) (rowLaw F y) ∧
          scalarSurplus (@rowLaw _ _ _ _ Q hQ y) = scalarValue (rowLaw F y) ∧
          p y = shapeFloor (s y) ∧ 0 ≤ p y ∧
          Pricing.quoteRevenue (Pricing.weakTail (Q y) Subtype.val) (p y) =
            scalarPosted (@rowLaw _ _ _ _ Q hQ y) ∧
          (∫ x : I, max (x.1-p y) 0 ∂Q y) = scalarValue (rowLaw F y) := by
  obtain ⟨s,hs,Q,hQ,p,hp,hm⟩ := conditional_optimal_shape hL hH F
  letI := hQ
  exact ⟨s,hs,Q,hQ,p,hp,
    taggedShapeRank_law hL hH lam s hs Q (fun y =>
      congrArg ProbabilityMeasure.toMeasure (hm y).1),
    fun y => (hm y).2⟩

end
end ResearchNotes.CountervailingPower
