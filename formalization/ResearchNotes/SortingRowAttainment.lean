import ResearchNotes.SortingRowDisintegration
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! Reverse construction of the tagged LP row constraints from measurable
optimal scalar posterior laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure

theorem quoteRamp_integral_le_posted (Q : ProbabilityMeasure I)
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (∫ x : I, quoteRamp q n x.1 ∂(Q : Measure I)) ≤ scalarPosted Q := by
  let S : Set I := {x | q ≤ x.1}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
  have hle : (∫ x : I, quoteRamp q n x.1 ∂(Q : Measure I)) ≤
      ∫ x : I, S.indicator (fun _ => q) x ∂(Q : Measure I) := by
    apply integral_mono
    · exact ((quoteRamp_continuous q n).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (integrable_const _).indicator hS
    · intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact mul_le_of_le_one_right hq (min_le_left _ _)
      · rw [indicator_of_notMem hx]
        unfold quoteRamp
        have h : x.1 < q := lt_of_not_ge hx
        change q * min 1 ((n : ℝ) * max (x.1-q) 0) ≤ 0
        rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero,min_eq_right zero_le_one,mul_zero]
  rw [integral_indicator_const _ hS] at hle
  apply hle.trans
  by_cases hqH : q ≤ max H 0
  · unfold scalarPosted
    have hr := Pricing.quoteRevenue_le_value
      (Pricing.weakTail_le_one (Q : Measure I) Subtype.val)
      (M := max H 0) (p := q) ⟨hq,hqH⟩
    simpa [S,Pricing.quoteRevenue,Pricing.weakTail,smul_eq_mul,mul_comm] using hr
  · have he : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hqH ((show q ≤ x.1 from hx).trans (x.2.2.trans (le_max_left H 0)))
    rw [he,measureReal_empty,zero_smul]
    exact Pricing.value_nonneg (le_max_right H 0) (Pricing.weakTail_le_one _ _)

/-- The canonical tagged finite measure of an optimal conditional law and its
actual monopoly revenue measure satisfy every LP row test, attaining the
scalar value integral. -/
theorem sorting_tagged_row_attainment (hLH : L ≤ H) (C : FM Z)
    (π : FM (I × Z)) (cap : ℝ≥0) (hcap : max H 0 ≤ (cap : ℝ))
    (F : Kernel Z I) [IsMarkovKernel F]
    (hF : ((C : Measure Z) ⊗ₘ F) = (π : Measure (I × Z)).map Prod.swap) :
    ∃ κ : FM (I × Z), ∃ ρ : FM Z,
      κ.map Prod.snd = C ∧
      (ρ : Measure Z) ≤ ((cap • C : FM Z) : Measure Z) ∧
      (∀ (χ : C(Z,ℝ)) (f : C(ℝ,ℝ)), (∀ z, 0 ≤ χ z) → ConvexOn ℝ univ f →
        (∫ x : I × Z, χ x.2 * f x.1.1 ∂(κ : Measure (I × Z))) ≤
          ∫ x : I × Z, χ x.2 * f x.1.1 ∂(π : Measure (I × Z))) ∧
      (∀ (χ : C(Z,ℝ)) (q : ℚ) (n : ℕ), (∀ z, 0 ≤ χ z) → 0 ≤ q →
        (∫ x : I × Z, χ x.2 * quoteRamp q n x.1.1 ∂(κ : Measure (I × Z))) ≤
          ∫ z, χ z ∂(ρ : Measure Z)) ∧
      ((∫ x : I × Z, max x.1.1 0 ∂(κ : Measure (I × Z))) - (ρ.mass : ℝ)) =
        ∫ z, scalarValue (rowLaw F z) ∂(C : Measure Z) := by
  obtain ⟨Q,hQ,hm⟩ := conditional_optimal_laws hLH F
  letI := hQ
  let r := fun z => scalarPosted (rowLaw Q z)
  have hr : Measurable r := by
    letI : MeasurableSpace (ProbabilityMeasure I) := borel (ProbabilityMeasure I)
    letI : BorelSpace (ProbabilityMeasure I) := ⟨rfl⟩
    exact scalarPosted_lsc.measurable.comp (kernel_weak_law_measurable Q)
  have hr0 (z : Z) : 0 ≤ r z :=
    Pricing.value_nonneg (le_max_right H 0) (Pricing.weakTail_le_one _ _)
  have hrb (z : Z) : r z ≤ max H 0 :=
    Pricing.value_le_cap (le_max_right H 0) (Pricing.weakTail_le_one _ _)
  have hir : Integrable r (C : Measure Z) := by
    apply Integrable.of_bound hr.aestronglyMeasurable (max H 0)
    exact Eventually.of_forall fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (hr0 z)] using hrb z
  let κ : FM (I × Z) := ⟨((C : Measure Z) ⊗ₘ Q).map Prod.swap,inferInstance⟩
  letI : IsFiniteMeasure ((C : Measure Z).withDensity (fun z => ENNReal.ofReal (r z))) :=
    isFiniteMeasure_withDensity_ofReal hir.2
  let ρ : FM Z := ⟨(C : Measure Z).withDensity (fun z => ENNReal.ofReal (r z)),inferInstance⟩
  have hκ : ((C : Measure Z) ⊗ₘ Q) = (κ : Measure (I × Z)).map Prod.swap := by
    change _ = (((C : Measure Z) ⊗ₘ Q).map Prod.swap).map Prod.swap
    rw [Measure.map_map measurable_swap measurable_swap]
    have he : (Prod.swap ∘ Prod.swap : Z × I → Z × I) = id := by funext x; exact Prod.swap_swap x
    rw [he,Measure.map_id]
  have hκsnd : κ.map Prod.snd = C := by
    apply FiniteMeasure.toMeasure_injective
    change (((C : Measure Z) ⊗ₘ Q).map Prod.swap).map Prod.snd = _
    rw [Measure.map_map measurable_snd measurable_swap]
    exact Measure.fst_compProd (C : Measure Z) Q
  have hρ : (ρ : Measure Z) ≤ ((cap • C : FM Z) : Measure Z) := by
    change (C : Measure Z).withDensity (fun z => ENNReal.ofReal (r z)) ≤ (cap : ℝ≥0∞) • (C : Measure Z)
    rw [← withDensity_const]
    apply withDensity_mono
    exact Eventually.of_forall fun z => by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((hrb z).trans hcap)
  have hrev (χ : C(Z,ℝ)) : (∫ z, χ z ∂(ρ : Measure Z)) =
      ∫ z, χ z * r z ∂(C : Measure Z) := by
    change (∫ z, χ z ∂(C : Measure Z).withDensity (fun z => ENNReal.ofReal (r z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal,hr0,smul_eq_mul,mul_comm]
  refine ⟨κ,ρ,hκsnd,hρ,?_,?_,?_⟩
  · intro χ f hχ hf
    let g : C(I × Z,ℝ) := ⟨fun x => χ x.2 * f x.1.1,
      (χ.continuous.comp continuous_snd).mul (f.continuous.comp
        (continuous_subtype_val.comp continuous_fst))⟩
    change (∫ x, g x ∂(κ : Measure (I × Z))) ≤ ∫ x, g x ∂(π : Measure (I × Z))
    rw [tagged_disintegrated_integral C κ Q hκ g,
      tagged_disintegrated_integral C π F hF g]
    simp only [g,ContinuousMap.coe_mk,integral_const_mul]
    let f' : C(I,ℝ) := ⟨fun x => f x.1,f.continuous.comp continuous_subtype_val⟩
    obtain ⟨b,hb⟩ := (isCompact_range χ.continuous.norm).bddAbove
    apply integral_mono
    · exact (finite_row_integrable (C : Measure Z) Q f').bdd_mul χ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => hb (mem_range_self z))
    · exact (finite_row_integrable (C : Measure Z) F f').bdd_mul χ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => hb (mem_range_self z))
    · intro z
      exact mul_le_mul_of_nonneg_left ((hm z).1 f hf) (hχ z)
  · intro χ q n hχ hq
    let g : C(I × Z,ℝ) := ⟨fun x => χ x.2 * quoteRamp q n x.1.1,
      (χ.continuous.comp continuous_snd).mul
        ((quoteRamp_continuous q n).comp (continuous_subtype_val.comp continuous_fst))⟩
    change (∫ x, g x ∂(κ : Measure (I × Z))) ≤ _
    rw [tagged_disintegrated_integral C κ Q hκ g,hrev χ]
    simp only [g,ContinuousMap.coe_mk,integral_const_mul]
    have hi := finite_row_integrable (C : Measure Z) Q
      (⟨fun x : I => quoteRamp q n x.1,(quoteRamp_continuous q n).comp continuous_subtype_val⟩ : C(I,ℝ))
    obtain ⟨b,hb⟩ := (isCompact_range χ.continuous.norm).bddAbove
    apply integral_mono
    · exact hi.bdd_mul χ.continuous.aestronglyMeasurable (Eventually.of_forall fun z => hb (mem_range_self z))
    · exact hir.bdd_mul χ.continuous.aestronglyMeasurable (Eventually.of_forall fun z => hb (mem_range_self z))
    · intro z
      exact mul_le_mul_of_nonneg_left (quoteRamp_integral_le_posted (rowLaw Q z) q (by exact_mod_cast hq) n) (hχ z)
  · let g : C(I × Z,ℝ) := ⟨fun x => max x.1.1 0,
      (continuous_subtype_val.comp continuous_fst).max continuous_const⟩
    let g' : C(I,ℝ) := ⟨fun x => max x.1 0, continuous_subtype_val.max continuous_const⟩
    have hm' := hrev (1 : C(Z,ℝ))
    simp only [ContinuousMap.one_apply,one_mul,integral_const,smul_eq_mul,mul_one] at hm'
    have hmass : (ρ.mass : ℝ) = ∫ z, r z ∂(C : Measure Z) := by
      rw [← hm']
      rfl
    change (∫ x, g x ∂(κ : Measure (I × Z))) - _ = _
    rw [tagged_disintegrated_integral C κ Q hκ g,hmass]
    change (∫ z, ∫ x, g' x ∂Q z ∂(C : Measure Z)) - _ = _
    rw [← integral_sub (finite_row_integrable (C : Measure Z) Q g') hir]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => (hm z).2

end
end ResearchNotes.CountervailingPower
