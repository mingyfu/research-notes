import ResearchNotes.SortingRowConvex

/-! Disintegrate actual tagged finite measures in the compact sorting LP,
recover the row convex order and unrestricted monopoly cap, and bound
the LP objective by the scalar optimal-value integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure

theorem finite_tagged_disintegrate (hLH : L ≤ H) (C : FM Z) (κ : FM (I × Z))
    (hκ : κ.map Prod.snd = C) :
    ∃ Q : Kernel Z I, IsMarkovKernel Q ∧
      ((C : Measure Z) ⊗ₘ Q) = (κ : Measure (I × Z)).map Prod.swap := by
  letI : Nonempty I := ⟨⟨L,le_rfl,hLH⟩⟩
  let ν := (κ : Measure (I × Z)).map Prod.swap
  have hfst : ν.fst = (C : Measure Z) := by
    unfold ν Measure.fst
    rw [Measure.map_map measurable_fst measurable_swap]
    exact congrArg FiniteMeasure.toMeasure hκ
  let Q := ν.condKernel
  exact ⟨Q,inferInstance,by rw [← hfst]; exact ν.disintegrate Q⟩

theorem tagged_disintegrated_integral (C : FM Z) (κ : FM (I × Z))
    (Q : Kernel Z I) [IsMarkovKernel Q]
    (hQ : ((C : Measure Z) ⊗ₘ Q) = (κ : Measure (I × Z)).map Prod.swap)
    (g : C(I × Z,ℝ)) :
    (∫ x, g x ∂(κ : Measure (I × Z))) =
      ∫ z, ∫ x, g (x,z) ∂Q z ∂(C : Measure Z) := by
  let f : Z × I → ℝ := fun p => g (p.2,p.1)
  have hf : Continuous f := g.continuous.comp continuous_swap
  have hi : Integrable f ((C : Measure Z) ⊗ₘ Q) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Measure.integral_compProd hi, hQ,
    integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem finite_row_integrable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (Q : Kernel Y I) [IsMarkovKernel Q] (g : C(I,ℝ)) :
    Integrable (fun y => ∫ x, g x ∂Q y) μ := by
  obtain ⟨b,hb⟩ := (isCompact_range g.continuous.norm).bddAbove
  apply Integrable.of_bound (g.continuous.stronglyMeasurable.integral_kernel (κ := Q)).aestronglyMeasurable b
  exact Eventually.of_forall fun y => by
    simpa using (norm_integral_le_of_norm_le_const (μ := Q y)
      (Eventually.of_forall fun x => hb (mem_range_self x)))

theorem finite_row_value_integrable {Y : Type*} [MeasurableSpace Y]
    (hLH : L ≤ H) (μ : Measure Y) [IsFiniteMeasure μ]
    (F : Kernel Y I) [IsMarkovKernel F] :
    Integrable (fun y => scalarValue (rowLaw F y)) μ := by
  obtain ⟨Q,hQ,hm⟩ := conditional_optimal_laws hLH F
  letI := hQ
  have hr : Integrable (fun y => scalarPosted (rowLaw Q y)) μ := by
    letI : MeasurableSpace (ProbabilityMeasure I) := borel (ProbabilityMeasure I)
    letI : BorelSpace (ProbabilityMeasure I) := ⟨rfl⟩
    have hm := scalarPosted_lsc.measurable.comp (kernel_weak_law_measurable Q)
    apply Integrable.of_bound hm.aestronglyMeasurable (max H 0)
    filter_upwards [] with y
    change ‖scalarPosted (rowLaw Q y)‖ ≤ max H 0
    unfold scalarPosted
    rw [Real.norm_eq_abs,abs_of_nonneg (Pricing.value_nonneg (le_max_right H 0)
      (Pricing.weakTail_le_one _ _))]
    exact Pricing.value_le_cap (le_max_right H 0) (Pricing.weakTail_le_one _ _)
  let g : C(I,ℝ) := ⟨fun x => max x.1 0,continuous_subtype_val.max continuous_const⟩
  exact ((finite_row_integrable μ Q g).sub hr).congr
    (Eventually.of_forall fun y => (hm y).2)

/-- A true pair of tagged prior and posterior measures with a dominated
revenue cap: continuous-test feasibility implies row feasibility, and the
positive-welfare-minus-cap objective is at most the scalar optimal value.
The bound holds for zero type mass as well. -/
theorem sorting_tagged_row_upper (hLH : L ≤ H) (C : FM Z) (π κ : FM (I × Z))
    (ρ : FM Z) (cap : ℝ≥0)
    (hπ : π.map Prod.snd = C) (hκ : κ.map Prod.snd = C)
    (hρ : (ρ : Measure Z) ≤ ((cap • C : FM Z) : Measure Z))
    (hcx : ∀ (χ : C(Z,ℝ)) (f : C(ℝ,ℝ)), (∀ z, 0 ≤ χ z) → ConvexOn ℝ univ f →
      (∫ x : I × Z, χ x.2 * f x.1.1 ∂(κ : Measure (I × Z))) ≤
        ∫ x : I × Z, χ x.2 * f x.1.1 ∂(π : Measure (I × Z)))
    (hprice : ∀ (χ : C(Z,ℝ)) (q : ℚ) (n : ℕ), (∀ z, 0 ≤ χ z) → 0 ≤ q →
      (∫ x : I × Z, χ x.2 * quoteRamp q n x.1.1 ∂(κ : Measure (I × Z))) ≤
        ∫ z, χ z ∂(ρ : Measure Z)) :
    ∃ F Q : Kernel Z I, ∃ (hF : IsMarkovKernel F) (hQ : IsMarkovKernel Q),
      ((C : Measure Z) ⊗ₘ F) = (π : Measure (I × Z)).map Prod.swap ∧
      ((C : Measure Z) ⊗ₘ Q) = (κ : Measure (I × Z)).map Prod.swap ∧
      (∀ᵐ z ∂(C : Measure Z), ScalarConvexOrder (@rowLaw L H Z _ Q hQ z) (@rowLaw L H Z _ F hF z)) ∧
      ((∫ x : I × Z, max x.1.1 0 ∂(κ : Measure (I × Z))) - (ρ.mass : ℝ)) ≤
        ∫ z, scalarValue (@rowLaw L H Z _ F hF z) ∂(C : Measure Z) := by
  obtain ⟨F,hF,hFlaw⟩ := finite_tagged_disintegrate hLH C π hπ
  obtain ⟨Q,hQ,hQlaw⟩ := finite_tagged_disintegrate hLH C κ hκ
  letI := hF
  letI := hQ
  let r := fun z => ((ρ : Measure Z).rnDeriv (C : Measure Z) z).toReal
  have hac : (ρ : Measure Z) ≪ (C : Measure Z) := Measure.absolutelyContinuous_of_le_smul hρ
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hir : Integrable r (C : Measure Z) :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      ((Measure.lintegral_rnDeriv_le (μ := (ρ : Measure Z)) (ν := (C : Measure Z))).trans_lt
        (measure_lt_top _ _)).ne
  have hrev (χ : C(Z,ℝ)) : (∫ z, χ z ∂(ρ : Measure Z)) =
      ∫ z, χ z * r z ∂(C : Measure Z) := by
    simpa [r,smul_eq_mul,mul_comm] using (integral_rnDeriv_smul (f := fun z => χ z) hac).symm
  have hcx' : ∀ᵐ z ∂(C : Measure Z), ScalarConvexOrder (rowLaw Q z) (rowLaw F z) := by
    apply tagged_convex_tests_imply_order Q F
    intro χ f hχ hf
    let g : C(I × Z,ℝ) := ⟨fun x => χ x.2 * f x.1.1,
      (χ.continuous.comp continuous_snd).mul (f.continuous.comp
        (continuous_subtype_val.comp continuous_fst))⟩
    have h := hcx χ f hχ hf
    change (∫ x, g x ∂(κ : Measure (I × Z))) ≤ ∫ x, g x ∂(π : Measure (I × Z)) at h
    rw [tagged_disintegrated_integral C κ Q hQlaw g,
      tagged_disintegrated_integral C π F hFlaw g] at h
    simp only [g,ContinuousMap.coe_mk,integral_const_mul] at h
    exact h
  have hprice' : ∀ᵐ z ∂(C : Measure Z), scalarPosted (rowLaw Q z) ≤ r z := by
    apply tagged_ramps_imply_revenue (C : Measure Z) Q r hr hir (fun _ => ENNReal.toReal_nonneg)
    intro q hq n χ hχ
    let g : C(I × Z,ℝ) := ⟨fun x => χ x.2 * quoteRamp q n x.1.1,
      (χ.continuous.comp continuous_snd).mul
        ((quoteRamp_continuous q n).comp (continuous_subtype_val.comp continuous_fst))⟩
    have h := hprice χ q n hχ hq
    change (∫ x, g x ∂(κ : Measure (I × Z))) ≤ ∫ z, χ z ∂(ρ : Measure Z) at h
    rw [tagged_disintegrated_integral C κ Q hQlaw g,hrev χ] at h
    simp only [g,ContinuousMap.coe_mk,integral_const_mul] at h
    exact h
  refine ⟨F,Q,hF,hQ,hFlaw,hQlaw,hcx',?_⟩
  let g : C(I × Z,ℝ) := ⟨fun x => max x.1.1 0,
    (continuous_subtype_val.comp continuous_fst).max continuous_const⟩
  let g' : C(I,ℝ) := ⟨fun x => max x.1 0, continuous_subtype_val.max continuous_const⟩
  have hw := tagged_disintegrated_integral C κ Q hQlaw g
  have hm := hrev (1 : C(Z,ℝ))
  simp only [ContinuousMap.one_apply,one_mul,integral_const,smul_eq_mul,mul_one] at hm
  have hmass : (ρ.mass : ℝ) = (∫ z, r z ∂(C : Measure Z)) := by
    rw [← hm]
    rfl
  change (∫ x, g x ∂(κ : Measure (I × Z))) - _ ≤ _
  rw [hw,hmass]
  change (∫ z, ∫ x, g' x ∂Q z ∂(C : Measure Z)) - _ ≤ _
  rw [← integral_sub (finite_row_integrable (C : Measure Z) Q g') hir]
  apply integral_mono_ae ((finite_row_integrable (C : Measure Z) Q g').sub hir)
    (finite_row_value_integrable hLH (C : Measure Z) F)
  filter_upwards [hcx',hprice'] with z hz hc
  have h := scalarSurplus_le_value (rowLaw F z) (rowLaw Q z) hz
  unfold scalarSurplus at h
  change (∫ x : I, max x.1 0 ∂Q z) - scalarPosted (rowLaw Q z) ≤ scalarValue (rowLaw F z) at h
  change (∫ x : I, max x.1 0 ∂Q z) - r z ≤ _
  linarith

end
end ResearchNotes.CountervailingPower
