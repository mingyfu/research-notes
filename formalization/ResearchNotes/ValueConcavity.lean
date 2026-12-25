import ResearchNotes.ConditionalOptimization

/-! The scalar surplus value is concave under arbitrary measurable mixtures,
not only binary combinations. Uses the measurable optimal posterior selector. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {Y : Type*} [MeasurableSpace Y]
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I

def mixedLaw (lam : ProbabilityMeasure Y) (K : Kernel Y I) [IsMarkovKernel K] : P :=
  ⟨K ∘ₘ (lam : Measure Y), inferInstance⟩

theorem mixedLaw_integral (lam : ProbabilityMeasure Y) (K : Kernel Y I) [IsMarkovKernel K]
    (g : I → ℝ) (hg : Integrable g (mixedLaw lam K : Measure I)) :
    (∫ x, g x ∂(mixedLaw lam K : Measure I)) = ∫ y, ∫ x, g x ∂K y ∂(lam : Measure Y) := by
  change (∫ x, g x ∂(K ∘ₘ (lam : Measure Y))) = _
  change Integrable g (K ∘ₘ (lam : Measure Y)) at hg
  rw [Measure.comp_eq_comp_const_apply] at hg ⊢
  rw [Kernel.integral_comp hg,Kernel.const_apply]

theorem row_integral_integrable (lam : ProbabilityMeasure Y) (K : Kernel Y I)
    [IsMarkovKernel K] (g : I → ℝ) (hg : Continuous g) :
    Integrable (fun y => ∫ x, g x ∂K y) (lam : Measure Y) := by
  obtain ⟨b,hb⟩ := (isCompact_range hg.norm).bddAbove
  refine Integrable.of_bound (hg.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable b ?_
  exact Eventually.of_forall fun y => by
    simpa using (norm_integral_le_of_norm_le_const
      (μ := K y) (Filter.Eventually.of_forall fun x => hb (mem_range_self x)))

theorem mixedLaw_cx (lam : ProbabilityMeasure Y) (Q F : Kernel Y I)
    [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(lam : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y)) :
    ScalarConvexOrder (mixedLaw lam Q) (mixedLaw lam F) := by
  intro f hf
  have hc : Continuous (fun x : I => f x.1) :=
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)).comp continuous_subtype_val
  rw [mixedLaw_integral lam Q _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    mixedLaw_integral lam F _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_mono_ae (row_integral_integrable lam Q _ hc)
    (row_integral_integrable lam F _ hc) (hcx.mono fun y hy => hy f hf)

theorem row_revenue_integrable (lam : ProbabilityMeasure Y) (Q : Kernel Y I)
    [IsMarkovKernel Q] : Integrable (fun y => scalarPosted (rowLaw Q y)) (lam : Measure Y) := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  have hm := scalarPosted_lsc.measurable.comp (kernel_weak_law_measurable Q)
  refine Integrable.of_bound hm.aestronglyMeasurable (max H 0) (Eventually.of_forall fun y => ?_)
  unfold scalarPosted
  rw [Real.norm_eq_abs,abs_of_nonneg (Pricing.value_nonneg (le_max_right H 0) (Pricing.weakTail_le_one _ _))]
  exact Pricing.value_le_cap (le_max_right H 0) (Pricing.weakTail_le_one _ _)

theorem mixedLaw_revenue_le (lam : ProbabilityMeasure Y) (Q : Kernel Y I)
    [IsMarkovKernel Q] :
    scalarPosted (mixedLaw lam Q) ≤ ∫ y, scalarPosted (rowLaw Q y) ∂(lam : Measure Y) := by
  apply Pricing.value_le (le_max_right H 0)
  intro p hp
  let A : Set I := {x | p ≤ x.1}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_subtype_val.measurable
  let g : I → ℝ := A.indicator (fun _ => p)
  have hm : Measurable g := measurable_const.indicator hA
  have hb : ∀ x, ‖g x‖ ≤ p := by
    intro x
    by_cases hx : x ∈ A <;> simp [g,hx,abs_of_nonneg hp.1,hp.1]
  have hi (μ : Measure I) [IsFiniteMeasure μ] : Integrable g μ :=
    Integrable.of_bound hm.aestronglyMeasurable p (Eventually.of_forall hb)
  have he (μ : Measure I) : (∫ x, g x ∂μ) =
      Pricing.quoteRevenue (Pricing.weakTail μ Subtype.val) p := by
    change (∫ x, A.indicator (fun _ => p) x ∂μ) = _
    rw [integral_indicator hA,setIntegral_const]
    simp [Pricing.quoteRevenue,Pricing.weakTail,A,mul_comm]
  rw [← he, mixedLaw_integral lam Q g (hi _)]
  refine integral_mono_ae ?_ (row_revenue_integrable lam Q)
    (Eventually.of_forall fun y => ?_)
  · refine Integrable.of_bound (hm.stronglyMeasurable.integral_kernel (κ := Q)).aestronglyMeasurable p ?_
    exact Eventually.of_forall fun y => by simpa using
      (norm_integral_le_of_norm_le_const (μ := Q y) (Eventually.of_forall hb))
  · change (∫ x, g x ∂Q y) ≤ scalarPosted (rowLaw Q y)
    rw [he]
    exact Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one _ _) hp

/-- Lemma 2's measurable-family Jensen inequality: mixing prior rows is
weakly better than averaging separately optimized buyer surpluses. -/
theorem scalarValue_measurable_mixture_ge (hLH : L ≤ H) (lam : ProbabilityMeasure Y)
    (F : Kernel Y I) [IsMarkovKernel F] :
    (∫ y, scalarValue (rowLaw F y) ∂(lam : Measure Y)) ≤ scalarValue (mixedLaw lam F) := by
  obtain ⟨Q,hQ,hm⟩ := conditional_optimal_laws hLH F
  letI := hQ
  have hcx := mixedLaw_cx lam Q F (Eventually.of_forall fun y => (hm y).1)
  have hv := scalarSurplus_le_value (mixedLaw lam F) (mixedLaw lam Q) hcx
  apply le_trans _ hv
  have hc : Continuous (fun x : I => max x.1 0) := continuous_subtype_val.max continuous_const
  calc
    _ = ∫ y, scalarSurplus (rowLaw Q y) ∂(lam : Measure Y) :=
      integral_congr_ae (Eventually.of_forall fun y => (hm y).2.symm)
    _ = (∫ x, max x.1 0 ∂(mixedLaw lam Q : Measure I)) -
          ∫ y, scalarPosted (rowLaw Q y) ∂(lam : Measure Y) := by
      change (∫ y, (∫ x : I, max x.1 0 ∂Q y) - scalarPosted (rowLaw Q y) ∂(lam : Measure Y)) = _
      rw [integral_sub (row_integral_integrable lam Q _ hc) (row_revenue_integrable lam Q),
        mixedLaw_integral lam Q _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    _ ≤ scalarSurplus (mixedLaw lam Q) :=
      sub_le_sub_left (mixedLaw_revenue_le lam Q) _

end
end ResearchNotes.CountervailingPower
