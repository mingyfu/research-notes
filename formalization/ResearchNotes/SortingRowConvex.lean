import ResearchNotes.SortingRowPrices

/-! Recover a simultaneous row-wise scalar convex order from rational
hinge and affine continuous test inequalities. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {L H : ℝ}
local notation "I" => Icc L H

theorem row_rational_hinges_convexOrder (Q F : ProbabilityMeasure I)
    (hmean : (∫ x : I, x.1 ∂(Q : Measure I)) = ∫ x : I, x.1 ∂(F : Measure I))
    (ht : ∀ t : ℚ, (∫ x : I, max (x.1-(t:ℝ)) 0 ∂(Q : Measure I)) ≤
      ∫ x : I, max (x.1-(t:ℝ)) 0 ∂(F : Measure I)) : ScalarConvexOrder Q F := by
  apply scalar_convex_order_of_stop_loss Q F hmean
  intro t
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show t-ε<t by linarith)
  have hi (a : ℝ) (P : ProbabilityMeasure I) :
      Integrable (fun x : I => max (x.1-a) 0) (P : Measure I) :=
    ((continuous_subtype_val.sub continuous_const).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ x : I, max (x.1-t) 0 ∂(Q : Measure I)) ≤
      ∫ x : I, max (x.1-(q:ℝ)) 0 ∂(Q : Measure I) :=
    integral_mono (hi t Q) (hi q Q) (fun x => max_le_max (by linarith) le_rfl)
  have h2 : (∫ x : I, max (x.1-(q:ℝ)) 0 ∂(F : Measure I)) ≤
      (∫ x : I, max (x.1-t) 0 ∂(F : Measure I)) + ε := by
    have h := integral_mono (hi q F) ((hi t F).add (integrable_const ε)) (fun x => by
      change max (x.1-(q:ℝ)) 0 ≤ max (x.1-t) 0 + ε
      apply max_le
      · linarith [le_max_left (x.1-t) 0]
      · linarith [le_max_right (x.1-t) 0])
    simpa [Pi.add_apply,integral_add (hi t F) (integrable_const ε),integral_const,probReal_univ] using h
  exact h1.trans ((ht q).trans h2)

/-- For continuous nonnegative functions of value, continuous tag tests
give the corresponding row integral inequality. -/
theorem tagged_positive_test {μ : Measure Z} [IsFiniteMeasure μ]
    (Q F : Kernel Z I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (g : C(I,ℝ)) (hg : ∀ x, 0 ≤ g x)
    (ht : ∀ χ : C(Z,ℝ), (∀ z, 0 ≤ χ z) →
      (∫ z, χ z * (∫ x, g x ∂Q z) ∂μ) ≤ ∫ z, χ z*(∫ x, g x ∂F z) ∂μ) :
    ∀ᵐ z ∂μ, (∫ x, g x ∂Q z) ≤ ∫ x, g x ∂F z := by
  have hK (K : Kernel Z I) [IsMarkovKernel K] :
      Measurable (fun z => ∫ x, g x ∂K z) ∧ Integrable (fun z => ∫ x, g x ∂K z) μ := by
    have hm := g.continuous.stronglyMeasurable.integral_kernel (κ := K)
    refine ⟨hm.measurable,?_⟩
    obtain ⟨b,hb⟩ := (isCompact_range g.continuous.norm).bddAbove
    apply Integrable.of_bound hm.aestronglyMeasurable b
    exact Eventually.of_forall fun z => by
      simpa using (norm_integral_le_of_norm_le_const (μ := K z)
        (Eventually.of_forall fun x => hb (mem_range_self x)))
  exact ae_le_of_continuous_tests μ (hK Q).1 (hK F).1 (hK Q).2 (hK F).2
    (fun _ => integral_nonneg hg) (fun _ => integral_nonneg hg) ht

/-- The paper's affine and convex tests can be localized without selecting
a null set for an uncountable family of convex functions. Only two affine
tests and the countable rational hinge family are needed. -/
theorem tagged_convex_tests_imply_order {μ : Measure Z} [IsFiniteMeasure μ]
    (Q F : Kernel Z I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (h : ∀ (χ : C(Z,ℝ)) (f : C(ℝ,ℝ)), (∀ z, 0 ≤ χ z) → ConvexOn ℝ univ f →
      (∫ z, χ z * (∫ x : I, f x.1 ∂Q z) ∂μ) ≤
        ∫ z, χ z * (∫ x : I, f x.1 ∂F z) ∂μ) :
    ∀ᵐ z ∂μ, ScalarConvexOrder (rowLaw Q z) (rowLaw F z) := by
  let a : C(ℝ,ℝ) := ⟨fun x => x-L, continuous_id.sub continuous_const⟩
  let b : C(ℝ,ℝ) := ⟨fun x => H-x, continuous_const.sub continuous_id⟩
  have ha : ConvexOn ℝ univ a := by
    have h := (convexOn_id (convex_univ : Convex ℝ (univ : Set ℝ))).add_const (-L)
    simpa [a, sub_eq_add_neg] using h
  have hb : ConvexOn ℝ univ b := by
    have h := ((concaveOn_id (convex_univ : Convex ℝ (univ : Set ℝ))).neg).add_const H
    simpa [b, sub_eq_add_neg, add_comm] using h
  let a' : C(I,ℝ) := ⟨fun x => a x.1,a.continuous.comp continuous_subtype_val⟩
  let b' : C(I,ℝ) := ⟨fun x => b x.1,b.continuous.comp continuous_subtype_val⟩
  have h1 := tagged_positive_test Q F a' (fun x => sub_nonneg.mpr x.2.1)
    (fun χ hχ => h χ a hχ ha)
  have h2 := tagged_positive_test Q F b' (fun x => sub_nonneg.mpr x.2.2)
    (fun χ hχ => h χ b hχ hb)
  have hmean : ∀ᵐ z ∂μ, (∫ x : I, x.1 ∂Q z) = ∫ x : I, x.1 ∂F z := by
    filter_upwards [h1,h2] with z hz hz'
    have hxi (K : Kernel Z I) [IsMarkovKernel K] :
        Integrable (fun x : I => x.1) (K z) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x : I, x.1-L ∂Q z) ≤ ∫ x : I, x.1-L ∂F z at hz
    change (∫ x : I, H-x.1 ∂Q z) ≤ ∫ x : I, H-x.1 ∂F z at hz'
    rw [integral_sub (hxi Q) (integrable_const _),
      integral_sub (hxi F) (integrable_const _)] at hz
    rw [integral_sub (integrable_const _) (hxi Q),
      integral_sub (integrable_const _) (hxi F)] at hz'
    simp only [integral_const,probReal_univ,one_smul] at hz hz'
    linarith
  have hhinge (q : ℚ) : ∀ᵐ z ∂μ,
      (∫ x : I, max (x.1-(q:ℝ)) 0 ∂Q z) ≤ ∫ x : I, max (x.1-(q:ℝ)) 0 ∂F z := by
    let f : C(ℝ,ℝ) := ⟨fun x => max (x-(q:ℝ)) 0,(continuous_id.sub continuous_const).max continuous_const⟩
    have hh : ConvexOn ℝ univ (fun x : ℝ => x-(q:ℝ)) := by
      simpa [sub_eq_add_neg] using (convexOn_id (convex_univ : Convex ℝ (univ : Set ℝ))).add_const (-(q:ℝ))
    have hf : ConvexOn ℝ univ f := hh.sup (convexOn_const _ convex_univ)
    let f' : C(I,ℝ) := ⟨fun x => f x.1,f.continuous.comp continuous_subtype_val⟩
    exact tagged_positive_test Q F f' (fun x => le_max_right _ _) (fun χ hχ => h χ f hχ hf)
  have hall : ∀ᵐ z ∂μ, ∀ q : ℚ,
      (∫ x : I, max (x.1-(q:ℝ)) 0 ∂Q z) ≤ ∫ x : I, max (x.1-(q:ℝ)) 0 ∂F z := by
    rw [ae_all_iff]
    exact hhinge
  filter_upwards [hmean,hall] with z hz hh
  exact row_rational_hinges_convexOrder (rowLaw Q z) (rowLaw F z) hz hh

end
end ResearchNotes.CountervailingPower
