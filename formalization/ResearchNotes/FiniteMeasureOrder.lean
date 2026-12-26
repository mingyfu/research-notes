import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.Tactic

/-! Closed measure domination on compact metric spaces. This is essential
for Borel (rather than topologically closed) workload masks. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem measure_le_continuous_test (μ ν : FiniteMeasure Z) :
    (μ : Measure Z) ≤ (ν : Measure Z) ↔
      ∀ f : C(Z,ℝ), (∀ z, 0 ≤ f z) →
        (∫ z, f z ∂(μ : Measure Z)) ≤ ∫ z, f z ∂(ν : Measure Z) := by
  constructor
  · intro hm f hf
    exact integral_mono_measure hm (Eventually.of_forall hf)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · intro h
    apply Measure.le_iff.mpr
    intro A hA
    apply le_of_forall_gt
    intro r hr
    obtain ⟨U,hAU,hU,hUr⟩ := A.exists_isOpen_lt_of_lt r hr
    apply lt_of_le_of_lt (measure_mono hAU)
    apply lt_of_le_of_lt _ hUr
    rw [hU.measure_eq_biSup_integral_continuous (μ : Measure Z)]
    simp only [iSup_le_iff]
    intro f hfc hfU hfn hf1
    exact (ENNReal.ofReal_le_ofReal (h ⟨f,hfc⟩ hfn)).trans
      (integral_le_measure (fun x _ => hf1 x) (fun x hx => (hfU hx).le))

/-- The order relation is weakly closed even when both measures vary. -/
theorem finiteMeasure_le_isClosed {A : Type*} [TopologicalSpace A]
    (μ ν : A → FiniteMeasure Z) (hμ : Continuous μ) (hν : Continuous ν) :
    IsClosed {a | (μ a : Measure Z) ≤ (ν a : Measure Z)} := by
  have he : {a | (μ a : Measure Z) ≤ (ν a : Measure Z)} =
      ⋂ (f : C(Z,ℝ)) (_ : ∀ z, 0 ≤ f z),
        {a | (∫ z, f z ∂(μ a : Measure Z)) ≤ ∫ z, f z ∂(ν a : Measure Z)} := by
    ext a
    simp only [mem_setOf_eq,mem_iInter]
    exact measure_le_continuous_test _ _
  rw [he]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le ((FiniteMeasure.continuous_integral_continuousMap f).comp hμ)
      ((FiniteMeasure.continuous_integral_continuousMap f).comp hν)

/-- Domination by the restriction of a fixed finite measure incorporates
a measurable admissibility mask without requiring that mask to be closed. -/
theorem workload_mask_closed (G : FiniteMeasure Z) (A : Set Z) :
    IsClosed {μ : FiniteMeasure Z | (μ : Measure Z) ≤ (G : Measure Z).restrict A} := by
  let ν : FiniteMeasure Z := ⟨(G : Measure Z).restrict A,inferInstance⟩
  exact finiteMeasure_le_isClosed id (fun _ => ν) continuous_id continuous_const

theorem workload_mask_iff (G μ : FiniteMeasure Z) (A : Set Z) (hA : MeasurableSet A) :
    (μ : Measure Z) ≤ (G : Measure Z).restrict A ↔
      (μ : Measure Z) ≤ (G : Measure Z) ∧ (μ : Measure Z) Aᶜ = 0 := by
  constructor
  · intro h
    refine ⟨h.trans Measure.restrict_le_self,?_⟩
    have h' := h Aᶜ
    rw [Measure.restrict_apply hA.compl,Set.compl_inter_self,measure_empty] at h'
    exact le_antisymm h' bot_le
  · rintro ⟨h,h0⟩
    apply Measure.le_iff.mpr
    intro X hX
    rw [Measure.restrict_apply hX]
    have hEq : (μ : Measure Z) X = (μ : Measure Z) (X ∩ A) := by
      have hzero : (μ : Measure Z) (X \ A) = 0 :=
        measure_mono_null (by intro x hx; exact hx.2) h0
      have he : (X ∩ A) ∪ (X \ A) = X := by ext x; simp
      have hd : Disjoint (X ∩ A) (X \ A) := Set.disjoint_left.mpr fun x hx hy => hy.2 hx.2
      conv_lhs => rw [← he]
      rw [measure_union hd (hX.diff hA),hzero,add_zero]
    rw [hEq]
    exact h _

end
end ResearchNotes.CountervailingPower
