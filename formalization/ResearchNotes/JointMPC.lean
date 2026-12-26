import ResearchNotes.RankDirect
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Conditional means imply joint MPC for the complete portfolio law, not
merely the scalar marginal comparisons. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {ι : Type*} [Fintype ι]
local notation "I" => Set.Icc L H
local notation "X" => (ι → I)
local notation "E" => Set.Icc (0 : ℝ) 1

def realPortfolio (x : X) : ι → ℝ := fun i => (x i).1

theorem realPortfolio_continuous : Continuous (realPortfolio : X → ι → ℝ) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

/-- For an actual measurable signal and a true-portfolio conditional
kernel, the individual conditional mean equations on a common full-mass
set imply every joint convex-test inequality from (MPC). -/
theorem joint_MPC_from_kernel {Y : Type*} [MeasurableSpace Y]
    (μ : ProbabilityMeasure Y) (K : Kernel Y X) [IsMarkovKernel K]
    (r : Y → X) (hr : Measurable r)
    (hm : ∀ᵐ y ∂(μ : Measure Y), ∀ i, (∫ x, (x i).1 ∂K y) = (r y i).1) :
    JointConvexOrder (μ.map hr.aemeasurable) (⟨K ∘ₘ (μ : Measure Y),inferInstance⟩) := by
  intro f hf
  have hfc : Continuous f := continuousOn_univ.mp (by simpa using hf.continuousOn_interior)
  let g := f ∘ (realPortfolio : X → ι → ℝ)
  have hg : Continuous g := hfc.comp realPortfolio_continuous
  have hV : ∀ y, Integrable (realPortfolio : X → ι → ℝ) (K y) :=
    fun y => realPortfolio_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : ∀ y, Integrable g (K y) := fun y =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : ∀ᵐ y ∂(μ : Measure Y), g (r y) ≤ ∫ x, g x ∂K y := by
    filter_upwards [hm] with y hy
    have hmean : (∫ x, realPortfolio x ∂K y) = realPortfolio (r y) := by
      funext i
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).integral_comp_comm (hV y)
      exact h.symm.trans (hy i)
    have hj := hf.map_integral_le hfc.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (hV y) (hgi y)
    rw [hmean] at hj
    exact hj
  have hmix : Integrable g (K ∘ₘ (μ : Measure Y)) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Integrable (fun y => g (r y)) (μ : Measure Y) :=
    (integrable_map_measure hg.aestronglyMeasurable hr.aemeasurable).mp
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change (∫ x, g x ∂((μ : Measure Y).map r)) ≤ ∫ x, g x ∂(K ∘ₘ (μ : Measure Y))
  rw [integral_map hr.aemeasurable hg.aestronglyMeasurable]
  rw [Measure.comp_eq_comp_const_apply] at hmix ⊢
  rw [Kernel.integral_comp hmix,Kernel.const_apply]
  have hrow : Integrable (fun y => ∫ x, g x ∂K y) (μ : Measure Y) := by
    obtain ⟨b,hb⟩ := (isCompact_range hg.norm).bddAbove
    apply Integrable.of_bound (hg.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable b
    exact Eventually.of_forall fun y => by
      simpa using (norm_integral_le_of_norm_le_const
        (μ := K y) (Filter.Eventually.of_forall fun x => hb (mem_range_self x)))
  exact integral_mono_ae hl hrow hJ

/-- In particular, any actual task-vector kernel with the prescribed
conditional shifted-rank means implements the full joint posterior law. -/
theorem shifted_joint_MPC (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (s : ι → (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H))
    (K : Kernel ℝ X) [IsMarkovKernel K]
    (hm : ∀ᵐ h ∂uniformUnit, ∀ i, (∫ x, (x i).1 ∂K h) =
      (rankVector hL hH e s h i).1) :
    JointConvexOrder (rankVectorLaw hL hH e s)
      (⟨K ∘ₘ uniformUnit,inferInstance⟩) :=
  joint_MPC_from_kernel (⟨uniformUnit,inferInstance⟩ : ProbabilityMeasure ℝ) K
    (rankVector hL hH e s) (rankVector_measurable hL hH e s) hm

end
end ResearchNotes.CountervailingPower
