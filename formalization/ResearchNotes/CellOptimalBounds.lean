import ResearchNotes.SortingRowMixture
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Uniform bounds for all optimal signed-payment menus and their aggregate
utility. These do not depend on a favorable tie-breaking selection. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {ι : Type*} [Fintype ι]
local notation "I" => Set.Icc L H
local notation "X" => (ι → I)
local notation "Law" => ProbabilityMeasure X
def cellBound (L H : ℝ) (ι : Type*) [Fintype ι] : ℝ :=
  (Fintype.card ι : ℝ) * max |L| |H|

theorem cellBound_nonneg : 0 ≤ cellBound L H ι :=
  mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg L).trans (le_max_left _ _))

theorem cell_optimal_expected_utility (hLH : L ≤ H) (P : Law)
    (m : CellMenu L H ι) (hm : m.optimal P) :
    0 ≤ (∫ x, m.utility x ∂(P : Measure X)) ∧
      (∫ x, m.utility x ∂(P : Measure X)) ≤ cellBound L H ι := by
  have hp : 0 ≤ m.profit P := by
    have h := hm (cellPostedMenu (fun _ => 0))
    simpa [CellMenu.profit,cellPostedMenu] using h
  have hgi : Integrable (fun x : X => ∑ i, (x i).1 * m.q i x) (P : Measure X) :=
    integrable_finset_sum _ (fun i _ => cell_alloc_integrable m P i)
  have hg : (∫ x : X, ∑ i, (x i).1 * m.q i x ∂(P : Measure X)) ≤ cellBound L H ι := by
    calc
      _ ≤ ∫ _ : X, cellBound L H ι ∂(P : Measure X) :=
        integral_mono hgi (integrable_const _) (fun x => (le_abs_self _).trans (cell_alloc_value_bound m x x))
      _ = _ := by simp
  refine ⟨integral_nonneg (m.ir),?_⟩
  unfold CellMenu.utility
  rw [integral_sub hgi (cell_payment_integrable hLH m P)]
  change _ - m.profit P ≤ _
  linarith

theorem cell_utility_oscillation (m : CellMenu L H ι) (x y : X) :
    m.utility x ≤ m.utility y + 2 * cellBound L H ι := by
  have h := m.ic y x
  have h1 := (abs_le.mp (cell_alloc_value_bound m x x)).2
  have h2 := (abs_le.mp (cell_alloc_value_bound m y x)).1
  unfold CellMenu.utility cellBound
  linarith

theorem cell_optimal_pointwise_utility (hLH : L ≤ H) (P : Law)
    (m : CellMenu L H ι) (hm : m.optimal P) (x : X) :
    0 ≤ m.utility x ∧ m.utility x ≤ 3 * cellBound L H ι := by
  refine ⟨m.ir x,?_⟩
  have hb := (cell_optimal_expected_utility hLH P m hm).2
  have h : m.utility x ≤ (∫ y, m.utility y ∂(P : Measure X)) + 2 * cellBound L H ι := by
    have h' := integral_mono (μ := (P : Measure X))
      (integrable_const (m.utility x))
      ((cell_utility_integrable hLH m P).add (integrable_const (2 * cellBound L H ι)))
      (cell_utility_oscillation m x)
    change (∫ _ : X, m.utility x ∂(P : Measure X)) ≤ ∫ y, m.utility y + 2 * cellBound L H ι ∂(P : Measure X) at h'
    rw [integral_add (cell_utility_integrable hLH m P) (integrable_const _)] at h'
    simpa using h'
  linarith

variable {Z W Cat : Type*} [MeasurableSpace Z] [Fintype W] [Fintype Cat]
  [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Measurable families of actual SP responses have integrable aggregate
utility even with unrestricted subsidies. Only occupied cells need be optimal. -/
theorem occupied_SP_aggregate_integrable (hLH : L ≤ H) (d : W → Cat → ℕ)
    (G : Measure Z) [IsFiniteMeasure G] (D : Kernel Z W) [IsMarkovKernel D]
    (Q : ∀ w, Kernel Z (ActiveSlots d w → Set.Icc L H)) [∀ w, IsMarkovKernel (Q w)]
    (m : ∀ w, Z → CellMenu L H (ActiveSlots d w))
    (hme : ∀ w, Measurable (fun p : Z × (ActiveSlots d w → I) => (m w p.1).utility p.2))
    (hSP : ∀ᵐ z ∂G, ∀ w, 0 < (D z {w}).toReal →
      (m w z).optimal (cellKernelLaw (L := L) (H := H) d w (Q w) z)) :
    Integrable (fun z => ∑ w, (D z {w}).toReal *
       ∫ x, (m w z).utility x ∂(Q w z)) G := by
  classical
  apply integrable_finset_sum
  intro w _
  have hf : Measurable (fun z => ∫ x, (m w z).utility x ∂(Q w z)) :=
    (hme w).stronglyMeasurable.integral_kernel_prod_right'.measurable
  apply Integrable.of_bound (((D.measurable_coe (measurableSet_singleton w)).ennreal_toReal.mul hf).aestronglyMeasurable)
    (cellBound L H (ActiveSlots d w))
  filter_upwards [hSP] with z hz
  by_cases h : (D z {w}).toReal = 0
  · simp [h,cellBound_nonneg]
  · have hpos : 0 < (D z {w}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
    have hU := cell_optimal_expected_utility hLH
      (cellKernelLaw (L := L) (H := H) d w (Q w) z) (m w z) (hz w hpos)
    change 0 ≤ (∫ x, (m w z).utility x ∂(Q w z)) ∧
      (∫ x, (m w z).utility x ∂(Q w z)) ≤ cellBound L H (ActiveSlots d w) at hU
    have hd : (D z {w}).toReal ≤ 1 := by
      have hh : D z {w} ≤ 1 := by
        simpa only [measure_univ] using (measure_mono (subset_univ ({w} : Set W)) (μ := D z))
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hh
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpos.le hU.1)]
    exact (mul_le_mul_of_nonneg_right hd hU.1).trans (by simpa using hU.2)

end
end ResearchNotes.CountervailingPower
