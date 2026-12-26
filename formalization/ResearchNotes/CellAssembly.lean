import ResearchNotes.CellMechanism
import ResearchNotes.SortingSlots

/-! Variable workloads and the category mixture at a fixed public type.
Each admitted workload has exactly its declared number of category slots.
We retain the full joint prior and posterior in each cell. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {W Cat : Type*} [Fintype W] [Fintype Cat]
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I

/-- Active slots are not padded coordinates: workload d has d_i slots of
category i, including the possibility of an entirely empty portfolio. -/
def ActiveSlots (d : W → Cat → ℕ) (w : W) := Σ i : Cat, Fin (d w i)
instance (d : W → Cat → ℕ) (w : W) : Fintype (ActiveSlots d w) :=
  inferInstanceAs (Fintype (Σ i : Cat, Fin (d w i)))

def meanLoad (d : W → Cat → ℕ) (α : W → ℝ) (i : Cat) : ℝ :=
  ∑ w, α w * (d w i : ℝ)

theorem category_weight_sum (d : W → Cat → ℕ) (α : W → ℝ) (i : Cat) :
    (∑ j : (Σ w : W, Fin (d w i)), α j.1) = meanLoad d α i := by
  rw [Fintype.sum_sigma]
  unfold meanLoad
  apply Finset.sum_congr rfl
  intro w _
  simp [nsmul_eq_mul,mul_comm]

/-- Finite workload aggregation, with exact prior-law equality for each
category. Zero-probability cells need not solve SP. -/
theorem public_type_SP_upper (hLH : L ≤ H)
    (d : W → Cat → ℕ) (α : W → ℝ) (ha : ∀ w, 0 ≤ α w)
    (prior post : ∀ w, ProbabilityMeasure (ActiveSlots d w → I))
    (m : ∀ w, CellMenu L H (ActiveSlots d w))
    (G : Cat → P)
    (hMPC : ∀ w, 0 < α w → JointConvexOrder (post w) (prior w))
    (hSP : ∀ w, 0 < α w → (m w).optimal (post w))
    (hmix : ∀ i, (∑ j : (Σ w : W, Fin (d w i)), ENNReal.ofReal (α j.1) •
      (cellMarginal (prior j.1) ⟨i,j.2⟩ : Measure I)) =
        ENNReal.ofReal (meanLoad d α i) • (G i : Measure I)) :
    (∑ w, α w * ∫ x, (m w).utility x ∂(post w : Measure (ActiveSlots d w → I))) ≤
      ∑ i, meanLoad d α i * scalarValue (G i) := by
  classical
  have hcell : (∑ w, α w * ∫ x, (m w).utility x ∂(post w : Measure (ActiveSlots d w → I))) ≤
      ∑ w, α w * ∑ j, scalarValue (cellMarginal (prior w) j) := by
    apply Finset.sum_le_sum
    intro w _
    rcases (ha w).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (cell_SP_upper hLH (post w) (prior w)
        (hMPC w hp) (m w) (hSP w hp)) (ha w)
  apply hcell.trans
  have he : (∑ w, α w * ∑ j, scalarValue (cellMarginal (prior w) j)) =
      ∑ i, ∑ j : (Σ w : W, Fin (d w i)), α j.1 *
        scalarValue (cellMarginal (prior j.1) ⟨i,j.2⟩) := by
    simp only [ActiveSlots, Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  have h := finite_weighted_value_upper hLH (fun j : (Σ w : W, Fin (d w i)) => α j.1)
    (fun j => ha j.1) (fun j => cellMarginal (prior j.1) ⟨i,j.2⟩) (G i)
    (by rw [category_weight_sum]; exact hmix i)
  rwa [category_weight_sum] at h

/-- Exact aggregation of a common category-specific scalar surplus over
all workload cells, including the zero-shift and positive-shift cases. -/
theorem public_type_exact_surplus (d : W → Cat → ℕ) (α : W → ℝ)
    (V : Cat → ℝ) (e : ℝ) :
    (∑ w, α w * ((1-e)*∑ j : ActiveSlots d w, V j.1)) =
      (1-e)*∑ i, meanLoad d α i * V i := by
  classical
  simp only [ActiveSlots,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold meanLoad
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The integrated upper bound for actual SP responses with finite
workloads. The row integrability assumptions are on the two aggregate
payoff functions, not on any arbitrary off-support contract. -/
theorem integrated_SP_upper {Z : Type*} [MeasurableSpace Z]
    (hLH : L ≤ H) (G : Measure Z) [IsFiniteMeasure G]
    (d : W → Cat → ℕ) (α : Z → W → ℝ)
    (prior post : ∀ w, Z → ProbabilityMeasure (ActiveSlots d w → I))
    (m : ∀ w, Z → CellMenu L H (ActiveSlots d w))
    (F : Z → Cat → P) (B : ℝ)
    (hrow : ∀ᵐ z ∂G, (∀ w, 0 ≤ α z w) ∧
      (∀ w, 0 < α z w → JointConvexOrder (post w z) (prior w z)) ∧
      (∀ w, 0 < α z w → (m w z).optimal (post w z)) ∧
      ∀ i, (∑ j : (Σ w : W, Fin (d w i)), ENNReal.ofReal (α z j.1) •
          (cellMarginal (prior j.1 z) ⟨i,j.2⟩ : Measure I)) =
        ENNReal.ofReal (meanLoad d (α z) i) • (F z i : Measure I))
    (hu : Integrable (fun z => ∑ w, α z w *
      ∫ x, (m w z).utility x ∂(post w z : Measure (ActiveSlots d w → I))) G)
    (hV : Integrable (fun z => ∑ i, meanLoad d (α z) i * scalarValue (F z i)) G) :
    B + (∫ z, ∑ w, α z w *
      ∫ x, (m w z).utility x ∂(post w z : Measure (ActiveSlots d w → I)) ∂G) ≤
    B + ∫ z, ∑ i, meanLoad d (α z) i * scalarValue (F z i) ∂G := by
  apply add_le_add (le_refl B) (integral_mono_ae hu hV ?_)
  filter_upwards [hrow] with z hz
  exact public_type_SP_upper hLH d (α z) hz.1
    (fun w => prior w z) (fun w => post w z) (fun w => m w z)
    (F z) hz.2.1 hz.2.2.1 hz.2.2.2

end
end ResearchNotes.CountervailingPower
