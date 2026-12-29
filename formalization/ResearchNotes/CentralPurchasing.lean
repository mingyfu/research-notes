import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Central purchasing in the revised Countervailing Power, Proposition 1.
The known characteristic measure of each category fixes its aggregate positive
input value, although individual labelled tasks need not be known to the seller.
A contract sells a bundle of supply rights; headquarters uses them on positive
tasks. The aggregate allocation is allowed to be fractional and measurable. -/
open Set MeasureTheory
open scoped BigOperators
namespace ResearchNotes.CountervailingPower
noncomputable section

variable {Cat : Type*} [Fintype Cat]
variable {X : Cat → Type*} [∀ i, MeasurableSpace (X i)]

def centralValue (γ : ∀ i, Measure (X i)) (v : ∀ i, X i → ℝ) : ℝ :=
  ∑ i, ∫ x, max (v i x) 0 ∂γ i

def centralGross (γ : ∀ i, Measure (X i)) (v q : ∀ i, X i → ℝ) : ℝ :=
  ∑ i, ∫ x, v i x * q i x ∂γ i

structure CentralContract (γ : ∀ i, Measure (X i)) (v : ∀ i, X i → ℝ) where
  q : ∀ i, X i → ℝ
  mq : ∀ i, Measurable (q i)
  feasible : ∀ i x, q i x ∈ Icc (0 : ℝ) 1
  payment : ℝ
  ir : payment ≤ centralGross γ v q

def CentralContract.utility {γ : ∀ i, Measure (X i)} {v : ∀ i, X i → ℝ}
    (c : CentralContract γ v) : ℝ :=
  centralGross γ v c.q - c.payment

theorem centralGross_le (γ : ∀ i, Measure (X i)) (v : ∀ i, X i → ℝ)
    (hv : ∀ i, Integrable (v i) (γ i)) (q : ∀ i, X i → ℝ)
    (hq : ∀ i, Measurable (q i)) (hf : ∀ i x, q i x ∈ Icc (0 : ℝ) 1) :
    centralGross γ v q ≤ centralValue γ v := by
  unfold centralGross centralValue
  apply Finset.sum_le_sum
  intro i _
  have hint : Integrable (fun x => v i x * q i x) (γ i) := by
    apply (hv i).mono ((hv i).aestronglyMeasurable.mul (hq i).aestronglyMeasurable)
    filter_upwards [] with x
    change ‖v i x * q i x‖ ≤ ‖v i x‖
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf i x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf i x).2
  have hvpos : Integrable (fun x => max (v i x) 0) (γ i) := by
    apply (hv i).mono ((hv i).aestronglyMeasurable.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    filter_upwards [] with x
    have hx : 0 ≤ max (v i x) 0 := le_max_right _ _
    simp only [Real.norm_eq_abs,abs_of_nonneg hx]
    exact max_le (le_abs_self _) (abs_nonneg _)
  apply integral_mono_ae hint hvpos
  filter_upwards [] with x
  by_cases hx : 0 ≤ v i x
  · exact (mul_le_of_le_one_right hx (hf i x).2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (hf i x).1).trans
      (le_max_right _ _)

def centralEfficient (v : ∀ i, X i → ℝ) (i : Cat) (x : X i) : ℝ :=
  if 0 < v i x then 1 else 0

theorem centralEfficient_gross (γ : ∀ i, Measure (X i)) (v : ∀ i, X i → ℝ) :
    centralGross γ v (centralEfficient v) = centralValue γ v := by
  unfold centralGross centralValue
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with x
  unfold centralEfficient
  split_ifs with h
  · simp [max_eq_left h.le]
  · simp [max_eq_right (le_of_not_gt h)]

/-- Proposition 1: an efficient all-positive-input bundle at the known
aggregate value is optimal. Every optimal central response extracts the
whole positive input value and retains zero procurement surplus. -/
theorem central_purchasing (γ : ∀ i, Measure (X i)) (v : ∀ i, X i → ℝ)
    (hm : ∀ i, Measurable (v i)) (hi : ∀ i, Integrable (v i) (γ i)) :
    ∃ c : CentralContract γ v,
      c.q = centralEfficient v ∧ c.payment = centralValue γ v ∧
      (∀ c' : CentralContract γ v, c'.payment ≤ c.payment) ∧ c.utility = 0 ∧
      ∀ c' : CentralContract γ v, (∀ c'' : CentralContract γ v, c''.payment ≤ c'.payment) →
        c'.payment = centralValue γ v ∧ c'.utility = 0 := by
  let c : CentralContract γ v := {
    q := centralEfficient v
    mq := fun i => Measurable.ite (measurableSet_lt measurable_const (hm i))
      measurable_const measurable_const
    feasible := by intro i x; unfold centralEfficient; split <;> simp
    payment := centralValue γ v
    ir := by rw [centralEfficient_gross] }
  have hmax (c' : CentralContract γ v) : c'.payment ≤ c.payment :=
    c'.ir.trans (centralGross_le γ v hi c'.q c'.mq c'.feasible)
  refine ⟨c,rfl,rfl,hmax,?_,?_⟩
  · unfold CentralContract.utility
    change centralGross γ v (centralEfficient v) - centralValue γ v = 0
    rw [centralEfficient_gross,sub_self]
  · intro c' hc'
    have hp : c'.payment = centralValue γ v := le_antisymm (hmax c') (hc' c)
    refine ⟨hp,?_⟩
    have hg := centralGross_le γ v hi c'.q c'.mq c'.feasible
    unfold CentralContract.utility
    linarith [c'.ir]

end
end ResearchNotes.CountervailingPower
