import ResearchNotes.PortfolioUpper

/-! The actual supplier problem (SP) on a finite portfolio in a public
cell: direct measurable IC/IR mechanisms, joint posterior convex order,
and unrestricted separate prices. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {ι : Type*} [Fintype ι]
local notation "I" => Set.Icc L H
local notation "X" => (ι → I)
local notation "Law" => ProbabilityMeasure X

structure CellMenu (L H : ℝ) (ι : Type*) [Fintype ι] where
  q : ι → (ι → Icc L H) → ℝ
  p : (ι → Icc L H) → ℝ
  mq : ∀ i, Measurable (q i)
  mp : Measurable p
  feasible : ∀ i x, q i x ∈ Icc (0:ℝ) 1
  ir : ∀ x, 0 ≤ (∑ i, (x i).1 * q i x) - p x
  ic : ∀ x y, (∑ i, (x i).1 * q i y) - p y ≤
    (∑ i, (x i).1 * q i x) - p x

def CellMenu.utility (m : CellMenu L H ι) (x : X) : ℝ :=
  (∑ i, (x i).1 * m.q i x) - m.p x

def CellMenu.profit (m : CellMenu L H ι) (P : Law) : ℝ :=
  ∫ x, m.p x ∂(P : Measure X)

def CellMenu.optimal (m : CellMenu L H ι) (P : Law) : Prop :=
  ∀ m' : CellMenu L H ι, m'.profit P ≤ m.profit P

theorem cell_alloc_value_bound (m : CellMenu L H ι) (x y : X) :
    |∑ i, (x i).1 * m.q i y| ≤ (Fintype.card ι : ℝ) * max |L| |H| := by
  calc
    _ ≤ ∑ i, |(x i).1 * m.q i y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, max |L| |H| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (m.feasible i y).1]
      apply (mul_le_of_le_one_right (abs_nonneg _) (m.feasible i y).2).trans
      apply abs_le.mpr
      exact ⟨by linarith [ (x i).2.1, neg_abs_le L, le_max_left |L| |H|],
        (x i).2.2.trans ((le_abs_self H).trans (le_max_right _ _))⟩
    _ = _ := by simp [nsmul_eq_mul]

theorem cell_payment_integrable (hLH : L ≤ H) (m : CellMenu L H ι) (P : Law) :
    Integrable m.p (P : Measure X) := by
  let x₀ : X := fun _ => ⟨L,le_rfl,hLH⟩
  let B : ℝ := (Fintype.card ι : ℝ) * max |L| |H|
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg L).trans (le_max_left _ _))
  apply Integrable.of_bound m.mp.aestronglyMeasurable (2*B+|m.p x₀|)
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have h1 := abs_le.mp (cell_alloc_value_bound m x x)
  have h2 := abs_le.mp (cell_alloc_value_bound m x₀ x)
  have h3 := abs_le.mp (cell_alloc_value_bound m x₀ x₀)
  have hIR := m.ir x
  have hIC := m.ic x₀ x
  change -B ≤ _ ∧ _ ≤ B at h1 h2 h3
  constructor <;> linarith [neg_abs_le (m.p x₀),le_abs_self (m.p x₀)]

theorem cell_alloc_integrable (m : CellMenu L H ι) (P : Law) (i : ι) :
    Integrable (fun x : X => (x i).1 * m.q i x) (P : Measure X) := by
  apply Integrable.of_bound
    (measurable_subtype_coe.comp (measurable_pi_apply i) |>.mul (m.mq i)).aestronglyMeasurable
    (max |L| |H|)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (m.feasible i x).1]
  apply (mul_le_of_le_one_right (abs_nonneg _) (m.feasible i x).2).trans
  change |(x i).1| ≤ max |L| |H|
  exact abs_le.mpr ⟨by linarith [(x i).2.1,neg_abs_le L,le_max_left |L| |H|],
    (x i).2.2.trans ((le_abs_self H).trans (le_max_right _ _))⟩

theorem cell_utility_integrable (hLH : L ≤ H) (m : CellMenu L H ι) (P : Law) :
    Integrable m.utility (P : Measure X) :=
  (integrable_finset_sum _ (fun i _ => cell_alloc_integrable m P i)).sub
    (cell_payment_integrable hLH m P)

def cellMarginal (P : Law) (i : ι) : ProbabilityMeasure I :=
  P.map (measurable_pi_apply i).aemeasurable

def JointConvexOrder (P F : Law) : Prop :=
  ∀ f : (ι → ℝ) → ℝ, ConvexOn ℝ univ f →
    (∫ x : X, f (fun i => (x i).1) ∂(P : Measure X)) ≤
      ∫ x : X, f (fun i => (x i).1) ∂(F : Measure X)

theorem joint_convexOrder_marginal (P F : Law) (hc : JointConvexOrder P F) (i : ι) :
    ScalarConvexOrder (cellMarginal P i) (cellMarginal F i) := by
  intro f hf
  have hfc : Continuous f := continuousOn_univ.mp (by simpa using hf.continuousOn_interior)
  have hc' : ConvexOn ℝ univ (fun x : ι → ℝ => f (x i)) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    exact hf.2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
  have hm (Q : Law) : (∫ x : I, f x.1 ∂(cellMarginal Q i : Measure I)) =
      ∫ x : X, f (x i).1 ∂(Q : Measure X) :=
    integral_map (measurable_pi_apply i).aemeasurable
      (hfc.comp continuous_subtype_val).aestronglyMeasurable
  rw [hm P,hm F]
  exact hc _ hc'

def cellPostedAlloc (a : ι → ℝ) (i : ι) (x : X) : ℝ :=
  if a i ≤ (x i).1 then 1 else 0

theorem cellPosted_term (a : ι → ℝ) (i : ι) (x : X) :
    ((x i).1 - a i) * cellPostedAlloc a i x = max ((x i).1-a i) 0 := by
  unfold cellPostedAlloc
  split_ifs with h
  · rw [mul_one,max_eq_left (sub_nonneg.mpr h)]
  · rw [mul_zero,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

theorem cellPosted_term_le (a : ι → ℝ) (i : ι) (x y : X) :
    ((x i).1 - a i) * cellPostedAlloc a i y ≤ max ((x i).1-a i) 0 := by
  unfold cellPostedAlloc
  split_ifs <;> simp [le_max_left,le_max_right]

def cellPostedMenu (a : ι → ℝ) : CellMenu L H ι where
  q := cellPostedAlloc a
  p := fun x => ∑ i, a i * cellPostedAlloc a i x
  mq := fun i => Measurable.ite
    (measurableSet_le measurable_const (measurable_subtype_coe.comp (measurable_pi_apply i)))
    measurable_const measurable_const
  mp := Finset.measurable_sum _ fun i _ => measurable_const.mul
    (Measurable.ite
      (measurableSet_le measurable_const (measurable_subtype_coe.comp (measurable_pi_apply i)))
      measurable_const measurable_const)
  feasible := by intro i x; unfold cellPostedAlloc; split <;> simp
  ir := by
    intro x
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul,cellPosted_term]
    exact Finset.sum_nonneg fun i _ => le_max_right _ _
  ic := by
    intro x y
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact Finset.sum_le_sum fun i _ => (cellPosted_term_le a i x y).trans_eq (cellPosted_term a i x).symm

theorem cellPosted_revenue (a : ι → ℝ) (P : Law) :
    (cellPostedMenu a : CellMenu L H ι).profit P =
      ∑ i, Pricing.quoteRevenue (Pricing.weakTail (cellMarginal P i : Measure I) Subtype.val) (a i) := by
  classical
  unfold CellMenu.profit cellPostedMenu
  change (∫ x : X, ∑ i, a i * cellPostedAlloc a i x ∂(P : Measure X)) = _
  have he (i : ι) : (fun x : X => a i * cellPostedAlloc a i x) =
      ({x : X | a i ≤ (x i).1}).indicator (fun _ => a i) := by
    funext x
    by_cases hx : a i ≤ (x i).1 <;> simp [cellPostedAlloc,hx,Set.indicator]
  have hs (i : ι) : MeasurableSet {x : X | a i ≤ (x i).1} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp (measurable_pi_apply i))
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [he i,integral_indicator_const _ (hs i)]
    unfold Pricing.quoteRevenue Pricing.weakTail Measure.real
    change _ = a i * (((P : Measure X).map (fun x => x i)) {x | a i ≤ x.1}).toReal
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_le measurable_const measurable_subtype_coe)]
    simp [smul_eq_mul,mul_comm]
  · intro i _
    rw [he i]
    exact (integrable_const _).indicator (hs i)

theorem cell_optimal_separate (P : Law) (m : CellMenu L H ι) (hm : m.optimal P)
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc 0 (max H 0)) :
    (∑ i, Pricing.quoteRevenue (Pricing.strictTail (cellMarginal P i : Measure I) Subtype.val) (a i)) ≤
      m.profit P := by
  have hp := hm (cellPostedMenu a)
  rw [cellPosted_revenue] at hp
  exact (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (Pricing.strictTail_le_weakTail _ _ _) (ha i).1)).trans hp

/-- Theorem 1(i) at the actual unrestricted direct-mechanism problem,
with joint MPC and no additional payment-integrability hypothesis. -/
theorem cell_SP_upper (hLH : L ≤ H) (P F : Law) (hc : JointConvexOrder P F)
    (m : CellMenu L H ι) (hm : m.optimal P) :
    (∫ x, m.utility x ∂(P : Measure X)) ≤ ∑ i, scalarValue (cellMarginal F i) := by
  exact portfolio_surplus_upper (P : Measure X) (cellMarginal F) (cellMarginal P)
    (fun i x => x i) m.q m.utility m.p (fun i => measurable_pi_apply i)
    (fun _ => rfl) (joint_convexOrder_marginal P F hc)
    (fun i => Eventually.of_forall (m.feasible i)) (cell_alloc_integrable m P)
    (cell_utility_integrable hLH m P) (cell_payment_integrable hLH m P)
    (Eventually.of_forall fun x => by unfold CellMenu.utility; ring)
    (cell_optimal_separate P m hm)

end
end ResearchNotes.CountervailingPower
