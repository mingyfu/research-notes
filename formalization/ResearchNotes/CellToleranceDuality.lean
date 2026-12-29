import ResearchNotes.CellMechanism
import ResearchNotes.PayoffDuality

/-! Instantiate the one-constraint duality in the actual direct
IC/IR cell-menu space, with arbitrary randomized allocations. -/
open MeasureTheory Set
open scoped BigOperators
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {ι : Type*} [Fintype ι]
local notation "X" => (ι → Set.Icc L H)
local notation "Law" => ProbabilityMeasure X

theorem mix_gross (m n : CellMenu L H ι) (a b : ℝ) (x y : X) :
    (∑ i, (x i).1 * (a * m.q i y + b * n.q i y)) =
      a * (∑ i, (x i).1 * m.q i y) + b * (∑ i, (x i).1 * n.q i y) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def mixCellMenu (m n : CellMenu L H ι) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : CellMenu L H ι where
  q := fun i x => a*m.q i x + b*n.q i x
  p := fun x => a*m.p x + b*n.p x
  mq := fun i => (measurable_const.mul (m.mq i)).add (measurable_const.mul (n.mq i))
  mp := (measurable_const.mul m.mp).add (measurable_const.mul n.mp)
  feasible := by
    intro i x
    exact ⟨add_nonneg (mul_nonneg ha (m.feasible i x).1) (mul_nonneg hb (n.feasible i x).1),
      by nlinarith [mul_le_mul_of_nonneg_left (m.feasible i x).2 ha,
        mul_le_mul_of_nonneg_left (n.feasible i x).2 hb]⟩
  ir := by
    intro x
    rw [mix_gross]
    nlinarith [mul_nonneg ha (m.ir x),mul_nonneg hb (n.ir x)]
  ic := by
    intro x y
    rw [mix_gross,mix_gross]
    nlinarith [mul_le_mul_of_nonneg_left (m.ic x y) ha,
      mul_le_mul_of_nonneg_left (n.ic x y) hb]

theorem mixCellMenu_utility (m n : CellMenu L H ι) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (x : X) :
    (mixCellMenu m n a b ha hb hab).utility x = a*m.utility x + b*n.utility x := by
  unfold CellMenu.utility mixCellMenu
  rw [mix_gross]
  ring

theorem mixCellMenu_profit (hLH : L ≤ H) (P : Law) (m n : CellMenu L H ι) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (mixCellMenu m n a b ha hb hab).profit P = a*m.profit P + b*n.profit P := by
  unfold CellMenu.profit mixCellMenu
  rw [integral_add ((cell_payment_integrable hLH m P).const_mul a)
    ((cell_payment_integrable hLH n P).const_mul b), integral_const_mul, integral_const_mul]

def cellPayoffPairs (P : Law) (best : CellMenu L H ι) : Set (ℝ × ℝ) :=
  {p | ∃ m : CellMenu L H ι, p = (best.profit P - m.profit P,
    ∫ x, m.utility x ∂(P : Measure X))}

theorem cellPayoffPairs_convex (hLH : L ≤ H) (P : Law) (best : CellMenu L H ι) :
    Convex ℝ (cellPayoffPairs P best) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  refine ⟨mixCellMenu m n a b ha hb hab,?_⟩
  apply Prod.ext
  · change a*(best.profit P-m.profit P) + b*(best.profit P-n.profit P) =
      best.profit P - (mixCellMenu m n a b ha hb hab).profit P
    rw [mixCellMenu_profit hLH]
    have he := congrArg (fun t : ℝ => t * best.profit P) hab
    nlinarith only [he]
  · change a*(∫ x, m.utility x ∂(P : Measure X)) + b*(∫ x, n.utility x ∂(P : Measure X)) =
      ∫ x, (mixCellMenu m n a b ha hb hab).utility x ∂(P : Measure X)
    simp_rw [mixCellMenu_utility]
    rw [integral_add ((cell_utility_integrable hLH m P).const_mul a)
      ((cell_utility_integrable hLH n P).const_mul b),integral_const_mul,integral_const_mul]

theorem cell_tolerance_duality (hLH : L ≤ H) (P : Law) (best : CellMenu L H ι)
    (hbest : best.optimal P) (η : ℝ) (hη : 0 < η) :
    sInf (toleranceSurpluses (cellPayoffPairs P best) η) =
      sSup {v : ℝ | ∃ lam > 0, v = sInf (dualSurpluses (cellPayoffPairs P best) η lam)} := by
  apply tolerance_inf_duality _ _ (cellPayoffPairs_convex hLH P best) _ hη
  · exact ⟨∫ x, best.utility x ∂(P : Measure X),best, by simp⟩
  · rintro _ ⟨m,rfl⟩
    exact ⟨sub_nonneg.mpr (hbest m),integral_nonneg m.ir⟩

end
end ResearchNotes.CountervailingPower
