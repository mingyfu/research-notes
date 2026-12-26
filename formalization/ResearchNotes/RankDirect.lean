import ResearchNotes.CellMechanism
import ResearchNotes.RankEconomics

/-! Transfer the rank-path economic lemmas to the actual direct
supplier problem on the joint distribution of posterior means. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {ι : Type*} [Fintype ι]
local notation "I" => Set.Icc L H
local notation "X" => (ι → I)
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)
local notation "E" => Set.Icc (0 : ℝ) 1

def rankVector (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) (h : ℝ) : X :=
  fun i => shiftedRank hL hH e (s i) h

theorem rankVector_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) :
    Measurable (rankVector hL hH e s) :=
  measurable_pi_lambda _ fun i => (shiftedRank_measurable hL hH e).comp
    (measurable_const.prodMk measurable_id)

def rankVectorLaw (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) :
    ProbabilityMeasure X :=
  ⟨uniformUnit.map (rankVector hL hH e s),
    Measure.isProbabilityMeasure_map (rankVector_measurable hL hH e s).aemeasurable⟩

theorem cell_utility_measurable (m : CellMenu L H ι) : Measurable m.utility := by
  unfold CellMenu.utility
  exact (Finset.measurable_sum _ fun i _ =>
    (measurable_subtype_coe.comp (measurable_pi_apply i)).mul (m.mq i)).sub m.mp

theorem rankVector_marginal (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) (i : ι) :
    cellMarginal (rankVectorLaw hL hH e s) i = shiftedLaw hL hH e (s i) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (uniformUnit.map (rankVector hL hH e s)).map (fun x => x i) = _
  rw [Measure.map_map (measurable_pi_apply i) (rankVector_measurable hL hH e s)]
  exact shiftedRank_law hL hH e (s i)

theorem rankVector_eq_ae (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) :
    ∀ᵐ h ∂uniformUnit, ∀ i, (rankVector hL hH e s h i).1 = shiftedBloc hL hH e (s i) h := by
  rw [ae_all_iff]
  intro i
  exact shiftedRank_eq_ae hL hH e (s i)

/-- Actual separate floor menu on the complete vector type interval,
not just the rank path. Its revenue and buyer surplus are exact. -/
theorem rank_direct_floor_payoffs (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) :
    let m : CellMenu L H ι := cellPostedMenu (fun i => shiftedFloor hL hH e (s i))
    let P := rankVectorLaw hL hH e s
    m.profit P = (∑ i, (s i).1.1*shiftedFloor hL hH e (s i)) ∧
    (∫ x, m.utility x ∂(P : Measure X)) =
      (1-e.1)*∑ i, scalarSurplus (shapeLaw hL hH (s i)) := by
  dsimp only
  let a := fun i => shiftedFloor hL hH e (s i)
  let m : CellMenu L H ι := cellPostedMenu a
  let P := rankVectorLaw hL hH e s
  let r := rankVector hL hH e s
  have hr := rankVector_measurable hL hH e s
  have hp : m.profit P = ∫ h, m.p (r h) ∂uniformUnit := integral_map hr.aemeasurable m.mp.aestronglyMeasurable
  have hu : (∫ x, m.utility x ∂(P : Measure X)) =
      ∫ h, m.utility (r h) ∂uniformUnit :=
    integral_map hr.aemeasurable (cell_utility_measurable m).aestronglyMeasurable
  have hpa : (fun h => m.p (r h)) =ᵐ[uniformUnit] fun h => ∑ i, floorPayment hL hH e (s i) h := by
    filter_upwards [rankVector_eq_ae hL hH e s] with h hh
    change (∑ i, a i*cellPostedAlloc a i (r h)) = _
    apply Finset.sum_congr rfl
    intro i _
    unfold cellPostedAlloc floorPayment a
    change shiftedFloor hL hH e (s i) * (if shiftedFloor hL hH e (s i) ≤
      (r h i).1 then 1 else 0) = _
    rw [hh i]
    split <;> simp
  have hua : (fun h => m.utility (r h)) =ᵐ[uniformUnit] fun h => ∑ i, floorUtility hL hH e (s i) h := by
    filter_upwards [rankVector_eq_ae hL hH e s] with h hh
    unfold m CellMenu.utility
    change (∑ i, (r h i).1 * cellPostedAlloc a i (r h)) -
      (∑ i, a i*cellPostedAlloc a i (r h)) = _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul,cellPosted_term]
    apply Finset.sum_congr rfl
    intro i _
    unfold floorUtility a
    rw [hh i]
  have hfloor := separate_floor_portfolio hL hH e s
  change m.profit P = _ ∧ (∫ x, m.utility x ∂(P : Measure X)) = _
  rw [hp,hu,integral_congr_ae hpa,integral_congr_ae hua]
  simpa only [intervalIntegral.integral_of_le zero_le_one, uniformUnit] using
    And.intro hfloor.2.2.1 hfloor.2.2.2

/-- Pull back an unrestricted direct IC/IR plan through the joint rank law.
All hypotheses of the common-rank lemma follow from the actual menu. -/
theorem rank_direct_cell (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape)
    (m : CellMenu L H ι) :
    let P := rankVectorLaw hL hH e s
    m.profit P ≤ (∑ i, (s i).1.1*shiftedFloor hL hH e (s i)) ∧
    (0 < e.1 → m.optimal P →
      (∫ x, m.utility x ∂(P : Measure X)) =
        (1-e.1)*∑ i, scalarSurplus (shapeLaw hL hH (s i))) := by
  dsimp only
  let P := rankVectorLaw hL hH e s
  let r := rankVector hL hH e s
  let q := fun i h => m.q i (r h)
  let u := fun h => m.utility (r h)
  let A : Set ℝ := {h | ∀ i, (r h i).1 = shiftedBloc hL hH e (s i) h}
  have hA : ∀ᵐ h ∂uniformUnit, h ∈ A := rankVector_eq_ae hL hH e s
  have hr := rankVector_measurable hL hH e s
  have hLH := hL.trans hH
  have hq : ∀ h ∈ A, ∀ i, q i h ∈ Icc (0:ℝ) 1 := fun h _ i => m.feasible i (r h)
  have hir : ∀ h ∈ A, 0 ≤ u h := fun h _ => m.ir (r h)
  have hic : ∀ a ∈ A, ∀ b ∈ A, u b + (∑ i, q i b *
      (shiftedBloc hL hH e (s i) a-shiftedBloc hL hH e (s i) b)) ≤ u a := by
    intro a ha b hb
    change (∀ i, (r a i).1 = _) at ha
    change (∀ i, (r b i).1 = _) at hb
    unfold u q CellMenu.utility
    simp_rw [← ha, ← hb, mul_sub, Finset.sum_sub_distrib]
    have h := m.ic (r a) (r b)
    simp_rw [mul_comm (m.q _ _) (_ : ℝ)] at *
    linarith
  have hpay : (fun h => (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h) =ᵐ[uniformUnit]
      fun h => m.p (r h) := by
    filter_upwards [hA] with h hh
    change (∀ i, (r h i).1 = _) at hh
    unfold q u CellMenu.utility
    simp_rw [← hh, mul_comm (m.q _ _) (_ : ℝ)]
    ring
  have hp : IntervalIntegrable (fun h => (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    change Integrable _ uniformUnit
    exact ((integrable_map_measure m.mp.aestronglyMeasurable hr.aemeasurable).mp
      (cell_payment_integrable hLH m P)).congr hpay.symm
  have hd (i : ι) : IntervalIntegrable (fun h => blocDeficit (s i).1.1
      (e.1*shapeMean hL hH (s i)) (s i).2.1.1 (q i h) h) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmq : Measurable (q i) := (m.mq i).comp hr
    have hm : Measurable (fun h => blocDeficit (s i).1.1
        (e.1*shapeMean hL hH (s i)) (s i).2.1.1 (q i h) h) := by
      unfold blocDeficit
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        (measurable_const.mul (measurable_const.sub hmq)) (measurable_const.mul hmq)
    apply Integrable.of_bound hm.aestronglyMeasurable
      (|e.1*shapeMean hL hH (s i)| + |(s i).2.1.1|)
    filter_upwards [] with h
    have hqh := m.feasible i (r h)
    rw [Real.norm_eq_abs]
    unfold blocDeficit
    split
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hqh.2)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hqh.1])).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · rw [abs_mul,abs_neg,abs_of_nonneg hqh.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hqh.2).trans
        (le_add_of_nonneg_left (abs_nonneg _))
  have hpr : m.profit P =
      ∫ h in (0:ℝ)..1, (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    change m.profit P = ∫ h, _ ∂uniformUnit
    rw [integral_congr_ae hpay]
    exact integral_map hr.aemeasurable m.mp.aestronglyMeasurable
  change m.profit P ≤ _ ∧ _
  refine ⟨hpr ▸ shifted_cell_revenue_bound hL hH e s A q u hA hq hir hic hp hd,?_⟩
  intro he hopt
  have hw (i : ι) : IntervalIntegrable (fun h => q i h*shiftedBloc hL hH e (s i) h) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hm : Measurable (fun x : X => (x i).1 * m.q i x) :=
      (measurable_subtype_coe.comp (measurable_pi_apply i)).mul (m.mq i)
    change Integrable _ uniformUnit
    apply ((integrable_map_measure hm.aestronglyMeasurable hr.aemeasurable).mp
      (cell_alloc_integrable m P i)).congr
    filter_upwards [hA] with h hh
    change (∀ i, (r h i).1 = _) at hh
    unfold q
    change (r h i).1 * m.q i (r h) = _
    rw [hh i,mul_comm]
  have hu : IntervalIntegrable u volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrable_map_measure (cell_utility_measurable m).aestronglyMeasurable
      hr.aemeasurable).mp (cell_utility_integrable hLH m P)
  have hopt' := hopt (cellPostedMenu (fun i => shiftedFloor hL hH e (s i)))
  rw [(rank_direct_floor_payoffs hL hH e s).1,hpr] at hopt'
  have hh := (shifted_cell_surplus hL hH e he s A q u hA hq hir hic hw hu hd hopt').2.2
  rw [intervalIntegral.integral_of_le zero_le_one] at hh
  have hueq : (∫ x, m.utility x ∂(P : Measure X)) = ∫ h, u h ∂uniformUnit :=
    integral_map hr.aemeasurable (cell_utility_measurable m).aestronglyMeasurable
  exact hueq.trans hh

theorem rank_direct_floor_optimal (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) :
    (cellPostedMenu (fun i => shiftedFloor hL hH e (s i)) : CellMenu L H ι).optimal
      (rankVectorLaw hL hH e s) := by
  intro m
  rw [(rank_direct_floor_payoffs hL hH e s).1]
  exact (rank_direct_cell hL hH e s m).1

end
end ResearchNotes.CountervailingPower
