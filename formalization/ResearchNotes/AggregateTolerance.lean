import ResearchNotes.CellToleranceDuality
import ResearchNotes.CellSellerExistence
import ResearchNotes.CellOptimalBounds

/-! A single multiplier for the supplier's aggregate ex ante shortfall,
not a different tolerance in each public cell. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {Z W Cat : Type*} [MeasurableSpace Z] [Fintype W] [Fintype Cat]
  [MeasurableSpace W] [MeasurableSingletonClass W]
variable (d : W → Cat → ℕ)
local notation "X" w => (ActiveSlots d w → Set.Icc L H)
abbrev AggregateMenus (Z : Type*) (L H : ℝ) (d : W → Cat → ℕ) := ∀ w : W, Z → CellMenu L H (ActiveSlots d w)
local notation "Menus" => AggregateMenus Z L H d
variable (D : Kernel Z W) (Q : ∀ w : W, Kernel Z (ActiveSlots d w → Set.Icc L H))

def familyRevenue (m : Menus) (z : Z) : ℝ :=
  ∑ w : W, (D z {w}).toReal * (∫ x : X w, (m w z).p x ∂(Q w z))
def familySurplus (m : Menus) (z : Z) : ℝ :=
  ∑ w : W, (D z {w}).toReal * (∫ x : X w, (m w z).utility x ∂(Q w z))

def aggregateAdmissible (G : Measure Z) (m : Menus) : Prop :=
  (∀ w i, Measurable (fun p : Z × X w => (m w p.1).q i p.2)) ∧
  (∀ w, Measurable (fun p : Z × X w => (m w p.1).p p.2)) ∧
  (∀ w, Measurable (fun p : Z × X w => (m w p.1).utility p.2)) ∧
  Integrable (familyRevenue d D Q m) G ∧ Integrable (familySurplus d D Q m) G

def aggregatePairs (G : Measure Z) (best : Menus) : Set (ℝ × ℝ) :=
  {p | ∃ m : Menus, aggregateAdmissible d D Q G m ∧
    p = ((∫ z, familyRevenue d D Q best z ∂G) -
      (∫ z, familyRevenue d D Q m z ∂G), ∫ z, familySurplus d D Q m z ∂G)}

variable [∀ w, IsMarkovKernel (Q w)]

theorem aggregate_mix (hLH : L ≤ H) (G : Measure Z) (m n : Menus)
    (hm : aggregateAdmissible d D Q G m) (hn : aggregateAdmissible d D Q G n)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    let k : Menus := fun w z => mixCellMenu (m w z) (n w z) a b ha hb hab
    aggregateAdmissible d D Q G k ∧
    familyRevenue d D Q k = (fun z => a*familyRevenue d D Q m z+b*familyRevenue d D Q n z) ∧
    familySurplus d D Q k = (fun z => a*familySurplus d D Q m z+b*familySurplus d D Q n z) := by
  classical
  let k : Menus := fun w z => mixCellMenu (m w z) (n w z) a b ha hb hab
  have hr : familyRevenue d D Q k = fun z => a*familyRevenue d D Q m z+b*familyRevenue d D Q n z := by
    funext z
    unfold familyRevenue
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    have h := mixCellMenu_profit hLH (⟨Q w z,inferInstance⟩ : ProbabilityMeasure (X w))
      (m w z) (n w z) a b ha hb hab
    change (∫ x, (k w z).p x ∂(Q w z)) =
      a*(∫ x, (m w z).p x ∂(Q w z)) + b*(∫ x, (n w z).p x ∂(Q w z)) at h
    rw [h]
    ring
  have hu : familySurplus d D Q k = (fun z => a*familySurplus d D Q m z+b*familySurplus d D Q n z) := by
    funext z
    unfold familySurplus
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    have hm' := cell_utility_integrable hLH (m w z) (⟨Q w z,inferInstance⟩ : ProbabilityMeasure (X w))
    have hn' := cell_utility_integrable hLH (n w z) (⟨Q w z,inferInstance⟩ : ProbabilityMeasure (X w))
    change Integrable (m w z).utility (Q w z) at hm'
    change Integrable (n w z).utility (Q w z) at hn'
    simp_rw [k,mixCellMenu_utility]
    rw [integral_add (hm'.const_mul a) (hn'.const_mul b), integral_const_mul,integral_const_mul]
    ring
  refine ⟨⟨?_,?_,?_,?_,?_⟩,hr,hu⟩
  · intro w i
    exact (measurable_const.mul (hm.1 w i)).add (measurable_const.mul (hn.1 w i))
  · intro w
    exact (measurable_const.mul (hm.2.1 w)).add (measurable_const.mul (hn.2.1 w))
  · intro w
    change Measurable (fun p : Z × X w => (mixCellMenu (m w p.1) (n w p.1) a b ha hb hab).utility p.2)
    simp_rw [mixCellMenu_utility]
    exact (measurable_const.mul (hm.2.2.1 w)).add (measurable_const.mul (hn.2.2.1 w))
  · rw [hr]
    exact (hm.2.2.2.1.const_mul a).add (hn.2.2.2.1.const_mul b)
  · rw [hu]
    exact (hm.2.2.2.2.const_mul a).add (hn.2.2.2.2.const_mul b)

theorem aggregatePairs_convex (hLH : L ≤ H) (G : Measure Z) (best : Menus) :
    Convex ℝ (aggregatePairs d D Q G best) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨m,hm,rfl⟩ := hx
  obtain ⟨n,hn,rfl⟩ := hy
  obtain ⟨hk,hr,hu⟩ := aggregate_mix d D Q hLH G m n hm hn a b ha hb hab
  let k : Menus := fun w z => mixCellMenu (m w z) (n w z) a b ha hb hab
  refine ⟨k,hk,?_⟩
  apply Prod.ext
  · change a*((∫ z, familyRevenue d D Q best z ∂G)-(∫ z, familyRevenue d D Q m z ∂G))+
      b*((∫ z, familyRevenue d D Q best z ∂G)-(∫ z, familyRevenue d D Q n z ∂G)) =
      (∫ z, familyRevenue d D Q best z ∂G)-(∫ z, familyRevenue d D Q k z ∂G)
    rw [hr,integral_add (hm.2.2.2.1.const_mul a) (hn.2.2.2.1.const_mul b),
      integral_const_mul,integral_const_mul]
    have h := congrArg (fun t : ℝ => t*(∫ z, familyRevenue d D Q best z ∂G)) hab
    nlinarith only [h]
  · change a*(∫ z, familySurplus d D Q m z ∂G)+b*(∫ z, familySurplus d D Q n z ∂G) =
      ∫ z, familySurplus d D Q k z ∂G
    rw [hu,integral_add (hm.2.2.2.2.const_mul a) (hn.2.2.2.2.const_mul b),
      integral_const_mul,integral_const_mul]

/-- Exact duality over all integrable jointly measurable menu families,
for a fixed policy with an admissible exact optimizing supplier response.
Shortfall is measured only after integrating over the entire population. -/
theorem aggregate_tolerance_duality (hLH : L ≤ H) (G : Measure Z) (best : Menus)
    (hb : aggregateAdmissible d D Q G best)
    (hbest : ∀ᵐ z ∂G, ∀ w, 0 < (D z {w}).toReal →
      (best w z).optimal (⟨Q w z,inferInstance⟩ : ProbabilityMeasure (X w)))
    (eta : ℝ) (heta : 0 < eta) :
    sInf (toleranceSurpluses (aggregatePairs d D Q G best) eta) =
      sSup {v : ℝ | ∃ lam > 0, v = sInf
        (dualSurpluses (aggregatePairs d D Q G best) eta lam)} := by
  apply tolerance_inf_duality _ _ (aggregatePairs_convex d D Q hLH G best) _ heta
  · exact ⟨∫ z, familySurplus d D Q best z ∂G,best,hb,by simp⟩
  · rintro _ ⟨m,hm,rfl⟩
    constructor
    · apply sub_nonneg.mpr
      apply integral_mono_ae hm.2.2.2.1 hb.2.2.2.1
      filter_upwards [hbest] with z hz
      unfold familyRevenue
      apply Finset.sum_le_sum
      intro w _
      by_cases h : (D z {w}).toReal = 0
      · simp [h]
      · have hpos : 0 < (D z {w}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
        exact mul_le_mul_of_nonneg_left (hz w hpos (m w z)) hpos.le
    · apply integral_nonneg
      intro z
      unfold familySurplus
      exact Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (m w z).ir)

theorem cell_best_profit_bounds {ι : Type*} [Fintype ι]
    (hLH : L ≤ H) (P : ProbabilityMeasure (ι → Icc L H))
    (m : CellMenu L H ι) (hm : m.optimal P) :
    0 ≤ m.profit P ∧ m.profit P ≤ cellBound L H ι := by
  have h0 := hm (cellPostedMenu (fun _ => 0))
  have hnonneg : 0 ≤ m.profit P := by
    simpa [CellMenu.profit,cellPostedMenu] using h0
  refine ⟨hnonneg,?_⟩
  unfold CellMenu.profit
  calc
    _ ≤ ∫ _ : ι → Icc L H, cellBound L H ι ∂(P : Measure (ι → Icc L H)) := by
      apply integral_mono (cell_payment_integrable hLH m P) (integrable_const _)
      intro x
      have hir := m.ir x
      have hbound := (le_abs_self _).trans (cell_alloc_value_bound m x x)
      unfold cellBound
      linarith
    _ = _ := by simp

variable [IsMarkovKernel D]
/-- The admissibility/strict-feasibility condition for the aggregate dual
is nonvacuous for every finite office law and actual posterior kernel. -/
theorem aggregate_best_admissible (hLH : L ≤ H) (G : Measure Z) [IsFiniteMeasure G] :
    ∃ m : Menus, aggregateAdmissible d D Q G m ∧
      ∀ z w, (m w z).optimal (⟨Q w z,inferInstance⟩ : ProbabilityMeasure (X w)) := by
  classical
  have h (w : W) := measurable_cell_seller hLH (Q w)
  choose m hbest hq hp hu using h
  refine ⟨m,⟨hq,hp,hu,?_,?_⟩,fun z w => hbest w z⟩
  · unfold familyRevenue
    apply integrable_finset_sum
    intro w _
    have hf : Measurable (fun z => ∫ x, (m w z).p x ∂(Q w z)) :=
      (hp w).stronglyMeasurable.integral_kernel_prod_right'.measurable
    apply Integrable.of_bound (((D.measurable_coe (measurableSet_singleton w)).ennreal_toReal.mul hf).aestronglyMeasurable)
      (cellBound L H (ActiveSlots d w))
    filter_upwards [] with z
    have hU := cell_best_profit_bounds hLH
      (⟨Q w z,inferInstance⟩ : ProbabilityMeasure (X w)) (m w z) (hbest w z)
    change 0 ≤ (∫ x, (m w z).p x ∂(Q w z)) ∧ _ ≤ _ at hU
    have hd : (D z {w}).toReal ≤ 1 := by
      have hh : D z {w} ≤ 1 := by
        simpa only [measure_univ] using (measure_mono (subset_univ ({w} : Set W)) (μ := D z))
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hh
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hU.1)]
    exact (mul_le_mul_of_nonneg_right hd hU.1).trans (by simpa using hU.2)
  · exact occupied_SP_aggregate_integrable hLH d G D Q m hu
      (Eventually.of_forall fun z w _ => hbest w z)


/-- For every fixed population policy, the adversarial surplus over
integrable measurable IC/IR menus has the exact S5 dual with one common
positive tilt parameter across all cells. The remaining S5.1 task is the
identification of this dual objective with the tilted-law value. -/
theorem aggregate_tolerance_tau (hLH : L ≤ H) (G : Measure Z) [IsFiniteMeasure G]
    (eta : ℝ) (heta : 0 < eta) :
    ∃ best : Menus, aggregateAdmissible d D Q G best ∧
      (∀ z w, (best w z).optimal (⟨Q w z,inferInstance⟩ : ProbabilityMeasure (X w))) ∧
      sInf (toleranceSurpluses (aggregatePairs d D Q G best) eta) =
      sSup {v : ℝ | ∃ tau > 0, v = sInf
        (dualSurpluses (aggregatePairs d D Q G best) eta (1/tau))} := by
  obtain ⟨m,hm,hbest⟩ := aggregate_best_admissible d D Q hLH G
  refine ⟨m,hm,hbest,?_⟩
  rw [aggregate_tolerance_duality d D Q hLH G m hm
    (Eventually.of_forall fun z w _ => hbest z w) eta heta]
  congr 1
  ext v
  constructor
  · rintro ⟨lam,hl,rfl⟩
    refine ⟨1/lam,one_div_pos.mpr hl,?_⟩
    simp
  · rintro ⟨tau,ht,rfl⟩
    exact ⟨1/tau,one_div_pos.mpr ht,rfl⟩


end
end ResearchNotes.CountervailingPower
