import ResearchNotes.RankSupport
import ResearchNotes.ShiftedShape

/-! Economic common-rank conclusions: posted floors attain the revenue
bound (including zero prices); every optimal menu for a positive shift
achieves the exact procurement surplus. -/
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)
local notation "E" => Set.Icc (0 : ℝ) 1

def shiftedBloc (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) (h : ℝ) : ℝ :=
  blocValue s.1.1 (shapeCap s) (s.1.1*shapeFloor s) (1-e.1)
    (e.1*shapeMean hL hH s) s.2.1.1 h

def shiftedFloor (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) : ℝ :=
  (1-e.1)*shapeFloor s+e.1*shapeMean hL hH s

theorem shiftedFloor_nonneg (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    0 ≤ shiftedFloor hL hH e s :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr e.2.2) (shapeFloor_nonneg s))
    (mul_nonneg e.2.1 ((shapeFloor_nonneg s).trans (shapeMean_mem hL hH s).1))

/-- Separate posted prices are individually attainable even if the floor
is zero. Weak tie acceptance is a feasible seller response. -/
theorem shiftedBloc_posted_payment (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    (∫ h in (0:ℝ)..1, if shiftedFloor hL hH e s ≤ shiftedBloc hL hH e s h
      then shiftedFloor hL hH e s else 0) = s.1.1*shiftedFloor hL hH e s := by
  rcases (shiftedFloor_nonneg hL hH e s).eq_or_lt with hz | hp
  · simp [← hz]
  · have he := bloc_posted_payment s.1.2 (shapeFloor_nonneg s) (shapeFloor_le_cap s)
      (sub_nonneg.mpr e.2.2) s.2.1.2.2 hp
    change _ = _ at he
    unfold shiftedFloor shiftedBloc
    rw [he]
    ring

theorem shiftedBloc_positive_welfare (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    (∫ h in (0:ℝ)..1, max (shiftedBloc hL hH e s h) 0) =
      s.1.1*shapeMean hL hH s := by
  have hc : Continuous (fun x : I => max x.1 0) := continuous_subtype_val.max continuous_const
  have hm : Measurable (shiftedRank hL hH e s) :=
    (shiftedRank_measurable hL hH e).comp (measurable_const.prodMk measurable_id)
  have he := shiftedLaw_positive_welfare hL hH e s
  rw [← shiftedRank_law,integral_map hm.aemeasurable hc.aestronglyMeasurable] at he
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ h, max (shiftedBloc hL hH e s h) 0 ∂uniformUnit) = _
  rw [← he]
  apply integral_congr_ae
  exact (shiftedRank_eq_ae hL hH e s).mono fun h hh => congrArg (fun x : ℝ => max x 0) hh.symm

/-- At positive shift, no inefficient allocation can remain in a strict
positive or negative region. A zero-mean positive component is harmless,
including when its nominal cap is nonzero. -/
theorem shiftedBloc_efficient_of_rigidity (hL : L ≤ 0) (hH : 0 ≤ H)
    (e : E) (he : 0 < e.1) (s : Shape) (h q : ℝ) (hh : 0 < h)
    (hpos : 0 < e.1*shapeMean hL hH s → h ≤ s.1.1 → q = 1)
    (hneg : s.2.1.1 < 0 → s.1.1 < h → q = 0) :
    q * shiftedBloc hL hH e s h = max (shiftedBloc hL hH e s h) 0 := by
  by_cases ha : h ≤ s.1.1
  · rw [shiftedBloc,blocValue,if_pos ha,if_neg (not_le.mpr hh)]
    have hb := le_min ((shapeFloor_nonneg s).trans (shapeFloor_le_cap s))
      (div_nonneg (mul_nonneg s.1.2.1 (shapeFloor_nonneg s)) hh.le)
    have hm : 0 ≤ shapeMean hL hH s := (shapeFloor_nonneg s).trans (shapeMean_mem hL hH s).1
    rw [max_eq_left (add_nonneg (mul_nonneg (sub_nonneg.mpr e.2.2) hb) (mul_nonneg e.2.1 hm))]
    rcases hm.eq_or_lt with hm0 | hm0
    · have hr := le_antisymm ((shapeMean_mem hL hH s).1.trans (le_of_eq hm0.symm)) (shapeFloor_nonneg s)
      simp [hr,← hm0, min_eq_right ((shapeFloor_nonneg s).trans (shapeFloor_le_cap s))]
    · rw [hpos (mul_pos he hm0) ha,one_mul]
  · rw [shiftedBloc,blocValue,if_neg ha,max_eq_right s.2.1.2.2]
    rcases s.2.1.2.2.eq_or_lt with hz | hn
    · rw [hz,mul_zero]
    · rw [hneg hn (lt_of_not_ge ha),zero_mul]

variable {ι : Type*} [Fintype ι]

/-- Fixed public workload cell: every revenue-maximizing menu on a common
full-measure support earns the sum of shifted floor revenues, serves
efficiently a.e., and leaves exactly (1-e) times the unshifted scalar
surplus. The best-response hypothesis is the attainable separate-price
benchmark, not a restriction to separate-price menus. -/
theorem shifted_cell_surplus (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (he : 0 < e.1)
    (s : ι → Shape) (G : Set ℝ) (q : ι → ℝ → ℝ) (u : ℝ → ℝ)
    (hG : ∀ᵐ h ∂uniformUnit, h ∈ G)
    (hq : ∀ h ∈ G, ∀ i, q i h ∈ Icc (0:ℝ) 1)
    (hir : ∀ h ∈ G, 0 ≤ u h)
    (hic : ∀ a ∈ G, ∀ b ∈ G, u b + ∑ i, q i b *
      (shiftedBloc hL hH e (s i) a-shiftedBloc hL hH e (s i) b) ≤ u a)
    (hw : ∀ i, IntervalIntegrable (fun h => q i h*shiftedBloc hL hH e (s i) h) volume 0 1)
    (hu : IntervalIntegrable u volume 0 1)
    (hd : ∀ i, IntervalIntegrable (fun h => blocDeficit (s i).1.1
      (e.1*shapeMean hL hH (s i)) (s i).2.1.1 (q i h) h) volume 0 1)
    (hopt : (∑ i, (s i).1.1*shiftedFloor hL hH e (s i)) ≤
      ∫ h in (0:ℝ)..1, (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h) :
    (∫ h in (0:ℝ)..1, (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h) =
      (∑ i, (s i).1.1*shiftedFloor hL hH e (s i)) ∧
    (∀ᵐ h ∂uniformUnit, ∀ i, q i h*shiftedBloc hL hH e (s i) h =
      max (shiftedBloc hL hH e (s i) h) 0) ∧
    (∫ h in (0:ℝ)..1, u h) =
      (1-e.1)*∑ i, scalarSurplus (shapeLaw hL hH (s i)) := by
  let A := fun i => (s i).1.1
  let cap := fun i => shapeCap (s i)
  let T := fun i => A i * shapeFloor (s i)
  let K := fun _ : ι => 1-e.1
  let S₀ := fun i => e.1*shapeMean hL hH (s i)
  let n := fun i => (s i).2.1.1
  have hsum : IntervalIntegrable (fun h => ∑ i, q i h*shiftedBloc hL hH e (s i) h) volume 0 1 := by
    let f := fun i h => q i h*shiftedBloc hL hH e (s i) h
    have heq : (fun h => ∑ i, f i h) = ∑ i, f i := by funext h; simp only [Finset.sum_apply]
    change IntervalIntegrable (fun h => ∑ i, f i h) volume 0 1
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (f := f) (fun i _ => hw i)
  have hr : (∑ i, (K i*T i+S₀ i*A i)) = ∑ i, (s i).1.1*shiftedFloor hL hH e (s i) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [K,T,S₀,A,shiftedFloor]
    ring
  have hopt' := hopt
  rw [← hr] at hopt'
  obtain ⟨hrev,hrig⟩ := commonRank_bloc_optimal_support (A := A) (cap := cap)
    (T := T) (K := K) (S := S₀) (n := n) (q := q) (u := u)
    (fun i => (s i).1.2) (fun i => (shapeFloor_nonneg (s i)).trans (shapeFloor_le_cap (s i)))
    (fun i => ⟨mul_nonneg (s i).1.2.1 (shapeFloor_nonneg (s i)),by
      simpa [T,A,cap,mul_comm] using mul_le_mul_of_nonneg_left (shapeFloor_le_cap (s i)) (s i).1.2.1⟩)
    (fun _ => sub_nonneg.mpr e.2.2)
    (fun i => mul_nonneg e.2.1 ((shapeFloor_nonneg (s i)).trans (shapeMean_mem hL hH (s i)).1))
    (fun i => (s i).2.1.2.2) hG hq hir hic (hsum.sub hu) hd hopt'
  change (∫ h in (0:ℝ)..1, (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h) = _ at hrev
  rw [hr] at hrev
  have heff : ∀ᵐ h ∂uniformUnit, ∀ i, q i h*shiftedBloc hL hH e (s i) h =
      max (shiftedBloc hL hH e (s i) h) 0 := by
    filter_upwards [hrig,ae_restrict_mem (μ := volume) measurableSet_Ioc (s := Ioc (0:ℝ) 1)] with h hh hh' i
    exact shiftedBloc_efficient_of_rigidity hL hH e he (s i) h (q i h) hh'.1 (hh i).1 (hh i).2
  refine ⟨hrev,heff,?_⟩
  have hwelf (i : ι) : (∫ h in (0:ℝ)..1, q i h*shiftedBloc hL hH e (s i) h) =
      (s i).1.1*shapeMean hL hH (s i) := by
    rw [← shiftedBloc_positive_welfare hL hH e (s i)]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    exact heff.mono fun h hh => hh i
  rw [intervalIntegral.integral_sub hsum hu,intervalIntegral.integral_finset_sum (fun i _ => hw i)] at hrev
  simp_rw [hwelf] at hrev
  have heq : (∑ i, (s i).1.1*shapeMean hL hH (s i)) -
      (∑ i, (s i).1.1*shiftedFloor hL hH e (s i)) =
        (1-e.1)*∑ i, scalarSurplus (shapeLaw hL hH (s i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [shape_surplus_formula]
    unfold shiftedFloor
    ring
  linarith

/-- Canonical separate-price choice, including weak acceptance at equality. -/
def floorAlloc (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) (h : ℝ) : ℝ :=
  if shiftedFloor hL hH e s ≤ shiftedBloc hL hH e s h then 1 else 0

def floorUtility (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) (h : ℝ) : ℝ :=
  max (shiftedBloc hL hH e s h-shiftedFloor hL hH e s) 0

def floorPayment (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) (h : ℝ) : ℝ :=
  if shiftedFloor hL hH e s ≤ shiftedBloc hL hH e s h then shiftedFloor hL hH e s else 0

theorem shiftedBloc_measurable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    Measurable (shiftedBloc hL hH e s) := by
  unfold shiftedBloc blocValue
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) _ measurable_const
  apply Measurable.add _ measurable_const
  apply Measurable.mul measurable_const
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  exact measurable_const.min (measurable_const.div measurable_id)

theorem floor_menu_IC (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) (a b : ℝ) :
    floorUtility hL hH e s b+floorAlloc hL hH e s b*
      (shiftedBloc hL hH e s a-shiftedBloc hL hH e s b) ≤ floorUtility hL hH e s a := by
  unfold floorUtility floorAlloc
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h),one_mul]
    linarith [le_max_left (shiftedBloc hL hH e s a-shiftedFloor hL hH e s) 0]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_mul,zero_add]
    exact le_max_right _ _

theorem floor_menu_payment_identity (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) (h : ℝ) :
    floorAlloc hL hH e s h*shiftedBloc hL hH e s h -
      floorUtility hL hH e s h = floorPayment hL hH e s h := by
  unfold floorAlloc floorUtility floorPayment
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h),one_mul]; ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_mul,sub_zero]

theorem floor_menu_efficient (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) (h : ℝ) :
    floorAlloc hL hH e s h*shiftedBloc hL hH e s h = max (shiftedBloc hL hH e s h) 0 := by
  unfold floorAlloc
  split_ifs with ha
  · rw [one_mul,max_eq_left ((shiftedFloor_nonneg hL hH e s).trans ha)]
  · rw [zero_mul,eq_comm]
    apply max_eq_right
    by_contra! hp
    have hb : h ≤ s.1.1 := by
      by_contra! hb
      rw [shiftedBloc,blocValue,if_neg (not_le.mpr hb)] at hp
      exact (not_lt.mpr s.2.1.2.2) hp
    apply ha
    unfold shiftedBloc shiftedFloor blocValue
    rw [if_pos hb]
    apply add_le_add_left _ _
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr e.2.2)
    split
    · exact shapeFloor_le_cap s
    · exact le_min (shapeFloor_le_cap s)
        ((le_div_iff₀ (lt_of_not_ge ‹¬ h ≤ 0›)).2 (by
          simpa [mul_comm] using mul_le_mul_of_nonneg_right hb (shapeFloor_nonneg s)))

theorem floor_menu_payment_integrable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    IntervalIntegrable (floorPayment hL hH e s) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : Measurable (floorPayment hL hH e s) :=
    Measurable.ite (measurableSet_le measurable_const (shiftedBloc_measurable hL hH e s))
      measurable_const measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (shiftedFloor hL hH e s) ?_
  filter_upwards [] with h
  unfold floorPayment
  split <;> simp [Real.norm_eq_abs,abs_of_nonneg (shiftedFloor_nonneg hL hH e s),
    shiftedFloor_nonneg hL hH e s]

theorem floor_menu_welfare_integrable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    IntervalIntegrable (fun h => max (shiftedBloc hL hH e s h) 0) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : Continuous (fun x : I => max x.1 0) := continuous_subtype_val.max continuous_const
  have hm : Measurable (shiftedRank hL hH e s) := (shiftedRank_measurable hL hH e).comp
    (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun x : I => max x.1 0) (shiftedLaw hL hH e s : Measure I) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← shiftedRank_law] at hi
  have hi' := (integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable).mp hi
  exact hi'.congr ((shiftedRank_eq_ae hL hH e s).mono fun h hh => congrArg (fun x : ℝ => max x 0) hh)

theorem floor_menu_utility_integrable (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    IntervalIntegrable (floorUtility hL hH e s) volume 0 1 := by
  have hex : (fun h => max (shiftedBloc hL hH e s h) 0-floorPayment hL hH e s h) =
      floorUtility hL hH e s := by
    funext h
    rw [← floor_menu_efficient,← floor_menu_payment_identity]
    ring
  rw [← hex]
  exact (floor_menu_welfare_integrable hL hH e s).sub (floor_menu_payment_integrable hL hH e s)

/-- The explicit posted-floor response achieves the cell revenue bound and
the desired procurement surplus, for any shift including epsilon=0. -/
theorem floor_menu_payoffs (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : Shape) :
    (∫ h in (0:ℝ)..1, floorPayment hL hH e s h) = s.1.1*shiftedFloor hL hH e s ∧
    (∫ h in (0:ℝ)..1, floorUtility hL hH e s h) =
      (1-e.1)*scalarSurplus (shapeLaw hL hH s) := by
  have hp := shiftedBloc_posted_payment hL hH e s
  change (∫ h in (0:ℝ)..1, floorPayment hL hH e s h) = _ at hp
  have heq : floorUtility hL hH e s =
      (fun h => max (shiftedBloc hL hH e s h) 0-floorPayment hL hH e s h) := by
    funext h
    rw [← floor_menu_efficient,← floor_menu_payment_identity]
    ring
  refine ⟨hp,?_⟩
  rw [heq,intervalIntegral.integral_sub (floor_menu_welfare_integrable hL hH e s)
    (floor_menu_payment_integrable hL hH e s),shiftedBloc_positive_welfare,hp,shape_surplus_formula]
  unfold shiftedFloor
  ring

/-- The menu obtained by adding the explicit floor contracts is IC/IR,
with exact additive revenue and utility. This is a feasible response of the
unrestricted supplier, even when some services have a zero price. -/
theorem separate_floor_portfolio (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (s : ι → Shape) :
    (∀ a b : ℝ, (∑ i, floorUtility hL hH e (s i) b) +
      (∑ i, floorAlloc hL hH e (s i) b*
        (shiftedBloc hL hH e (s i) a-shiftedBloc hL hH e (s i) b)) ≤
      ∑ i, floorUtility hL hH e (s i) a) ∧
    (∀ h, 0 ≤ ∑ i, floorUtility hL hH e (s i) h) ∧
    (∫ h in (0:ℝ)..1, ∑ i, floorPayment hL hH e (s i) h) =
      (∑ i, (s i).1.1*shiftedFloor hL hH e (s i)) ∧
    (∫ h in (0:ℝ)..1, ∑ i, floorUtility hL hH e (s i) h) =
      (1-e.1)*∑ i, scalarSurplus (shapeLaw hL hH (s i)) := by
  refine ⟨?_,fun h => Finset.sum_nonneg (fun i _ => le_max_right _ _),?_,?_⟩
  · intro a b
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => floor_menu_IC hL hH e (s i) a b
  · rw [intervalIntegral.integral_finset_sum (fun i _ => floor_menu_payment_integrable hL hH e (s i))]
    exact Finset.sum_congr rfl fun i _ => (floor_menu_payoffs hL hH e (s i)).1
  · rw [intervalIntegral.integral_finset_sum (fun i _ => floor_menu_utility_integrable hL hH e (s i)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (floor_menu_payoffs hL hH e (s i)).2


/-- Supplier's revenue cannot exceed the attainable separate-floor benchmark,
even at epsilon=0 and even if the supplier may choose arbitrary IC/IR
portfolio menus on the realized support. -/
theorem shifted_cell_revenue_bound (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (s : ι → Shape) (G : Set ℝ) (q : ι → ℝ → ℝ) (u : ℝ → ℝ)
    (hG : ∀ᵐ h ∂uniformUnit, h ∈ G)
    (hq : ∀ h ∈ G, ∀ i, q i h ∈ Icc (0:ℝ) 1)
    (hir : ∀ h ∈ G, 0 ≤ u h)
    (hic : ∀ a ∈ G, ∀ b ∈ G, u b + ∑ i, q i b *
      (shiftedBloc hL hH e (s i) a-shiftedBloc hL hH e (s i) b) ≤ u a)
    (hp : IntervalIntegrable (fun h => (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h) volume 0 1)
    (hd : ∀ i, IntervalIntegrable (fun h => blocDeficit (s i).1.1
      (e.1*shapeMean hL hH (s i)) (s i).2.1.1 (q i h) h) volume 0 1) :
    (∫ h in (0:ℝ)..1, (∑ i, q i h*shiftedBloc hL hH e (s i) h)-u h) ≤
      ∑ i, (s i).1.1*shiftedFloor hL hH e (s i) := by
  let A := fun i => (s i).1.1
  let cap := fun i => shapeCap (s i)
  let T := fun i => A i*shapeFloor (s i)
  let K := fun _ : ι => 1-e.1
  let S₀ := fun i => e.1*shapeMean hL hH (s i)
  let n := fun i => (s i).2.1.1
  have hr : (∑ i, (K i*T i+S₀ i*A i)) = ∑ i, (s i).1.1*shiftedFloor hL hH e (s i) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [K,T,S₀,A,shiftedFloor]
    ring
  rw [← hr]
  exact commonRank_payment_bound_support (A := A) (cap := cap) (T := T) (K := K)
    (S := S₀) (n := n) (q := q) (u := u)
    (fun i => (s i).1.2) (fun i => (shapeFloor_nonneg (s i)).trans (shapeFloor_le_cap (s i)))
    (fun i => ⟨mul_nonneg (s i).1.2.1 (shapeFloor_nonneg (s i)),by
      simpa [T,A,cap,mul_comm] using mul_le_mul_of_nonneg_left (shapeFloor_le_cap (s i)) (s i).1.2.1⟩)
    (fun _ => sub_nonneg.mpr e.2.2)
    (fun i => mul_nonneg e.2.1 ((shapeFloor_nonneg (s i)).trans (shapeMean_mem hL hH (s i)).1))
    (fun i => (s i).2.1.2.2) hG hq hir hic hp hd


end
end ResearchNotes.CountervailingPower
