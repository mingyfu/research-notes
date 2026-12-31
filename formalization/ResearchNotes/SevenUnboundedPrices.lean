import ResearchNotes.SevenPriceCopies

/-! Clipping of arbitrary nonnegative quotes, with a quantitative bound on
the lost payment and surplus, in the seven-cell model. -/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BigOperators
namespace ResearchNotes.DistributivePower.SevenParameters
noncomputable section
set_option maxHeartbeats 1500000

def PriceCopy (H : ℝ) := Icc (0:ℝ) H × (Fin 3 → Icc (0:ℝ) 1)
instance (H : ℝ) : MetricSpace (PriceCopy H) := by unfold PriceCopy; infer_instance
instance (H : ℝ) : CompactSpace (PriceCopy H) := by unfold PriceCopy; infer_instance
instance (H : ℝ) : MeasurableSpace (PriceCopy H) := by unfold PriceCopy; infer_instance
instance (H : ℝ) : BorelSpace (PriceCopy H) := by unfold PriceCopy; infer_instance
instance (H : ℝ) [Fact (0 ≤ H)] : Nonempty (PriceCopy H) :=
  ⟨(⟨0,le_rfl,Fact.out⟩,fun _ => ⟨0,le_rfl,zero_le_one⟩)⟩

def priceCoord (H : ℝ) : C(PriceCopy H,ℝ) :=
  ⟨fun s => s.1,continuous_subtype_val.comp continuous_fst⟩

def acceptCoord (H : ℝ) (k : Fin 3) : C(PriceCopy H,ℝ) :=
  ⟨fun s => s.2 k,continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)⟩

theorem priceCoord_range (H : ℝ) (s : PriceCopy H) :
    priceCoord H s ∈ Icc (0:ℝ) H := s.1.property

theorem acceptCoord_range (H : ℝ) (k : Fin 3) (s : PriceCopy H) :
    acceptCoord H k s ∈ Icc (0:ℝ) 1 := (s.2 k).property

variable (K : SevenParameters)
def capPrice : ℝ := K.v+1
theorem cap_pos : 0 < K.capPrice := by unfold capPrice; linarith [K.hp,K.hpT,K.hTb,K.hbv]
theorem cap_gt : K.v < K.capPrice := by unfold capPrice; linarith
instance : Fact (0 ≤ K.capPrice) := ⟨K.cap_pos.le⟩

def lowMean (k : Fin 3) : ℝ := if k = 1 then K.b else K.p
def highMean (k : Fin 3) : ℝ := if k = 1 then K.b else K.v

theorem low_pos (k : Fin 3) : 0 < K.lowMean k := by
  unfold lowMean; split <;> linarith [K.hp,K.hpT,K.hTb]
theorem high_le (k : Fin 3) : K.highMean k ≤ K.v := by
  unfold highMean; split <;> linarith [K.hbv]
theorem low_le_high (k : Fin 3) : K.lowMean k ≤ K.highMean k := by
  unfold lowMean highMean; split <;> linarith [K.hpT,K.hTb,K.hbv]
theorem value_bound (i k : Fin 3) : K.game.value i k ∈ Icc (0:ℝ) K.v := by
  have hpv : K.p ≤ K.v := K.hpT.le.trans (K.hTb.trans K.hbv.le)
  have hb0 : 0 ≤ K.b := K.hp.le.trans (K.hpT.le.trans K.hTb)
  have hv0 : 0 ≤ K.v := hb0.trans K.hbv.le
  fin_cases i <;> fin_cases k <;>
    simp [game,sevenGame,cellMean,mem_Icc,K.hp.le,hpv,hb0,hv0,K.hbv.le]

/-- The actual E1/E4 conditions for a single quote imply both strict-bound
error inequalities. No continuity of the belief or acceptance is needed. -/
theorem purchase_error_bounds {lo hi h x d δ : ℝ}
    (hlo : lo ≤ h) (hhi : h ≤ hi) (hd : d ∈ Icc (0:ℝ) 1)
    (he : max (h-x) 0 - d*(h-x) ≤ δ) :
    max (lo-x) 0*(1-d) ≤ δ ∧ max (x-hi) 0*d ≤ δ := by
  have hδ : 0 ≤ δ := by
    by_cases ht : h-x ≥ 0
    · rw [max_eq_left ht] at he
      nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) ht]
    · push_neg at ht
      rw [max_eq_right ht.le] at he
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.1 ht.le]
  constructor
  · by_cases ht : lo-x ≥ 0
    · rw [max_eq_left ht]
      have hh : 0 ≤ h-x := by linarith
      rw [max_eq_left hh] at he
      nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hlo)]
    · rw [max_eq_right (le_of_not_ge ht),zero_mul]; exact hδ
  · by_cases ht : x-hi ≥ 0
    · rw [max_eq_left ht]
      have hh : h-x ≤ 0 := by linarith
      rw [max_eq_right hh] at he
      nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr hhi)]
    · rw [max_eq_right (le_of_not_ge ht),zero_mul]; exact hδ

/-- On discarded quotes the conditional expected payment is at most
(H+1)δ, and the absolute surplus is no larger. Here H is the value cap. -/
theorem high_quote_clipping {H x d h z δ : ℝ}
    (hH : 0 ≤ H) (hx : H+1 ≤ x) (hh : h ≤ H) (hz : z ∈ Icc (0:ℝ) H)
    (hd : d ∈ Icc (0:ℝ) 1) (he : max (h-x) 0-d*(h-x) ≤ δ) :
    0 ≤ x*d ∧ x*d ≤ (H+1)*δ ∧ |d*(z-x)| ≤ (H+1)*δ := by
  have hsub : 0 ≤ x-H := by linarith
  have hsub' : h-x ≤ 0 := by linarith
  rw [max_eq_right hsub'] at he
  have h1 : d*(x-H) ≤ δ := by nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr hh)]
  have h2 : d ≤ δ := by nlinarith [mul_nonneg hd.1 (show 0 ≤ x-H-1 by linarith)]
  have h3 : x*d ≤ (H+1)*δ := by
    nlinarith [mul_nonneg hH (sub_nonneg.mpr h2)]
  have h4 : d*(z-x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.1 (by linarith [hz.2])
  refine ⟨mul_nonneg (by linarith) hd.1,h3,?_⟩
  rw [abs_of_nonpos h4]
  nlinarith [mul_nonneg hd.1 hz.1]

variable {P : Type*} [MeasurableSpace P] [Nonempty P]

/-- Quote strategies on an arbitrary price domain. In the application,
P is the nonnegative real interval and the price function is its inclusion.
E2 is in joint row-payoff units and E3 is the Bayes identity against the
common reference law. -/
structure RawPriceProfile (K : SevenParameters) (δ : ℝ) where
  x : P → ℝ
  d : Fin 3 → P → ℝ
  h : Fin 3 → P → ℝ
  σ : Fin 3 → ProbabilityMeasure P
  x_meas : Measurable x
  d_meas : ∀ k, Measurable (d k)
  h_meas : ∀ k, Measurable (h k)
  x_nonneg : ∀ p, 0 ≤ x p
  full : ∀ r ≥ 0, ∃ p, x p = r
  d_range : ∀ k p, d k p ∈ Icc (0:ℝ) 1
  bounds : ∀ k p, h k p ∈ Icc (K.lowMean k) (K.highMean k)
  buyer : ∀ k p, max (h k p-x p) 0 - d k p*(h k p-x p) ≤ δ
  seller : ∀ i p, x p*(∑ k, K.game.mass i k*d k p) -
    (∫ q, x q*(∑ k, K.game.mass i k*d k q) ∂(σ i : Measure P)) ≤ δ
  bayes : ∀ k, let μ : Fin 3 → Measure P := fun i => σ i
    ∀ᵐ p ∂(commonLaw μ),
      h k p*(∑ i, K.game.mass i k*rowDensity μ i p) =
        ∑ i, K.game.mass i k*rowDensity μ i p*K.game.value i k

namespace RawPriceProfile
variable {K} {δ : ℝ} (A : RawPriceProfile K δ (P:=P))

def clipX (p : P) : ℝ := min (A.x p) K.capPrice
def clipD (k : Fin 3) (p : P) : ℝ := if A.x p < K.capPrice then A.d k p else 0

def clip (p : P) : PriceCopy K.capPrice :=
  (⟨A.clipX p,le_min (A.x_nonneg p) K.cap_pos.le,min_le_right _ _⟩,
    fun k => ⟨A.clipD k p,by
      unfold clipD
      split <;> first | exact A.d_range k p | exact ⟨le_rfl,zero_le_one⟩⟩)

theorem clip_measurable : Measurable A.clip := by
  unfold clip
  apply Measurable.prodMk
  · exact (A.x_meas.min measurable_const).subtype_mk
  · apply measurable_pi_lambda
    intro k
    exact ((A.d_meas k).piecewise (measurableSet_lt A.x_meas measurable_const)
      measurable_const).subtype_mk

theorem clip_full (r : ℝ) (hr : r ∈ Icc (0:ℝ) K.capPrice) :
    ∃ p, priceCoord K.capPrice (A.clip p) = r := by
  obtain ⟨p,hp⟩ := A.full r hr.1
  exact ⟨p,by change min (A.x p) K.capPrice = r; rw [hp,min_eq_left hr.2]⟩

theorem clip_errors (hδ : 0 ≤ δ) (k : Fin 3) (p : P) :
    copyBuyError K (priceCoord K.capPrice) (acceptCoord K.capPrice) k (A.clip p) ≤ δ ∧
    copyRejectError K (priceCoord K.capPrice) (acceptCoord K.capPrice) k (A.clip p) ≤ δ := by
  change max (K.lowMean k-A.clipX p) 0*(1-A.clipD k p) ≤ δ ∧
    max (A.clipX p-K.highMean k) 0*A.clipD k p ≤ δ
  by_cases hc : A.x p < K.capPrice
  · simpa [clipX,clipD,hc,min_eq_left hc.le] using purchase_error_bounds
      (A.bounds k p).1 (A.bounds k p).2 (A.d_range k p) (A.buyer k p)
  · have hh : K.lowMean k ≤ K.capPrice := (K.low_le_high k).trans ((K.high_le k).trans K.cap_gt.le)
    simp [clipX,clipD,hc,min_eq_right (le_of_not_gt hc),max_eq_right (sub_nonpos.mpr hh),hδ]

theorem high_bounds (k : Fin 3) (p : P) (hp : K.capPrice ≤ A.x p) (i : Fin 3) :
    0 ≤ A.x p*A.d k p ∧ A.x p*A.d k p ≤ K.capPrice*δ ∧
      |A.d k p*(K.game.value i k-A.x p)| ≤ K.capPrice*δ := by
  exact high_quote_clipping (show 0 ≤ K.v from (K.low_pos k).le.trans
      ((K.low_le_high k).trans (K.high_le k))) hp
    ((A.bounds k p).2.trans (K.high_le k)) (K.value_bound i k) (A.d_range k p) (A.buyer k p)


def rawRevenue (i : Fin 3) (p : P) : ℝ := A.x p*(∑ k, K.game.mass i k*A.d k p)
def clippedRevenue (i : Fin 3) (p : P) : ℝ :=
  copyRevenue K (priceCoord K.capPrice) (acceptCoord K.capPrice) i (A.clip p)

def rawSurplus (i k : Fin 3) (p : P) : ℝ :=
  K.game.mass i k*A.d k p*(K.game.value i k-A.x p)
def clippedSurplus (i k : Fin 3) (p : P) : ℝ :=
  copySurplus K (priceCoord K.capPrice) (acceptCoord K.capPrice) i k (A.clip p)

theorem cell_payment_error (hδ : 0 ≤ δ) (i k : Fin 3) (p : P) :
    0 ≤ K.game.mass i k*(A.x p*A.d k p-A.clipX p*A.clipD k p) ∧
    K.game.mass i k*(A.x p*A.d k p-A.clipX p*A.clipD k p) ≤
      K.game.mass i k*(K.capPrice*δ) := by
  by_cases hc : A.x p < K.capPrice
  · simp [clipX,clipD,hc,min_eq_left hc.le,mul_nonneg (K.game.mass_nonneg i k) (mul_nonneg K.cap_pos.le hδ)]
  · obtain ⟨hn,hle,_⟩ := A.high_bounds k p (le_of_not_gt hc) i
    simpa [clipD,hc] using ⟨mul_nonneg (K.game.mass_nonneg i k) hn,
      mul_le_mul_of_nonneg_left hle (K.game.mass_nonneg i k)⟩

theorem revenue_error (hδ : 0 ≤ δ) (i : Fin 3) (p : P) :
    0 ≤ A.rawRevenue i p - A.clippedRevenue i p ∧
    A.rawRevenue i p - A.clippedRevenue i p ≤
      (∑ k, K.game.mass i k)*(K.capPrice*δ) := by
  have he : A.rawRevenue i p - A.clippedRevenue i p =
      ∑ k, K.game.mass i k*(A.x p*A.d k p-A.clipX p*A.clipD k p) := by
    simp [rawRevenue,clippedRevenue,copyRevenue,priceCoord,acceptCoord,clip,Fin.sum_univ_three]
    ring
  rw [he,Finset.sum_mul]
  exact ⟨Finset.sum_nonneg fun k _ => (A.cell_payment_error hδ i k p).1,
    Finset.sum_le_sum fun k _ => (A.cell_payment_error hδ i k p).2⟩

theorem surplus_error (hδ : 0 ≤ δ) (i k : Fin 3) (p : P) :
    |A.rawSurplus i k p - A.clippedSurplus i k p| ≤ K.game.mass i k*(K.capPrice*δ) := by
  change |K.game.mass i k*A.d k p*(K.game.value i k-A.x p) -
    K.game.mass i k*A.clipD k p*(K.game.value i k-A.clipX p)| ≤ _
  by_cases hc : A.x p < K.capPrice
  · simp [clipX,clipD,hc,min_eq_left hc.le,mul_nonneg (K.game.mass_nonneg i k) (mul_nonneg K.cap_pos.le hδ)]
  · simp only [clipD,if_neg hc,mul_zero,zero_mul,sub_zero]
    rw [mul_assoc,abs_mul,abs_of_nonneg (K.game.mass_nonneg i k)]
    exact mul_le_mul_of_nonneg_left (A.high_bounds k p (le_of_not_gt hc) i).2.2 (K.game.mass_nonneg i k)

private theorem clipped_integrable (f : C(PriceCopy K.capPrice,ℝ)) (i : Fin 3) :
    Integrable (fun p => f (A.clip p)) (A.σ i : Measure P) := by
  obtain ⟨c,hc⟩ := (isCompact_range f.continuous.norm).bddAbove
  exact Integrable.of_bound (f.continuous.measurable.comp A.clip_measurable).aestronglyMeasurable c
    (Eventually.of_forall fun p => hc ⟨A.clip p,rfl⟩)

theorem rawRevenue_integrable (hδ : 0 ≤ δ) (i : Fin 3) :
    Integrable (A.rawRevenue i) (A.σ i : Measure P) := by
  have hc : Integrable (A.clippedRevenue i) (A.σ i : Measure P) :=
    A.clipped_integrable (copyRevenue K (priceCoord K.capPrice) (acceptCoord K.capPrice) i) i
  have hm : Measurable (A.rawRevenue i) := A.x_meas.mul (Finset.measurable_sum _
    fun k _ => measurable_const.mul (A.d_meas k))
  have hd : Integrable (fun p => A.rawRevenue i p-A.clippedRevenue i p) (A.σ i : Measure P) :=
    Integrable.of_bound (hm.aestronglyMeasurable.sub hc.aestronglyMeasurable) _ (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (A.revenue_error hδ i p).1]
        exact (A.revenue_error hδ i p).2)
  convert hd.add hc using 1
  ext p; simp

theorem rawSurplus_integrable (hδ : 0 ≤ δ) (i k : Fin 3) :
    Integrable (A.rawSurplus i k) (A.σ i : Measure P) := by
  have hc : Integrable (A.clippedSurplus i k) (A.σ i : Measure P) :=
    A.clipped_integrable (copySurplus K (priceCoord K.capPrice) (acceptCoord K.capPrice) i k) i
  have hm : Measurable (A.rawSurplus i k) := (measurable_const.mul (A.d_meas k)).mul
    (measurable_const.sub A.x_meas)
  have hd : Integrable (fun p => A.rawSurplus i k p-A.clippedSurplus i k p) (A.σ i : Measure P) :=
    Integrable.of_bound (hm.aestronglyMeasurable.sub hc.aestronglyMeasurable) _
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using A.surplus_error hδ i k p)
  convert hd.add hc using 1
  ext p; simp

theorem expected_revenue_error (hδ : 0 ≤ δ) (i : Fin 3) :
    0 ≤ (∫ p, A.rawRevenue i p ∂(A.σ i : Measure P)) -
      (∫ p, A.clippedRevenue i p ∂(A.σ i : Measure P)) ∧
    (∫ p, A.rawRevenue i p ∂(A.σ i : Measure P)) -
      (∫ p, A.clippedRevenue i p ∂(A.σ i : Measure P)) ≤
        (∑ k, K.game.mass i k)*(K.capPrice*δ) := by
  have hc := A.clipped_integrable (copyRevenue K (priceCoord K.capPrice) (acceptCoord K.capPrice) i) i
  change Integrable (A.clippedRevenue i) _ at hc
  rw [← integral_sub (A.rawRevenue_integrable hδ i) hc]
  refine ⟨integral_nonneg (fun p => (A.revenue_error hδ i p).1),?_⟩
  have hh := norm_integral_le_of_norm_le_const (μ := (A.σ i : Measure P))
    (f := fun p => A.rawRevenue i p-A.clippedRevenue i p)
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (A.revenue_error hδ i p).1]
      exact (A.revenue_error hδ i p).2)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    (le_abs_self (∫ p, A.rawRevenue i p-A.clippedRevenue i p ∂(A.σ i : Measure P))).trans hh

theorem expected_surplus_error (hδ : 0 ≤ δ) (i k : Fin 3) :
    |(∫ p, A.rawSurplus i k p ∂(A.σ i : Measure P)) -
      (∫ p, A.clippedSurplus i k p ∂(A.σ i : Measure P))| ≤
      K.game.mass i k*(K.capPrice*δ) := by
  have hc := A.clipped_integrable (copySurplus K (priceCoord K.capPrice) (acceptCoord K.capPrice) i k) i
  change Integrable (A.clippedSurplus i k) _ at hc
  rw [← integral_sub (A.rawSurplus_integrable hδ i k) hc]
  have hh := norm_integral_le_of_norm_le_const (μ := (A.σ i : Measure P))
    (f := fun p => A.rawSurplus i k p-A.clippedSurplus i k p)
    (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using A.surplus_error hδ i k p)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hh

/-- Every clipped deviation is still approximately dominated by the
clipped row payoff, with the explicit lost-payment error. -/
theorem clipped_regret (hδ : 0 ≤ δ) (i : Fin 3) (p : P) :
    A.clippedRevenue i p - (∫ q, A.clippedRevenue i q ∂(A.σ i : Measure P)) ≤
      δ + (∑ k, K.game.mass i k)*(K.capPrice*δ) := by
  have h1 := (A.revenue_error hδ i p).1
  have h2 := (A.expected_revenue_error hδ i).2
  have h3 := A.seller i p
  change A.rawRevenue i p - (∫ q, A.rawRevenue i q ∂(A.σ i : Measure P)) ≤ δ at h3
  linarith


private theorem weighted_floor_integral (F : Fin 3 → P → ℝ) (m : Fin 3 → ℝ)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i, ∃ C : ℝ, ∀ p, |F i p| ≤ C)
    (hpoint : let μ : Fin 3 → Measure P := fun i => A.σ i
      ∀ᵐ p ∂(commonLaw μ),
        ∑ i, (-δ*m i)*rowDensity μ i p ≤ ∑ i, F i p*rowDensity μ i p) :
    -δ*(∑ i, m i) ≤ ∑ i, ∫ p, F i p ∂(A.σ i : Measure P) := by
  let μ : Fin 3 → Measure P := fun i => A.σ i
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => inferInstanceAs (IsProbabilityMeasure (A.σ i : Measure P))
  letI : IsFiniteMeasure (commonLaw μ) := by unfold commonLaw; infer_instance
  have hFi (i : Fin 3) : Integrable (fun p => F i p*rowDensity μ i p) (commonLaw μ) := by
    obtain ⟨C,hC⟩ := hbound i
    apply ((rowDensity_laws μ (fun _ => inferInstance) i).2.2.1).bdd_mul (hF i).aestronglyMeasurable (c := C)
    exact Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hC p
  have hmi (i : Fin 3) : Integrable (fun p => (-δ*m i)*rowDensity μ i p) (commonLaw μ) :=
    ((rowDensity_laws μ (fun _ => inferInstance) i).2.2.1).const_mul _
  have hi := integral_mono_ae (integrable_finset_sum _ fun i _ => hmi i)
    (integrable_finset_sum _ fun i _ => hFi i) hpoint
  rw [integral_finset_sum _ (fun i _ => hmi i),integral_finset_sum _ (fun i _ => hFi i)] at hi
  have hL (i : Fin 3) : (∫ p, (-δ*m i)*rowDensity μ i p ∂(commonLaw μ)) = -δ*m i := by
    rw [integral_const_mul,(rowDensity_laws μ (fun _ => inferInstance) i).2.2.2.1,mul_one]
  have hR (i : Fin 3) : (∫ p, F i p*rowDensity μ i p ∂(commonLaw μ)) =
      ∫ p, F i p ∂(A.σ i : Measure P) :=
    ((rowDensity_laws μ (fun _ => inferInstance) i).2.2.2.2 (F i)).symm
  simp_rw [hL,hR] at hi
  rwa [Finset.mul_sum]

private theorem scale_floor {a t δ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (ht : -δ ≤ t) : -δ ≤ a*t := by
  have h1 := mul_le_mul_of_nonneg_left ht ha.1
  have h2 := mul_le_mul_of_nonneg_right ha.2 hδ
  nlinarith

/-- E1, E3, E4 imply all the clipped buyer tests, in joint payoff units.
For a removed high quote, purchase contributes zero and rejection has
nonnegative value. -/
theorem clipped_buyer_tests (hδ : 0 ≤ δ) (k : Fin 3)
    (a : C(PriceCopy K.capPrice,ℝ)) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) :
    -δ*(∑ i, K.game.mass i k) ≤ ∑ i, ∫ p,
      a (A.clip p)*(A.clipD k p*K.game.mass i k*(K.game.value i k-A.clipX p)) ∂(A.σ i : Measure P) := by
  let f (i : Fin 3) : C(PriceCopy K.capPrice,ℝ) :=
    ⟨fun s => a s*(acceptCoord K.capPrice k s*K.game.mass i k*(K.game.value i k-priceCoord K.capPrice s)),
      a.continuous.mul (((acceptCoord K.capPrice k).continuous.mul continuous_const).mul
        (continuous_const.sub (priceCoord K.capPrice).continuous))⟩
  let F := fun i p => f i (A.clip p)
  change -δ*(∑ i, K.game.mass i k) ≤ ∑ i, ∫ p, F i p ∂(A.σ i : Measure P)
  apply A.weighted_floor_integral F (fun i => K.game.mass i k)
    (fun i => (f i).continuous.measurable.comp A.clip_measurable)
  · intro i
    obtain ⟨C,hC⟩ := (isCompact_range (f i).continuous.norm).bddAbove
    exact ⟨C,fun p => hC ⟨A.clip p,rfl⟩⟩
  · let μ : Fin 3 → Measure P := fun i => A.σ i
    change ∀ᵐ p ∂(commonLaw μ), (∑ i, (-δ*K.game.mass i k)*rowDensity μ i p) ≤
      ∑ i, F i p*rowDensity μ i p
    filter_upwards [A.bayes k] with p hp
    let W := ∑ i, K.game.mass i k*rowDensity μ i p
    have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
      mul_nonneg (K.game.mass_nonneg i k) ENNReal.toReal_nonneg
    have hL : (∑ i, (-δ*K.game.mass i k)*rowDensity μ i p) = -δ*W := by
      simp [W,Fin.sum_univ_three]; ring
    rw [hL]
    by_cases hc : A.x p < K.capPrice
    · have hb : -δ ≤ A.d k p*(A.h k p-A.x p) := by
        linarith [A.buyer k p,le_max_right (A.h k p-A.x p) 0]
      have he : (∑ i, F i p*rowDensity μ i p) = (a (A.clip p)*(A.d k p*(A.h k p-A.x p)))*W := by
        change (∑ i, a (A.clip p)*(A.clipD k p*K.game.mass i k*(K.game.value i k-A.clipX p))*rowDensity μ i p) = _
        simp [clipD,clipX,hc,min_eq_left hc.le,W,Fin.sum_univ_three]
        change A.h k p*(∑ i, K.game.mass i k*rowDensity μ i p) =
          ∑ i, K.game.mass i k*rowDensity μ i p*K.game.value i k at hp
        simp only [Fin.sum_univ_three] at hp
        linear_combination -a (A.clip p)*A.d k p*hp
      rw [he]
      exact mul_le_mul_of_nonneg_right (scale_floor (ha _) hδ hb) hW
    · have hz : (∑ i, F i p*rowDensity μ i p) = 0 := by
        simp [F,f,acceptCoord,clip,clipD,hc]
      rw [hz]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hW

theorem clipped_reject_tests (hδ : 0 ≤ δ) (k : Fin 3)
    (a : C(PriceCopy K.capPrice,ℝ)) (ha : ∀ s, a s ∈ Icc (0:ℝ) 1) :
    -δ*(∑ i, K.game.mass i k) ≤ ∑ i, ∫ p,
      a (A.clip p)*((1-A.clipD k p)*K.game.mass i k*(A.clipX p-K.game.value i k)) ∂(A.σ i : Measure P) := by
  let f (i : Fin 3) : C(PriceCopy K.capPrice,ℝ) :=
    ⟨fun s => a s*((1-acceptCoord K.capPrice k s)*K.game.mass i k*(priceCoord K.capPrice s-K.game.value i k)),
      a.continuous.mul (((continuous_const.sub (acceptCoord K.capPrice k).continuous).mul continuous_const).mul
        ((priceCoord K.capPrice).continuous.sub continuous_const))⟩
  let F := fun i p => f i (A.clip p)
  change -δ*(∑ i, K.game.mass i k) ≤ ∑ i, ∫ p, F i p ∂(A.σ i : Measure P)
  apply A.weighted_floor_integral F (fun i => K.game.mass i k)
    (fun i => (f i).continuous.measurable.comp A.clip_measurable)
  · intro i
    obtain ⟨C,hC⟩ := (isCompact_range (f i).continuous.norm).bddAbove
    exact ⟨C,fun p => hC ⟨A.clip p,rfl⟩⟩
  · let μ : Fin 3 → Measure P := fun i => A.σ i
    change ∀ᵐ p ∂(commonLaw μ), (∑ i, (-δ*K.game.mass i k)*rowDensity μ i p) ≤
      ∑ i, F i p*rowDensity μ i p
    filter_upwards [A.bayes k] with p hp
    let W := ∑ i, K.game.mass i k*rowDensity μ i p
    have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
      mul_nonneg (K.game.mass_nonneg i k) ENNReal.toReal_nonneg
    have hL : (∑ i, (-δ*K.game.mass i k)*rowDensity μ i p) = -δ*W := by
      simp [W,Fin.sum_univ_three]; ring
    rw [hL]
    by_cases hc : A.x p < K.capPrice
    · have hb : -δ ≤ (1-A.d k p)*(A.x p-A.h k p) := by
        linarith [A.buyer k p,le_max_left (A.h k p-A.x p) 0]
      have he : (∑ i, F i p*rowDensity μ i p) =
          (a (A.clip p)*((1-A.d k p)*(A.x p-A.h k p)))*W := by
        change (∑ i, a (A.clip p)*((1-A.clipD k p)*K.game.mass i k*(A.clipX p-K.game.value i k))*rowDensity μ i p) = _
        simp [clipD,clipX,hc,min_eq_left hc.le,W,Fin.sum_univ_three]
        change A.h k p*(∑ i, K.game.mass i k*rowDensity μ i p) =
          ∑ i, K.game.mass i k*rowDensity μ i p*K.game.value i k at hp
        simp only [Fin.sum_univ_three] at hp
        linear_combination a (A.clip p)*(1-A.d k p)*hp
      rw [he]
      exact mul_le_mul_of_nonneg_right (scale_floor (ha _) hδ hb) hW
    · have hn : 0 ≤ ∑ i, F i p*rowDensity μ i p := by
        apply Finset.sum_nonneg
        intro i _
        have hv : K.game.value i k ≤ K.capPrice := (K.value_bound i k).2.trans K.cap_gt.le
        have h0 : 0 ≤ a (A.clip p)*K.game.mass i k*(K.capPrice-K.game.value i k) :=
          mul_nonneg (mul_nonneg (ha _).1 (K.game.mass_nonneg i k)) (sub_nonneg.mpr hv)
        simpa [F,f,priceCoord,acceptCoord,clip,clipD,clipX,hc,min_eq_right (le_of_not_gt hc),mul_assoc]
          using mul_nonneg h0 (show 0 ≤ rowDensity μ i p from ENNReal.toReal_nonneg)
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hW).trans hn


theorem rowMass_le_one (hMass : (∑ i, ∑ k, K.game.mass i k) = 1) (i : Fin 3) :
    (∑ k, K.game.mass i k) ≤ 1 := by
  rw [← hMass]
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => K.game.mass_nonneg j k)
    (Finset.mem_univ i)

theorem colMass_le_one (hMass : (∑ i, ∑ k, K.game.mass i k) = 1) (k : Fin 3) :
    (∑ i, K.game.mass i k) ≤ 1 := by
  rw [← hMass,Finset.sum_comm]
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => K.game.mass_nonneg i j)
    (Finset.mem_univ k)

/-- A closed-graph approximate copy menu is constructed from every original
unbounded-price approximate profile. All errors increase by at most
the explicit factor 1+H+1, where H is the upper cell mean. -/
def toCopyApprox (hδ : 0 ≤ δ) (hMass : (∑ i, ∑ k, K.game.mass i k) = 1)
    (Δ : ℝ) (hΔ : (1+K.capPrice)*δ ≤ Δ) :
    CopyApprox K (priceCoord K.capPrice) (acceptCoord K.capPrice) K.capPrice Δ := by
  have hδΔ : δ ≤ Δ := by nlinarith [mul_nonneg K.cap_pos.le hδ]
  apply copyApproxOfResponse K (priceCoord K.capPrice) (acceptCoord K.capPrice)
    K.capPrice Δ A.clip A.clip_measurable A.σ A.clip_full
  · intro k p
    exact (A.clip_errors hδ k p).1.trans hδΔ
  · intro k p
    exact (A.clip_errors hδ k p).2.trans hδΔ
  · intro i p
    have hr := A.clipped_regret hδ i p
    have hn := mul_le_mul_of_nonneg_right (rowMass_le_one (K:=K) hMass i) (mul_nonneg K.cap_pos.le hδ)
    change A.clippedRevenue i p - (∫ q, A.clippedRevenue i q ∂(A.σ i : Measure P)) ≤ Δ
    nlinarith
  · intro k a ha
    have hh := A.clipped_buyer_tests hδ k a ha
    have hn := mul_le_mul_of_nonneg_right (colMass_le_one (K:=K) hMass k) hδ
    change -Δ ≤ ∑ i, ∫ p, a (A.clip p)*(A.clipD k p*K.game.mass i k*(K.game.value i k-A.clipX p)) ∂(A.σ i : Measure P)
    linarith
  · intro k a ha
    have hh := A.clipped_reject_tests hδ k a ha
    have hn := mul_le_mul_of_nonneg_right (colMass_le_one (K:=K) hMass k) hδ
    change -Δ ≤ ∑ i, ∫ p, a (A.clip p)*((1-A.clipD k p)*K.game.mass i k*(A.clipX p-K.game.value i k)) ∂(A.σ i : Measure P)
    linarith

def sellerPayoff : ℝ := ∑ i, ∫ p, A.rawRevenue i p ∂(A.σ i : Measure P)
def buyerPayoff : ℝ := ∑ k, ∑ i, ∫ p, A.rawSurplus i k p ∂(A.σ i : Measure P)

/-- Quantitative loss of seller profit and buyer surplus from clipping:
each is bounded by (H+1)δ under normalized total mass. -/
theorem clipping_payoffs (hδ : 0 ≤ δ) (hMass : (∑ i, ∑ k, K.game.mass i k) = 1)
    (Δ : ℝ) (hΔ : (1+K.capPrice)*δ ≤ Δ) :
    let C := A.toCopyApprox hδ hMass Δ hΔ
    |A.sellerPayoff-copySellerPayoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) C.σ|
      ≤ K.capPrice*δ ∧
    |A.buyerPayoff-copyBuyerPayoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) C.σ|
      ≤ K.capPrice*δ := by
  dsimp only
  have hp : (A.toCopyApprox hδ hMass Δ hΔ).σ = fun i => (A.σ i).map A.clip_measurable.aemeasurable := rfl
  rw [hp,response_seller_payoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) A.clip A.clip_measurable A.σ,
    response_buyer_payoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) A.clip A.clip_measurable A.σ]
  change |(∑ i, ∫ p, A.rawRevenue i p ∂(A.σ i : Measure P)) -
    (∑ i, ∫ p, A.clippedRevenue i p ∂(A.σ i : Measure P))| ≤ K.capPrice*δ ∧
    |(∑ k, ∑ i, ∫ p, A.rawSurplus i k p ∂(A.σ i : Measure P)) -
    (∑ k, ∑ i, ∫ p, A.clippedSurplus i k p ∂(A.σ i : Measure P))| ≤ K.capPrice*δ
  simp_rw [← Finset.sum_sub_distrib]
  constructor
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, (∑ k, K.game.mass i k)*(K.capPrice*δ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_of_nonneg (A.expected_revenue_error hδ i).1]
        exact (A.expected_revenue_error hδ i).2
      _ = _ := by rw [← Finset.sum_mul,hMass,one_mul]
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k, ∑ i, K.game.mass i k*(K.capPrice*δ) := by
        apply Finset.sum_le_sum
        intro k _
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => A.expected_surplus_error hδ i k)
      _ = _ := by simp_rw [← Finset.sum_mul]; rw [Finset.sum_comm (f := fun k i => K.game.mass i k),hMass,one_mul]

end RawPriceProfile

/-- A positive tolerance for the actual unbounded quote profile,
obtained from the uniform all-limiting-menu bound with strict slack. -/
theorem raw_positive_tolerance (K : SevenParameters)
    (hMass : (∑ i, ∑ k, K.game.mass i k) = 1)
    (Ptarget B ε : ℝ) (hε : 0 < ε)
    (hExact : ∀ M : K.RowLawMenu (PriceCopy K.capPrice),
      |M.sellerPayoff-Ptarget| < ε/4 ∧ |M.buyerPayoff-B| < ε/4) :
    ∃ δ > 0, ∀ (A : RawPriceProfile K δ (P := P)),
      |A.sellerPayoff-Ptarget| < ε ∧ |A.buyerPayoff-B| < ε := by
  obtain ⟨Δ,hΔ,hC⟩ := copy_positive_tolerance K (priceCoord K.capPrice)
    (acceptCoord K.capPrice) K.capPrice Ptarget B (ε/2)
    (priceCoord_range _) (acceptCoord_range _) K.cap_gt.le (by positivity)
      (by intro M; obtain ⟨ha,hb⟩ := hExact M; constructor <;> linarith)
  let δ := min (Δ/(1+K.capPrice)) (ε/(4*K.capPrice))
  have hδ : 0 < δ := lt_min (div_pos hΔ (by linarith [K.cap_pos])) (div_pos hε (by positivity [K.cap_pos]))
  have hδ₁ : (1+K.capPrice)*δ ≤ Δ := by
    have hh := (le_div_iff₀ (show 0 < 1+K.capPrice by linarith [K.cap_pos])).mp
      (min_le_left (Δ/(1+K.capPrice)) (ε/(4*K.capPrice)))
    linarith
  have hδ₂ : K.capPrice*δ ≤ ε/4 := by
    have hh := (le_div_iff₀ (show 0 < 4*K.capPrice by positivity [K.cap_pos])).mp
      (min_le_right (Δ/(1+K.capPrice)) (ε/(4*K.capPrice)))
    linarith
  refine ⟨δ,hδ,fun A => ?_⟩
  let C := A.toCopyApprox hδ.le hMass Δ hδ₁
  obtain ⟨hs,hb⟩ := hC C
  obtain ⟨hss,hbb⟩ := A.clipping_payoffs hδ.le hMass Δ hδ₁
  change |A.sellerPayoff-copySellerPayoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) C.σ| ≤ _ at hss
  change |A.buyerPayoff-copyBuyerPayoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) C.σ| ≤ _ at hbb
  constructor
  · linarith [abs_sub_le A.sellerPayoff
      (copySellerPayoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) C.σ) Ptarget]
  · linarith [abs_sub_le A.buyerPayoff
      (copyBuyerPayoff K (priceCoord K.capPrice) (acceptCoord K.capPrice) C.σ) B]

end
end ResearchNotes.DistributivePower.SevenParameters

namespace ResearchNotes.DistributivePower.SevenParameters
noncomputable section
set_option maxHeartbeats 1500000
open ResearchNotes.FiniteEquilibrium

/-- Theorem 1(a), fixed matching and interior target, for the seven-cell
policy: prior preservation, exact finite-support witness (all real
deviations), and a positive tolerance for every measurable row strategy
on the full nonnegative real quote domain. The boundary and public
lottery/free-matching extensions are separate. -/
theorem fixed_prior_raw_implementation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : Integrable Z μ)
    {p f ε η : ℝ} (hp0 : 0 < p) (hp : p < ∫ s, Z s ∂μ)
    (hf : f ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hlpos : 0 < μ.real {s | Z s < p}) (hupos : 0 < μ.real {s | Z s < p}ᶜ) :
    let w := ∫ s, Z s ∂μ
    ∃ b v j c : ℝ, w < b ∧ b < v ∧ v < w+η ∧
      (b-p)/p < j ∧ c = f*((b-p)/(v-b))*j ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
        ∃ K : SevenParameters,
          K.game.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
          K.game.value = cellMean p b v ∧
          (∃ σ d h, K.game.Exact {p,b} σ d h) ∧
          (∃ rule : (Fin 3 × Fin 3) → Ω → ℝ,
            (∀ i, Measurable (rule i)) ∧ (∀ i s, 0 ≤ rule i s) ∧
            (∀ s, ∑ i, rule i s = 1) ∧
            ∀ i, (∫ s, rule i s ∂μ) = K.game.mass i.1 i.2 ∧
              (∫ s, Z s*rule i s ∂μ) = K.game.mass i.1 i.2*K.game.value i.1 i.2) ∧
          ∃ δ > 0, ∀ A : RawPriceProfile K δ (P := Ici (0:ℝ)),
            |A.sellerPayoff-p| < ε ∧ |A.buyerPayoff-(w-p)*(1-f)| < ε := by
  obtain ⟨b,v,j,c,hb,hv,hvη,hj,hc,hU⟩ :=
    fixed_prior_rowlaw_implementation μ Z hZm hZ hp0 hp hf (show 0 < ε/4 by positivity) hη hlpos hupos
  refine ⟨b,v,j,c,hb,hv,hvη,hj,hc,?_⟩
  filter_upwards [hU] with t hT
  obtain ⟨K,hm,hval,hex,hrule,hbound⟩ := hT
  refine ⟨K,hm,hval,hex,hrule,?_⟩
  have hMass : (∑ i, ∑ k, K.game.mass i k) = 1 := by
    rw [hm]
    exact cellMass_sum _ _ _ _ _ _ _ _
  exact raw_positive_tolerance K hMass p (((∫ s, Z s ∂μ)-p)*(1-f)) ε hε (fun M =>
    hbound (PriceCopy K.capPrice) M)
end
end ResearchNotes.DistributivePower.SevenParameters

namespace ResearchNotes.DistributivePower.SevenParameters
noncomputable section
set_option maxHeartbeats 1500000
open ResearchNotes.FiniteEquilibrium

/-- Every feasible point of the nondegenerate triangle is a limit of
strictly interior points. Explicit slack is retained in both coordinates. -/
theorem interior_triangle_approx {k w p B ε : ℝ}
    (hk : 0 ≤ k) (hkw : k < w) (hp : k ≤ p) (hB : 0 ≤ B)
    (htriangle : p+B ≤ w) (hε : 0 < ε) :
    ∃ p' B', k < p' ∧ p' < w ∧ 0 < B' ∧ p'+B' < w ∧
      |p'-p| < ε ∧ |B'-B| < ε := by
  let m := (k+w)/2
  let b := (w-m)/2
  let L := 1+|m-p|+|b-B|
  have hL : 0 < L := by dsimp [L]; positivity
  let t := min (1/2 : ℝ) (ε/(2*L))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have htL : t*L ≤ ε/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*L by positivity)).mp
      (min_le_right (1/2 : ℝ) (ε/(2*L)))
    linarith
  refine ⟨(1-t)*p+t*m,(1-t)*B+t*b,?_,?_,?_,?_,?_,?_⟩
  · have hm : 0 < m-k := by dsimp [m]; linarith
    nlinarith [mul_pos ht hm,mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr hp)]
  · have hm : 0 < w-m := by dsimp [m]; linarith
    nlinarith [mul_pos ht hm,mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ w-p by linarith)]
  · have hb : 0 < b := by dsimp [b,m]; linarith
    nlinarith [mul_pos ht hb,mul_nonneg (show 0 ≤ 1-t by linarith) hB]
  · have hb : 0 < w-m-b := by dsimp [b,m]; linarith
    nlinarith [mul_pos ht hb,mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ w-p-B by linarith)]
  · rw [show (1-t)*p+t*m-p = t*(m-p) by ring,abs_mul,abs_of_nonneg ht.le]
    have he : |m-p| ≤ L := by dsimp [L]; linarith [abs_nonneg (b-B)]
    linarith [mul_le_mul_of_nonneg_left he ht.le]
  · rw [show (1-t)*B+t*b-B = t*(b-B) by ring,abs_mul,abs_of_nonneg ht.le]
    have he : |b-B| ≤ L := by dsimp [L]; linarith [abs_nonneg (m-p)]
    linarith [mul_le_mul_of_nonneg_left he ht.le]

/-- The nondegenerate fixed-prior triangle, including boundary target
points. The only prior-side restriction beyond integrability is that
every price strictly above k and below the mean has positive lower
probability; an essential minimum k has this property. -/
theorem fixed_prior_triangle_approx {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : Integrable Z μ)
    {k P B ε : ℝ} (hk : 0 ≤ k) (hkw : k < ∫ s, Z s ∂μ)
    (hP : k ≤ P) (hB : 0 ≤ B) (htriangle : P+B ≤ ∫ s, Z s ∂μ)
    (hε : 0 < ε)
    (hlow : ∀ p, k < p → p < ∫ s, Z s ∂μ → 0 < μ.real {s | Z s < p}) :
    ∃ K : SevenParameters, (∑ i, ∑ j, K.game.mass i j) = 1 ∧
      (∃ σ d h, K.game.Exact {K.p,K.b} σ d h) ∧
      (∃ rule : (Fin 3 × Fin 3) → Ω → ℝ,
        (∀ i, Measurable (rule i)) ∧ (∀ i s, 0 ≤ rule i s) ∧
        (∀ s, ∑ i, rule i s = 1) ∧
        ∀ i, (∫ s, rule i s ∂μ) = K.game.mass i.1 i.2 ∧
          (∫ s, Z s*rule i s ∂μ) = K.game.mass i.1 i.2*K.game.value i.1 i.2) ∧
      ∃ δ > 0, ∀ A : RawPriceProfile K δ (P:=Ici (0:ℝ)),
        |A.sellerPayoff-P| < ε ∧ |A.buyerPayoff-B| < ε := by
  let w := ∫ s, Z s ∂μ
  obtain ⟨p,b,hkp,hpw,hb,hpb,hP',hB'⟩ := interior_triangle_approx
    hk hkw hP hB htriangle (show 0 < ε/2 by positivity)
  let f := 1-b/(w-p)
  have hwp : 0 < w-p := sub_pos.mpr hpw
  have hf : f ∈ Ioo (0:ℝ) 1 := by
    constructor
    · dsimp [f]; have hh := (div_lt_one hwp).mpr (show b < w-p by linarith); linarith
    · dsimp [f]; linarith [div_pos hb hwp]
  have hbf : (w-p)*(1-f) = b := by
    dsimp [f]; field_simp
    <;> ring
  have hu : 0 < μ.real {s | Z s < p}ᶜ := by
    by_contra! h
    have hz : μ {s | Z s < p}ᶜ = 0 := by
      have he : μ.real {s | Z s < p}ᶜ = 0 := le_antisymm h ENNReal.toReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp he
    have hae : ∀ᵐ s ∂μ, Z s < p := by
      rw [ae_iff]; exact hz
    have he := integral_mono_ae hZ (integrable_const p)
      (hae.mono fun s hs => le_of_lt hs)
    simp at he
    exact (not_lt_of_ge he hpw)
  obtain ⟨b₀,v,j,c,Hb,Hv,Hvη,Hj,Hc,H⟩ :=
    fixed_prior_raw_implementation μ Z hZm hZ (hk.trans_lt hkp) hpw hf
      (show 0 < ε/2 by positivity) (show (0:ℝ) < 1 by norm_num) (hlow p hkp hpw) hu
  obtain ⟨t,ht⟩ := H.exists
  obtain ⟨K,hm,hv,hex,hrule,δ,hδ,hbound⟩ := ht
  have hmass : (∑ i, ∑ j, K.game.mass i j) = 1 := by rw [hm]; exact cellMass_sum _ _ _ _ _ _ _ _
  -- The finite support in the exact witness is {p,b₀}.  We do not need
  -- identify these two real numbers with the corresponding K fields.
  refine ⟨K,hmass,?_,hrule,δ,hδ,?_⟩
  · -- Equivalence of the exact-support statement requires relating K's
    -- internal parameters to the cell means.  This follows from equality
    -- of the full value matrix, including its low and middle cells.
    have he1 := congrFun (congrFun hv 0) 0
    have he2 := congrFun (congrFun hv 1) 1
    simp [game,sevenGame,cellMean] at he1 he2
    simpa [he1,he2] using hex
  · intro A
    obtain ⟨ha,hba⟩ := hbound A
    change |A.buyerPayoff-(w-p)*(1-f)| < ε/2 at hba
    rw [hbf] at hba
    constructor
    · linarith [abs_sub_le A.sellerPayoff p P]
    · linarith [abs_sub_le A.buyerPayoff b B]
end
end ResearchNotes.DistributivePower.SevenParameters
