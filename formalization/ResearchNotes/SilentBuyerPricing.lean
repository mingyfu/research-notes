import ResearchNotes.ProbabilityPricing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Real.Sqrt

/-! # Matching alone with informed buyers: pricing at a fixed matching

E4 fixes the buyer's conditional mean after every quote. The following
bounds are uniform over approximate acceptance rules, including at atoms
and at arbitrarily large nonnegative quotes. They do not require an
integrable quote itself, nor a maximizer of posted-price revenue.
-/

open MeasureTheory Set
namespace ResearchNotes.DistributivePower.SilentBuyerPricing

open ResearchNotes.Pricing

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def posted (Y : Ω → ℝ) (p : ℝ) : ℝ := quoteRevenue (weakTail ν Y) p

def earn (a : Ω → ℝ → ℝ) (p : ℝ) : ℝ := ∫ x, p * a x p ∂ν

structure Obedience (Y : Ω → ℝ) (a : Ω → ℝ → ℝ) (δ : ℝ) : Prop where
  measurable : ∀ p, Measurable (fun x => a x p)
  range : ∀ x p, a x p ∈ Icc (0 : ℝ) 1
  regret : ∀ x p, 0 ≤ p → max (Y x - p) 0 ≤ a x p * (Y x - p) + δ

variable {Y : Ω → ℝ} {a : Ω → ℝ → ℝ} {H δ η : ℝ}

private theorem Obedience.earn_integrable (e : Obedience Y a δ) (p : ℝ) :
    Integrable (fun x => p * a x p) ν := by
  apply (integrable_const |p|).mono' (measurable_const.mul (e.measurable p)).aestronglyMeasurable
  exact ae_of_all ν fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (e.range x p).1]
    exact mul_le_of_le_one_right (abs_nonneg p) (e.range x p).2

private theorem indicator_integrable (hY : Measurable Y) (q c : ℝ) :
    Integrable (indicator {x | q ≤ Y x} (fun _ => c)) ν :=
  (integrable_const c).indicator (measurableSet_le measurable_const hY)

omit [IsProbabilityMeasure ν] in
private theorem integral_cutoff (hY : Measurable Y) (q c : ℝ) :
    (∫ x, indicator {x | q ≤ Y x} (fun _ => c) x ∂ν) = c * weakTail ν Y q := by
  rw [integral_indicator (measurableSet_le measurable_const hY), setIntegral_const]
  simp [weakTail, smul_eq_mul, mul_comm]

omit [IsProbabilityMeasure ν] in
private theorem Obedience.small_accept (e : Obedience Y a δ) (x : Ω) {p t : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) (hy : Y x ≤ p - t) : a x p ≤ δ / t := by
  apply (le_div_iff₀ ht).2
  have hh := (le_max_right (Y x - p) 0).trans (e.regret x p hp)
  have hm := mul_le_mul_of_nonneg_left hy (e.range x p).1
  nlinarith only [hh, hm]

omit [IsProbabilityMeasure ν] in
private theorem Obedience.large_accept (e : Obedience Y a δ) (x : Ω) {p t : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) (hy : p + t ≤ Y x) : 1 - δ / t ≤ a x p := by
  have hh := (le_max_left (Y x - p) 0).trans (e.regret x p hp)
  have hm := mul_le_mul_of_nonneg_left (show t ≤ Y x - p by linarith)
    (sub_nonneg.mpr (e.range x p).2)
  have hd : (1 - a x p) * t ≤ δ := by nlinarith only [hh, hm]
  have h' := (le_div_iff₀ ht).2 hd
  linarith

/-- Clip an undercut of the actual quote to the feasible benchmark interval. -/
def shiftPrice (H η p : ℝ) : ℝ := min H (max 0 (p - η))

theorem shiftPrice_mem (hH : 0 ≤ H) (η p : ℝ) :
    shiftPrice H η p ∈ Icc 0 H :=
  ⟨le_min hH (le_max_left _ _), min_le_left _ _⟩

/-- Every quote's expected revenue is bounded by the monopoly supremum
plus a uniform error. In particular, the bound includes unbounded price laws. -/
theorem Obedience.quote_upper_shift (e : Obedience Y a δ)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hη : 0 < η) {p : ℝ} (hp : 0 ≤ p) :
    earn ν a p ≤ posted ν Y (shiftPrice H η p) + η + (H + η) * (δ / η) := by
  let R := posted ν Y (shiftPrice H η p)
  have hR : 0 ≤ R := mul_nonneg (shiftPrice_mem hH η p).1 ENNReal.toReal_nonneg
  have he : 0 ≤ (H + η) * (δ / η) := mul_nonneg (by linarith) (div_nonneg hδ hη.le)
  by_cases hlo : p < η
  · have hi := integral_mono_ae (e.earn_integrable ν p) (integrable_const p)
      (ae_of_all ν fun x => mul_le_of_le_one_right hp (e.range x p).2)
    have hb : earn ν a p ≤ p := by simpa [earn] using hi
    change earn ν a p ≤ R + η + (H + η) * (δ / η)
    linarith
  · by_cases hhi : p ≤ H + η
    · have hq : p - η ∈ Icc (0 : ℝ) H := ⟨by linarith, by linarith⟩
      let C := (H + η) * (δ / η)
      have hi := integral_mono_ae (e.earn_integrable ν p)
        ((indicator_integrable ν hY (p - η) (p - η)).add (integrable_const (η + C)))
        (ae_of_all ν fun x => show p * a x p ≤
          indicator {x | p - η ≤ Y x} (fun _ => p - η) x + (η + C) from by
          by_cases hx : p - η ≤ Y x
          · rw [indicator_of_mem (show x ∈ {x | p - η ≤ Y x} from hx)]
            have hh := mul_le_of_le_one_right hp (e.range x p).2
            change 0 ≤ C at he
            linarith
          · rw [indicator_of_notMem (show x ∉ {x | p - η ≤ Y x} from hx)]
            have hh := mul_le_mul_of_nonneg_left (e.small_accept x hp hη (le_of_not_ge hx)) hp
            have hhc := mul_le_mul_of_nonneg_right hhi (div_nonneg hδ hη.le)
            dsimp [C]
            linarith)
      simp only [Pi.add_apply] at hi
      rw [integral_add (indicator_integrable ν hY (p - η) (p - η)) (integrable_const _),
        integral_cutoff ν hY] at hi
      simp only [integral_const, probReal_univ, one_smul] at hi
      have hrev : (p - η) * weakTail ν Y (p - η) = R := by
        dsimp [R, posted, quoteRevenue, shiftPrice]
        rw [max_eq_right hq.1, min_eq_right hq.2]
      change earn ν a p ≤ R + η + C
      change earn ν a p ≤ (p - η) * weakTail ν Y (p - η) + (η + C) at hi
      linarith
    · have hi := integral_mono_ae (e.earn_integrable ν p) (integrable_const ((H + η) * (δ / η)))
        (ae_of_all ν fun x => by
          have hx := hcap x
          have hh := (le_max_right (Y x - p) 0).trans (e.regret x p hp)
          have ha := e.small_accept x hp hη (by linarith)
          have hm := mul_le_mul_of_nonneg_left hx (e.range x p).1
          have hc := mul_le_mul_of_nonneg_left ha hH
          have hd : p * a x p ≤ δ + H * (δ / η) := by nlinarith only [hh, hm, hc]
          have heq : η * (δ / η) = δ := by field_simp
          nlinarith only [hd, heq])
      have hb : earn ν a p ≤ (H + η) * (δ / η) := by simpa [earn] using hi
      change earn ν a p ≤ R + η + (H + η) * (δ / η)
      linarith

theorem Obedience.quote_upper (e : Obedience Y a δ)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hη : 0 < η) {p : ℝ} (hp : 0 ≤ p) :
    earn ν a p ≤ revenueValue H (weakTail ν Y) + η + (H + η) * (δ / η) := by
  have h := e.quote_upper_shift ν hY hcap hH hδ hη hp
  have hr := quoteRevenue_le_value (weakTail_le_one ν Y) (shiftPrice_mem hH η p)
  change posted ν Y (shiftPrice H η p) ≤ revenueValue H (weakTail ν Y) at hr
  linarith

/-- Undercutting any benchmark price by a positive margin secures its
inclusive-tail revenue, up to a uniform error even at atoms. -/
theorem Obedience.undercut_lower (e : Obedience Y a δ)
    (hY : Measurable Y) (hδ : 0 ≤ δ) (hη : 0 < η)
    {q : ℝ} (hq : q ∈ Icc η H) :
    posted ν Y q - η - H * (δ / η) ≤ earn ν a (q - η) := by
  have hp : 0 ≤ q - η := sub_nonneg.mpr hq.1
  let C := η + H * (δ / η)
  have hC : 0 ≤ C := add_nonneg hη.le (mul_nonneg (((hη.le.trans hq.1)).trans hq.2) (div_nonneg hδ hη.le))
  have hi := integral_mono_ae
    ((indicator_integrable ν hY q q).sub (integrable_const C))
    (e.earn_integrable ν (q - η))
    (ae_of_all ν fun x => show indicator {x | q ≤ Y x} (fun _ => q) x - C ≤
      (q - η) * a x (q - η) from by
      by_cases hx : q ≤ Y x
      · rw [indicator_of_mem (show x ∈ {x | q ≤ Y x} from hx)]
        have hh := mul_le_mul_of_nonneg_left (e.large_accept x hp hη (by linarith)) hp
        have hm := mul_le_mul_of_nonneg_right (show q - η ≤ H by linarith [hq.2]) (div_nonneg hδ hη.le)
        dsimp [C]
        nlinarith only [hh, hm]
      · rw [indicator_of_notMem (show x ∉ {x | q ≤ Y x} from hx)]
        linarith [mul_nonneg hp (e.range x (q - η)).1])
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (indicator_integrable ν hY q q) (integrable_const C), integral_cutoff ν hY] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  change q * weakTail ν Y q - C ≤ earn ν a (q - η) at hi
  unfold posted quoteRevenue
  dsimp [C] at hi
  linarith

/-- The reduced silent game with informed buyers, at a fixed matching.
The seller has a single observation. The conditional expected value Y is
its buyers' price-independent forecast. -/
def seller (μ : Measure ℝ) (a : Ω → ℝ → ℝ) : ℝ := ∫ p, earn ν a p ∂μ

structure Equilibrium (Y : Ω → ℝ) (a : Ω → ℝ → ℝ) (μ : Measure ℝ) (δ : ℝ) : Prop where
  obey : Obedience Y a δ
  quotes_nonneg : ∀ᵐ p ∂μ, 0 ≤ p
  revenue_measurable : AEStronglyMeasurable (earn ν a) μ
  deviations : ∀ p, 0 ≤ p → earn ν a p ≤ seller ν μ a + δ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The uniform quote bound implies integrability of realized expected
revenue, not of the price itself. Seller regret then forces the seller's
payoff near the monopoly supremum. -/
theorem Equilibrium.seller_bounds (e : Equilibrium ν Y a μ δ)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hη : 0 < η) :
    revenueValue H (weakTail ν Y) - (η + H * (δ / η) + δ) ≤ seller ν μ a ∧
    seller ν μ a ≤ revenueValue H (weakTail ν Y) + η + (H + η) * (δ / η) := by
  let R := revenueValue H (weakTail ν Y)
  let U := R + η + (H + η) * (δ / η)
  have hn (p : ℝ) (hp : 0 ≤ p) : 0 ≤ earn ν a p :=
    integral_nonneg (fun x => mul_nonneg hp (e.obey.range x p).1)
  have hu : ∀ᵐ p ∂μ, earn ν a p ≤ U :=
    e.quotes_nonneg.mono fun p hp => e.obey.quote_upper ν hY hcap hH hδ hη hp
  have hi : Integrable (earn ν a) μ := by
    apply (integrable_const U).mono' e.revenue_measurable
    filter_upwards [hu, e.quotes_nonneg] with p hpu hp
    rwa [Real.norm_eq_abs, abs_of_nonneg (hn p hp)]
  have hupper := integral_mono_ae hi (integrable_const U) hu
  have hS : 0 ≤ seller ν μ a :=
    integral_nonneg_of_ae (e.quotes_nonneg.mono hn)
  refine ⟨?_, by simpa [seller, U, R] using hupper⟩
  have hlow : R ≤ seller ν μ a + (η + H * (δ / η) + δ) := by
    apply value_le hH
    intro q hq
    by_cases h : η ≤ q
    · have hh := e.obey.undercut_lower ν hY hδ hη (show q ∈ Icc η H from ⟨h, hq.2⟩)
      have hd := e.deviations (q - η) (sub_nonneg.mpr h)
      change q * weakTail ν Y q - η - H * (δ / η) ≤ earn ν a (q - η) at hh
      unfold quoteRevenue
      linarith
    · have hh := mul_le_of_le_one_right hq.1 (weakTail_le_one ν Y q)
      have hd := mul_nonneg hH (div_nonneg hδ hη.le)
      unfold quoteRevenue
      push_neg at h
      linarith
  change R - (η + H * (δ / η) + δ) ≤ seller ν μ a
  linarith

/-- Exact seller extraction of monopoly revenue, regardless of which
optimal price(s) the seller uses or how buyers resolve ties. -/
theorem Equilibrium.seller_exact (e : Equilibrium ν Y a μ 0)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H) :
    seller ν μ a = revenueValue H (weakTail ν Y) := by
  apply le_antisymm
  · by_contra! hh
    have hb := (e.seller_bounds ν hY hcap hH le_rfl
      (η := (seller ν μ a - revenueValue H (weakTail ν Y)) / 2) (by linarith)).2
    simp at hb
    linarith
  · by_contra! hh
    have hb := (e.seller_bounds ν hY hcap hH le_rfl
      (η := (revenueValue H (weakTail ν Y) - seller ν μ a) / 2) (by linarith)).1
    simp at hb
    linarith

/-- A convenient single-parameter error bound for small tolerances. -/
theorem Equilibrium.seller_sqrt (e : Equilibrium ν Y a μ δ)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    (hδ : δ ∈ Icc (0 : ℝ) 1) :
    |seller ν μ a - revenueValue H (weakTail ν Y)| ≤ (H + 2) * Real.sqrt δ := by
  rcases eq_or_lt_of_le hδ.1 with h | h
  · subst δ
    rw [e.seller_exact ν hY hcap hH, sub_self, abs_zero, Real.sqrt_zero, mul_zero]
  · have ht := Real.sqrt_pos.2 h
    have hsq := Real.sq_sqrt h.le
    have h1 : Real.sqrt δ ≤ 1 := by
      nlinarith [Real.sqrt_nonneg δ, hδ.2]
    have hd : δ / Real.sqrt δ = Real.sqrt δ := by
      apply (div_eq_iff (ne_of_gt ht)).2
      nlinarith only [hsq]
    have hb := e.seller_bounds ν hY hcap hH h.le ht
    rw [hd] at hb
    have hh : δ ≤ Real.sqrt δ := by nlinarith only [hsq, mul_le_of_le_one_right ht.le h1]
    apply abs_le.mpr
    constructor <;> nlinarith only [hb.1, hb.2, hh, hsq]

/-- Net buyer utility at any quote differs from the optimized stop-loss
by at most the interim obedience tolerance, even if buyers mix. -/
theorem Obedience.net_close (e : Obedience Y a δ) (x : Ω) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ max (Y x - p) 0 - a x p * (Y x - p) ∧
    max (Y x - p) 0 - a x p * (Y x - p) ≤ δ := by
  refine ⟨?_, by linarith [e.regret x p hp]⟩
  by_cases h : 0 ≤ Y x - p
  · rw [max_eq_left h]
    linarith [mul_le_of_le_one_left h (e.range x p).2]
  · rw [max_eq_right (le_of_not_ge h)]
    linarith [mul_nonpos_of_nonneg_of_nonpos (e.range x p).1 (le_of_not_ge h)]

/-- Buyer surplus at an optimized acceptance decision and at the given
approximate response, conditional on the price. -/
def surplus (Y : Ω → ℝ) (p : ℝ) : ℝ := ∫ x, max (Y x - p) 0 ∂ν
def buyerAt (Y : Ω → ℝ) (a : Ω → ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ x, a x p * (Y x - p) ∂ν

private theorem surplus_integrable (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (p : ℝ) :
    Integrable (fun x => max (Y x - p) 0) ν := by
  apply (integrable_const (max (H - p) 0)).mono'
    (((hY.sub measurable_const).max measurable_const).aestronglyMeasurable)
  exact ae_of_all ν fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_sub_right (hcap x) p) le_rfl

theorem surplus_bounds (hH : 0 ≤ H) (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H)
    {p : ℝ} (hp : 0 ≤ p) : surplus ν Y p ∈ Icc (0 : ℝ) H := by
  refine ⟨integral_nonneg (fun x => le_max_right _ _), ?_⟩
  have hh := integral_mono_ae (surplus_integrable ν hY hcap p) (integrable_const H)
    (ae_of_all ν fun x => max_le (by linarith [hcap x]) hH)
  simpa [surplus] using hh

theorem surplus_lipschitz (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) :
    LipschitzWith 1 (surplus ν Y) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  unfold surplus
  rw [← integral_sub (surplus_integrable ν hY hcap p) (surplus_integrable ν hY hcap q)]
  apply abs_integral_le_integral_abs.trans
  have hi := (surplus_integrable ν hY hcap p).sub (surplus_integrable ν hY hcap q)
  have hh := integral_mono_ae hi.abs (integrable_const |p - q|)
    (ae_of_all ν fun x => by
      change |max (Y x - p) 0 - max (Y x - q) 0| ≤ |p - q|
      have hh := abs_max_sub_max_le_abs (Y x - p) (Y x - q) 0
      have he : Y x - p - (Y x - q) = -(p - q) := by ring
      rwa [he, abs_neg] at hh)
  simpa using hh

/-- Interim buyer regret survives taking conditional expectations. -/
theorem Obedience.buyerAt_close (e : Obedience Y a δ)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) {p : ℝ} (hp : 0 ≤ p) :
    surplus ν Y p - δ ≤ buyerAt ν Y a p ∧ buyerAt ν Y a p ≤ surplus ν Y p := by
  have hb : Integrable (fun x => a x p * (Y x - p)) ν := by
    apply (integrable_const (H + δ)).mono'
      ((e.measurable p).mul (hY.sub measurable_const)).aestronglyMeasurable
    exact ae_of_all ν fun x => by
      rw [Real.norm_eq_abs]
      have hh := e.net_close x hp
      have htop : max (Y x - p) 0 ≤ H := max_le (by linarith [hcap x]) hH
      exact abs_le.mpr ⟨by linarith [hh.2, le_max_right (Y x - p) 0], by linarith [hh.1]⟩
  have hi := surplus_integrable ν hY hcap p
  have hlo := integral_mono_ae (hi.sub (integrable_const δ)) hb
    (ae_of_all ν fun x => by dsimp; linarith [(e.net_close x hp).2])
  have hup := integral_mono_ae hb hi (ae_of_all ν fun x => by linarith [(e.net_close x hp).1])
  simp only [Pi.sub_apply, integral_sub hi (integrable_const δ), integral_const,
    probReal_univ, one_smul] at hlo
  exact ⟨hlo, hup⟩

/-- Inclusive-tail acceptance is an exact best response at every quote,
including at atoms. -/
def tieAccept (Y : Ω → ℝ) (x : Ω) (p : ℝ) : ℝ := if p ≤ Y x then 1 else 0

theorem tieAccept_obedience (hY : Measurable Y) : Obedience Y (tieAccept Y) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have he : (fun x => tieAccept Y x p) = indicator {x | p ≤ Y x} (fun _ => (1 : ℝ)) := by
      funext x
      by_cases h : p ≤ Y x <;> simp [tieAccept, indicator, h]
    rw [he]
    exact measurable_const.indicator (measurableSet_le measurable_const hY)
  · intro x p
    by_cases h : p ≤ Y x <;> simp [tieAccept, h]
  · intro x p hp
    by_cases h : p ≤ Y x
    · simp [tieAccept, h]
    · simp [tieAccept, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

omit [IsProbabilityMeasure ν] in
theorem tieAccept_earn (hY : Measurable Y) (p : ℝ) : earn ν (tieAccept Y) p = posted ν Y p := by
  unfold earn posted quoteRevenue
  have he : (fun x => p * tieAccept Y x p) = indicator {x | p ≤ Y x} (fun _ => p) := by
    funext x
    by_cases h : p ≤ Y x <;> simp [tieAccept, indicator, h]
  rw [he, integral_cutoff ν hY]

theorem posted_measurable (Y : Ω → ℝ) : Measurable (posted ν Y) := by
  have hm : Antitone (weakTail ν Y) := by
    intro p q hpq
    exact measureReal_mono (fun x hx => hpq.trans hx)
  exact measurable_id.mul hm.measurable

theorem posted_le_sup (hH : 0 ≤ H) (hcap : ∀ x, Y x ≤ H) {p : ℝ} (hp : 0 ≤ p) :
    posted ν Y p ≤ revenueValue H (weakTail ν Y) := by
  by_cases h : p ≤ H
  · exact quoteRevenue_le_value (weakTail_le_one ν Y) ⟨hp, h⟩
  · have he : {x | p ≤ Y x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h (le_trans hx (hcap x))
    unfold posted quoteRevenue weakTail
    rw [he]
    simp
    exact value_nonneg hH (weakTail_le_one ν Y)

theorem shiftPrice_measurable (H η : ℝ) : Measurable (shiftPrice H η) :=
  measurable_const.min (measurable_const.max (measurable_id.sub measurable_const))

/-- Expected monopoly revenue loss of the clipped undercut goes to zero
uniformly over all approximate equilibria. This is the concentration
estimate preceding the compact optimal-price payoff argument. -/
theorem Equilibrium.shifted_deficit (e : Equilibrium ν Y a μ δ)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hη : 0 < η) :
    (∫ p, revenueValue H (weakTail ν Y) - posted ν Y (shiftPrice H η p) ∂μ) ≤
      2 * η + (2 * H + η) * (δ / η) + δ := by
  let R := revenueValue H (weakTail ν Y)
  let U := R + η + (H + η) * (δ / η)
  let r := fun p => posted ν Y (shiftPrice H η p)
  let C := η + (H + η) * (δ / η)
  have hr (p : ℝ) : 0 ≤ r p ∧ r p ≤ R :=
    ⟨mul_nonneg (shiftPrice_mem hH η p).1 ENNReal.toReal_nonneg,
      quoteRevenue_le_value (weakTail_le_one ν Y) (shiftPrice_mem hH η p)⟩
  have hri : Integrable r μ := by
    apply (integrable_const R).mono' ((posted_measurable ν Y).comp (shiftPrice_measurable H η)).aestronglyMeasurable
    exact ae_of_all μ fun p => by
      change ‖r p‖ ≤ R
      rw [Real.norm_eq_abs, abs_of_nonneg (hr p).1]
      exact (hr p).2
  have hi : Integrable (earn ν a) μ := by
    apply (integrable_const U).mono' e.revenue_measurable
    filter_upwards [e.quotes_nonneg] with p hp
    have hn : 0 ≤ earn ν a p := integral_nonneg (fun x => mul_nonneg hp (e.obey.range x p).1)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact e.obey.quote_upper ν hY hcap hH hδ hη hp
  have hb := integral_mono_ae hi (hri.add (integrable_const C))
    (e.quotes_nonneg.mono fun p hp => by
      simpa [r, C, Pi.add_apply, add_assoc] using e.obey.quote_upper_shift ν hY hcap hH hδ hη hp)
  simp only [Pi.add_apply, integral_add hri (integrable_const C), integral_const,
    probReal_univ, one_smul] at hb
  have hl := (e.seller_bounds ν hY hcap hH hδ hη).1
  change R - (η + H * (δ / η) + δ) ≤ ∫ p, earn ν a p ∂μ at hl
  change (∫ p, R - r p ∂μ) ≤ _
  rw [integral_sub (integrable_const R) hri]
  simp only [integral_const, probReal_univ, one_smul]
  dsimp [C] at hb
  linarith

/-- Every positive acceptance probability at an exact quote is confined
to the weak acceptance tail, regardless of buyer tie breaking. -/
theorem Obedience.exact_quote_le_posted (e : Obedience Y a 0) (hY : Measurable Y)
    {p : ℝ} (hp : 0 ≤ p) : earn ν a p ≤ posted ν Y p := by
  have hi := integral_mono_ae (e.earn_integrable ν p) (indicator_integrable ν hY p p)
    (ae_of_all ν fun x => show p * a x p ≤ indicator {x | p ≤ Y x} (fun _ => p) x from by
      by_cases hx : p ≤ Y x
      · rw [indicator_of_mem (show x ∈ {x | p ≤ Y x} from hx)]
        exact mul_le_of_le_one_right hp (e.range x p).2
      · rw [indicator_of_notMem (show x ∉ {x | p ≤ Y x} from hx)]
        have ht : 0 < p - Y x := by linarith
        have hh := e.small_accept x hp ht (show Y x ≤ p - (p - Y x) by linarith)
        simp at hh
        exact mul_nonpos_of_nonneg_of_nonpos hp hh)
  rw [integral_cutoff ν hY] at hi
  exact hi

/-- Exact equilibria put almost every realized quote on the monopoly
revenue level set. This conclusion allows an arbitrary mixed quote law. -/
theorem Equilibrium.exact_quotes_optimal (e : Equilibrium ν Y a μ 0)
    (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H) :
    ∀ᵐ p ∂μ, posted ν Y p = revenueValue H (weakTail ν Y) := by
  let R := revenueValue H (weakTail ν Y)
  have hR : 0 ≤ R := value_nonneg hH (weakTail_le_one ν Y)
  have hu : ∀ᵐ p ∂μ, earn ν a p ≤ R :=
    e.quotes_nonneg.mono fun p hp => (e.obey.exact_quote_le_posted ν hY hp).trans
      (posted_le_sup ν hH hcap hp)
  have hi : Integrable (earn ν a) μ := by
    apply (integrable_const R).mono' e.revenue_measurable
    filter_upwards [hu, e.quotes_nonneg] with p hpu hp
    have hn : 0 ≤ earn ν a p := integral_nonneg (fun x => mul_nonneg hp (e.obey.range x p).1)
    rwa [Real.norm_eq_abs, abs_of_nonneg hn]
  have he : (∫ p, earn ν a p ∂μ) = ∫ _ : ℝ, R ∂μ := by
    simpa [seller, R] using e.seller_exact ν hY hcap hH
  have hh := (integral_eq_iff_of_ae_le hi (integrable_const R) hu).mp he
  filter_upwards [hh, e.quotes_nonneg] with p hpp hp
  have hlo := e.obey.exact_quote_le_posted ν hY hp
  rw [show earn ν a p = R from hpp] at hlo
  exact le_antisymm (posted_le_sup ν hH hcap hp) hlo

open Filter Topology

/-- Left continuity of the inclusive tail, with no atomlessness assumption. -/
theorem weakTail_left_seq (hY : Measurable Y) (p : ℝ) :
    Tendsto (fun n : ℕ => weakTail ν Y (p - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (weakTail ν Y p)) := by
  let C (n : ℕ) := {x | p - 1 / ((n : ℝ) + 1) ≤ Y x}
  have hc : Antitone C := by
    intro n m hnm x hx
    have hh : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    exact (show p - 1 / ((n : ℝ) + 1) ≤ p - 1 / ((m : ℝ) + 1) by linarith).trans hx
  have he : (⋂ n, C n) = {x | p ≤ Y x} := by
    ext x
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      by_contra! hn
      obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.mpr hn)
      have hnn : p - 1 / ((n : ℝ) + 1) ≤ Y x := h n
      linarith
    · intro h n
      change p - 1 / ((n : ℝ) + 1) ≤ Y x
      linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  have ht : Tendsto (ν ∘ C) atTop (𝓝 (ν (⋂ n, C n))) :=
    tendsto_measure_iInter_atTop
      (fun n => (measurableSet_le measurable_const hY).nullMeasurableSet)
      hc ⟨0, measure_ne_top _ _⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- The monopoly objective is upper semicontinuous on nonnegative prices. -/
theorem posted_usc (hY : Measurable Y) (H : ℝ) :
    UpperSemicontinuousOn (posted ν Y) (Icc 0 H) := by
  intro p hp b hb
  have hlim : Tendsto (fun n : ℕ => (p + 1 / ((n : ℝ) + 1)) *
      weakTail ν Y (p - 1 / ((n : ℝ) + 1))) atTop (𝓝 (posted ν Y p)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [posted, quoteRevenue] using h.mul (weakTail_left_seq ν hY p)
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds hb)).exists
  let d : ℝ := 1 / ((n : ℝ) + 1)
  have hd : 0 < d := by positivity
  have hb' : (p + d) * weakTail ν Y (p - d) < b := hn
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (show p < p + d by linarith)),
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds (show p - d < p by linarith)),
    self_mem_nhdsWithin] with q hq1 hq2 hq3
  have htail : weakTail ν Y q ≤ weakTail ν Y (p - d) :=
    measureReal_mono (fun x hx => hq2.le.trans hx)
  have hn0 : 0 ≤ weakTail ν Y q := ENNReal.toReal_nonneg
  have hmul : q * weakTail ν Y q ≤ (p + d) * weakTail ν Y (p - d) :=
    (mul_le_mul_of_nonneg_right hq1.le hn0).trans
      (mul_le_mul_of_nonneg_left htail (by linarith [hp.1]))
  exact hmul.trans_lt hb'

/-- A bounded buyer forecast always has an attaining nonnegative monopoly
price, with the inclusive demand convention (atoms allowed). -/
theorem monopoly_attained (hY : Measurable Y) (hH : 0 ≤ H) :
    ∃ p ∈ Icc (0 : ℝ) H, posted ν Y p = revenueValue H (weakTail ν Y) := by
  obtain ⟨p, hp, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (Icc (0 : ℝ) H).Nonempty from ⟨0, le_rfl, hH⟩) isCompact_Icc (posted_usc ν hY H)
  refine ⟨p, hp, le_antisymm (quoteRevenue_le_value (weakTail_le_one ν Y) hp) ?_⟩
  apply value_le hH
  intro q hq
  exact hm hq

/-- For a fixed matching, compactness of the monopoly-price problem
turns a revenue deficit into buyer-surplus error. The endpoints L and U
may be any bounds on surplus at *all* attaining monopoly prices. -/
theorem surplus_gap (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    {L U ε : ℝ} (hL : L ≤ H) (hU : 0 ≤ U) (hε : 0 < ε)
    (hopt : ∀ p ∈ Icc (0 : ℝ) H, posted ν Y p = revenueValue H (weakTail ν Y) →
      L ≤ surplus ν Y p ∧ surplus ν Y p ≤ U) :
    ∃ C ≥ 0, ∀ p ∈ Icc (0 : ℝ) H,
      L - ε - C * (revenueValue H (weakTail ν Y) - posted ν Y p) ≤ surplus ν Y p ∧
      surplus ν Y p ≤ U + ε + C * (revenueValue H (weakTail ν Y) - posted ν Y p) := by
  let R := revenueValue H (weakTail ν Y)
  let A := Icc (0 : ℝ) H ∩ ({p | surplus ν Y p ≤ L - ε} ∪ {p | U + ε ≤ surplus ν Y p})
  have hcont := (surplus_lipschitz ν hY hcap).continuous
  have hcompact : IsCompact A :=
    isCompact_Icc.inter_right ((isClosed_le hcont continuous_const).union (isClosed_le continuous_const hcont))
  have hR (p : ℝ) (hp : p ∈ Icc (0 : ℝ) H) : posted ν Y p ≤ R :=
    quoteRevenue_le_value (weakTail_le_one ν Y) hp
  have hno (p : ℝ) (hp : p ∈ A) : posted ν Y p < R := by
    refine lt_of_le_of_ne (hR p hp.1) ?_
    intro hh
    have h := hopt p hp.1 hh
    rcases hp.2 with h' | h'
    · change surplus ν Y p ≤ L - ε at h'
      linarith [h.1]
    · change U + ε ≤ surplus ν Y p at h'
      linarith [h.2]
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ p ∈ A, posted ν Y p ≤ R - g := by
    by_cases ha : A.Nonempty
    · have husc : UpperSemicontinuousOn (posted ν Y) A :=
        (posted_usc ν hY H).mono inter_subset_left
      obtain ⟨q, hq, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn ha hcompact husc
      refine ⟨R - posted ν Y q, sub_pos.mpr (hno q hq), ?_⟩
      intro p hp
      have hm' : posted ν Y p ≤ posted ν Y q := hm hp
      linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro p hp
      exact (ha ⟨p, hp⟩).elim
  refine ⟨H / g, div_nonneg hH hg.le, ?_⟩
  intro p hp
  have hd : 0 ≤ R - posted ν Y p := sub_nonneg.mpr (hR p hp)
  have hc : 0 ≤ (H / g) * (R - posted ν Y p) := mul_nonneg (div_nonneg hH hg.le) hd
  have hb := surplus_bounds ν hH hY hcap hp.1
  by_cases ha : p ∈ A
  · have hh := mul_le_mul_of_nonneg_left (show g ≤ R - posted ν Y p by linarith [hgap p ha])
      (div_nonneg hH hg.le)
    have he : H / g * g = H := by field_simp
    rw [he] at hh
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · have hn : ¬(surplus ν Y p ≤ L - ε ∨ U + ε ≤ surplus ν Y p) :=
      fun h => ha ⟨hp, h⟩
    push_neg at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

/-- Replacing a possibly very large quote by its clipped undercut changes
optimized buyer surplus by no more than the undercut size. -/
theorem surplus_shift_close (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H)
    (hH : 0 ≤ H) (hη : 0 ≤ η) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ surplus ν Y (shiftPrice H η p) - surplus ν Y p ∧
    surplus ν Y (shiftPrice H η p) - surplus ν Y p ≤ η := by
  have hs : shiftPrice H η p ≤ p :=
    (min_le_right _ _).trans (max_le hp (by linarith))
  have hl := integral_mono_ae (surplus_integrable ν hY hcap p)
    (surplus_integrable ν hY hcap (shiftPrice H η p))
    (ae_of_all ν fun x => max_le_max (by linarith) le_rfl)
  refine ⟨sub_nonneg.mpr hl, ?_⟩
  by_cases hh : p - η ≤ H
  · have he : shiftPrice H η p = max 0 (p - η) := by
      unfold shiftPrice
      exact min_eq_right (max_le hH hh)
    have hd : |shiftPrice H η p - p| ≤ η := by
      rw [abs_of_nonpos (sub_nonpos.mpr hs), he]
      linarith [le_max_right (0 : ℝ) (p - η)]
    have h := (lipschitzWith_iff_dist_le_mul.mp (surplus_lipschitz ν hY hcap))
      (shiftPrice H η p) p
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact (le_abs_self _).trans (h.trans hd)
  · have he : shiftPrice H η p = H := by
      unfold shiftPrice
      apply min_eq_left
      exact (le_of_not_ge hh).trans (le_max_right _ _)
    have hzero (q : ℝ) (hq : H ≤ q) : surplus ν Y q = 0 := by
      unfold surplus
      have h : (fun x => max (Y x - q) 0) = fun _ => 0 := by
        funext x
        exact max_eq_right (by linarith [hcap x])
      rw [h, integral_zero]
    rw [he, hzero H le_rfl, hzero p (by linarith), sub_zero]
    exact hη

/-- Buyer payoff bound for arbitrary mixed prices, with the expected
conditional buyer payoff measurable. The coefficient C is chosen from
the fixed matching and the desired slack, not from the equilibrium. -/
theorem Equilibrium.buyer_bounds (hY : Measurable Y) (hcap : ∀ x, Y x ≤ H) (hH : 0 ≤ H)
    {L U ε : ℝ} (hL : L ≤ H) (hU : 0 ≤ U) (hε : 0 < ε)
    (hopt : ∀ p ∈ Icc (0 : ℝ) H, posted ν Y p = revenueValue H (weakTail ν Y) →
      L ≤ surplus ν Y p ∧ surplus ν Y p ≤ U) :
    ∃ C ≥ 0, ∀ {a : Ω → ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ η : ℝ},
      Equilibrium ν Y a μ δ → AEStronglyMeasurable (buyerAt ν Y a) μ →
      0 ≤ δ → 0 < η →
      L - ε - C * (2 * η + (2 * H + η) * (δ / η) + δ) - η - δ ≤
        (∫ p, buyerAt ν Y a p ∂μ) ∧
      (∫ p, buyerAt ν Y a p ∂μ) ≤ U + ε + C * (2 * η + (2 * H + η) * (δ / η) + δ) := by
  obtain ⟨C, hC, hg⟩ := surplus_gap ν hY hcap hH hL hU hε hopt
  refine ⟨C, hC, ?_⟩
  intro a μ inst δ η e hm hδ hη
  let R := revenueValue H (weakTail ν Y)
  let d := fun p => R - posted ν Y (shiftPrice H η p)
  let E := 2 * η + (2 * H + η) * (δ / η) + δ
  have hd (p : ℝ) : 0 ≤ d p ∧ d p ≤ R := by
    have hh := quoteRevenue_le_value (weakTail_le_one ν Y) (shiftPrice_mem hH η p)
    have hn : 0 ≤ posted ν Y (shiftPrice H η p) :=
      mul_nonneg (shiftPrice_mem hH η p).1 ENNReal.toReal_nonneg
    exact ⟨sub_nonneg.mpr hh, by dsimp [d]; linarith⟩
  have hdi : Integrable d μ := by
    refine (integrable_const R).mono' ?_ (ae_of_all μ fun p => ?_)
    · exact (measurable_const.sub ((posted_measurable ν Y).comp
        (shiftPrice_measurable H η))).aestronglyMeasurable
    · change ‖d p‖ ≤ R
      rw [Real.norm_eq_abs, abs_of_nonneg (hd p).1]
      exact (hd p).2
  have hbi : Integrable (buyerAt ν Y a) μ := by
    apply (integrable_const (H + δ)).mono' hm
    filter_upwards [e.quotes_nonneg] with p hp
    rw [Real.norm_eq_abs]
    have hh := e.obey.buyerAt_close ν hY hcap hH hδ hp
    have hs := surplus_bounds ν hH hY hcap hp
    exact abs_le.mpr ⟨by linarith [hh.1, hs.1], by linarith [hh.2, hs.2]⟩
  have hde : ∫ p, d p ∂μ ≤ E := e.shifted_deficit ν hY hcap hH hδ hη
  have hmul := mul_le_mul_of_nonneg_left hde hC
  have hp (p : ℝ) (hp : 0 ≤ p) :
      L - ε - η - δ - C * d p ≤ buyerAt ν Y a p ∧
      buyerAt ν Y a p ≤ U + ε + C * d p := by
    have hg' := hg (shiftPrice H η p) (shiftPrice_mem hH η p)
    have hc := surplus_shift_close ν hY hcap hH hη.le hp
    have hb := e.obey.buyerAt_close ν hY hcap hH hδ hp
    change L - ε - C * d p ≤ surplus ν Y (shiftPrice H η p) ∧
      surplus ν Y (shiftPrice H η p) ≤ U + ε + C * d p at hg'
    exact ⟨by linarith [hg'.1, hc.2, hb.1], by linarith [hg'.2, hc.1, hb.2]⟩
  have hlo := integral_mono_ae ((integrable_const (L - ε - η - δ)).sub (hdi.const_mul C)) hbi
    (e.quotes_nonneg.mono fun p h => (hp p h).1)
  have hup := integral_mono_ae hbi ((integrable_const (U + ε)).add (hdi.const_mul C))
    (e.quotes_nonneg.mono fun p h => (hp p h).2)
  simp only [Pi.sub_apply, integral_sub (integrable_const (L - ε - η - δ)) (hdi.const_mul C),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hlo
  simp only [Pi.add_apply, integral_add (integrable_const (U + ε)) (hdi.const_mul C),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hup
  change L - ε - C * E - η - δ ≤ _ ∧ _ ≤ U + ε + C * E
  exact ⟨by linarith, by linarith⟩

/-- Every attaining monopoly price supports an exact pure-price equilibrium
in the reduced silent game. Attainment is not assumed elsewhere. -/
theorem monopoly_exact_exists (hY : Measurable Y) (hH : 0 ≤ H) (hcap : ∀ x, Y x ≤ H)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) H) (hopt : posted ν Y p = revenueValue H (weakTail ν Y)) :
    Equilibrium ν Y (tieAccept Y) (Measure.dirac p) 0 := by
  have he : earn ν (tieAccept Y) = posted ν Y :=
    funext (tieAccept_earn ν hY)
  have hm : Measurable (earn ν (tieAccept Y)) := he.symm ▸ posted_measurable ν Y
  refine ⟨tieAccept_obedience hY, ?_, hm.aestronglyMeasurable, ?_⟩
  · simpa only [ae_dirac_eq] using hp.1
  · intro q hq
    unfold seller
    rw [integral_dirac]
    rw [he, hopt, add_zero]
    exact posted_le_sup ν hH hcap hq

/-- The reduced silent game has an exact pure-price equilibrium for every
bounded forecast on every probability space. -/
theorem exact_exists (hY : Measurable Y) (hH : 0 ≤ H) (hcap : ∀ x, Y x ≤ H) :
    ∃ p ∈ Icc (0 : ℝ) H, Equilibrium ν Y (tieAccept Y) (Measure.dirac p) 0 := by
  obtain ⟨p, hp, hopt⟩ := monopoly_attained ν hY hH
  exact ⟨p, hp, monopoly_exact_exists ν hY hH hcap hp hopt⟩

end
end ResearchNotes.DistributivePower.SilentBuyerPricing
