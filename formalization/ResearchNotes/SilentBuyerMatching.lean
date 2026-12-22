import ResearchNotes.SilentBuyerRegion
import ResearchNotes.SilentSellerIdentification
import Mathlib.MeasureTheory.Integral.Prod

/-! # Only buyers informed: bridge to the matching game

The first coordinate is the informed buyer's type. The sole seller
observation makes the quote independent of the realized match. Payoffs
are expectations over the match and then the common quote distribution.
Null buyer rows can be repaired without changing any quote's revenues.
-/
open MeasureTheory Set
open ResearchNotes.Pricing
namespace ResearchNotes.DistributivePower.SilentBuyerPricing

noncomputable section

variable {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]
variable (ν : Measure Q) [IsProbabilityMeasure ν]
variable (π : Measure (Q × V)) [IsProbabilityMeasure π]
variable (Z : Q × V → ℝ) (Y : Q → ℝ)

def matchEarn (a : Q → ℝ → ℝ) (p : ℝ) := ∫ x, p * a x.1 p ∂π
def matchBuyer (a : Q → ℝ → ℝ) (p : ℝ) := ∫ x, a x.1 p * (Z x - p) ∂π

/-- Bayes in bounded measurable test-function form, with independent
price draws and a single seller observation. -/
def buyerBayes (μ : Measure ℝ) (m : Q → ℝ → ℝ) : Prop :=
  ∀ f : Q → ℝ → ℝ, Measurable (Function.uncurry f) →
    (∃ C : ℝ, ∀ q p, |f q p| ≤ C) →
    (∫ p, ∫ q, f q p * m q p ∂ν ∂μ) = ∫ p, ∫ x, f x.1 p * Z x ∂π ∂μ

structure MatchedEquilibrium (a m : Q → ℝ → ℝ) (μ : Measure ℝ) (δ : ℝ) : Prop where
  nonnegative : ∀ᵐ p ∂μ, 0 ≤ p
  measurable_accept : Measurable (Function.uncurry a)
  measurable_beliefs : Measurable (Function.uncurry m)
  range : ∀ q p, a q p ∈ Icc (0 : ℝ) 1
  E1 : ∀ᵐ q ∂ν, ∀ p, 0 ≤ p → max (m q p - p) 0 ≤ a q p * (m q p - p) + δ
  E2 : ∀ p, 0 ≤ p → matchEarn π a p ≤ (∫ r, matchEarn π a r ∂μ) + δ
  E3 : buyerBayes ν π Z μ m
  E4 : ∀ᵐ q ∂ν, ∀ p, 0 ≤ p → m q p ∈ Icc (Y q) (Y q)

def matchedPayoffs (δ : ℝ) : Set Payoff :=
  {z | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    ∃ a m : Q → ℝ → ℝ, MatchedEquilibrium ν π Z Y a m μ δ ∧
      z = (∫ xp : (Q × V) × ℝ, a xp.1.1 xp.2 * (Z xp.1 - xp.2) ∂(π.prod μ),
        ∫ xp : (Q × V) × ℝ, xp.2 * a xp.1.1 xp.2 ∂(π.prod μ))}

variable {ν π Z Y} {H δ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure π] in
private theorem fare_eq {a : Q → ℝ → ℝ} (ha : Measurable (Function.uncurry a))
    (hν : π.map Prod.fst = ν) (p : ℝ) : matchEarn π a p = earn ν a p := by
  unfold matchEarn earn
  rw [← hν]
  exact (integral_map (f := fun q => p * a q p) measurable_fst.aemeasurable
    (measurable_const.mul (ha.comp measurable_prodMk_right)).aestronglyMeasurable).symm

private theorem matchBuyer_eq {a : Q → ℝ → ℝ}
    (hν : π.map Prod.fst = ν) (hZ : Measurable Z) (hZb : ∀ x, Z x ∈ Icc 0 H)
    (hY : Measurable Y) (hYb : ∀ q, Y q ∈ Icc 0 H)
    (hc : ∀ f : Q → ℝ, Measurable f →
      (∫ x, f x.1 * Z x ∂π) = ∫ q, f q * Y q ∂ν)
    (ha : Measurable (Function.uncurry a)) (hr : ∀ q p, a q p ∈ Icc 0 1)
    (p : ℝ) : matchBuyer π Z a p = buyerAt ν Y a p := by
  have hap : Measurable (fun q => a q p) := ha.comp measurable_prodMk_right
  have hi : Integrable (fun q => a q p) ν :=
    (integrable_const (1 : ℝ)).mono' hap.aestronglyMeasurable
      (ae_of_all ν fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hr q p).1]; exact (hr q p).2)
  have hij : Integrable (fun x : Q × V => a x.1 p) π := by
    rw [← hν] at hi
    exact hi.comp_measurable measurable_fst
  have hI : Integrable (fun x : Q × V => a x.1 p * Z x) π := by
    apply (integrable_const H).mono' ((hap.comp measurable_fst).mul hZ).aestronglyMeasurable
    exact ae_of_all π fun x => by
      change ‖a x.1 p * Z x‖ ≤ H
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr x.1 p).1, abs_of_nonneg (hZb x).1]
      exact (mul_le_of_le_one_left (hZb x).1 (hr x.1 p).2).trans (hZb x).2
  have hJ : Integrable (fun q => a q p * Y q) ν := by
    apply (integrable_const H).mono' (hap.mul hY).aestronglyMeasurable
    exact ae_of_all ν fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr q p).1, abs_of_nonneg (hYb q).1]
      exact (mul_le_of_le_one_left (hYb q).1 (hr q p).2).trans (hYb q).2
  unfold matchBuyer buyerAt
  simp only [mul_sub]
  rw [integral_sub hI (hij.mul_const p), integral_sub hJ (hi.mul_const p), hc _ hap]
  have hh := fare_eq (π := π) (ν := ν) ha hν p
  unfold matchEarn earn at hh
  simp only [mul_comm p] at hh
  rw [hh]

private theorem tieAccept_joint (hY : Measurable Y) : Measurable (Function.uncurry (tieAccept Y)) := by
  have he : Function.uncurry (tieAccept Y) =
      indicator {x : Q × ℝ | x.2 ≤ Y x.1} (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x.2 ≤ Y x.1 <;> simp [Function.uncurry, tieAccept, indicator, hx]
  rw [he]
  exact measurable_const.indicator (measurableSet_le measurable_snd (hY.comp measurable_fst))

omit [IsProbabilityMeasure ν] in
/-- Expectations over the realized match and independent quote draw
are genuine product-law integrals. E1 and E4 bound the actual accepted
payment almost surely, so no finite mean-price assumption is necessary. -/
theorem matched_product_payoffs {a m : Q → ℝ → ℝ}
    (e : MatchedEquilibrium ν π Z Y a m μ δ) (_hδ : 0 ≤ δ)
    (hν : π.map Prod.fst = ν) (hZ : Measurable Z) (hZb : ∀ x, Z x ∈ Icc 0 H)
    (_hH : 0 ≤ H) (hYb : ∀ q, Y q ∈ Icc 0 H) :
    (∫ xp : (Q × V) × ℝ, a xp.1.1 xp.2 * (Z xp.1 - xp.2) ∂(π.prod μ)) =
      ∫ p, matchBuyer π Z a p ∂μ ∧
    (∫ xp : (Q × V) × ℝ, xp.2 * a xp.1.1 xp.2 ∂(π.prod μ)) =
      ∫ p, matchEarn π a p ∂μ := by
  let pay := fun xp : (Q × V) × ℝ => xp.2 * a xp.1.1 xp.2
  let val := fun xp : (Q × V) × ℝ => a xp.1.1 xp.2 * Z xp.1
  have ha : Measurable (fun xp : (Q × V) × ℝ => a xp.1.1 xp.2) :=
    e.measurable_accept.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hpaym : Measurable pay := measurable_snd.mul ha
  have hvalm : Measurable val := ha.mul (hZ.comp measurable_fst)
  have hgood : ∀ᵐ q ∂ν, ∀ p, 0 ≤ p → ‖p * a q p‖ ≤ H + δ := by
    filter_upwards [e.E1,e.E4] with q h1 h4 p hp
    have hm := h4 p hp
    have hm' : m q p = Y q := le_antisymm hm.2 hm.1
    have h := (le_max_right (m q p - p) 0).trans (h1 p hp)
    rw [hm'] at h
    have hA := e.range q p
    have hB := (mul_le_of_le_one_left (hYb q).1 hA.2).trans (hYb q).2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hA.1)]
    nlinarith only [h,hB]
  rw [← hν] at hgood
  have hgood' := ae_of_ae_map measurable_fst.aemeasurable hgood
  have hpayI : Integrable pay (π.prod μ) := by
    apply (integrable_const (H + δ)).mono' hpaym.aestronglyMeasurable
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hpaym.norm measurable_const)]
    exact hgood'.mono fun x hx => e.nonnegative.mono fun p hp => hx p hp
  have hvalI : Integrable val (π.prod μ) := by
    apply (integrable_const H).mono' hvalm.aestronglyMeasurable
    exact ae_of_all _ fun xp => by
      change ‖a xp.1.1 xp.2 * Z xp.1‖ ≤ H
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (e.range xp.1.1 xp.2).1,
        abs_of_nonneg (hZb xp.1).1]
      exact (mul_le_of_le_one_left (hZb xp.1).1 (e.range xp.1.1 xp.2).2).trans (hZb xp.1).2
  have he : (fun xp : (Q × V) × ℝ => a xp.1.1 xp.2 * (Z xp.1 - xp.2)) = val - pay := by
    funext xp
    dsimp [val,pay]
    ring
  refine ⟨?_, integral_prod_symm pay hpayI⟩
  rw [he, integral_prod_symm _ (hvalI.sub hpayI)]
  unfold matchBuyer
  congr 1
  funext p
  congr 1
  funext x
  simp [val,pay,mul_sub,mul_comm]

omit [IsProbabilityMeasure μ] in
/-- Every measurable full profile reduces to the pricing game, via a
common null-row repair of E1/E4 (all prices share the same null set).
Price deviations and actual buyer payoffs are unchanged. -/
theorem matched_subset {a m : Q → ℝ → ℝ}
    (e : MatchedEquilibrium ν π Z Y a m μ δ) (hδ : 0 ≤ δ)
    (hν : π.map Prod.fst = ν) (hZ : Measurable Z) (hZb : ∀ x, Z x ∈ Icc 0 H)
    (hY : Measurable Y) (hYb : ∀ q, Y q ∈ Icc 0 H)
    (hc : ∀ f : Q → ℝ, Measurable f →
      (∫ x, f x.1 * Z x ∂π) = ∫ q, f q * Y q ∂ν) :
    ∃ b : Q → ℝ → ℝ, Equilibrium ν Y b μ δ ∧
      AEStronglyMeasurable (buyerAt ν Y b) μ ∧
      (∫ p, matchBuyer π Z a p ∂μ) = ∫ p, buyerAt ν Y b p ∂μ ∧
      (∫ p, matchEarn π a p ∂μ) = seller ν μ b := by
  classical
  have good : ∀ᵐ q ∂ν, ∀ p, 0 ≤ p → max (Y q - p) 0 ≤ a q p * (Y q - p) + δ := by
    filter_upwards [e.E1,e.E4] with q h1 h4 p hp
    have hh := h4 p hp
    have he : m q p = Y q := le_antisymm hh.2 hh.1
    simpa [he] using h1 p hp
  obtain ⟨N,hN,hmN,hnN⟩ := exists_measurable_superset_of_null (ae_iff.mp good)
  let b q p := if q ∈ N then tieAccept Y q p else a q p
  have htid := tieAccept_joint hY
  have hbm : Measurable (Function.uncurry b) :=
    Measurable.ite (hmN.preimage measurable_fst) htid e.measurable_accept
  have hbr (q p) : b q p ∈ Icc (0 : ℝ) 1 := by
    by_cases h : q ∈ N
    · simpa [b,h] using (tieAccept_obedience hY).range q p
    · simpa [b,h] using e.range q p
  have hb : Obedience Y b δ := by
    refine ⟨fun p => hbm.comp measurable_prodMk_right, hbr, ?_⟩
    intro q p hp
    by_cases h : q ∈ N
    · have hh := (tieAccept_obedience hY).regret q p hp
      dsimp [b]
      rw [if_pos h]
      linarith
    · have hg : ∀ p, 0 ≤ p → max (Y q - p) 0 ≤ a q p * (Y q - p) + δ := by
        by_contra hbad
        exact h (hN hbad)
      simpa [b,h] using hg p hp
  have hag : ∀ᵐ q ∂ν, ∀ p, a q p = b q p := by
    have hh : ∀ᵐ q ∂ν, q ∉ N := by rw [ae_iff]; simpa using hnN
    exact hh.mono fun q h p => by simp [b,h]
  have hearn (p : ℝ) : matchEarn π a p = earn ν b p := by
    rw [fare_eq e.measurable_accept hν]
    exact integral_congr_ae (hag.mono fun q h => by simp only [h p])
  have hbuy (p : ℝ) : matchBuyer π Z a p = buyerAt ν Y b p := by
    rw [matchBuyer_eq hν hZ hZb hY hYb hc e.measurable_accept e.range]
    exact integral_congr_ae (hag.mono fun q h => by simp only [h p])
  have hEarnM : Measurable (earn ν b) :=
    ((measurable_snd.mul hbm).stronglyMeasurable.integral_prod_left').measurable
  have hBuyM : Measurable (buyerAt ν Y b) :=
    ((hbm.mul ((hY.comp measurable_fst).sub measurable_snd)).stronglyMeasurable.integral_prod_left').measurable
  have hh : (∫ p, matchEarn π a p ∂μ) = seller ν μ b := integral_congr_ae (ae_of_all _ hearn)
  refine ⟨b,⟨hb,e.nonnegative,hEarnM.aestronglyMeasurable,?_⟩,hBuyM.aestronglyMeasurable,
    integral_congr_ae (ae_of_all _ hbuy),hh⟩
  intro p hp
  simpa only [hearn p, hh] using e.E2 p hp

/-- Every monopoly price has a full exact profile, with the conditional
mean as the belief at every price and tie acceptance at every type. -/
theorem matched_monopoly_witness (hν : π.map Prod.fst = ν) (hZ : Measurable Z)
    (hZb : ∀ x, Z x ∈ Icc 0 H) (hH : 0 ≤ H)
    (hY : Measurable Y) (hYb : ∀ q, Y q ∈ Icc 0 H)
    (hc : ∀ f : Q → ℝ, Measurable f →
      (∫ x, f x.1 * Z x ∂π) = ∫ q, f q * Y q ∂ν)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) H)
    (hopt : posted ν Y p = revenueValue H (weakTail ν Y)) :
    (surplus ν Y p, revenueValue H (weakTail ν Y)) ∈ matchedPayoffs ν π Z Y 0 := by
  let a := tieAccept Y
  let m := fun q : Q => fun _ : ℝ => Y q
  let μ := Measure.dirac p
  have e := monopoly_exact_exists ν hY hH (fun q => (hYb q).2) hp hopt
  have ha := tieAccept_joint hY
  have hr := (tieAccept_obedience hY).range
  have hearn (q : ℝ) : matchEarn π a q = earn ν a q := fare_eq ha hν q
  have hS : (∫ q, matchEarn π a q ∂μ) = seller ν μ a :=
    integral_congr_ae (ae_of_all _ hearn)
  have hB (q : ℝ) : matchBuyer π Z a q = surplus ν Y q := by
    rw [matchBuyer_eq hν hZ hZb hY hYb hc ha hr]
    unfold buyerAt surplus
    apply integral_congr_ae
    exact ae_of_all ν fun x => by
      dsimp [a]
      by_cases hx : q ≤ Y x
      · simp [tieAccept,hx]
      · simp [tieAccept,hx,max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
  refine ⟨μ,inferInstance,a,m,⟨e.quotes_nonneg,ha,hY.comp measurable_fst,hr,?_,?_,?_,?_⟩,?_⟩
  · exact ae_of_all ν (tieAccept_obedience hY).regret
  · intro q hq
    rw [hearn,hS]
    exact e.deviations q hq
  · intro f hf _
    exact integral_congr_ae (ae_of_all μ fun q => (hc _ (hf.comp measurable_prodMk_right)).symm)
  · exact ae_of_all ν fun _ _ _ => ⟨le_rfl,le_rfl⟩
  · have hfull : MatchedEquilibrium ν π Z Y a m μ 0 := by
      refine ⟨e.quotes_nonneg,ha,hY.comp measurable_fst,hr,ae_of_all ν (tieAccept_obedience hY).regret,?_,?_,?_⟩
      · intro q hq; rw [hearn,hS]; exact e.deviations q hq
      · intro f hf _; exact integral_congr_ae (ae_of_all μ fun q => (hc _ (hf.comp measurable_prodMk_right)).symm)
      · exact ae_of_all ν fun _ _ _ => ⟨le_rfl,le_rfl⟩
    have hprod := matched_product_payoffs hfull le_rfl hν hZ hZb hH hYb
    rw [hprod.1,hprod.2]
    have hB' : (∫ q, matchBuyer π Z a q ∂μ) = surplus ν Y p := by
      rw [integral_congr_ae (ae_of_all μ hB), integral_dirac]
    rw [hB', hS, e.seller_exact ν hY (fun q => (hYb q).2) hH]

section Matching
variable {B S : Type*} [MetricSpace B] [MetricSpace S] [CompactSpace B] [CompactSpace S]
  [MeasurableSpace B] [MeasurableSpace S] [BorelSpace B] [BorelSpace S]
  [BorelSpace (B × S)]
variable (F : ProbabilityMeasure B) (G : ProbabilityMeasure S)
local notation "P" => SilentUninformed.marginalFiber F G

/-- Bounded measurable version of the buyer's conditional forecast,
identified by all measurable test functions of buyer type. -/
def matchingForecast (Z : C(B × S, ℝ)) {H : ℝ} (hH : 0 ≤ H)
    (hZ : ∀ x, Z x ∈ Icc 0 H) : P → B → ℝ :=
  fun i b => min H (max 0 ((SilentSellerInformed.SellerForecast.ofMatching F G Z hH hZ).mean i b))

omit [BorelSpace (B × S)] in
theorem forecast_measurable (Z : C(B × S, ℝ)) (hH : 0 ≤ H)
    (hZ : ∀ x, Z x ∈ Icc 0 H) (i : P) :
    Measurable (matchingForecast F G Z hH hZ i) :=
  measurable_const.min (measurable_const.max
    ((SilentSellerInformed.SellerForecast.ofMatching F G Z hH hZ).measurable_mean i))

omit [BorelSpace (B × S)] in
theorem forecast_bounded (Z : C(B × S, ℝ)) (hH : 0 ≤ H)
    (hZ : ∀ x, Z x ∈ Icc 0 H) (i : P) (b : B) :
    matchingForecast F G Z hH hZ i b ∈ Icc 0 H :=
  ⟨le_min hH (le_max_left _ _), min_le_left _ _⟩

omit [BorelSpace (B × S)] in
theorem forecast_condition (Z : C(B × S, ℝ)) (hH : 0 ≤ H)
    (hZ : ∀ x, Z x ∈ Icc 0 H) (i : P) (f : B → ℝ) (hf : Measurable f) :
    (∫ x, f x.1 * Z x ∂i.val.val) = ∫ b, f b * matchingForecast F G Z hH hZ i b ∂(F : Measure B) := by
  let s := SilentSellerInformed.SellerForecast.ofMatching F G Z hH hZ
  rw [s.condition i f hf]
  apply integral_congr_ae
  filter_upwards [s.nonneg_mean i, s.bounded_mean i] with b hn hb
  change f b * s.mean i b = f b * min H (max 0 (s.mean i b))
  change (0 : ℝ) ≤ s.mean i b at hn
  rw [max_eq_right hn, min_eq_right hb]

omit [BorelSpace (B × S)] in
/-- Theorem 3(c) for the public manuscript: the full silent matching game
with only buyers informed implements exactly the monopoly-price region.
The first matching coordinate is buyer taste; swapping coordinates gives
the conventional quality/taste order. -/
theorem theorem3c_silent_matching_bounded (Z : C(B × S, ℝ)) {H : ℝ}
    (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc 0 H) :
    {z | robustlyImplements
      (fun i : P => matchedPayoffs (F : Measure B) i.val.val Z
        (matchingForecast F G Z hH hZ i)) z} =
      ⋂ ε > 0, closure (monopolyOutcomes (F : Measure B)
        (matchingForecast F G Z hH hZ) H ε) := by
  let Y := matchingForecast F G Z hH hZ
  have hYm : ∀ i, Measurable (Y i) := forecast_measurable F G Z hH hZ
  have hYb : ∀ i b, Y i b ∈ Icc 0 H := forecast_bounded F G Z hH hZ
  have hc := forecast_condition F G Z hH hZ
  have hm (i : P) : i.val.val.map Prod.fst = (F : Measure B) :=
    ((SilentUninformed.fiber_mem_iff F G i.val).mp i.property).1
  apply theorem3c_of_payoff_transfer
  · intro i δ hδ z hz
    obtain ⟨μ,hμ,a,m,e,rfl⟩ := hz
    letI : IsProbabilityMeasure μ := hμ
    letI : IsProbabilityMeasure i.val.val := i.val.property
    obtain ⟨b,eb,hmb,hb,hs⟩ := matched_subset e hδ (hm i) Z.continuous.measurable hZ
      (hYm i) (hYb i) (hc i)
    have hprod := matched_product_payoffs e hδ (hm i) Z.continuous.measurable hZ hH (hYb i)
    exact ⟨μ,hμ,b,eb,hmb,Prod.ext (hprod.1.trans hb) (hprod.2.trans hs)⟩
  · intro i p hp
    letI : IsProbabilityMeasure i.val.val := i.val.property
    exact matched_monopoly_witness (hm i) Z.continuous.measurable hZ hH
      (hYm i) (hYb i) (hc i) hp.1 hp.2
  · exact hYm
  · exact hH
  · exact fun i x => (hYb i x).2

omit [BorelSpace (B × S)] in
/-- Theorem 3(c), with exactly the unrestricted nonnegative monopoly-price
region of Definition 6. Prices above the value bound cannot add a distinct
monopoly outcome, including in the zero-revenue case. -/
theorem theorem3c_silent_matching (Z : C(B × S, ℝ)) {H : ℝ}
    (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc 0 H) :
    {z | robustlyImplements
      (fun i : P => matchedPayoffs (F : Measure B) i.val.val Z
        (matchingForecast F G Z hH hZ i)) z} =
      ⋂ ε > 0, closure (monopolyOutcomesAll (F : Measure B)
        (matchingForecast F G Z hH hZ) H ε) := by
  simp_rw [monopolyOutcomesAll_eq (forecast_measurable F G Z hH hZ) hH
    (fun i b => (forecast_bounded F G Z hH hZ i b).2)]
  exact theorem3c_silent_matching_bounded F G Z hH hZ

end Matching

end
end ResearchNotes.DistributivePower.SilentBuyerPricing
