import ResearchNotes.SilentBuyerPricing
import ResearchNotes.PublicLottery

/-! The reduced monopoly-price region for a family of bounded conditional
buyer forecasts at fixed buyer marginal. This is the price-game step of
Distributive Power Theorem 3(c); the bridge from the actual E1–E4 match-level
game to these payoffs is separate. -/

open MeasureTheory Set Filter Topology
open ResearchNotes.Pricing
namespace ResearchNotes.DistributivePower.SilentBuyerPricing

noncomputable section

variable {Ω P : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
variable (Y : P → Ω → ℝ) (H : ℝ)

def payoffSet (i : P) (δ : ℝ) : Set Payoff :=
  {z | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    ∃ a : Ω → ℝ → ℝ, Equilibrium ν (Y i) a μ δ ∧
      AEStronglyMeasurable (buyerAt ν (Y i) a) μ ∧
      z = (∫ p, buyerAt ν (Y i) a p ∂μ, seller ν μ a)}

def monopoly (i : P) (p : ℝ) : Prop :=
  p ∈ Icc 0 H ∧ posted ν (Y i) p = revenueValue H (weakTail ν (Y i))

def outcome (i : P) (p : ℝ) : Payoff :=
  (surplus ν (Y i) p, revenueValue H (weakTail ν (Y i)))

def narrow (i : P) (ε : ℝ) : Prop :=
  ∀ p q, monopoly ν Y H i p → monopoly ν Y H i q →
    |surplus ν (Y i) p - surplus ν (Y i) q| ≤ ε

def monopolyOutcomes (ε : ℝ) : Set Payoff :=
  {z | ∃ i p, monopoly ν Y H i p ∧ narrow ν Y H i ε ∧ z = outcome ν Y H i p}

/-- The manuscript's monopoly prices range over all nonnegative quotes.
The bounded-price representation above is equivalent even if revenue is
zero and prices above H also attain it. -/
def monopolyAll (i : P) (p : ℝ) : Prop :=
  0 ≤ p ∧ posted ν (Y i) p = revenueValue H (weakTail ν (Y i))

def monopolyOutcomesAll (ε : ℝ) : Set Payoff :=
  {z | ∃ i p, monopolyAll ν Y H i p ∧
    (∀ q r, monopolyAll ν Y H i q → monopolyAll ν Y H i r →
      |surplus ν (Y i) q - surplus ν (Y i) r| ≤ ε) ∧ z = outcome ν Y H i p}

variable {ν Y H}

theorem pure_outcome (i : P) (hY : Measurable (Y i)) (hH : 0 ≤ H)
    (hcap : ∀ x, Y i x ≤ H) {p : ℝ} (hp : monopoly ν Y H i p) :
    outcome ν Y H i p ∈ payoffSet ν Y i 0 := by
  let μ := Measure.dirac p
  have e := monopoly_exact_exists ν hY hH hcap hp.1 hp.2
  have he : buyerAt ν (Y i) (tieAccept (Y i)) = surplus ν (Y i) := by
    funext q
    unfold buyerAt surplus
    apply integral_congr_ae
    exact ae_of_all ν fun x => by
      by_cases hx : q ≤ Y i x
      · simp [tieAccept, hx]
      · simp [tieAccept, hx, max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
  refine ⟨μ, inferInstance, tieAccept (Y i), e, ?_, ?_⟩
  · rw [he]
    exact (surplus_lipschitz ν hY hcap).continuous.measurable.aestronglyMeasurable
  · unfold outcome
    rw [he, integral_dirac, e.seller_exact ν hY hcap hH]

theorem monopoly_clip (i : P) (hY : Measurable (Y i)) (hH : 0 ≤ H)
    (hcap : ∀ x, Y i x ≤ H) {p : ℝ} (hp : monopolyAll ν Y H i p) :
    monopoly ν Y H i (min H p) ∧ surplus ν (Y i) (min H p) = surplus ν (Y i) p := by
  have hs := surplus_shift_close ν hY hcap hH (η := 0) le_rfl hp.1
  have he : shiftPrice H 0 p = min H p := by simp [shiftPrice,max_eq_right hp.1]
  rw [he] at hs
  refine ⟨⟨⟨le_min hH hp.1,min_le_left _ _⟩,?_⟩,by linarith [hs.1,hs.2]⟩
  by_cases hh : p ≤ H
  · simpa [min_eq_right hh] using hp.2
  · rw [min_eq_left (le_of_not_ge hh)]
    have hempty : {x | p ≤ Y i x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hh (hx.trans (hcap x))
    have hz : posted ν (Y i) p = 0 := by simp [posted,quoteRevenue,weakTail,hempty]
    have hR : revenueValue H (weakTail ν (Y i)) = 0 := hp.2.symm.trans hz
    have hup := posted_le_sup ν hH hcap (p := H) hH
    have hlo : 0 ≤ posted ν (Y i) H := mul_nonneg hH ENNReal.toReal_nonneg
    linarith

theorem monopolyOutcomesAll_eq (hY : ∀ i, Measurable (Y i)) (hH : 0 ≤ H)
    (hcap : ∀ i x, Y i x ≤ H) (ε : ℝ) :
    monopolyOutcomesAll ν Y H ε = monopolyOutcomes ν Y H ε := by
  ext z
  constructor
  · rintro ⟨i,p,hp,hspread,rfl⟩
    obtain ⟨hclip,hs⟩ := monopoly_clip i (hY i) hH (hcap i) hp
    refine ⟨i,min H p,hclip,?_ ,?_⟩
    · exact fun q r hq hr => hspread q r ⟨hq.1.1,hq.2⟩ ⟨hr.1.1,hr.2⟩
    · unfold outcome
      rw [hs]
  · rintro ⟨i,p,hp,hspread,rfl⟩
    refine ⟨i,p,⟨hp.1.1,hp.2⟩,?_,rfl⟩
    intro q r hq hr
    obtain ⟨hq',hsq⟩ := monopoly_clip i (hY i) hH (hcap i) hq
    obtain ⟨hr',hsr⟩ := monopoly_clip i (hY i) hH (hcap i) hr
    simpa only [hsq,hsr] using hspread _ _ hq' hr'

/-- For any chosen positive accuracy the fixed-matching payoff set is
close to its optimal-price buyer payoff interval uniformly for small
interim deviations. -/
theorem fixed_robust (i : P) (hY : Measurable (Y i)) (hH : 0 ≤ H)
    (hcap : ∀ x, Y i x ≤ H) {p ε : ℝ} (hp : monopoly ν Y H i p) (hε : 0 < ε)
    (hn : narrow ν Y H i (ε / 4)) :
    ∃ κ > 0, ∀ δ ∈ Icc 0 κ, ∀ z ∈ payoffSet ν Y i δ,
      payoffClose (ε / 2) z (outcome ν Y H i p) := by
  let b := surplus ν (Y i) p
  let L := b - ε / 4
  let U := b + ε / 4
  have hb := surplus_bounds ν hH hY hcap hp.1.1
  have hL : L ≤ H := by dsimp [L, b]; linarith [hb.2]
  have hU : 0 ≤ U := by dsimp [U, b]; linarith [hb.1]
  have hopt : ∀ q ∈ Icc 0 H, posted ν (Y i) q = revenueValue H (weakTail ν (Y i)) →
      L ≤ surplus ν (Y i) q ∧ surplus ν (Y i) q ≤ U := by
    intro q hq he
    have hh := abs_le.mp (hn q p ⟨hq,he⟩ hp)
    dsimp [L,U,b]
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  obtain ⟨C,hC,hbounds⟩ :=
    Equilibrium.buyer_bounds ν hY hcap hH hL hU (show 0 < ε / 16 by positivity) hopt
  let η := ε / (64 * (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have heq : 64 * (C + 1) * η = ε := by dsimp [η]; field_simp
  have hm : 0 ≤ C * η := mul_nonneg hC hη.le
  have hηb : η ≤ ε / 64 := by nlinarith only [heq,hm]
  have hb0 : C * (2 * η) + η < ε / 8 := by nlinarith only [heq, hm, hη.le, hε]
  let f := fun δ : ℝ => C * (2 * η + (2 * H + η) * (δ / η) + δ) + η + δ
  let g := fun δ : ℝ => η + H * (δ / η) + δ
  let k := fun δ : ℝ => η + (H + η) * (δ / η)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  have hfb : f 0 < ε / 8 := by simpa [f] using hb0
  have hgb : g 0 < ε / 2 := by simp [g]; linarith
  have hkb : k 0 < ε / 2 := by simp [k]; linarith
  have hevent : ∀ᶠ d in 𝓝 (0 : ℝ), f d < ε / 8 ∧ g d < ε / 2 ∧ k d < ε / 2 :=
    (hf.continuousAt.eventually_lt continuousAt_const hfb).and
      ((hg.continuousAt.eventually_lt continuousAt_const hgb).and
        (hk.continuousAt.eventually_lt continuousAt_const hkb))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨r/2, by positivity, ?_⟩
  intro δ hδ z hz
  obtain ⟨μ,hμ,a,e,hm',rfl⟩ := hz
  letI : IsProbabilityMeasure μ := hμ
  have hδball : δ ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    linarith [hδ.2]
  have herr := hball hδball
  have hs := e.seller_bounds ν hY hcap hH hδ.1 hη
  have hu := hbounds e hm' hδ.1 hη
  unfold payoffClose outcome
  constructor
  · apply abs_le.mpr
    change - (ε / 2) ≤ (∫ p, buyerAt ν (Y i) a p ∂μ) - b ∧
      (∫ p, buyerAt ν (Y i) a p ∂μ) - b ≤ ε / 2
    change f δ < ε / 8 ∧ g δ < ε / 2 ∧ k δ < ε / 2 at herr
    dsimp [f] at herr
    dsimp [L,U] at hu
    exact ⟨by linarith [hu.1, herr.1], by linarith [hu.2, herr.1, hδ.1, hη.le]⟩
  · apply abs_le.mpr
    dsimp [g,k] at herr
    exact ⟨by linarith [hs.1,herr.2.1], by linarith [hs.2,herr.2.2]⟩

/-- Reduced version of Equation (12): exact existence plus arbitrarily
accurate all-equilibrium implementation is equivalent to the intersection
of closures of monopoly outcomes with vanishing tie-payoff spread. -/
theorem theorem3c_of_payoff_transfer (E : P → ℝ → Set Payoff)
    (hsub : ∀ i δ, 0 ≤ δ → E i δ ⊆ payoffSet ν Y i δ)
    (hpure : ∀ i p, monopoly ν Y H i p → outcome ν Y H i p ∈ E i 0)
    (hY : ∀ i, Measurable (Y i)) (hH : 0 ≤ H)
    (hcap : ∀ i x, Y i x ≤ H) :
    {z | robustlyImplements E z} =
      ⋂ ε > 0, closure (monopolyOutcomes ν Y H ε) := by
  ext z
  simp only [mem_setOf_eq, mem_iInter]
  constructor
  · intro h ε hε
    rw [Metric.mem_closure_iff]
    intro r hr
    let d := min (ε / 3) (r / 2)
    have hd : 0 < d := lt_min (by positivity) (by positivity)
    obtain ⟨i,κ,hκ,he,hrob⟩ := h d hd
    obtain ⟨p,hp,hopt⟩ := monopoly_attained ν (hY i) hH
    have hp' : monopoly ν Y H i p := ⟨hp,hopt⟩
    have hall (q : ℝ) (hq : monopoly ν Y H i q) :=
      hrob 0 ⟨le_rfl,hκ.le⟩ _ (hpure i q hq)
    have hn : narrow ν Y H i ε := by
      intro q t hq ht
      have hq' := abs_le.mp (hall q hq).1
      have ht' := abs_le.mp (hall t ht).1
      dsimp [outcome] at hq' ht'
      have hd' : d ≤ ε / 3 := min_le_left _ _
      apply abs_le.mpr
      exact ⟨by linarith [hq'.1,ht'.2], by linarith [hq'.2,ht'.1]⟩
    refine ⟨outcome ν Y H i p, ⟨i,p,hp',hn,rfl⟩, ?_⟩
    have hh := hall p hp'
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [abs_sub_comm z.1, abs_sub_comm z.2]
    exact max_lt (lt_of_le_of_lt hh.1 (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
      (lt_of_le_of_lt hh.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
  · intro h ε hε
    obtain ⟨w,⟨i,p,hp,hn,rfl⟩,hw⟩ :=
      Metric.mem_closure_iff.mp (h (ε/4) (by positivity)) (ε/4) (by positivity)
    obtain ⟨κ,hκ,hrob⟩ := fixed_robust i (hY i) hH (hcap i) hp hε hn
    refine ⟨i,κ,hκ,⟨_,hpure i p hp⟩,?_⟩
    intro δ hδ x hx
    have h1 := hrob δ hδ x (hsub i δ hδ.1 hx)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hw
    have h2 := abs_le.mp (le_of_lt ((max_lt_iff.mp hw).1))
    have h3 := abs_le.mp (le_of_lt ((max_lt_iff.mp hw).2))
    have h4 := abs_le.mp h1.1
    have h5 := abs_le.mp h1.2
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem theorem3c_reduced (hY : ∀ i, Measurable (Y i)) (hH : 0 ≤ H)
    (hcap : ∀ i x, Y i x ≤ H) :
    {z | robustlyImplements (payoffSet ν Y) z} =
      ⋂ ε > 0, closure (monopolyOutcomes ν Y H ε) :=
  theorem3c_of_payoff_transfer (payoffSet ν Y) (fun _ _ _ => Set.Subset.rfl)
    (fun i _ hp => pure_outcome i (hY i) hH (hcap i) hp) hY hH hcap

end
end ResearchNotes.DistributivePower.SilentBuyerPricing
