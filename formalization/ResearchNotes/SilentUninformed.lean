import ResearchNotes.PublicLottery
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Matching only, neither trader initially informed

For a fixed matching the only conditional value is its mean. The E4
interval includes this single value both on and off path. The equilibrium
quote law below is an arbitrary probability measure on the real line.
-/

open MeasureTheory Set
open scoped MeasureTheory
namespace ResearchNotes.DistributivePower.SilentUninformed

noncomputable section

def seller (μ : Measure ℝ) (a : ℝ → ℝ) : ℝ := ∫ p, p * a p ∂μ
def buyer (w : ℝ) (μ : Measure ℝ) (a : ℝ → ℝ) : ℝ := ∫ p, a p * (w - p) ∂μ

structure Equilibrium (w δ : ℝ) (μ : Measure ℝ) (a m : ℝ → ℝ) : Prop where
  quotes_nonneg : ∀ᵐ p ∂μ, 0 ≤ p
  accept_measurable : Measurable a
  accept_range : ∀ p, a p ∈ Icc (0 : ℝ) 1
  obedience : ∀ p, 0 ≤ p → max (m p - p) 0 ≤ a p * (m p - p) + δ
  deviations : ∀ p, 0 ≤ p → p * a p ≤ seller μ a + δ
  posterior_interval : ∀ p l u, 0 ≤ p → w ∈ Icc l u → m p ∈ Icc l u

variable {w δ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {a m : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Equilibrium.posterior_eq (e : Equilibrium w δ μ a m) {p : ℝ} (hp : 0 ≤ p) :
    m p = w := by
  have h := e.posterior_interval p w w hp ⟨le_rfl, le_rfl⟩
  exact le_antisymm h.2 h.1

omit [IsProbabilityMeasure μ] in
private theorem Equilibrium.net_bounds (e : Equilibrium w δ μ a m) {p : ℝ} (hp : 0 ≤ p) :
    -δ ≤ a p * (w - p) ∧ w - p ≤ a p * (w - p) + δ := by
  have h := e.obedience p hp
  rw [e.posterior_eq hp] at h
  exact ⟨by linarith [(le_max_right (w - p) 0).trans h], (le_max_left _ _).trans h⟩

omit [IsProbabilityMeasure μ] in
private theorem Equilibrium.payment_bounds (e : Equilibrium w δ μ a m)
    (hw : 0 ≤ w) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ p * a p ∧ p * a p ≤ w + δ := by
  have ha := e.accept_range p
  have hwa := mul_le_of_le_one_right hw ha.2
  exact ⟨mul_nonneg hp ha.1, by nlinarith only [(e.net_bounds hp).1, hwa]⟩

private theorem Equilibrium.integrable_payment (e : Equilibrium w δ μ a m) (hw : 0 ≤ w) :
    Integrable (fun p => p * a p) μ :=
  (integrable_const (w + δ)).mono'
    (measurable_id.mul e.accept_measurable).aestronglyMeasurable <|
    e.quotes_nonneg.mono fun p hp => by
      have hh := e.payment_bounds hw hp
      simpa [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (e.accept_range p).1] using hh.2

private theorem Equilibrium.integrable_welfare (e : Equilibrium w δ μ a m) (hw : 0 ≤ w) :
    Integrable (fun p => w * a p) μ :=
  (integrable_const w).mono'
    (measurable_const.mul e.accept_measurable).aestronglyMeasurable <|
    ae_of_all μ fun p => by
      have ha := e.accept_range p
      simpa [Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg ha.1] using
        mul_le_of_le_one_right hw ha.2

private theorem Equilibrium.integrable_net (e : Equilibrium w δ μ a m) (hw : 0 ≤ w) :
    Integrable (fun p => a p * (w - p)) μ := by
  have he : (fun p => a p * (w - p)) = fun p => w * a p - p * a p := by
    funext p; ring
  rw [he]
  exact (e.integrable_welfare hw).sub (e.integrable_payment hw)

/-- Expected buyer utility is bounded below by the obedience tolerance;
expected total surplus does not exceed the matching's mean. -/
theorem Equilibrium.payoff_bounds (e : Equilibrium w δ μ a m) (hw : 0 ≤ w) :
    -δ ≤ buyer w μ a ∧ seller μ a ≤ w + δ ∧ buyer w μ a + seller μ a ≤ w := by
  have hb := e.integrable_net hw
  have hs := e.integrable_payment hw
  have hl := integral_mono_ae (integrable_const (-δ)) hb
    (e.quotes_nonneg.mono fun _ hp => (e.net_bounds hp).1)
  have hu := integral_mono_ae hs (integrable_const (w + δ))
    (e.quotes_nonneg.mono fun _ hp => (e.payment_bounds hw hp).2)
  have he : (fun p => a p * (w - p) + p * a p) = fun p => w * a p := by
    funext p; ring
  have ht : buyer w μ a + seller μ a = ∫ p, w * a p ∂μ := by
    unfold buyer seller
    rw [← integral_add hb hs, he]
  have hv := integral_mono_ae (e.integrable_welfare hw) (integrable_const w)
    (ae_of_all μ fun p => mul_le_of_le_one_right hw (e.accept_range p).2)
  refine ⟨by simpa [buyer] using hl, by simpa [seller] using hu, ?_⟩
  rw [ht]
  simpa using hv

omit [IsProbabilityMeasure μ] in
/-- The seller can shave an arbitrary positive margin off the mean.
The bound holds for every equilibrium and every quote law. -/
theorem Equilibrium.seller_lower (e : Equilibrium w δ μ a m) (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    {η : ℝ} (hη : 0 < η) :
    w - (η + w * (δ / η) + δ) ≤ seller μ a := by
  by_cases h : η ≤ w
  · have hp : 0 ≤ w - η := sub_nonneg.mpr h
    have hb := (e.net_bounds hp).2
    have hm : (1 - a (w - η)) * η ≤ δ := by nlinarith only [hb]
    have hd : 1 - δ / η ≤ a (w - η) := by
      have h' := (le_div_iff₀ hη).2 hm
      linarith
    have hr := (mul_le_mul_of_nonneg_left hd hp).trans (e.deviations _ hp)
    have he : 0 ≤ η * (δ / η) := mul_nonneg hη.le (div_nonneg hδ hη.le)
    nlinarith only [hr, he]
  · have hs := e.deviations 0 le_rfl
    have hh := mul_nonneg hw (div_nonneg hδ hη.le)
    push_neg at h
    simp only [zero_mul] at hs
    linarith

/-- Exact extraction, independently of the acceptance tie rule in an equilibrium. -/
theorem Equilibrium.exact_payoffs (e : Equilibrium w 0 μ a m) (hw : 0 ≤ w) :
    (buyer w μ a, seller μ a) = (0, w) := by
  have hb := e.payoff_bounds hw
  have hs : w ≤ seller μ a := by
    by_contra! h
    have hx := e.seller_lower (hw := hw) le_rfl (η := (w - seller μ a) / 2) (by linarith)
    simp at hx
    linarith
  apply Prod.ext
  · linarith [hb.1, hb.2.2]
  · linarith [hb.2.1]

private def buyAt (w p : ℝ) : ℝ := if p ≤ w then 1 else 0

/-- A matching's mean can always be implemented by a pure price equal to
that mean, accepted at equality. -/
theorem exact_exists (w : ℝ) (hw : 0 ≤ w) :
    Equilibrium w 0 (Measure.dirac w) (buyAt w) (fun _ => w) := by
  have hmeas : Measurable (buyAt w) := by
    simpa [buyAt, Set.indicator] using
      (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).indicator
        (measurableSet_le measurable_id measurable_const : MeasurableSet {p : ℝ | p ≤ w})
  have hs : seller (Measure.dirac w) (buyAt w) = w := by simp [seller, buyAt]
  refine ⟨?_, hmeas, ?_, ?_, ?_, fun _ _ _ _ h => h⟩
  · simpa only [ae_dirac_eq] using hw
  · intro p
    by_cases h : p ≤ w <;> simp [buyAt, h]
  · intro p _
    by_cases h : p ≤ w
    · simp [buyAt, h]
    · simp [buyAt, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  · intro p _
    by_cases h : p ≤ w <;> simp [hs, buyAt, h, hw]

/-- On the quote space the seller/buyer cell mean is constant. Equation
(E3) is therefore a consequence of E4 at every quote in the price law. -/
theorem Equilibrium.bayes_consistent (e : Equilibrium w δ μ a m)
    {obs : MeasurableSpace ℝ} (hobs : obs ≤ Real.measurableSpace) :
    μ[fun _ : ℝ => w | obs] =ᵐ[μ] m := by
  rw [condExp_const (μ := μ) hobs w]
  exact e.quotes_nonneg.mono fun _ hp => (e.posterior_eq hp).symm

/-- The reduced buyer and seller payoffs equal their match-level values:
when the seller observes nothing, the draw from the quote law is
independent of the underlying match. -/
theorem Equilibrium.payoffs_eq_matched {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : Integrable Z ν) (hw : 0 ≤ w) (hme : (∫ x, Z x ∂ν) = w)
    (e : Equilibrium w δ μ a m) :
    (∫ y : Ω × ℝ, (Z y.1 - y.2) * a y.2 ∂ν.prod μ) = buyer w μ a ∧
    (∫ y : Ω × ℝ, y.2 * a y.2 ∂ν.prod μ) = seller μ a := by
  have ha : Integrable a μ :=
    (integrable_const (1 : ℝ)).mono' e.accept_measurable.aestronglyMeasurable <|
      ae_of_all μ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (e.accept_range p).1]
        exact (e.accept_range p).2
  have hs := (e.integrable_payment hw).comp_snd ν
  have he : (fun y : Ω × ℝ => (Z y.1 - y.2) * a y.2) =
      fun y => Z y.1 * a y.2 - y.2 * a y.2 := by funext y; ring
  have he' : (fun p => a p * (w - p)) = fun p => w * a p - p * a p := by
    funext p; ring
  have hf : (∫ y : Ω × ℝ, y.2 * a y.2 ∂ν.prod μ) = seller μ a := by
    simpa [probReal_univ, seller] using
      (integral_fun_snd (μ := ν) (ν := μ) (fun p => p * a p))
  refine ⟨?_, hf⟩
  rw [he, integral_sub (hZ.mul_prod ha) hs, integral_prod_mul, hf, hme, buyer, he',
    integral_sub (ha.const_mul _) (e.integrable_payment hw), integral_const_mul, seller]

/-- A uniform square-root payoff estimate for all nonnegative quote laws. -/
theorem Equilibrium.close_payoffs (e : Equilibrium w δ μ a m)
    {H : ℝ} (hw : 0 ≤ w) (hwH : w ≤ H) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    payoffClose ((H + 2) * Real.sqrt δ) (buyer w μ a, seller μ a) (0, w) := by
  rcases eq_or_lt_of_le hδ.1 with he | hp
  · subst δ
    rw [e.exact_payoffs hw]
    simp [payoffClose]
  have hk := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hδ.1
  have h1 : Real.sqrt δ ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hδ.2⟩
  have hd : δ ≤ Real.sqrt δ := by nlinarith only [hsq, mul_le_mul_of_nonneg_left h1 hk.le]
  have hdiv : δ / Real.sqrt δ = Real.sqrt δ := (div_eq_iff hk.ne').2 (by nlinarith only [hsq])
  have hl := e.seller_lower hw hδ.1 hk
  rw [hdiv] at hl
  have hb := e.payoff_bounds hw
  have hw' := mul_le_mul_of_nonneg_right hwH hk.le
  have hH' := mul_nonneg (hw.trans hwH) hk.le
  constructor
  · change |buyer w μ a - 0| ≤ (H + 2) * Real.sqrt δ
    apply abs_le.2
    constructor <;> nlinarith only [hb.1, hb.2.2, hl, hd, hw', hk.le, hH']
  · change |seller μ a - w| ≤ (H + 2) * Real.sqrt δ
    apply abs_le.2
    constructor <;> nlinarith only [hb.2.1, hl, hd, hw', hk.le, hH']

/-- E4 fixes every posterior mean, so E3 follows in the silent subgame:
the seller's private randomization has no information about the state.
No finiteness condition is imposed on the support of the price law. -/
def payoffs (w δ : ℝ) : Set Payoff :=
  {v | ∃ (μ : Measure ℝ) (a m : ℝ → ℝ), IsProbabilityMeasure μ ∧
        Equilibrium w δ μ a m ∧ v = (buyer w μ a, seller μ a)}

theorem payoffs_zero (w : ℝ) (hw : 0 ≤ w) : payoffs w 0 = {(0, w)} := by
  ext v
  constructor
  · rintro ⟨μ, a, m, hμ, e, rfl⟩
    exact Set.mem_singleton_iff.mpr (e.exact_payoffs hw)
  · intro hv
    rw [Set.mem_singleton_iff.mp hv]
    have e := exact_exists w hw
    exact ⟨Measure.dirac w, buyAt w, fun _ => w, inferInstance, e,
      (e.exact_payoffs hw).symm⟩

/-- Theorem 3(a)'s payoff interval: a family of silent matchings whose means
range over the closed welfare interval implements exactly that vertical segment.
The range hypothesis separates the coupling/welfare extremum calculation
from the unrestricted-quote equilibrium argument. -/
theorem theorem3a_region_of_mean_range {M : Type*} (w : M → ℝ) {L U H : ℝ}
    (hb : ∀ k, w k ∈ Icc (0 : ℝ) H)
    (hrange : Set.range w = Icc L U) :
    {z | robustlyImplements (fun k => payoffs (w k)) z} =
      ({0} : Set ℝ) ×ˢ Icc L U := by
  ext z
  constructor
  · intro hz
    have hc : ∀ ε > 0, ∃ k, payoffClose ε (0, w k) z := by
      intro ε hε
      obtain ⟨k, η, hη, _, h⟩ := hz ε hε
      refine ⟨k, h 0 ⟨le_rfl, hη.le⟩ _ ?_⟩
      change (0, w k) ∈ payoffs (w k) 0
      rw [payoffs_zero _ (hb k).1]
      exact mem_singleton _
    change z.1 ∈ ({0} : Set ℝ) ∧ z.2 ∈ Icc L U
    refine ⟨Set.mem_singleton_iff.mpr ?_, ⟨?_, ?_⟩⟩
    · by_contra hn
      obtain ⟨k, h⟩ := hc (|z.1| / 2) (half_pos (abs_pos.mpr hn))
      have hh := h.1
      change |0 - z.1| ≤ |z.1| / 2 at hh
      rw [zero_sub, abs_neg] at hh
      linarith [abs_pos.mpr hn]
    · by_contra! hn
      obtain ⟨k, h⟩ := hc ((L - z.2) / 2) (by linarith)
      have hk : w k ∈ Icc L U := hrange ▸ Set.mem_range_self k
      have hh := (abs_le.mp h.2).2
      change w k - z.2 ≤ (L - z.2) / 2 at hh
      linarith [hk.1]
    · by_contra! hn
      obtain ⟨k, h⟩ := hc ((z.2 - U) / 2) (by linarith)
      have hk : w k ∈ Icc L U := hrange ▸ Set.mem_range_self k
      have hh := (abs_le.mp h.2).1
      change -((z.2 - U) / 2) ≤ w k - z.2 at hh
      linarith [hk.2]
  · rintro ⟨hz, hz'⟩ ε hε
    obtain ⟨k, hk⟩ : z.2 ∈ Set.range w := hrange.symm ▸ hz'
    have hzEq : z = (0, w k) := Prod.ext (Set.mem_singleton_iff.mp hz) hk.symm
    rw [hzEq]
    have hH : 0 < H + 2 := by linarith [(hb k).1, (hb k).2]
    let θ := ε / (H + 2)
    have hθ : 0 < θ := div_pos hε hH
    refine ⟨k, min 1 (θ ^ 2), lt_min zero_lt_one (sq_pos_of_pos hθ), ?_, ?_⟩
    · change (payoffs (w k) 0).Nonempty
      rw [payoffs_zero _ (hb k).1]
      exact ⟨_, mem_singleton _⟩
    · intro δ hδ v hv
      obtain ⟨μ, a, m, hμ, e, rfl⟩ := hv
      have he := e.close_payoffs (hb k).1 (hb k).2
        ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
      have hle := (Real.sqrt_le_iff).2 ⟨hθ.le, hδ.2.trans (min_le_right _ _)⟩
      have hm := mul_le_mul_of_nonneg_left hle hH.le
      have hθeq : (H + 2) * θ = ε := by dsimp [θ]; field_simp
      rw [hθeq] at hm
      exact ⟨he.1.trans hm, he.2.trans hm⟩

section Couplings

variable {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]

/-- Genuine joint laws with fixed quality and taste marginals. -/
def Matching (G : Measure Q) (F : Measure V) :=
  {π : Measure (Q × V) // π.map Prod.fst = G ∧ π.map Prod.snd = F}

variable {G : Measure Q} {F : Measure V} [IsProbabilityMeasure G]

instance (π : Matching G F) : IsProbabilityMeasure π.val := by
  constructor
  have h := congrArg (fun ν : Measure Q => ν univ) π.property.1
  change (π.val.map Prod.fst) univ = G univ at h
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  simpa using h

def welfare (Z : Q × V → ℝ) (π : Matching G F) : ℝ := ∫ x, Z x ∂π.val

set_option linter.unusedSectionVars false in
private theorem integrable_value {Z : Q × V → ℝ} (hZ : Measurable Z)
    {H : ℝ} (hV : ∀ x, Z x ∈ Icc (0 : ℝ) H) (π : Matching G F) :
    Integrable Z π.val :=
  (integrable_const H).mono' hZ.aestronglyMeasurable <|
    ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hV x).1] using (hV x).2

theorem welfare_mem_Icc {Z : Q × V → ℝ} (hZ : Measurable Z)
    {H : ℝ} (hV : ∀ x, Z x ∈ Icc (0 : ℝ) H) (π : Matching G F) :
    welfare Z π ∈ Icc (0 : ℝ) H := by
  refine ⟨integral_nonneg (fun x => (hV x).1), ?_⟩
  have hi := integral_mono (integrable_value hZ hV π)
    (integrable_const H) (fun x => (hV x).2)
  simpa [welfare] using hi

def mix (π ρ : Matching G F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matching G F := by
  have h : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨ENNReal.ofReal a • π.val + ENNReal.ofReal b • ρ.val, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      π.property.1, ρ.property.1, ← add_smul, h, one_smul]
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
      π.property.2, ρ.property.2, ← add_smul, h, one_smul]

set_option linter.unusedSectionVars false in
theorem welfare_mix {Z : Q × V → ℝ} (hZ : Measurable Z)
    {H : ℝ} (hV : ∀ x, Z x ∈ Icc (0 : ℝ) H) (π ρ : Matching G F) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    welfare Z (mix π ρ ha hb hab) = a * welfare Z π + b * welfare Z ρ := by
  have hi := (integrable_value hZ hV π).smul_measure (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
  have hj := (integrable_value hZ hV ρ).smul_measure (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top
  change ∫ x, Z x ∂(ENNReal.ofReal a • π.val + ENNReal.ofReal b • ρ.val) = _
  rw [integral_add_measure hi hj, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

/-- Theorem 3(a) for genuine couplings, conditional only on attainment
of both welfare extrema. Mixing the two attaining couplings preserves
both marginals and realizes every intermediate mean. -/
theorem theorem3a_of_welfare_extrema {Z : Q × V → ℝ} (hZ : Measurable Z)
    {H : ℝ} (hV : ∀ x, Z x ∈ Icc (0 : ℝ) H)
    (πlo πhi : Matching G F)
    (he : ∀ π : Matching G F, welfare Z π ∈ Icc (welfare Z πlo) (welfare Z πhi)) :
    {z | robustlyImplements (fun π : Matching G F => payoffs (welfare Z π)) z} =
      ({0} : Set ℝ) ×ˢ Icc (welfare Z πlo) (welfare Z πhi) := by
  apply theorem3a_region_of_mean_range (w := welfare Z) (H := H) (welfare_mem_Icc hZ hV)
  have hc : Convex ℝ (range (welfare Z : Matching G F → ℝ)) := by
    rintro _ ⟨π, rfl⟩ _ ⟨ρ, rfl⟩ a b ha hb hab
    exact ⟨mix π ρ ha hb hab, welfare_mix hZ hV π ρ ha hb hab⟩
  exact Set.Subset.antisymm
    (by rintro _ ⟨π, rfl⟩; exact he π)
    (hc.ordConnected.out (mem_range_self πlo) (mem_range_self πhi))

end Couplings

end
end ResearchNotes.DistributivePower.SilentUninformed
