import ResearchNotes.SilentSellerIdentification
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The seller-only silent matching game with row-wise price kernels

The buyer has only one observation, so every seller row faces the same
acceptance function. A quote law need not have a finite first moment:
buyer obedience bounds the payment *including* its trade probability.
-/
open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory
namespace ResearchNotes.DistributivePower.SilentSellerInformed
noncomputable section

variable {Q : Type*} [MeasurableSpace Q]
variable {ν : Measure Q} [IsProbabilityMeasure ν]
variable {κ : Kernel Q ℝ} [IsMarkovKernel κ]
variable {a m : ℝ → ℝ} {l w u H δ : ℝ}

/-- A measurable purchase rule satisfying E1 and the upper bound of E4
makes actual expected payment integrable even for an unbounded price law. -/
theorem payment_integrable_of_obedience {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hn : ∀ᵐ p ∂μ, 0 ≤ p) (ha : Measurable a)
    (hr : ∀ p, a p ∈ Icc (0 : ℝ) 1)
    (hE1 : ∀ p, 0 ≤ p → max (m p - p) 0 ≤ a p * (m p - p) + δ)
    (hupper : ∀ p, 0 ≤ p → m p ≤ H) (hH : 0 ≤ H) :
    Integrable (fun p => p * a p) μ := by
  refine (integrable_const (H + δ)).mono' (measurable_id.mul ha).aestronglyMeasurable ?_
  filter_upwards [hn] with p hp
  have h0 := mul_nonneg hp (hr p).1
  have h1 := (le_max_right (m p - p) 0).trans (hE1 p hp)
  have h2 : a p * m p ≤ H :=
    (mul_le_mul_of_nonneg_left (hupper p hp) (hr p).1).trans
      (by simpa [mul_comm] using mul_le_of_le_one_right hH (hr p).2)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  linarith only [h1, h2, show a p * (m p - p) = a p * m p - p * a p by ring]

omit [IsMarkovKernel κ] in
/-- Integrating E2 over seller observations gives each deviation inequality
under the public quote law. The exceptional row set is allowed to depend
on the deviation in this lemma; E2 in the manuscript is stronger. -/
theorem aggregate_pricing_deviation
    (hint : Integrable (fun p => p * a p) (κ ∘ₘ ν))
    (hE2 : ∀ p, 0 ≤ p → ∀ᵐ q ∂ν,
      p * a p ≤ (∫ r, r * a r ∂κ q) + δ) :
    ∀ p, 0 ≤ p → p * a p ≤ SilentUninformed.seller (κ ∘ₘ ν) a + δ := by
  have hid : (∫ p, p * a p ∂(κ ∘ₘ ν)) = ∫ q, ∫ p, p * a p ∂κ q ∂ν := by
    rw [Measure.comp_eq_comp_const_apply] at hint ⊢
    simpa using (ProbabilityTheory.Kernel.integral_comp hint)
  have hinner : Integrable (fun q => ∫ p, p * a p ∂κ q) ν := by
    rw [Measure.comp_eq_comp_const_apply] at hint
    simpa using hint.integral_comp
  intro p hp
  have hb : (∫ _ : Q, p * a p ∂ν) ≤ ∫ q, (∫ r, r * a r ∂κ q) + δ ∂ν :=
    integral_mono_ae (integrable_const _) (hinner.add (integrable_const _)) (hE2 p hp)
  simpa [integral_add hinner (integrable_const _), ← hid, SilentUninformed.seller] using hb

open scoped ProbabilityTheory in
/-- Price-conditional mean identity in test-function form. The integrated
value on the right is the seller's forecast in the row-price joint law. -/
def KernelBayes (ν : Measure Q) (κ : Kernel Q ℝ) (v : Q → ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ), Measurable f → (∃ C : ℝ, ∀ p, |f p| ≤ C) →
    (∫ p, f p * m p ∂(κ ∘ₘ ν)) = ∫ qp, f qp.2 * v qp.1 ∂(ν ⊗ₘ κ)

theorem KernelBayes.tower {v : Q → ℝ} (hb : KernelBayes ν κ v m)
    (hv : Integrable v ν) :
    (∫ p, m p ∂(κ ∘ₘ ν)) = ∫ q, v q ∂ν := by
  have h := hb (fun _ => 1) measurable_const ⟨1, by simp⟩
  have hi : Integrable (fun qp : Q × ℝ => v qp.1) (ν ⊗ₘ κ) := by
    rw [← Measure.fst_compProd ν κ] at hv
    exact hv.comp_measurable measurable_fst
  simp only [one_mul] at h
  rw [h, Measure.integral_compProd hi]
  simp

/-- Reduction of the full row-wise quote game to the aggregate quote game,
using only measurable row pricing and the price-conditional value identity. -/
theorem kernel_to_reduced {v : Q → ℝ}
    (hn : ∀ᵐ q ∂ν, ∀ᵐ p ∂κ q, 0 ≤ p)
    (ha : Measurable a) (hr : ∀ p, a p ∈ Icc (0 : ℝ) 1)
    (hE1 : ∀ p, 0 ≤ p → max (m p - p) 0 ≤ a p * (m p - p) + δ)
    (hE2 : ∀ᵐ q ∂ν, ∀ p, 0 ≤ p →
      p * a p ≤ (∫ r, r * a r ∂κ q) + δ)
    (hE3 : KernelBayes ν κ v m)
    (hE4 : ∀ p, 0 ≤ p → m p ∈ Icc l u)
    (hu : u ≤ H) (hH : 0 ≤ H)
    (hv : Integrable v ν) (hw : (∫ q, v q ∂ν) = w) :
    Equilibrium l w u δ (κ ∘ₘ ν) a m := by
  have hnonneg : ∀ᵐ p ∂(κ ∘ₘ ν), 0 ≤ p :=
    Measure.ae_comp_of_ae_ae (measurableSet_le measurable_const measurable_id) hn
  refine ⟨hnonneg, ha, hr, hE1, ?_, hE4, (hE3.tower hv).trans hw⟩
  apply aggregate_pricing_deviation
    (payment_integrable_of_obedience hnonneg ha hr hE1 (fun p hp => (hE4 p hp).2.trans hu) hH)
  intro p hp
  exact hE2.mono fun _ h => h p hp


/-- Given a row kernel and any bounded measurable test of price, integrating
true value over the realized matching/quote law agrees with integrating the
seller's conditional mean over the row/quote law. This is the link between
the posterior condition and actual buyer payoff. -/
theorem quote_test_value {V : Type*} [MeasurableSpace V]
    {π : Measure (Q × V)} [IsProbabilityMeasure π]
    {Z : Q × V → ℝ} {v : Q → ℝ} {H : ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hZ : Measurable Z) (hZb : ∀ x, ‖Z x‖ ≤ H)
    (hv : Measurable v) (hvb : ∀ᵐ q ∂ν, ‖v q‖ ≤ H)
    (hf : Measurable f) (hfb : ∀ p, ‖f p‖ ≤ C)
    (hc : ∀ g : Q → ℝ, Measurable g →
      (∫ x, g x.1 * Z x ∂π) = ∫ q, g q * v q ∂ν) :
    (∫ xp, f xp.2 * Z xp.1 ∂(π ⊗ₘ κ.comap Prod.fst measurable_fst)) =
      ∫ qp, f qp.2 * v qp.1 ∂(ν ⊗ₘ κ) := by
  let τ := π ⊗ₘ κ.comap Prod.fst measurable_fst
  have hi₁ : Integrable (fun xp : (Q × V) × ℝ => f xp.2 * Z xp.1) τ := by
    refine (integrable_const (C * H)).mono'
      ((hf.comp measurable_snd).mul (hZ.comp measurable_fst)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul (hfb x.2) (hZb x.1) (norm_nonneg _) ((norm_nonneg (f 0)).trans (hfb 0))
  have hi₂ : Integrable (fun qp : Q × ℝ => f qp.2 * v qp.1) (ν ⊗ₘ κ) := by
    have hvint : Integrable v ν := (integrable_const H).mono' hv.aestronglyMeasurable hvb
    have hν : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
    rw [← hν] at hvint
    exact (hvint.comp_measurable measurable_fst).bdd_mul
      (hf.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun x => hfb x.2)
  rw [Measure.integral_compProd hi₁, Measure.integral_compProd hi₂]
  simp only [Kernel.comap_apply, integral_mul_const]
  exact hc _ hf.stronglyMeasurable.integral_kernel.measurable


omit [IsProbabilityMeasure ν] in
/-- The quote marginal can be computed using just seller observations. -/
theorem quote_marginal {V : Type*} [MeasurableSpace V]
    {π : Measure (Q × V)} [IsProbabilityMeasure π]
    (hν : π.map Prod.fst = ν) :
    (π ⊗ₘ κ.comap Prod.fst measurable_fst).map Prod.snd = κ ∘ₘ ν := by
  change (π ⊗ₘ κ.comap Prod.fst measurable_fst).snd = _
  rw [Measure.snd_compProd]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _), ← hν,
    lintegral_map (Kernel.measurable_coe _ hA) measurable_fst]
  simp [Kernel.comap_apply]

/-- Buyer payoff computed from actual match values equals the reduced
payoff computed using posterior means. Bayes is used with acceptance as
the test, and E1 ensures integrability of the paid amount. -/
theorem true_buyer_eq {V : Type*} [MeasurableSpace V]
    {π : Measure (Q × V)} [IsProbabilityMeasure π]
    {Z : Q × V → ℝ} (hZ : Measurable Z) (hZb : ∀ x, ‖Z x‖ ≤ H)
    (hν : π.map Prod.fst = ν)
    (ha : Measurable a) (hr : ∀ p, a p ∈ Icc (0 : ℝ) 1) (hm : Measurable m)
    (hmB : ∀ᵐ p ∂(κ ∘ₘ ν), ‖m p‖ ≤ H)
    (hint : Integrable (fun p => p * a p) (κ ∘ₘ ν))
    (htrade : (∫ xp, a xp.2 * Z xp.1 ∂(π ⊗ₘ κ.comap Prod.fst measurable_fst)) =
      ∫ p, a p * m p ∂(κ ∘ₘ ν)) :
    (∫ xp, a xp.2 * (Z xp.1 - xp.2) ∂(π ⊗ₘ κ.comap Prod.fst measurable_fst)) =
      buyer (κ ∘ₘ ν) a m := by
  let τ := π ⊗ₘ κ.comap Prod.fst measurable_fst
  have hμ : τ.map Prod.snd = κ ∘ₘ ν := quote_marginal hν
  have haB (p : ℝ) : ‖a p‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hr p).1]
    exact (hr p).2
  have ht : Integrable (fun xp : (Q × V) × ℝ => a xp.2 * Z xp.1) τ := by
    refine (integrable_const H).mono'
      ((ha.comp measurable_snd).mul (hZ.comp measurable_fst)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (haB x.2)).trans (hZb x.1)
  have hmt : Integrable (fun p => a p * m p) (κ ∘ₘ ν) :=
    ((integrable_const H).mono' hm.aestronglyMeasurable hmB).bdd_mul
      ha.aestronglyMeasurable (ae_of_all _ haB)
  have hp : Integrable (fun x : (Q × V) × ℝ => x.2 * a x.2) τ := by
    rw [← hμ] at hint
    exact hint.comp_measurable measurable_snd
  have hp' : (∫ x, x.2 * a x.2 ∂τ) = ∫ p, p * a p ∂(κ ∘ₘ ν) := by
    have hf : Measurable (fun p : ℝ => p * a p) := measurable_id.mul ha
    rw [← hμ, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  have feq (x p : ℝ) : a p * (x - p) = a p * x - p * a p := by ring
  simp only [buyer, feq]
  rw [integral_sub ht hp, integral_sub hmt hint, htrade, hp']

/-- A uniform row quote is generated by a constant Markov kernel, not an
exogenously imposed quote distribution. Bayes holds at its atom for every
test function. -/
theorem pooled_kernel_bayes {v : Q → ℝ} (hv : Integrable v ν)
    (hw : (∫ q, v q ∂ν) = w) (q : ℝ) :
    KernelBayes ν (Kernel.const Q (Measure.dirac q)) v (pooledMean l w q) := by
  intro f hf hb
  have hcomp : (Kernel.const Q (Measure.dirac q)) ∘ₘ ν = Measure.dirac q := by
    simp [Measure.const_comp]
  rw [hcomp]
  have hi : Integrable (fun qp : Q × ℝ => f qp.2 * v qp.1)
      (ν ⊗ₘ Kernel.const Q (Measure.dirac q)) := by
    let τ := ν ⊗ₘ Kernel.const Q (Measure.dirac q)
    have h1 : Integrable (fun qp : Q × ℝ => v qp.1) τ := by
      have hν : τ.map Prod.fst = ν := Measure.fst_compProd ν _
      have hv' := hv
      rw [← hν] at hv'
      exact hv'.comp_measurable measurable_fst
    obtain ⟨C, hC⟩ := hb
    exact h1.bdd_mul (hf.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun qp => by simpa [Real.norm_eq_abs] using hC qp.2)
  rw [Measure.integral_compProd hi]
  simp [pooledMean, integral_const_mul, hw]

/-- E1–E4 for a constant buyer observation and informed seller rows.
E3 is stated as its conditional-expectation test identity. E4 is the
closed essential interval, not an off-path density constraint. -/
structure RowEquilibrium (ν : Measure Q) (κ : Kernel Q ℝ)
    (v : Q → ℝ) (l u δ : ℝ) (a m : ℝ → ℝ) : Prop where
  quotes_nonneg : ∀ᵐ q ∂ν, ∀ᵐ p ∂κ q, 0 ≤ p
  accept_measurable : Measurable a
  mean_measurable : Measurable m
  accept_range : ∀ p, a p ∈ Icc (0 : ℝ) 1
  obedience : ∀ p, 0 ≤ p → max (m p - p) 0 ≤ a p * (m p - p) + δ
  interim_pricing : ∀ᵐ q ∂ν, ∀ p, 0 ≤ p → p * a p ≤ (∫ r, r * a r ∂κ q) + δ
  bayes : KernelBayes ν κ v m
  interval : ∀ p, 0 ≤ p → m p ∈ Icc l u

theorem row_pooling {v : Q → ℝ} (hv : Integrable v ν)
    (hw : (∫ q, v q ∂ν) = w)
    (hl : 0 ≤ l) {q : ℝ} (hq : q ∈ Icc l w) (hu : w ≤ u) :
    RowEquilibrium ν (Kernel.const Q (Measure.dirac q)) v l u 0
      (threshold l q) (pooledMean l w q) := by
  have he := pooling hl hq hu
  have hm : Measurable (pooledMean l w q) :=
    Measurable.ite (measurableSet_singleton q) measurable_const measurable_const
  refine ⟨ae_of_all _ fun _ => ?_, he.accept_measurable, hm, he.accept_range, he.obedience,
    ae_of_all _ fun _ p hp => ?_, pooled_kernel_bayes hv hw q, he.posterior_interval⟩
  · simpa using he.quotes_nonneg
  · simpa only [Kernel.const_apply, SilentUninformed.seller] using he.deviations p hp

end

section MatchingKernel

variable {Q V : Type*} [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [MeasurableSpace Q] [MeasurableSpace V] [BorelSpace Q] [BorelSpace V]
  [BorelSpace (Q × V)]
variable (G : ProbabilityMeasure Q) (F : ProbabilityMeasure V)
local notation "P" => SilentUninformed.marginalFiber G F

noncomputable section

def rowBuyer (π : P) (Z : C(Q × V, ℝ)) (κ : Kernel Q ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ xp, a xp.2 * (Z xp.1 - xp.2) ∂(π.val.val ⊗ₘ κ.comap Prod.fst measurable_fst)

def rowPayoffs {Z : C(Q × V, ℝ)} {H : ℝ}
    (s : SellerForecast G F Z H) (π : P) (δ : ℝ) : Set Payoff :=
  { z | ∃ (κ : Kernel Q ℝ) (_ : IsMarkovKernel κ) (a m : ℝ → ℝ),
    RowEquilibrium (G : Measure Q) κ (s.mean π) (s.lower G F π) (s.upper G F π) δ a m ∧
    z = (rowBuyer G F π Z κ a, SilentUninformed.seller (κ ∘ₘ (G : Measure Q)) a) }

omit [CompactSpace Q] [CompactSpace V] [BorelSpace Q] [BorelSpace V]
  [BorelSpace (Q × V)] in
theorem SellerForecast.upper_le_bound {Z : C(Q × V, ℝ)} {H : ℝ}
    (s : SellerForecast G F Z H) (π : P) : s.upper G F π ≤ H := by
  have hb : (ae (G : Measure Q)).IsBoundedUnder (· ≥ ·) (s.mean π) :=
    ⟨0, s.nonneg_mean π⟩
  exact Filter.limsup_le_of_le (Filter.IsBounded.isCobounded_le hb) (s.bounded_mean π)

omit [CompactSpace Q] [BorelSpace (Q × V)] in
theorem RowEquilibrium.true_buyer {Z : C(Q × V, ℝ)} {H δ : ℝ}
    {s : SellerForecast G F Z H} {π : P} {κ : Kernel Q ℝ} [IsMarkovKernel κ]
    {a m : ℝ → ℝ} (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc (0 : ℝ) H)
    (e : RowEquilibrium (G : Measure Q) κ (s.mean π) (s.lower G F π) (s.upper G F π) δ a m) :
    rowBuyer G F π Z κ a = buyer (κ ∘ₘ (G : Measure Q)) a m := by
  letI : IsProbabilityMeasure π.val.val := inferInstanceAs (IsProbabilityMeasure (π.val : Measure (Q × V)))
  have hl : 0 ≤ s.lower G F π := by
    have hb : (ae (G : Measure Q)).IsBoundedUnder (· ≤ ·) (s.mean π) :=
      ⟨H, s.bounded_mean π⟩
    exact Filter.le_liminf_of_le (Filter.IsBounded.isCobounded_ge hb) (s.nonneg_mean π)
  have hu : s.upper G F π ≤ H := s.upper_le_bound G F π
  have hν : π.val.val.map Prod.fst = (G : Measure Q) :=
    ((SilentUninformed.fiber_mem_iff G F π.val).mp π.property).1
  have hn : ∀ᵐ p ∂(κ ∘ₘ (G : Measure Q)), 0 ≤ p :=
    Measure.ae_comp_of_ae_ae (measurableSet_le measurable_const measurable_id) e.quotes_nonneg
  have hp := payment_integrable_of_obedience hn e.accept_measurable e.accept_range e.obedience
    (fun p hp => (e.interval p hp).2.trans hu) hH
  have ha (p : ℝ) : ‖a p‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (e.accept_range p).1]
    exact (e.accept_range p).2
  refine true_buyer_eq Z.continuous.measurable
    (fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hZ x).1] using (hZ x).2)
    hν e.accept_measurable e.accept_range e.mean_measurable ?_ hp ?_
  · filter_upwards [hn] with p hpn
    rw [Real.norm_eq_abs, abs_of_nonneg (hl.trans (e.interval p hpn).1)]
    exact (e.interval p hpn).2.trans hu
  · rw [e.bayes a e.accept_measurable ⟨1, fun p => by simpa [Real.norm_eq_abs] using ha p⟩]
    exact quote_test_value Z.continuous.measurable
      (fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hZ x).1] using (hZ x).2)
      (s.measurable_mean π) (by
        filter_upwards [s.nonneg_mean π, s.bounded_mean π] with q hq hqb
        simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hqb)
      e.accept_measurable ha (s.condition π)

omit [CompactSpace Q] [BorelSpace (Q × V)] in
theorem rowPayoffs_subset {Z : C(Q × V, ℝ)} {H δ : ℝ}
    (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc (0 : ℝ) H)
    (s : SellerForecast G F Z H) (π : P) :
    rowPayoffs G F s π δ ⊆
      payoffs (s.lower G F π) (matchedWelfare G F Z π) (s.upper G F π) δ := by
  rintro z ⟨κ, hκ, a, m, e, rfl⟩
  refine ⟨κ ∘ₘ (G : Measure Q), inferInstance, a, m, ?_, ?_⟩
  · exact kernel_to_reduced e.quotes_nonneg e.accept_measurable e.accept_range
      e.obedience e.interim_pricing e.bayes e.interval
      (s.upper_le_bound G F π) hH (s.integrable_mean π) (s.integral_mean G F π)
  · rw [e.true_buyer G F hH hZ]

omit [CompactSpace Q] [BorelSpace (Q × V)] in
theorem rowPayoffs_pooling {Z : C(Q × V, ℝ)} {H : ℝ}
    (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc (0 : ℝ) H)
    (s : SellerForecast G F Z H) (π : P) {p : ℝ}
    (hp : p ∈ Icc (s.lower G F π) (matchedWelfare G F Z π)) :
    (matchedWelfare G F Z π - p, p) ∈ rowPayoffs G F s π 0 := by
  have hl : 0 ≤ s.lower G F π := by
    have hb : (ae (G : Measure Q)).IsBoundedUnder (· ≤ ·) (s.mean π) :=
      ⟨H, s.bounded_mean π⟩
    exact Filter.le_liminf_of_le (Filter.IsBounded.isCobounded_ge hb) (s.nonneg_mean π)
  have hu : matchedWelfare G F Z π ≤ s.upper G F π := by
    rw [← s.integral_mean G F π]
    simpa using integral_mono_ae (s.integrable_mean π)
      (integrable_const (s.upper G F π)) (s.upper_ae G F π)
  have e := row_pooling (s.integrable_mean π) (s.integral_mean G F π) hl hp hu
  refine ⟨Kernel.const Q (Measure.dirac p), inferInstance, _, _, e, ?_⟩
  rw [e.true_buyer G F hH hZ]
  simpa using (pooling_payoffs hl hp hu).2.symm

/-- Theorem 3(b), with arbitrary row-wise Markov quote kernels, price-wise
E1/E4, interim E2, Bayes E3, and payoff evaluated using true realized values.
The displayed condition is mean independence under the implementing matching. -/
theorem theorem3b_silent_matching (Z : C(Q × V, ℝ)) {H : ℝ}
    (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc (0 : ℝ) H) :
    let s := SellerForecast.ofMatching G F Z hH hZ
    {z | robustlyImplements (rowPayoffs G F s) z} =
    {z | ∃ π : P, z = (0, matchedWelfare G F Z π) ∧
      s.mean π =ᵐ[(G : Measure Q)] fun _ => matchedWelfare G F Z π} := by
  let s := SellerForecast.ofMatching G F Z hH hZ
  change {z | robustlyImplements (rowPayoffs G F s) z} = _
  have hlw (π : P) : s.lower G F π ≤ matchedWelfare G F Z π := by
    rw [← s.integral_mean G F π]
    simpa using integral_mono_ae (integrable_const (s.lower G F π))
      (s.integrable_mean π) (s.lower_ae G F π)
  apply theorem3b_matching_of_payoff_sandwich G F s _
    (fun π δ => rowPayoffs_subset G F (δ := δ) hH hZ s π)
  · intro π
    simpa using rowPayoffs_pooling G F hH hZ s π ⟨hlw π, le_rfl⟩
  · intro π
    exact rowPayoffs_pooling G F hH hZ s π ⟨le_rfl, hlw π⟩

end
end MatchingKernel
end ResearchNotes.DistributivePower.SilentSellerInformed
