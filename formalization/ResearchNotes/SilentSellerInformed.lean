import ResearchNotes.SilentUninformed
import ResearchNotes.SilentMatchingCompact

/-!
# Silent matching with only the seller informed
A reduced quote game. The buyer sees just the quote; E4 bounds its
posterior by the essential endpoints of the seller's conditional mean.
The on-path mean restriction is the tower identity from E3. The pooled
witness below also has the pointwise Bayes value at its sole occupied
quote. The definition uses aggregate seller regret, a necessary
consequence of interim regret since every seller faces the same acceptance.
-/
open MeasureTheory Set
open scoped MeasureTheory
open scoped Topology
namespace ResearchNotes.DistributivePower.SilentSellerInformed
noncomputable section

def buyer (μ : Measure ℝ) (a m : ℝ → ℝ) : ℝ :=
  ∫ p, a p * (m p - p) ∂μ

structure Equilibrium (l w u δ : ℝ) (μ : Measure ℝ) (a m : ℝ → ℝ) : Prop where
  quotes_nonneg : ∀ᵐ p ∂μ, 0 ≤ p
  accept_measurable : Measurable a
  accept_range : ∀ p, a p ∈ Icc (0 : ℝ) 1
  obedience : ∀ p, 0 ≤ p → max (m p - p) 0 ≤ a p * (m p - p) + δ
  deviations : ∀ p, 0 ≤ p → p * a p ≤ SilentUninformed.seller μ a + δ
  posterior_interval : ∀ p, 0 ≤ p → m p ∈ Icc l u
  bayes_mean : (∫ p, m p ∂μ) = w

def threshold (l q p : ℝ) : ℝ := if p ≤ l ∨ p = q then 1 else 0
def pooledMean (l w q p : ℝ) : ℝ := if p = q then w else l

/-- Each price between the seller's essential lower mean and the prior
mean supports full trade at that quote. All seller rows can use this same
quote; E3 on path is the prior mean, and E4 permits the pessimistic lower
endpoint off path. -/
theorem pooling {l w u q : ℝ} (hl : 0 ≤ l) (hq : q ∈ Icc l w) (hu : w ≤ u) :
    Equilibrium l w u 0 (Measure.dirac q) (threshold l q) (pooledMean l w q) := by
  have h0 := hl.trans hq.1
  have hmset : MeasurableSet {p : ℝ | p ≤ l ∨ p = q} :=
    (measurableSet_le measurable_id measurable_const).union (measurableSet_singleton q)
  have hmeas : Measurable (threshold l q) :=
    Measurable.ite hmset measurable_const measurable_const
  have hs : SilentUninformed.seller (Measure.dirac q) (threshold l q) = q := by
    simp [SilentUninformed.seller, threshold]
  refine ⟨?_, hmeas, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ae_dirac_eq] using h0
  · intro p
    by_cases h : p ≤ l ∨ p = q <;> simp [threshold, h]
  · intro p hp
    by_cases h : p = q
    · subst p
      simp [pooledMean, threshold, max_eq_left (sub_nonneg.mpr hq.2)]
    · by_cases hh : p ≤ l
      · simp [pooledMean, h, threshold, hh]
      · simp [pooledMean, h, threshold, hh, max_eq_right (sub_nonpos.mpr (le_of_not_ge hh))]
  · intro p hp
    rw [hs]
    by_cases h : p ≤ l ∨ p = q
    · rcases h with h | rfl
      · simpa [threshold, h] using h.trans hq.1
      · simp [threshold]
    · simpa [threshold, h] using h0
  · intro p hp
    by_cases h : p = q
    · simpa [pooledMean, h] using (show w ∈ Icc l u from ⟨hq.1.trans hq.2, hu⟩)
    · simpa [pooledMean, h] using (show l ∈ Icc l u from ⟨le_rfl, hq.1.trans (hq.2.trans hu)⟩)
  · simp [pooledMean]

theorem pooling_payoffs {l w u q : ℝ} (hl : 0 ≤ l) (hq : q ∈ Icc l w) (hu : w ≤ u) :
    Equilibrium l w u 0 (Measure.dirac q) (threshold l q) (pooledMean l w q) ∧
      (buyer (Measure.dirac q) (threshold l q) (pooledMean l w q),
        SilentUninformed.seller (Measure.dirac q) (threshold l q)) = (w - q, q) := by
  exact ⟨pooling hl hq hu, by simp [buyer, SilentUninformed.seller, threshold, pooledMean]⟩

/-- Equal essential endpoints, as occurs under mean independence, reduce
the game to the constant-posterior case. -/
theorem Equilibrium.toUninformed {w δ : ℝ} {μ : Measure ℝ} {a m : ℝ → ℝ}
    (e : Equilibrium w w w δ μ a m) : SilentUninformed.Equilibrium w δ μ a m := by
  refine ⟨e.quotes_nonneg, e.accept_measurable, e.accept_range, e.obedience, e.deviations, ?_⟩
  intro p l u hp h
  have h' := e.posterior_interval p hp
  rw [le_antisymm h'.2 h'.1]
  exact h

theorem Equilibrium.buyer_eq_of_equal_endpoints {w δ : ℝ} {μ : Measure ℝ} {a m : ℝ → ℝ}
    (e : Equilibrium w w w δ μ a m) : buyer μ a m = SilentUninformed.buyer w μ a := by
  unfold buyer SilentUninformed.buyer
  apply integral_congr_ae
  filter_upwards [e.quotes_nonneg] with p hp
  rw [e.toUninformed.posterior_eq hp]

def payoffs (l w u δ : ℝ) : Set Payoff :=
  {z | ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (a m : ℝ → ℝ),
    Equilibrium l w u δ μ a m ∧ z = (buyer μ a m, SilentUninformed.seller μ a)}

theorem pooling_mem {l w u q : ℝ} (hl : 0 ≤ l) (hq : q ∈ Icc l w) (hu : w ≤ u) :
    (w - q, q) ∈ payoffs l w u 0 := by
  have h := pooling_payoffs hl hq hu
  exact ⟨Measure.dirac q, inferInstance, threshold l q, pooledMean l w q, h.1, h.2.symm⟩

/-- Necessary restriction in Definition 2: any successful approximating
family must close the gap between the essential lower seller mean and the
prior mean. It must also drive buyer surplus to zero. -/
theorem implementation_forces_mean_gap_of_pooling {P : Type*} {l w : P → ℝ}
    {game : P → ℝ → Set Payoff}
    (high : ∀ p, (0, w p) ∈ game p 0)
    (low : ∀ p, (w p - l p, l p) ∈ game p 0)
    {z : Payoff} (hz : robustlyImplements game z) :
    z.1 = 0 ∧ ∀ ε > 0, ∃ p, |w p - z.2| ≤ ε ∧ w p - l p ≤ 2 * ε := by
  have h : ∀ ε > 0, |z.1| ≤ ε ∧ ∃ p, |w p - z.2| ≤ ε ∧ w p - l p ≤ 2 * ε := by
    intro ε hε
    obtain ⟨p, η, hη, _, hall⟩ := hz ε hε
    have hδ : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
    have h1 := hall 0 hδ _ (high p)
    have h2 := hall 0 hδ _ (low p)
    refine ⟨?_, p, h1.2, ?_⟩
    · simpa using h1.1
    · have hw := (abs_le.mp h1.2).2
      have hlow := (abs_le.mp h2.2).1
      linarith
  refine ⟨?_, fun ε hε => (h ε hε).2⟩
  by_contra hn
  have hp : 0 < |z.1| := abs_pos.mpr hn
  have ha := (h (|z.1| / 2) (by positivity)).1
  linarith

theorem implementation_forces_mean_gap {P : Type*} {l w u : P → ℝ}
    (hl : ∀ p, 0 ≤ l p) (hlw : ∀ p, l p ≤ w p) (hwu : ∀ p, w p ≤ u p)
    {z : Payoff} (hz : robustlyImplements (fun p δ => payoffs (l p) (w p) (u p) δ) z) :
    z.1 = 0 ∧ ∀ ε > 0, ∃ p, |w p - z.2| ≤ ε ∧ w p - l p ≤ 2 * ε :=
  implementation_forces_mean_gap_of_pooling
    (fun p => by simpa using pooling_mem (hl p) ⟨hlw p, le_rfl⟩ (hwu p))
    (fun p => pooling_mem (hl p) ⟨le_rfl, hlw p⟩ (hwu p)) hz

/-- Any matching whose seller conditional means are constant robustly
implements its full-extraction payoff, in this reduced equilibrium set. -/
theorem implements_of_equal_endpoints {P : Type*} {l w u : P → ℝ} (p : P)
    (hl : l p = w p) (hu : u p = w p) (hw : 0 ≤ w p) :
    robustlyImplements (fun p δ => payoffs (l p) (w p) (u p) δ) (0, w p) := by
  intro ε hε
  let η := min 1 ((ε / (w p + 2)) ^ 2)
  have hden : 0 < w p + 2 := by linarith
  have heta : 0 < η := lt_min zero_lt_one (pow_pos (div_pos hε hden) 2)
  refine ⟨p, η, heta, ?_, ?_⟩
  · change (payoffs (l p) (w p) (u p) 0).Nonempty
    rw [hl, hu]
    exact ⟨(0, w p), by simpa using
      (pooling_mem (q := w p) hw ⟨le_rfl, le_rfl⟩ le_rfl)⟩
  · intro δ hδ z hz
    change z ∈ payoffs (l p) (w p) (u p) δ at hz
    rw [hl, hu] at hz
    obtain ⟨μ, hμ, a, m, he, rfl⟩ := hz
    rw [he.buyer_eq_of_equal_endpoints]
    have h1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
    have h2 : δ ≤ (ε / (w p + 2)) ^ 2 := hδ.2.trans (min_le_right _ _)
    have hs := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (div_nonneg hε.le hden.le)] at hs
    have hbound : (w p + 2) * Real.sqrt δ ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hden).mp hs
    have hc := he.toUninformed.close_payoffs hw (le_refl (w p)) ⟨hδ.1, h1⟩
    exact ⟨hc.1.trans hbound, hc.2.trans hbound⟩

/-- A lower bound on the seller conditional mean and its fixed prior
mean control every bounded test, not only the mean itself. -/
theorem conditional_moment_bound {Q : Type*} [MeasurableSpace Q] (ν : Measure Q)
    [IsProbabilityMeasure ν] {ζ f : Q → ℝ} {l w C : ℝ}
    (hζ : Integrable ζ ν) (hf : Measurable f) (hlo : ∀ᵐ q ∂ν, l ≤ ζ q)
    (hmean : (∫ q, ζ q ∂ν) = w) (hwl : l ≤ w)
    (hC : 0 ≤ C) (hbound : ∀ q, |f q| ≤ C) :
    |∫ q, f q * (ζ q - w) ∂ν| ≤ 2 * (w - l) * C := by
  have hg : Integrable (fun q => ζ q - l) ν := hζ.sub (integrable_const l)
  have hmajor : Integrable (fun q => C * ((ζ q - l) + (w - l))) ν :=
    (hg.add (integrable_const (w - l))).const_mul C
  have hpoint : ∀ᵐ q ∂ν, |f q * (ζ q - w)| ≤ C * ((ζ q - l) + (w - l)) :=
    hlo.mono fun q hq => by
      have hsplit : ζ q - w = (ζ q - l) + (-(w - l)) := by ring
      have hj := abs_add_le (ζ q - l) (-(w - l))
      rw [← hsplit, abs_neg, abs_of_nonneg (sub_nonneg.mpr hq),
        abs_of_nonneg (sub_nonneg.mpr hwl)] at hj
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hbound q) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hj hC)
  have hint : Integrable (fun q => f q * (ζ q - w)) ν := hmajor.mono'
    (hf.aestronglyMeasurable.mul (hζ.sub (integrable_const w)).aestronglyMeasurable)
    (by simpa only [Real.norm_eq_abs] using hpoint)
  calc
    _ ≤ ∫ q, |f q * (ζ q - w)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ q, C * ((ζ q - l) + (w - l)) ∂ν := integral_mono_ae hint.abs hmajor hpoint
    _ = _ := by
      rw [integral_const_mul, integral_add hg (integrable_const (w - l)),
        integral_sub hζ (integrable_const l), hmean]
      simp
      ring

/-- The limiting-matching step of Theorem 3(b), in continuous moment
coordinates. The bound on each moment is supplied by the essential lower
seller mean; equality of the moments identifies mean independence. -/
theorem limit_moments_of_mean_gap {P I : Type*} [TopologicalSpace P] [CompactSpace P]
    {l w : P → ℝ} (hwc : Continuous w)
    (moment : I → P → ℝ) (hm : ∀ i, Continuous (moment i))
    (bound : I → ℝ) (hb : ∀ i, 0 ≤ bound i)
    (herror : ∀ p i, |moment i p| ≤ (w p - l p) * bound i)
    {z : Payoff} (hzero : z.1 = 0)
    (happ : ∀ ε > 0, ∃ p, |w p - z.2| ≤ ε ∧ w p - l p ≤ 2 * ε) :
    ∃ p, z = (0, w p) ∧ ∀ i, moment i p = 0 := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hep (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hed (n : ℕ) : e (n + 1) ≤ e n := by
    dsimp [e]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let t (n : ℕ) : Set P :=
    {p | |w p - z.2| ≤ e n} ∩ ⋂ i, {p | |moment i p| ≤ 2 * e n * bound i}
  have hclosed (n : ℕ) : IsClosed (t n) :=
    (isClosed_le (hwc.sub continuous_const).abs continuous_const).inter
      (isClosed_iInter fun i => isClosed_le (hm i).abs continuous_const)
  have hn (n : ℕ) : (t n).Nonempty := by
    obtain ⟨p, h1, h2⟩ := happ (e n) (hep n)
    exact ⟨p, h1, mem_iInter.mpr fun i =>
      (herror p i).trans (mul_le_mul_of_nonneg_right h2 (hb i))⟩
  have hd (n : ℕ) : t (n + 1) ⊆ t n := by
    rintro p ⟨h1, h2⟩
    exact ⟨h1.trans (hed n), mem_iInter.mpr fun i =>
      (mem_iInter.mp h2 i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hed n) (by norm_num)) (hb i))⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hd hn (hclosed 0).isCompact hclosed
  have hzlim : Filter.Tendsto e Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft : |w p - z.2| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hzlim fun n => (mem_iInter.mp hp n).1
  refine ⟨p, Prod.ext hzero ?_, fun i => ?_⟩
  · have h := abs_nonpos_iff.mp hleft
    linarith
  · suffices h : |moment i p| ≤ 0 from abs_nonpos_iff.mp h
    have ht : Filter.Tendsto (fun n => 2 * e n * bound i) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hzlim).mul
        (tendsto_const_nhds (x := bound i))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n =>
      mem_iInter.mp (mem_iInter.mp hp n).2 i

theorem limit_moments_of_implementation {P I : Type*} [TopologicalSpace P] [CompactSpace P]
    {l w u : P → ℝ} (hl : ∀ p, 0 ≤ l p) (hlw : ∀ p, l p ≤ w p)
    (hwu : ∀ p, w p ≤ u p) (hwc : Continuous w)
    (moment : I → P → ℝ) (hm : ∀ i, Continuous (moment i))
    (bound : I → ℝ) (hb : ∀ i, 0 ≤ bound i)
    (herror : ∀ p i, |moment i p| ≤ (w p - l p) * bound i)
    {z : Payoff} (hz : robustlyImplements (fun p δ => payoffs (l p) (w p) (u p) δ) z) :
    ∃ p, z = (0, w p) ∧ ∀ i, moment i p = 0 := by
  obtain ⟨hzero, happ⟩ := implementation_forces_mean_gap hl hlw hwu hz
  exact limit_moments_of_mean_gap hwc moment hm bound hb herror hzero happ

/-- A characterization conditional on the continuous moment test for
mean independence connecting back to essential endpoints. -/
theorem region_of_moment_test {P I : Type*} [TopologicalSpace P] [CompactSpace P]
    {l w u : P → ℝ} (hl : ∀ p, 0 ≤ l p) (hlw : ∀ p, l p ≤ w p)
    (hwu : ∀ p, w p ≤ u p) (hwc : Continuous w)
    (moment : I → P → ℝ) (hm : ∀ i, Continuous (moment i))
    (bound : I → ℝ) (hb : ∀ i, 0 ≤ bound i)
    (herror : ∀ p i, |moment i p| ≤ (w p - l p) * bound i)
    (hidentify : ∀ p, (∀ i, moment i p = 0) → l p = w p ∧ u p = w p) :
    {z | robustlyImplements (fun p δ => payoffs (l p) (w p) (u p) δ) z} =
      {z | ∃ p, z = (0, w p) ∧ l p = w p ∧ u p = w p} := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, h, hmom⟩ :=
      limit_moments_of_implementation hl hlw hwu hwc moment hm bound hb herror hz
    exact ⟨p, h, hidentify p hmom⟩
  · rintro ⟨p, rfl, h₁, h₂⟩
    exact implements_of_equal_endpoints p h₁ h₂ ((hl p).trans (hlw p))

section MatchingMoments
variable {Q V : Type*} [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [MeasurableSpace Q] [MeasurableSpace V] [BorelSpace Q] [BorelSpace V]

/-- The product-space moment used to test mean independence is continuous
in the weak topology, before imposing the fixed marginals. -/
theorem centered_matching_moment_continuous (Z : C(Q × V, ℝ)) (f : C(Q, ℝ)) :
    Continuous (fun π : ProbabilityMeasure (Q × V) =>
      (∫ x, f x.1 * Z x ∂π.val) -
        (∫ x, Z x ∂π.val) * (∫ x, f x.1 ∂π.val)) := by
  let f₁ : C(Q × V, ℝ) := f.comp ⟨Prod.fst, continuous_fst⟩
  have h₁ := ProbabilityMeasure.continuous_integral_continuousMap (f₁ * Z)
  have h₂ := ProbabilityMeasure.continuous_integral_continuousMap Z
  have h₃ := ProbabilityMeasure.continuous_integral_continuousMap f₁
  exact h₁.sub (h₂.mul h₃)

end MatchingMoments

end
end ResearchNotes.DistributivePower.SilentSellerInformed
