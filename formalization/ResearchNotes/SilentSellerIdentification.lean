import ResearchNotes.SilentSellerInformed
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Continuous-test identification in the silent seller-informed game

A bounded nonnegative conditional mean is identified by its continuous moments.
This closes the weak-limit step of Theorem 3(b) on the compact matching fiber,
independently of the still separate passage from the full PBE model.
-/

open MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace ResearchNotes.DistributivePower.SilentSellerInformed
noncomputable section

/-- A nonnegative density with the same bounded continuous test integrals as
a constant is almost everywhere equal to that constant. -/
theorem ae_eq_const_of_continuous_moments {Q : Type*} [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [IsFiniteMeasure ν]
    {ζ : Q → ℝ} {w : ℝ} (hζ : Measurable ζ) (hi : Integrable ζ ν)
    (hn : 0 ≤ᵐ[ν] ζ) (hw : 0 ≤ w)
    (ht : ∀ f : Q →ᵇ ℝ,
      (∫ q, f q * ζ q ∂ν) = w * (∫ q, f q ∂ν)) :
    ζ =ᵐ[ν] fun _ => w := by
  let a : Q → ℝ≥0∞ := fun q => ENNReal.ofReal (ζ q)
  let b : Q → ℝ≥0∞ := fun _ => ENNReal.ofReal w
  letI : IsFiniteMeasure (ν.withDensity a) := isFiniteMeasure_withDensity_ofReal hi.2
  letI : IsFiniteMeasure (ν.withDensity b) :=
    isFiniteMeasure_withDensity_ofReal (integrable_const w (μ := ν)).2
  have ha : Measurable a := hζ.ennreal_ofReal
  have hb : Measurable b := measurable_const
  have ha' : ∀ᵐ q ∂ν, a q < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hb' : ∀ᵐ q ∂ν, b q < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hD : ν.withDensity a = ν.withDensity b := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_withDensity_eq_integral_toReal_smul ha ha',
      integral_withDensity_eq_integral_toReal_smul hb hb']
    calc
      _ = ∫ q, f q * ζ q ∂ν := by
        apply integral_congr_ae
        filter_upwards [hn] with q hq
        simp [a, ENNReal.toReal_ofReal hq, smul_eq_mul, mul_comm]
      _ = w * (∫ q, f q ∂ν) := ht f
      _ = _ := by simp [b, ENNReal.toReal_ofReal hw, smul_eq_mul, integral_const_mul]
  have he := (withDensity_eq_iff_of_sigmaFinite ha.aemeasurable hb.aemeasurable).mp hD
  filter_upwards [he, hn] with q hq h
  have hh := congrArg ENNReal.toReal hq
  simpa [a, b, ENNReal.toReal_ofReal h, ENNReal.toReal_ofReal hw] using hh

section CompactMatching
variable {Q V : Type*} [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [MeasurableSpace Q] [MeasurableSpace V] [BorelSpace Q] [BorelSpace V]
  [BorelSpace (Q × V)]
variable (G : ProbabilityMeasure Q) (F : ProbabilityMeasure V)
local notation "P" => SilentUninformed.marginalFiber G F

/-- A measurable version of the seller's forecast, with its defining
conditioning identity against measurable real functions of quality.
The bounds are the bounds on realized values, not restrictions on quotes. -/
structure SellerForecast (Z : C(Q × V, ℝ)) (H : ℝ) where
  mean : P → Q → ℝ
  measurable_mean : ∀ π, Measurable (mean π)
  nonneg_mean : ∀ π, 0 ≤ᵐ[(G : Measure Q)] mean π
  bounded_mean : ∀ π, mean π ≤ᵐ[(G : Measure Q)] fun _ => H
  integrable_mean : ∀ π, Integrable (mean π) (G : Measure Q)
  condition : ∀ (π : P) (f : Q → ℝ), Measurable f →
    (∫ x, f x.1 * Z x ∂π.val.val) = ∫ q, f q * mean π q ∂(G : Measure Q)

/-- A conditional mean can be constructed from the weak matching itself:
weight each pair by value, project to quality, and take the density with
respect to the fixed seller marginal. No continuity of this density is used. -/
def SellerForecast.ofMatching (Z : C(Q × V, ℝ)) {H : ℝ}
    (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc (0 : ℝ) H) :
    SellerForecast G F Z H := by
  let ν : Measure Q := G
  let ρ (π : P) := (π.val.val.withDensity (fun x => ENNReal.ofReal (Z x))).map Prod.fst
  let d (π : P) := (ρ π).rnDeriv ν
  have hm (π : P) : Measurable (d π) := Measure.measurable_rnDeriv _ _
  have hz : Measurable (fun x => ENNReal.ofReal (Z x)) :=
    Z.continuous.measurable.ennreal_ofReal
  have hle (π : P) : ρ π ≤ ENNReal.ofReal H • ν := by
    have ha : π.val.val.withDensity (fun x => ENNReal.ofReal (Z x)) ≤
        π.val.val.withDensity (fun _ => ENNReal.ofReal H) :=
      withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hZ x).2)
    have hb := Measure.map_mono ha (measurable_fst : Measurable (Prod.fst : Q × V → Q))
    rw [withDensity_const, Measure.map_smul] at hb
    have hmarg : π.val.val.map (Prod.fst : Q × V → Q) = ν :=
      ((SilentUninformed.fiber_mem_iff G F π.val).mp π.property).1
    exact hb.trans_eq (congrArg (fun m : Measure Q => ENNReal.ofReal H • m) hmarg)
  have finiteρ (π : P) : IsFiniteMeasure (ρ π) := by
    constructor
    exact (hle π univ).trans_lt (by
      change ENNReal.ofReal H * ν univ < ∞
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have ac (π : P) : ρ π ≪ ν := Measure.absolutelyContinuous_of_le_smul (hle π)
  have hdb (π : P) : d π ≤ᵐ[ν] fun _ => ENNReal.ofReal H := by
    letI := finiteρ π
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hm π)
    intro t ht _
    have hx := hle π t
    dsimp only [d]
    rw [Measure.setLIntegral_rnDeriv' (ac π) ht]
    simpa only [setLIntegral_const, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ] using hx
  have hi (π : P) : Integrable (fun q => (d π q).toReal) ν := by
    letI := finiteρ π
    exact integrable_toReal_of_lintegral_ne_top (hm π).aemeasurable
      ((Measure.lintegral_rnDeriv_le (μ := ρ π) (ν := ν)).trans_lt (measure_lt_top _ _)).ne
  refine ⟨fun π q => (d π q).toReal, fun π => (hm π).ennreal_toReal, ?_, ?_, hi, ?_⟩
  · exact fun _ => Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  · intro π
    filter_upwards [hdb π] with q hq
    simpa only [ENNReal.toReal_ofReal hH] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  · intro π f hf
    letI := finiteρ π
    calc
      _ = ∫ q, f q ∂(ρ π) := by
        unfold ρ
        rw [integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hz
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simp [ENNReal.toReal_ofReal (hZ x).1, smul_eq_mul, mul_comm]
      _ = _ := by
        simpa only [d, smul_eq_mul, mul_comm] using
          (integral_rnDeriv_smul (f := fun q => f q) (ac π)).symm

def matchedWelfare (Z : C(Q × V, ℝ)) (π : P) : ℝ := ∫ x, Z x ∂π.val.val

def SellerForecast.lower {Z : C(Q × V, ℝ)} {H : ℝ} (s : SellerForecast G F Z H)
    (π : P) : ℝ := essInf (s.mean π) (G : Measure Q)

def SellerForecast.upper {Z : C(Q × V, ℝ)} {H : ℝ} (s : SellerForecast G F Z H)
    (π : P) : ℝ := essSup (s.mean π) (G : Measure Q)

omit [CompactSpace Q] [CompactSpace V] [BorelSpace Q] [BorelSpace V] [BorelSpace (Q × V)] in
theorem SellerForecast.integral_mean {Z : C(Q × V, ℝ)} {H : ℝ}
    (s : SellerForecast G F Z H) (π : P) :
    (∫ q, s.mean π q ∂(G : Measure Q)) = matchedWelfare G F Z π := by
  simpa [matchedWelfare] using (s.condition π (fun _ => 1) measurable_const).symm

omit [CompactSpace Q] [CompactSpace V] [BorelSpace Q] [BorelSpace V] [BorelSpace (Q × V)] in
theorem SellerForecast.lower_ae {Z : C(Q × V, ℝ)} {H : ℝ}
    (s : SellerForecast G F Z H) (π : P) : ∀ᵐ q ∂(G : Measure Q), s.lower G F π ≤ s.mean π q := by
  exact ae_essInf_le ⟨0, s.nonneg_mean π⟩

omit [CompactSpace Q] [CompactSpace V] [BorelSpace Q] [BorelSpace V] [BorelSpace (Q × V)] in
theorem SellerForecast.upper_ae {Z : C(Q × V, ℝ)} {H : ℝ}
    (s : SellerForecast G F Z H) (π : P) : ∀ᵐ q ∂(G : Measure Q), s.mean π q ≤ s.upper G F π := by
  exact ae_le_essSup ⟨H, s.bounded_mean π⟩

set_option maxHeartbeats 500000 in
/-- Transfer the characterization to a game whose payoffs map into the
reduced game and which has both exact pooling witnesses. Necessity uses
the two original-game witnesses, not a converse payoff inclusion. -/
theorem theorem3b_matching_of_payoff_sandwich {Z : C(Q × V, ℝ)} {H : ℝ}
    (s : SellerForecast G F Z H) (game : P → ℝ → Set Payoff)
    (included : ∀ π δ, game π δ ⊆
      payoffs (s.lower G F π) (matchedWelfare G F Z π) (s.upper G F π) δ)
    (high : ∀ π, (0, matchedWelfare G F Z π) ∈ game π 0)
    (low : ∀ π, (matchedWelfare G F Z π - s.lower G F π, s.lower G F π) ∈ game π 0) :
    {z | robustlyImplements game z} =
    {z | ∃ π : P, z = (0, matchedWelfare G F Z π) ∧
        s.mean π =ᵐ[(G : Measure Q)] fun _ => matchedWelfare G F Z π} := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp (SilentUninformed.fiber_isCompact G F)
  let w := matchedWelfare G F Z
  let l := s.lower G F
  let u := s.upper G F
  have hl (π : P) : 0 ≤ l π := by
    have hb : (ae (G : Measure Q)).IsBoundedUnder (· ≤ ·) (s.mean π) :=
      ⟨H, s.bounded_mean π⟩
    exact Filter.le_liminf_of_le (Filter.IsBounded.isCobounded_ge hb) (s.nonneg_mean π)
  have hlw (π : P) : l π ≤ w π := by
    calc
      l π = ∫ _ : Q, l π ∂(G : Measure Q) := by simp
      _ ≤ ∫ q, s.mean π q ∂(G : Measure Q) :=
        integral_mono_ae (integrable_const _) (s.integrable_mean π) (s.lower_ae G F π)
      _ = w π := s.integral_mean G F π
  have hwc : Continuous w :=
    (ProbabilityMeasure.continuous_integral_continuousMap Z).comp continuous_subtype_val
  let moment (f : Q →ᵇ ℝ) (π : P) :=
    (∫ x, f x.1 * Z x ∂π.val.val) - w π * (∫ x, f x.1 ∂π.val.val)
  have hm (f : Q →ᵇ ℝ) : Continuous (moment f) :=
    (centered_matching_moment_continuous Z f.toContinuousMap).comp continuous_subtype_val
  have hmap (f : Q →ᵇ ℝ) (π : P) :
      (∫ x, f x.1 ∂π.val.val) = ∫ q, f q ∂(G : Measure Q) := by
    have hf : π.val.val.map (Prod.fst : Q × V → Q) = (G : Measure Q) :=
      ((SilentUninformed.fiber_mem_iff G F π.val).mp π.property).1
    rw [← hf, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have hmom (f : Q →ᵇ ℝ) (π : P) :
      moment f π = (∫ q, f q * s.mean π q ∂(G : Measure Q)) -
        w π * (∫ q, f q ∂(G : Measure Q)) := by
    unfold moment
    rw [s.condition π f f.continuous.measurable, hmap f π]
  have herror (π : P) (f : Q →ᵇ ℝ) :
      |moment f π| ≤ (w π - l π) * (2 * ‖f‖) := by
    rw [hmom f π]
    have hi := f.integrable (μ := (G : Measure Q))
    have hj : Integrable (fun q => f q * s.mean π q) (G : Measure Q) :=
      (s.integrable_mean π).bdd_mul (f.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun q => f.norm_coe_le_norm q)
    have hs : Integrable (fun q => f q * w π) (G : Measure Q) := hi.mul_const _
    have hsplit : (∫ q, f q * (s.mean π q - w π) ∂(G : Measure Q)) =
        (∫ q, f q * s.mean π q ∂(G : Measure Q)) - w π * (∫ q, f q ∂(G : Measure Q)) := by
      simp only [mul_sub]
      rw [integral_sub hj hs, integral_mul_const, mul_comm (w π)]
    rw [← hsplit]
    convert conditional_moment_bound (G : Measure Q) (s.integrable_mean π)
      f.continuous.measurable (s.lower_ae G F π) (s.integral_mean G F π)
      (hlw π) (norm_nonneg f) (fun q => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm q)
      using 1
    ring
  have hid (π : P) (he : ∀ f, moment f π = 0) :
      s.mean π =ᵐ[(G : Measure Q)] fun _ => w π := by
    apply ae_eq_const_of_continuous_moments _ (s.measurable_mean π) (s.integrable_mean π)
      (s.nonneg_mean π) ((hl π).trans (hlw π))
    intro f
    have hf := he f
    rw [hmom f π] at hf
    exact sub_eq_zero.mp hf
  ext z
  constructor
  · intro hz
    obtain ⟨hzero, happ⟩ := implementation_forces_mean_gap_of_pooling high low hz
    obtain ⟨π, hπ, htests⟩ := limit_moments_of_mean_gap hwc
      moment hm (fun f => 2 * ‖f‖) (fun _ => by positivity) herror hzero happ
    exact ⟨π, hπ, hid π htests⟩
  · rintro ⟨π, rfl, hπ⟩
    intro ε hε
    let η := min 1 ((ε / (w π + 2)) ^ 2)
    have hw : 0 ≤ w π := (hl π).trans (hlw π)
    have hn : 0 < w π + 2 := by linarith
    have hη : 0 < η := lt_min zero_lt_one (pow_pos (div_pos hε hn) 2)
    have hl' : l π = w π := (essInf_congr_ae hπ).trans (essInf_const' _)
    have hu' : u π = w π := (essSup_congr_ae hπ).trans (essSup_const' _)
    refine ⟨π, η, hη, ⟨_, high π⟩, ?_⟩
    intro d hd z hz
    have hz' : z ∈ payoffs (l π) (w π) (u π) d := included π d hz
    rw [hl', hu'] at hz'
    obtain ⟨μ, hμ, a, m, heq, rfl⟩ := hz'
    rw [heq.buyer_eq_of_equal_endpoints]
    have h1 : d ≤ 1 := hd.2.trans (min_le_left _ _)
    have h2 : d ≤ (ε / (w π + 2)) ^ 2 := hd.2.trans (min_le_right _ _)
    have hs := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (div_nonneg hε.le hn.le)] at hs
    have hb : (w π + 2) * Real.sqrt d ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hn).mp hs
    have hc := heq.toUninformed.close_payoffs hw le_rfl ⟨hd.1, h1⟩
    exact ⟨hc.1.trans hb, hc.2.trans hb⟩

/-- The compact-matching characterization for the reduced quote game. -/
theorem theorem3b_reduced_matching {Z : C(Q × V, ℝ)} {H : ℝ}
    (s : SellerForecast G F Z H) :
    {z | robustlyImplements (fun (π : P) δ =>
        payoffs (s.lower G F π) (matchedWelfare G F Z π) (s.upper G F π) δ) z} =
    {z | ∃ π : P, z = (0, matchedWelfare G F Z π) ∧
        s.mean π =ᵐ[(G : Measure Q)] fun _ => matchedWelfare G F Z π} := by
  have hb (π : P) : 0 ≤ s.lower G F π ∧
      s.lower G F π ≤ matchedWelfare G F Z π ∧
      matchedWelfare G F Z π ≤ s.upper G F π := by
    have hf : (ae (G : Measure Q)).IsBoundedUnder (· ≤ ·) (s.mean π) :=
      ⟨H, s.bounded_mean π⟩
    refine ⟨Filter.le_liminf_of_le (Filter.IsBounded.isCobounded_ge hf) (s.nonneg_mean π), ?_, ?_⟩
    · rw [← s.integral_mean G F π]
      simpa using integral_mono_ae (integrable_const (s.lower G F π))
        (s.integrable_mean π) (s.lower_ae G F π)
    · rw [← s.integral_mean G F π]
      simpa using integral_mono_ae (s.integrable_mean π)
        (integrable_const (s.upper G F π)) (s.upper_ae G F π)
  apply theorem3b_matching_of_payoff_sandwich G F s _ (fun _ _ => Subset.rfl)
  · intro π
    simpa using pooling_mem (hb π).1 ⟨(hb π).2.1, le_rfl⟩ (hb π).2.2
  · intro π
    exact pooling_mem (hb π).1 ⟨le_rfl, (hb π).2.1⟩ (hb π).2.2

/-- The reduced-game characterization stated entirely in terms of the
given marginals and the continuous nonnegative match value. -/
theorem theorem3b_reduced_silent_matching (Z : C(Q × V, ℝ)) {H : ℝ}
    (hH : 0 ≤ H) (hZ : ∀ x, Z x ∈ Icc (0 : ℝ) H) :
    let s := SellerForecast.ofMatching G F Z hH hZ
    {z | robustlyImplements (fun (π : P) δ =>
        payoffs (s.lower G F π) (matchedWelfare G F Z π) (s.upper G F π) δ) z} =
    {z | ∃ π : P, z = (0, matchedWelfare G F Z π) ∧
        s.mean π =ᵐ[(G : Measure Q)] fun _ => matchedWelfare G F Z π} :=
  theorem3b_reduced_matching G F (SellerForecast.ofMatching G F Z hH hZ)

end CompactMatching

end
end ResearchNotes.DistributivePower.SilentSellerInformed
