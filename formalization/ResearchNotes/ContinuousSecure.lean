import ResearchNotes.SecureKernel
import ResearchNotes.FiniteChoice
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous price tests for conditional secure profit

Appendix B.1: finite price grids and inner regularity allow continuous
price tests to approximate the actual conditional monopoly revenue.
Strict acceptance makes the resulting revenue lower semicontinuous in
the joint law (even at atoms).
-/
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal
namespace ResearchNotes.DistributivePower
noncomputable section

variable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]

def strictQuote (K : Kernel I Ω) (L : Ω → ℝ) (p : ℝ) (i : I) : ℝ :=
  p * Pricing.strictTail (K i) L p

theorem strictQuote_bounds (K : Kernel I Ω) [IsMarkovKernel K] (L : Ω → ℝ)
    {H p : ℝ} (hp : p ∈ Icc (0 : ℝ) H) (i : I) :
    strictQuote K L p i ∈ Icc (0 : ℝ) H := by
  refine ⟨mul_nonneg hp.1 ENNReal.toReal_nonneg, ?_⟩
  exact (mul_le_of_le_one_right hp.1
    ((Pricing.strictTail_le_weakTail _ _ _).trans (Pricing.weakTail_le_one _ _ _))).trans hp.2

theorem strictQuote_le_secure (H : ℝ) (K : Kernel I Ω) [IsMarkovKernel K] (L : Ω → ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) H) (i : I) :
    strictQuote K L p i ≤ conditionalSecure H K L i := by
  exact (mul_le_mul_of_nonneg_left (Pricing.strictTail_le_weakTail _ _ _) hp.1).trans
    (Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one _ _) hp)

theorem strictQuote_measurable (K : Kernel I Ω) (L : Ω → ℝ) (hL : Measurable L) (p : ℝ) :
    Measurable (strictQuote K L p) :=
  measurable_const.mul ((K.measurable_coe (measurableSet_lt measurable_const hL)).ennreal_toReal)

private theorem strict_grid (H : ℝ) (hH : 0 ≤ H) (d : ℝ) (hd : 0 < d) :
    ∃ N : ℕ, ∃ price : Fin (N+1) → ℝ,
      (∀ j, price j ∈ Icc (0 : ℝ) H) ∧
      ∀ p ∈ Icc (0 : ℝ) H, ∃ j, price j ≤ p ∧
        p - price j ≤ 2*d ∧ (p = 0 ∨ price j < p) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (H/d)
  let price : Fin (N+1) → ℝ := fun j => min H (max 0 ((j.val:ℝ)*d-d))
  refine ⟨N,price,fun j => ⟨le_min hH (le_max_left _ _),min_le_left _ _⟩,?_⟩
  intro p hp
  let k := ⌊p/d⌋₊
  have hlo : (k:ℝ) ≤ p/d := Nat.floor_le (div_nonneg hp.1 hd.le)
  have hhi : p/d < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkN : k ≤ N := by
    exact_mod_cast (hlo.trans ((div_le_div_of_nonneg_right hp.2 hd.le).trans hN.le))
  have h1 := (le_div_iff₀ hd).mp hlo
  have h2 := (div_lt_iff₀ hd).mp hhi
  let j : Fin (N+1) := ⟨k,Nat.lt_succ_of_le hkN⟩
  have he : price j = max 0 ((k:ℝ)*d-d) := by
    unfold price j
    apply min_eq_right
    exact max_le hH (by linarith [hp.2])
  refine ⟨j,?_,?_,?_⟩
  · rw [he]; exact max_le hp.1 (by linarith)
  · rw [he]; linarith [le_max_right 0 ((k:ℝ)*d-d)]
  · by_cases h : p=0
    · exact Or.inl h
    · right; rw [he]; exact max_lt (lt_of_le_of_ne hp.1 (Ne.symm h)) (by linarith)

theorem finite_strict_approx (H : ℝ) (hH : 0 ≤ H) (d : ℝ) (hd : 0 < d)
    (K : Kernel I Ω) [IsMarkovKernel K] (L : Ω → ℝ) (hL : Measurable L) :
    ∃ N : ℕ, ∃ price : Fin (N+1) → ℝ, ∃ pick : I → Fin (N+1),
      (∀ j, price j ∈ Icc (0 : ℝ) H) ∧ Measurable pick ∧
      ∀ i, conditionalSecure H K L i ≤ strictQuote K L (price (pick i)) i + 2*d := by
  obtain ⟨N,price,hp,hgrid⟩ := strict_grid H hH d hd
  let score := fun j => strictQuote K L (price j)
  obtain ⟨pick,hpick,_,_,hmax⟩ :=
    exists_measurable_finite_maximizer (Finset.univ : Finset (Fin (N+1)))
      Finset.univ_nonempty score (fun j _ => strictQuote_measurable K L hL (price j))
  refine ⟨N,price,pick,hp,hpick,fun i => ?_⟩
  apply Pricing.value_le hH
  intro p hpp
  obtain ⟨j,hjp,herr,hpos⟩ := hgrid p hpp
  have hm := hmax j (Finset.mem_univ _) i
  rcases hpos with rfl | hj
  · simp [Pricing.quoteRevenue]
    linarith [(strictQuote_bounds K L (hp (pick i)) i).1]
  · have ht : Pricing.weakTail (K i) L p ≤ Pricing.strictTail (K i) L (price j) :=
      measureReal_mono (fun x hx => lt_of_lt_of_le hj hx)
    unfold score at hm
    calc
      Pricing.quoteRevenue (Pricing.weakTail (K i) L) p =
          price j * Pricing.weakTail (K i) L p +
          (p-price j)*Pricing.weakTail (K i) L p := by unfold Pricing.quoteRevenue; ring
      _ ≤ strictQuote K L (price j) i + (p-price j) :=
        add_le_add (mul_le_mul_of_nonneg_left ht (hp j).1)
          (mul_le_of_le_one_right (sub_nonneg.mpr hjp) (Pricing.weakTail_le_one _ _ _))
      _ ≤ _ := by linarith

section ContinuousApprox
variable [MetricSpace I] [CompactSpace I] [BorelSpace I]
variable (μ : Measure I) [IsProbabilityMeasure μ]

/-- A finite measurable price rule agrees with a continuous bounded rule
outside a set of arbitrarily small marginal probability. The proof uses
compact inner approximations to its finitely many fibers and Urysohn. -/
theorem finite_price_continuous_approx {N : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (price : Fin (N+1) → ℝ) (hp : ∀ j, price j ∈ Icc (0 : ℝ) H)
    (pick : I → Fin (N+1)) (hm : Measurable pick)
    (ε : ℝ) (he : 0 < ε) :
    ∃ p : C(I,ℝ), (∀ i, p i ∈ Icc (0 : ℝ) H) ∧
      μ.real {i | p i ≠ price (pick i)} ≤ ε := by
  classical
  let A := fun j : Fin (N+1) => pick ⁻¹' {j}
  let e := ε / (N+1 : ℝ)
  have he' : 0 < e := div_pos he (by positivity)
  have hA (j) : MeasurableSet (A j) := hm (measurableSet_singleton j)
  have hex (j) : ∃ C : Set I, C ⊆ A j ∧ IsCompact C ∧ μ (A j \ C) < ENNReal.ofReal e :=
    (hA j).exists_isCompact_diff_lt (measure_ne_top _ _) (by simpa using he')
  choose C hsub hC hsmall using hex
  let other := fun j : Fin (N+1) => ⋃ k : {k : Fin (N+1) // k ≠ j}, C k
  have hother (j) : IsClosed (other j) := isClosed_iUnion_of_finite (fun k => (hC k).isClosed)
  have hdis (j) : Disjoint (other j) (C j) := by
    apply Set.disjoint_left.mpr
    intro x hx hxc
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have h1 : pick x = k.val := hsub k hk
    have h2 : pick x = j := hsub j hxc
    exact k.property (h1.symm.trans h2)
  have hf (j) := exists_continuous_zero_one_of_isClosed (hother j) (hC j).isClosed (hdis j)
  choose f hf0 hf1 hfb using hf
  let p : C(I,ℝ) := ⟨fun i => min H (∑ j, price j * f j i),
    continuous_const.min (continuous_finset_sum _ (fun j _ => continuous_const.mul (f j).continuous))⟩
  have hp' (i) : p i ∈ Icc (0 : ℝ) H := by
    exact ⟨le_min hH (Finset.sum_nonneg (fun j _ => mul_nonneg (hp j).1 (hfb j i).1)),min_le_left _ _⟩
  have heq (j) (i) (hi : i ∈ C j) : p i = price j := by
    have eq : (∑ k, price k * f k i) = price j := by
      rw [Finset.sum_eq_single j]
      · rw [show f j i = 1 from hf1 j hi, mul_one]
      · intro k _ hk
        have hio : i ∈ other k := mem_iUnion.mpr ⟨⟨j,Ne.symm hk⟩,hi⟩
        rw [show f k i = 0 from hf0 k hio, mul_zero]
      · simp
    change min H (∑ k, price k * f k i) = price j
    rw [eq, min_eq_right (hp j).2]
  refine ⟨p,hp',?_⟩
  have hsubset : {i | p i ≠ price (pick i)} ⊆ ⋃ j, A j \ C j := by
    intro i hi
    apply mem_iUnion.mpr
    refine ⟨pick i, rfl, ?_⟩
    intro hc
    exact hi (heq _ _ hc)
  calc
    μ.real {i | p i ≠ price (pick i)} ≤ μ.real (⋃ j, A j \ C j) := measureReal_mono hsubset
    _ ≤ ∑ j, μ.real (A j \ C j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (N+1), e := Finset.sum_le_sum (fun j _ => by
      apply le_of_lt
      have hh := ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top |>.2 (hsmall j)
      rwa [ENNReal.toReal_ofReal he'.le] at hh)
    _ = ε := by simp [e]; field_simp

end ContinuousApprox

def strictTrade (L : Ω → ℝ) (p : I → ℝ) (x : I × Ω) : ℝ :=
  if p x.1 < L x.2 then p x.1 else 0

theorem strictTrade_measurable (L : Ω → ℝ) (hL : Measurable L)
    (p : I → ℝ) (hp : Measurable p) : Measurable (strictTrade L p) :=
  Measurable.ite (measurableSet_lt (hp.comp measurable_fst) (hL.comp measurable_snd))
    (hp.comp measurable_fst) measurable_const

theorem strictTrade_bounds (L : Ω → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) H) (x : I × Ω) :
    strictTrade L p x ∈ Icc (0 : ℝ) H := by
  unfold strictTrade
  split_ifs <;> simp_all

theorem strictTrade_integral (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (L : Ω → ℝ) (hL : Measurable L)
    {H : ℝ} (hH : 0 ≤ H) (p : I → ℝ) (hp : Measurable p)
    (hb : ∀ i, p i ∈ Icc (0 : ℝ) H) :
    (∫ x, strictTrade L p x ∂(μ ⊗ₘ K)) =
      ∫ i, strictQuote K L (p i) i ∂μ := by
  have hint : Integrable (strictTrade L p) (μ ⊗ₘ K) :=
    Integrable.of_bound (strictTrade_measurable L hL p hp).aestronglyMeasurable H
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (strictTrade_bounds L hH p hb x).1]
        exact (strictTrade_bounds L hH p hb x).2)
  rw [Measure.integral_compProd hint]
  apply integral_congr_ae
  filter_upwards [] with i
  have hfun : (fun x => strictTrade L p (i,x)) = {x | p i < L x}.indicator (fun _ => p i) := by
    funext x; simp [strictTrade,Set.indicator]
  rw [hfun,integral_indicator_const _ (measurableSet_lt measurable_const hL)]
  simp [strictQuote,Pricing.strictTail,smul_eq_mul,mul_comm]

theorem strictQuote_variable_measurable (K : Kernel I Ω) [IsMarkovKernel K]
    (L : Ω → ℝ) (hL : Measurable L) (p : I → ℝ) (hp : Measurable p) :
    Measurable (fun i => strictQuote K L (p i) i) := by
  have hm : Measurable (fun i => ∫ x, strictTrade L p (i,x) ∂K i) :=
    ((strictTrade_measurable L hL p hp).stronglyMeasurable.integral_kernel_prod_right'
      (κ := K)).measurable
  convert hm using 1
  funext i
  have hfun : (fun x => strictTrade L p (i,x)) = {x | p i < L x}.indicator (fun _ => p i) := by
    funext x; simp [strictTrade,Set.indicator]
  rw [hfun,integral_indicator_const _ (measurableSet_lt measurable_const hL)]
  simp [strictQuote,Pricing.strictTail,smul_eq_mul,mul_comm]

section
variable [MetricSpace I] [CompactSpace I] [BorelSpace I]
variable (μ : Measure I) [IsProbabilityMeasure μ]

/-- The strict-trade payoff of a continuous nonnegative bounded price
test is at most the conditional secure profit of the actual kernel. -/
theorem continuous_test_le (H : ℝ) (hH : 0 ≤ H) (K : Kernel I Ω) [IsMarkovKernel K]
    (L : Ω → ℝ) (hL : Measurable L) (p : C(I,ℝ)) (hp : ∀ i, p i ∈ Icc (0 : ℝ) H) :
    (∫ x, strictTrade L p x ∂(μ ⊗ₘ K)) ≤ ∫ i, conditionalSecure H K L i ∂μ := by
  rw [strictTrade_integral μ K L hL hH p p.continuous.measurable hp]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall (fun i => (strictQuote_bounds K L (hp i) i).1)
  · apply Integrable.of_bound (conditionalSecure_measurable H hH K L hL).aestronglyMeasurable H
    exact Eventually.of_forall (fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH K L i).1]
      exact (conditionalSecure_bounds H hH K L i).2)
  · exact Eventually.of_forall (fun i => strictQuote_le_secure H K L (hp i) i)

/-- Continuous price tests approach conditional secure profit arbitrarily
closely, on an arbitrary compact metric information space and arbitrary
Markov valuation kernel, with no atomlessness assumption. -/
theorem continuous_test_approx (H : ℝ) (hH : 0 ≤ H) (K : Kernel I Ω) [IsMarkovKernel K]
    (L : Ω → ℝ) (hL : Measurable L) (ε : ℝ) (he : 0 < ε) :
    ∃ p : C(I,ℝ), (∀ i, p i ∈ Icc (0 : ℝ) H) ∧
      (∫ i, conditionalSecure H K L i ∂μ) ≤ (∫ x, strictTrade L p x ∂(μ ⊗ₘ K)) + ε := by
  let d := ε/4
  let e := ε/(2*(H+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have he' : 0 < e := by dsimp [e]; positivity
  obtain ⟨N,price,pick,hp,hm,happrox⟩ := finite_strict_approx H hH d hd K L hL
  obtain ⟨p,hpb,hbad⟩ := finite_price_continuous_approx μ hH price hp pick hm e he'
  let q := fun i => price (pick i)
  have hq : Measurable q := (measurable_of_finite price).comp hm
  let A := {i | p i ≠ q i}
  have hA : MeasurableSet A := (measurableSet_eq_fun p.continuous.measurable hq).compl
  let f := fun i => strictQuote K L (q i) i
  let g := fun i => strictQuote K L (p i) i
  have hf : Integrable f μ := Integrable.of_bound
    (strictQuote_variable_measurable K L hL q hq).aestronglyMeasurable H
    (Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (strictQuote_bounds K L (hp (pick i)) i).1]
      exact (strictQuote_bounds K L (hp (pick i)) i).2)
  have hg : Integrable g μ := Integrable.of_bound
    (strictQuote_variable_measurable K L hL p p.continuous.measurable).aestronglyMeasurable H
    (Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (strictQuote_bounds K L (hpb i) i).1]
      exact (strictQuote_bounds K L (hpb i) i).2)
  have hK : Integrable (conditionalSecure H K L) μ := Integrable.of_bound
    (conditionalSecure_measurable H hH K L hL).aestronglyMeasurable H
    (Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH K L i).1]
      exact (conditionalSecure_bounds H hH K L i).2)
  have h1 := integral_mono hK (hf.add (integrable_const (2*d))) happrox
  change (∫ i, conditionalSecure H K L i ∂μ) ≤ ∫ i, f i + 2*d ∂μ at h1
  rw [integral_add hf (integrable_const (2*d)),integral_const] at h1
  simp only [probReal_univ,one_smul] at h1
  have h2 : (∫ i, f i ∂μ) ≤ (∫ i, g i ∂μ) + H*e := by
    have hi := (integrable_const (μ := μ) H).indicator hA
    have hmono := integral_mono hf (hg.add hi) (fun i => by
      change f i ≤ g i + A.indicator (fun _ => H) i
      by_cases h : i ∈ A
      · rw [Set.indicator_of_mem h]
        exact (strictQuote_bounds K L (hp (pick i)) i).2.trans
          (le_add_of_nonneg_left (strictQuote_bounds K L (hpb i) i).1)
      · rw [Set.indicator_of_notMem h,add_zero]
        have heq : p i = q i := not_ne_iff.mp h
        simp [f,g,heq])
    change (∫ i, f i ∂μ) ≤ ∫ i, g i + A.indicator (fun _ => H) i ∂μ at hmono
    rw [integral_add hg hi,integral_indicator_const _ hA,smul_eq_mul] at hmono
    change μ.real A ≤ e at hbad
    linarith [mul_le_mul_of_nonneg_right hbad hH]
  refine ⟨p,hpb,?_⟩
  rw [strictTrade_integral μ K L hL hH p p.continuous.measurable hpb]
  change _ ≤ (∫ i, g i ∂μ) + ε
  have h3 : H*e ≤ ε/2 := by
    dsimp [e]
    have hpos : 0 < 2*(H+1) := by positivity
    -- the denominator is positive; compare the fraction directly
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpos).2
    nlinarith
  dsimp [d] at h1
  linarith

end

section Weak
variable [MetricSpace I] [CompactSpace I] [BorelSpace I]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [BorelSpace (I × Ω)]

def priceRamp (L : Ω → ℝ) (p : I → ℝ) (n : ℕ) (x : I × Ω) : ℝ :=
  p x.1 * min 1 (max 0 ((n:ℝ) * (L x.2-p x.1)))

theorem priceRamp_continuous (L : C(Ω,ℝ)) (p : C(I,ℝ)) (n : ℕ) :
    Continuous (priceRamp L p n) :=
  (p.continuous.comp continuous_fst).mul
    (continuous_const.min (continuous_const.max (continuous_const.mul
      ((L.continuous.comp continuous_snd).sub (p.continuous.comp continuous_fst)))))

theorem priceRamp_bounds (L : Ω → ℝ) {H : ℝ} (hH : 0 ≤ H) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) H) (n : ℕ) (x : I × Ω) :
    0 ≤ priceRamp L p n x ∧ priceRamp L p n x ≤ strictTrade L p x := by
  have h0 : 0 ≤ min (1:ℝ) (max 0 ((n:ℝ)*(L x.2-p x.1))) := le_min zero_le_one (le_max_left _ _)
  refine ⟨mul_nonneg (hp x.1).1 h0,?_⟩
  by_cases h : p x.1 < L x.2
  · unfold priceRamp strictTrade
    rw [if_pos h]
    exact mul_le_of_le_one_right (hp x.1).1 (min_le_left _ _)
  · have hm : (n:ℝ)*(L x.2-p x.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (le_of_not_gt h))
    simp [priceRamp,strictTrade,h,max_eq_left hm]

theorem priceRamp_tendsto (L : Ω → ℝ) (p : I → ℝ) (x : I × Ω) :
    Tendsto (fun n => priceRamp L p n x) atTop (𝓝 (strictTrade L p x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : p x.1 < L x.2
  · obtain ⟨N,hN⟩ := exists_nat_gt (1/(L x.2-p x.1))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : 1 ≤ (n:ℝ)*(L x.2-p x.1) := by
      have hn' : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
      have hz := (div_lt_iff₀ (sub_pos.mpr h)).mp hN
      exact hz.le.trans (mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr h.le))
    have hm : 1 ≤ max 0 ((n:ℝ)*(L x.2-p x.1)) := hle.trans (le_max_right _ _)
    simp [priceRamp,strictTrade,h,min_eq_left hle]
  · filter_upwards [] with n
    have hm : (n:ℝ)*(L x.2-p x.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (le_of_not_gt h))
    simp [priceRamp,strictTrade,h,max_eq_left hm]

/-- Each continuous strict-price test is lower semicontinuous as a
function of the joint probability measure. Continuous clipped ramps
approximate the strict trade payoff from below, including at ties. -/
theorem continuous_test_lsc (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ)) (p : C(I,ℝ))
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) H) :
    LowerSemicontinuous (fun π : ProbabilityMeasure (I × Ω) =>
      ∫ x, strictTrade L p x ∂(π : Measure (I × Ω))) := by
  let G := fun (n : ℕ) (π : ProbabilityMeasure (I × Ω)) => ∫ x, priceRamp L p n x ∂(π : Measure (I × Ω))
  let F := fun π : ProbabilityMeasure (I × Ω) => ∫ x, strictTrade L p x ∂(π : Measure (I × Ω))
  have hG (n) : Continuous (G n) :=
    ProbabilityMeasure.continuous_integral_continuousMap (⟨_,priceRamp_continuous L p n⟩ : C(I × Ω,ℝ))
  have hbound (n) (π : ProbabilityMeasure (I × Ω)) : G n π ≤ F π := by
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun x => (priceRamp_bounds L hH p hp n x).1)
    · apply Integrable.of_bound
        (strictTrade_measurable L L.continuous.measurable p p.continuous.measurable).aestronglyMeasurable H
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (strictTrade_bounds L hH p hp x).1]
        exact (strictTrade_bounds L hH p hp x).2)
    · exact Eventually.of_forall (fun x => (priceRamp_bounds L hH p hp n x).2)
  have hlim (π : ProbabilityMeasure (I × Ω)) : Tendsto (fun n => G n π) atTop (𝓝 (F π)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => H)
    · intro n
      exact (priceRamp_continuous L p n).measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (priceRamp_bounds L hH p hp n x).1]
        exact (priceRamp_bounds L hH p hp n x).2.trans (strictTrade_bounds L hH p hp x).2)
    · exact Eventually.of_forall (priceRamp_tendsto L p)
  change LowerSemicontinuous F
  intro π a ha
  obtain ⟨n,hn⟩ := ((hlim π).eventually (Ioi_mem_nhds ha)).exists
  filter_upwards [(hG n).continuousAt.lowerSemicontinuousAt a hn] with π' hπ'
  exact hπ'.trans_le (hbound n π')

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Secure profit computed from the actual disintegration of a joint law. -/
def jointSecure (H : ℝ) (L : Ω → ℝ) (π : ProbabilityMeasure (I × Ω)) : ℝ :=
  ∫ i, conditionalSecure H (π : Measure (I × Ω)).condKernel L i ∂(π : Measure (I × Ω)).fst

theorem jointSecure_test_le (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (π : ProbabilityMeasure (I × Ω)) (p : C(I,ℝ)) (hp : ∀ i, p i ∈ Icc (0 : ℝ) H) :
    (∫ x, strictTrade L p x ∂(π : Measure (I × Ω))) ≤ jointSecure H L π := by
  have h := continuous_test_le (π : Measure (I × Ω)).fst H hH (π : Measure (I × Ω)).condKernel L L.continuous.measurable p hp
  rw [(π : Measure (I × Ω)).disintegrate (π : Measure (I × Ω)).condKernel] at h
  exact h

theorem jointSecure_test_approx (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (π : ProbabilityMeasure (I × Ω)) (ε : ℝ) (he : 0 < ε) :
    ∃ p : C(I,ℝ), (∀ i, p i ∈ Icc (0 : ℝ) H) ∧
      jointSecure H L π ≤ (∫ x, strictTrade L p x ∂(π : Measure (I × Ω))) + ε := by
  obtain ⟨p,hp,ha⟩ := continuous_test_approx (π : Measure (I × Ω)).fst H hH (π : Measure (I × Ω)).condKernel L L.continuous.measurable ε he
  rw [(π : Measure (I × Ω)).disintegrate (π : Measure (I × Ω)).condKernel] at ha
  exact ⟨p,hp,ha⟩

/-- Appendix B.1: conditional monopoly revenue is lower semicontinuous
under weak convergence of the full law, not only the fixed marginals. -/
theorem jointSecure_lsc (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ)) :
    LowerSemicontinuous (jointSecure (I := I) H L) := by
  intro π a ha
  let ε := (jointSecure H L π-a)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨p,hp,happ⟩ := jointSecure_test_approx H hH L π ε he
  have hlt : a < (∫ x, strictTrade L p x ∂(π : Measure (I × Ω))) := by dsimp [ε] at happ; linarith only [ha,happ]
  filter_upwards [continuous_test_lsc H hH L p hp π a hlt] with π' hπ'
  exact hπ'.trans_le (jointSecure_test_le H hH L π' p hp)

theorem jointSecure_compProd (H : ℝ) (L : Ω → ℝ) (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] :
    jointSecure H L (⟨μ ⊗ₘ K,inferInstance⟩ : ProbabilityMeasure (I × Ω)) =
      ∫ i, conditionalSecure H K L i ∂μ := by
  unfold jointSecure
  change (∫ i, conditionalSecure H (μ ⊗ₘ K).condKernel L i ∂(μ ⊗ₘ K).fst) = _
  rw [Measure.fst_compProd]
  apply integral_congr_ae
  filter_upwards [condKernel_compProd μ K] with i hi
  simp [conditionalSecure,hi]

/-- Limit part of DP Lemma 1. Once the exact joint initial-information
law has been identified, the nonnegative buyer payoff, secure-profit
floor and welfare upper bound pass to weak limits with vanishing
equilibrium tolerance. No convergence of conditional kernels is required. -/
theorem weak_limit_outer (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ))
    (Z : C(I × Ω,ℝ)) (π : ℕ → ProbabilityMeasure (I × Ω))
    (π₀ : ProbabilityMeasure (I × Ω)) (hπ : Tendsto π atTop (𝓝 π₀))
    (B S δ : ℕ → ℝ) (b s : ℝ)
    (hB : Tendsto B atTop (𝓝 b)) (hS : Tendsto S atTop (𝓝 s))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, -δ n ≤ B n)
    (hs : ∀ n, jointSecure H L (π n) - (H+1)*Real.sqrt (δ n) ≤ S n)
    (hw : ∀ n, B n + S n ≤ ∫ x, Z x ∂(π n : Measure (I × Ω))) :
    0 ≤ b ∧ jointSecure H L π₀ ≤ s ∧ b+s ≤ ∫ x, Z x ∂(π₀ : Measure (I × Ω)) := by
  refine ⟨?_,?_,?_⟩
  · have hh := le_of_tendsto_of_tendsto' hδ.neg hB hb
    simpa using hh
  · by_contra! h
    let a := (jointSecure H L π₀+s)/2
    have ha : a < jointSecure H L π₀ := by dsimp [a]; linarith
    have h1 : ∀ᶠ n in atTop, a < jointSecure H L (π n) := hπ.eventually (jointSecure_lsc H hH L π₀ a ha)
    have hlim : Tendsto (fun n => S n + (H+1)*Real.sqrt (δ n)) atTop (𝓝 s) := by
      have h' := hS.add (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hδ) :
        Tendsto (fun n => (H+1)*Real.sqrt (δ n)) atTop (𝓝 ((H+1)*Real.sqrt 0)))
      simpa using h'
    have h2 : ∀ᶠ n in atTop, S n + (H+1)*Real.sqrt (δ n) < a :=
      hlim.eventually (Iio_mem_nhds (show s < a from by dsimp [a]; linarith))
    obtain ⟨n,hn1,hn2⟩ := (h1.and h2).exists
    linarith [hs n]
  · exact le_of_tendsto_of_tendsto' (hB.add hS)
      ((ProbabilityMeasure.continuous_integral_continuousMap Z).continuousAt.tendsto.comp hπ) hw


/-- Compose the actual refinement and buyer-information kernels, identify
their joint initial-information law, and apply the equilibrium
seller-deviation bound to its canonical conditional secure profit. -/
theorem initial_joint_seller_bound {J : Type*} [MeasurableSpace J]
    (ν : Measure I) [IsProbabilityMeasure ν] (μ : Measure J) [IsProbabilityMeasure μ]
    (C : Kernel I J) [IsMarkovKernel C] (K : Kernel J Ω) [IsMarkovKernel K]
    (σ : Kernel J ℝ) [IsMarkovKernel σ]
    (hμ : μ = (ν ⊗ₘ C).map Prod.snd)
    (π : ProbabilityMeasure (I × Ω)) (hπ : (π : Measure (I × Ω)) = ν ⊗ₘ (K ∘ₖ C))
    (L : Ω → ℝ) (hL : Measurable L) (u a : ℝ → Ω → ℝ)
    (H δ : ℝ) (hH : 0 ≤ H) (hδ : δ ∈ Icc (0:ℝ) 1)
    (ha : ∀ p, Measurable (a p))
    (hb : ∀ᵐ x ∂(μ ⊗ₘ K), ∀ p ∈ Icc (0 : ℝ) H,
      0 ≤ a p x.2 ∧ a p x.2 ≤ 1 ∧ L x.2 ≤ u p x.2 ∧
      (1-a p x.2)*(u p x.2-p) ≤ δ)
    (hs : ∀ᵐ i ∂μ, ∀ p ∈ Icc (0 : ℝ) H,
      (∫ ω, p * a p ω ∂K i) - δ ≤ rowSeller K σ a i)
    (hS : Integrable (rowSeller K σ a) μ) :
    jointSecure H L π - (H+1)*Real.sqrt δ ≤ ∫ i, rowSeller K σ a i ∂μ := by
  have he : π = (⟨ν ⊗ₘ (K ∘ₖ C),inferInstance⟩ : ProbabilityMeasure (I × Ω)) :=
    ProbabilityMeasure.toMeasure_injective hπ
  rw [he,jointSecure_compProd]
  exact secureKernel_initial_sqrt ν μ C K σ hμ L hL u a H δ hH hδ ha hb hs hS

/-- Weak-limit bounds also hold when the initial-information law is a
continuous projection of the matching law, as for an uninformed seller.
The welfare function is still evaluated on the original matching. -/
theorem weak_limit_outer_projected {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (H : ℝ) (hH : 0 ≤ H) (L : C(Ω,ℝ)) (obs : C(X,I × Ω))
    (Z : C(X,ℝ)) (π : ℕ → ProbabilityMeasure X)
    (π₀ : ProbabilityMeasure X) (hπ : Tendsto π atTop (𝓝 π₀))
    (B S δ : ℕ → ℝ) (b s : ℝ)
    (hB : Tendsto B atTop (𝓝 b)) (hS : Tendsto S atTop (𝓝 s))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, -δ n ≤ B n)
    (hs : ∀ n, jointSecure H L ((π n).map obs.continuous.measurable.aemeasurable) -
      (H+1)*Real.sqrt (δ n) ≤ S n)
    (hw : ∀ n, B n + S n ≤ ∫ x, Z x ∂(π n : Measure X)) :
    0 ≤ b ∧ jointSecure H L (π₀.map obs.continuous.measurable.aemeasurable) ≤ s ∧
      b+s ≤ ∫ x, Z x ∂(π₀ : Measure X) := by
  refine ⟨?_,?_,?_⟩
  · have hh := le_of_tendsto_of_tendsto' hδ.neg hB hb
    simpa using hh
  · by_contra! h
    let a := (jointSecure H L (π₀.map obs.continuous.measurable.aemeasurable)+s)/2
    have ha : a < jointSecure H L (π₀.map obs.continuous.measurable.aemeasurable) := by
      dsimp [a]; linarith
    have hmap := (ProbabilityMeasure.continuous_map obs.continuous).continuousAt.tendsto.comp hπ
    have h1 : ∀ᶠ n in atTop, a < jointSecure H L ((π n).map obs.continuous.measurable.aemeasurable) :=
      hmap.eventually (jointSecure_lsc H hH L _ a ha)
    have hlim : Tendsto (fun n => S n + (H+1)*Real.sqrt (δ n)) atTop (𝓝 s) := by
      have h' := hS.add (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hδ) :
        Tendsto (fun n => (H+1)*Real.sqrt (δ n)) atTop (𝓝 ((H+1)*Real.sqrt 0)))
      simpa using h'
    have h2 : ∀ᶠ n in atTop, S n + (H+1)*Real.sqrt (δ n) < a :=
      hlim.eventually (Iio_mem_nhds (show s < a from by dsimp [a]; linarith))
    obtain ⟨n,hn1,hn2⟩ := (h1.and h2).exists
    linarith [hs n]
  · exact le_of_tendsto_of_tendsto' (hB.add hS)
      ((ProbabilityMeasure.continuous_integral_continuousMap Z).continuousAt.tendsto.comp hπ) hw


end Weak

end
end ResearchNotes.DistributivePower
