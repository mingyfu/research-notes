import ResearchNotes.SecureProfit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Secure profit for arbitrary seller information and conditional Markov
laws (Distributive Power, Lemma 1). The buyer's obedience and floor are
required jointly almost surely for all nonnegative deviations, not merely
at equilibrium quotes. The row best-response condition uses unrestricted
real-price deviations. We derive the integrated lower bound and
measurability of the conditional monopoly revenue. -/
open Set MeasureTheory ProbabilityTheory Filter
namespace ResearchNotes.DistributivePower
noncomputable section

variable {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]

def conditionalSecure (H : ℝ) (K : Kernel I Ω) (L : Ω → ℝ) (i : I) : ℝ :=
  Pricing.revenueValue H (Pricing.weakTail (K i) L)

def clippedRational (H : ℝ) (q : ℚ) : ℝ := min H (max 0 (q : ℝ))

theorem clippedRational_mem (H : ℝ) (hH : 0 ≤ H) (q : ℚ) :
    clippedRational H q ∈ Icc (0 : ℝ) H :=
  ⟨le_min hH (le_max_left _ _),min_le_left _ _⟩

theorem conditionalSecure_countable (H : ℝ) (hH : 0 ≤ H) (K : Kernel I Ω)
    [IsMarkovKernel K] (L : Ω → ℝ) (i : I) :
    conditionalSecure H K L i =
      ⨆ q : ℚ, Pricing.quoteRevenue (Pricing.weakTail (K i) L) (clippedRational H q) := by
  let f := fun q : ℚ => Pricing.quoteRevenue (Pricing.weakTail (K i) L) (clippedRational H q)
  have hbound : BddAbove (range f) := by
    refine ⟨H,?_⟩
    rintro _ ⟨q,rfl⟩
    exact (mul_le_of_le_one_right (clippedRational_mem H hH q).1
      (Pricing.weakTail_le_one (K i) L _)).trans (clippedRational_mem H hH q).2
  have h0 : 0 ≤ iSup f := by
    have hh := le_ciSup hbound (0 : ℚ)
    simpa [f,clippedRational,hH,Pricing.quoteRevenue] using hh
  change conditionalSecure H K L i = iSup f
  apply le_antisymm
  · unfold conditionalSecure
    apply Pricing.value_le hH
    intro p hp
    by_contra! hn
    let ε := (Pricing.quoteRevenue (Pricing.weakTail (K i) L) p - iSup f) / 2
    have he : 0 < ε := by unfold ε; linarith
    have hqle : Pricing.quoteRevenue (Pricing.weakTail (K i) L) p ≤ p :=
      mul_le_of_le_one_right hp.1 (Pricing.weakTail_le_one (K i) L p)
    have hpos : 0 < p := by linarith
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show max 0 (p-ε) < p from
      max_lt hpos (sub_lt_self p he))
    have hq0 : 0 ≤ (q:ℝ) := (le_max_left _ _).trans hq1.le
    have hc : clippedRational H q = q := by
      unfold clippedRational
      rw [max_eq_right hq0,min_eq_right (hq2.le.trans hp.2)]
    have ht : Pricing.weakTail (K i) L p ≤ Pricing.weakTail (K i) L (q:ℝ) :=
      measureReal_mono (fun x h => hq2.le.trans h)
    have hdiff : p - (q:ℝ) ≤ ε := by linarith [le_max_right 0 (p-ε)]
    have hcalc : Pricing.quoteRevenue (Pricing.weakTail (K i) L) p ≤ f q + ε := by
      unfold Pricing.quoteRevenue f
      rw [hc]
      calc
        p * Pricing.weakTail (K i) L p =
          (q:ℝ) * Pricing.weakTail (K i) L p +
            (p-(q:ℝ)) * Pricing.weakTail (K i) L p := by ring
        _ ≤ (q:ℝ) * Pricing.weakTail (K i) L q + (p-(q:ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left ht hq0)
            (mul_le_of_le_one_right (sub_nonneg.mpr hq2.le) (Pricing.weakTail_le_one _ _ _))
        _ ≤ _ := by unfold Pricing.quoteRevenue; linarith
    have hb := le_ciSup hbound q
    unfold ε at hcalc
    linarith
  · apply ciSup_le
    intro q
    exact Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one (K i) L)
      (clippedRational_mem H hH q)

theorem conditionalSecure_measurable (H : ℝ) (hH : 0 ≤ H) (K : Kernel I Ω)
    [IsMarkovKernel K] (L : Ω → ℝ) (hL : Measurable L) :
    Measurable (conditionalSecure H K L) := by
  have he : conditionalSecure H K L =
      fun i => ⨆ q : ℚ, Pricing.quoteRevenue (Pricing.weakTail (K i) L) (clippedRational H q) :=
    funext (conditionalSecure_countable H hH K L)
  rw [he]
  apply Measurable.iSup
  intro q
  exact measurable_const.mul ((K.measurable_coe
    (measurableSet_le measurable_const hL)).ennreal_toReal)

theorem conditionalSecure_bounds (H : ℝ) (hH : 0 ≤ H) (K : Kernel I Ω)
    [IsMarkovKernel K] (L : Ω → ℝ) (i : I) :
    conditionalSecure H K L i ∈ Icc (0 : ℝ) H :=
  ⟨Pricing.value_nonneg hH (Pricing.weakTail_le_one (K i) L),
    Pricing.value_le_cap hH (Pricing.weakTail_le_one (K i) L)⟩

 /-- Refining seller information cannot reduce expected secure profit:
the seller can still use any quote feasible under the coarser information. -/
theorem conditionalSecure_refinement {J : Type*} [MeasurableSpace J]
    (H : ℝ) (hH : 0 ≤ H) (K : Kernel I Ω) [IsMarkovKernel K]
    (C : Kernel J I) [IsMarkovKernel C] (L : Ω → ℝ) (hL : Measurable L) (j : J) :
    conditionalSecure H (K ∘ₖ C) L j ≤ ∫ i, conditionalSecure H K L i ∂C j := by
  have hi : Integrable (conditionalSecure H K L) (C j) := by
    apply Integrable.of_bound (conditionalSecure_measurable H hH K L hL).aestronglyMeasurable H
    filter_upwards [] with i
    rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH K L i).1]
    exact (conditionalSecure_bounds H hH K L i).2
  unfold conditionalSecure at ⊢
  apply Pricing.value_le hH
  intro p hp
  let A : Set Ω := {x | p ≤ L x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hL
  have htail : Pricing.weakTail ((K ∘ₖ C) j) L p =
      ∫ i, Pricing.weakTail (K i) L p ∂C j := by
    unfold Pricing.weakTail
    change (((K ∘ₖ C) j) A).toReal = ∫ i, (K i A).toReal ∂C j
    rw [Kernel.comp_apply' _ _ _ hA]
    exact (integral_toReal (K.measurable_coe hA).aemeasurable
      (Eventually.of_forall fun i => lt_top_iff_ne_top.mpr (measure_ne_top _ _))).symm
  have ht : Integrable (fun i => Pricing.weakTail (K i) L p) (C j) := by
    apply Integrable.of_bound ((K.measurable_coe hA).ennreal_toReal.aestronglyMeasurable) 1
    filter_upwards [] with i
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact Pricing.weakTail_le_one (K i) L p
  unfold Pricing.quoteRevenue
  rw [htail,← integral_const_mul]
  apply integral_mono_ae (ht.const_mul p) hi
  filter_upwards [] with i
  exact Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one (K i) L) hp

/-- Gives the seller's actual interim earnings from any Markov quote law.
The separate E2 condition compares its expectation with all pure deviations. -/
def rowSeller (K : Kernel I Ω) (σ : Kernel I ℝ)
    (a : ℝ → Ω → ℝ) (i : I) : ℝ :=
  ∫ p, ∫ ω, p * a p ω ∂K i ∂σ i

theorem secureKernel_bound (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (L : Ω → ℝ) (hL : Measurable L) (u a : ℝ → Ω → ℝ)
    (H η δ : ℝ) (hH : 0 ≤ H) (hη : 0 < η) (hδη : δ ≤ η)
    (ha : ∀ p, Measurable (a p))
    (hb : ∀ᵐ x ∂(μ ⊗ₘ K), ∀ p ∈ Icc (0 : ℝ) H,
      0 ≤ a p x.2 ∧ a p x.2 ≤ 1 ∧ L x.2 ≤ u p x.2 ∧
      (1-a p x.2)*(u p x.2-p) ≤ δ)
    (hs : ∀ᵐ i ∂μ, ∀ p ∈ Icc (0 : ℝ) H,
      (∫ ω, p * a p ω ∂K i) - δ ≤ rowSeller K σ a i)
    (hS : Integrable (rowSeller K σ a) μ) :
    (1-δ/η) * ((∫ i, conditionalSecure H K L i ∂μ)-η)-δ ≤
      ∫ i, rowSeller K σ a i ∂μ := by
  have hi : Integrable (conditionalSecure H K L) μ := by
    apply Integrable.of_bound (conditionalSecure_measurable H hH K L hL).aestronglyMeasurable H
    filter_upwards [] with i
    rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH K L i).1]
    exact (conditionalSecure_bounds H hH K L i).2
  have hp : ∀ᵐ i ∂μ, (1-δ/η)*(conditionalSecure H K L i-η)-δ ≤ rowSeller K σ a i := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hb,hs] with i hbi hsi
    have hm (p : ℝ) (hp : p ∈ Icc (0:ℝ) H) : Integrable (a p) (K i) := by
      apply Integrable.of_bound (ha p).aestronglyMeasurable 1
      filter_upwards [hbi] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (hx p hp).1]
      exact (hx p hp).2.1
    apply secure_value_bound (K i) L u a H η δ (rowSeller K σ a i) hH hη hδη hL hm
    · intro p hp; filter_upwards [hbi] with x hx using (hx p hp).1
    · intro p hp; filter_upwards [hbi] with x hx using (hx p hp).2.1
    · intro p hp; filter_upwards [hbi] with x hx using (hx p hp).2.2.1
    · intro p hp; filter_upwards [hbi] with x hx using (hx p hp).2.2.2
    · exact hsi
  have h := integral_mono_ae ((hi.sub (integrable_const η)).const_mul (1-δ/η) |>.sub
    (integrable_const δ)) hS hp
  change (∫ i, (1-δ/η)*(conditionalSecure H K L i-η)-δ ∂μ) ≤ _ at h
  have hshift : Integrable (fun i => conditionalSecure H K L i-η) μ :=
    hi.sub (integrable_const η)
  rw [integral_sub (hshift.const_mul (1-δ/η)) (integrable_const δ),
    integral_const_mul,integral_sub hi (integrable_const η)] at h
  simpa using h

theorem secureKernel_exact (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (L : Ω → ℝ) (hL : Measurable L) (u a : ℝ → Ω → ℝ)
    (H : ℝ) (hH : 0 ≤ H) (ha : ∀ p, Measurable (a p))
    (hb : ∀ᵐ x ∂(μ ⊗ₘ K), ∀ p ∈ Icc (0 : ℝ) H,
      0 ≤ a p x.2 ∧ a p x.2 ≤ 1 ∧ L x.2 ≤ u p x.2 ∧
      (1-a p x.2)*(u p x.2-p) ≤ 0)
    (hs : ∀ᵐ i ∂μ, ∀ p ∈ Icc (0 : ℝ) H,
      (∫ ω, p * a p ω ∂K i) ≤ rowSeller K σ a i)
    (hS : Integrable (rowSeller K σ a) μ) :
    (∫ i, conditionalSecure H K L i ∂μ) ≤ ∫ i, rowSeller K σ a i ∂μ := by
  by_contra! hn
  let η := ((∫ i, conditionalSecure H K L i ∂μ) - ∫ i, rowSeller K σ a i ∂μ)/2
  have he : 0 < η := by unfold η; linarith
  have h := secureKernel_bound μ K σ L hL u a H η 0 hH he he.le ha hb
    (hs.mono fun i hi p hp => by simpa using hi p hp) hS
  simp at h
  unfold η at h
  linarith

 /-- Integration of the information-refinement inequality under the true
joint law of the initial and refined seller information. -/
theorem integratedSecure_refinement {J : Type*} [MeasurableSpace J]
    (ν : Measure J) [IsProbabilityMeasure ν]
    (H : ℝ) (hH : 0 ≤ H) (K : Kernel I Ω) [IsMarkovKernel K]
    (C : Kernel J I) [IsMarkovKernel C] (L : Ω → ℝ) (hL : Measurable L) :
    (∫ j, conditionalSecure H (K ∘ₖ C) L j ∂ν) ≤
      ∫ i, conditionalSecure H K L i ∂((ν ⊗ₘ C).map Prod.snd) := by
  have hm := conditionalSecure_measurable H hH K L hL
  have hprod : Integrable (fun p : J × I => conditionalSecure H K L p.2) (ν ⊗ₘ C) := by
    apply Integrable.of_bound (hm.comp measurable_snd).aestronglyMeasurable H
    filter_upwards [] with p
    change ‖conditionalSecure H K L p.2‖ ≤ H
    rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH K L p.2).1]
    exact (conditionalSecure_bounds H hH K L p.2).2
  have hcoarse : Integrable (conditionalSecure H (K ∘ₖ C) L) ν := by
    apply Integrable.of_bound (conditionalSecure_measurable H hH (K ∘ₖ C) L hL).aestronglyMeasurable H
    filter_upwards [] with j
    rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH (K ∘ₖ C) L j).1]
    exact (conditionalSecure_bounds H hH (K ∘ₖ C) L j).2
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    Measure.integral_compProd hprod]
  apply integral_mono_ae hcoarse hprod.integral_compProd
  exact Eventually.of_forall (conditionalSecure_refinement H hH K C L hL)

/-- Conditional secure profit in Definition 3 is a lower bound on actual
seller earnings with any additional private message. No finite grid
or ex ante safe-deviation hypothesis is needed. -/
theorem secureKernel_initial_exact {J : Type*} [MeasurableSpace J]
    (ν : Measure J) [IsProbabilityMeasure ν] (μ : Measure I) [IsProbabilityMeasure μ]
    (C : Kernel J I) [IsMarkovKernel C] (K : Kernel I Ω) [IsMarkovKernel K]
    (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (hμ : μ = (ν ⊗ₘ C).map Prod.snd)
    (L : Ω → ℝ) (hL : Measurable L) (u a : ℝ → Ω → ℝ)
    (H : ℝ) (hH : 0 ≤ H) (ha : ∀ p, Measurable (a p))
    (hb : ∀ᵐ x ∂(μ ⊗ₘ K), ∀ p ∈ Icc (0 : ℝ) H,
      0 ≤ a p x.2 ∧ a p x.2 ≤ 1 ∧ L x.2 ≤ u p x.2 ∧
      (1-a p x.2)*(u p x.2-p) ≤ 0)
    (hs : ∀ᵐ i ∂μ, ∀ p ∈ Icc (0 : ℝ) H,
      (∫ ω, p * a p ω ∂K i) ≤ rowSeller K σ a i)
    (hS : Integrable (rowSeller K σ a) μ) :
    (∫ j, conditionalSecure H (K ∘ₖ C) L j ∂ν) ≤ ∫ i, rowSeller K σ a i ∂μ := by
  have hr := integratedSecure_refinement ν H hH K C L hL
  rw [← hμ] at hr
  exact hr.trans (secureKernel_exact μ K σ L hL u a H hH ha hb hs hS)

 /-- Approximate version, uniform in the extra information and quote law. -/
theorem secureKernel_initial_bound {J : Type*} [MeasurableSpace J]
    (ν : Measure J) [IsProbabilityMeasure ν] (μ : Measure I) [IsProbabilityMeasure μ]
    (C : Kernel J I) [IsMarkovKernel C] (K : Kernel I Ω) [IsMarkovKernel K]
    (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (hμ : μ = (ν ⊗ₘ C).map Prod.snd)
    (L : Ω → ℝ) (hL : Measurable L) (u a : ℝ → Ω → ℝ)
    (H η δ : ℝ) (hH : 0 ≤ H) (hη : 0 < η) (hδη : δ ≤ η)
    (ha : ∀ p, Measurable (a p))
    (hb : ∀ᵐ x ∂(μ ⊗ₘ K), ∀ p ∈ Icc (0 : ℝ) H,
      0 ≤ a p x.2 ∧ a p x.2 ≤ 1 ∧ L x.2 ≤ u p x.2 ∧
      (1-a p x.2)*(u p x.2-p) ≤ δ)
    (hs : ∀ᵐ i ∂μ, ∀ p ∈ Icc (0 : ℝ) H,
      (∫ ω, p * a p ω ∂K i) - δ ≤ rowSeller K σ a i)
    (hS : Integrable (rowSeller K σ a) μ) :
    (1-δ/η)*((∫ j, conditionalSecure H (K ∘ₖ C) L j ∂ν)-η)-δ ≤
      ∫ i, rowSeller K σ a i ∂μ := by
  have hr := integratedSecure_refinement ν H hH K C L hL
  rw [← hμ] at hr
  have hnon : 0 ≤ 1-δ/η := sub_nonneg.mpr ((div_le_one hη).2 hδη)
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hr η) hnon) δ).trans
    (secureKernel_bound μ K σ L hL u a H η δ hH hη hδη ha hb hs hS)

 /-- A uniform square-root error bound, including the exact endpoint. -/
theorem secureKernel_initial_sqrt {J : Type*} [MeasurableSpace J]
    (ν : Measure J) [IsProbabilityMeasure ν] (μ : Measure I) [IsProbabilityMeasure μ]
    (C : Kernel J I) [IsMarkovKernel C] (K : Kernel I Ω) [IsMarkovKernel K]
    (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (hμ : μ = (ν ⊗ₘ C).map Prod.snd)
    (L : Ω → ℝ) (hL : Measurable L) (u a : ℝ → Ω → ℝ)
    (H δ : ℝ) (hH : 0 ≤ H) (hδ : δ ∈ Icc (0:ℝ) 1)
    (ha : ∀ p, Measurable (a p))
    (hb : ∀ᵐ x ∂(μ ⊗ₘ K), ∀ p ∈ Icc (0 : ℝ) H,
      0 ≤ a p x.2 ∧ a p x.2 ≤ 1 ∧ L x.2 ≤ u p x.2 ∧
      (1-a p x.2)*(u p x.2-p) ≤ δ)
    (hs : ∀ᵐ i ∂μ, ∀ p ∈ Icc (0 : ℝ) H,
      (∫ ω, p * a p ω ∂K i) - δ ≤ rowSeller K σ a i)
    (hS : Integrable (rowSeller K σ a) μ) :
    (∫ j, conditionalSecure H (K ∘ₖ C) L j ∂ν) - (H+1)*Real.sqrt δ ≤
      ∫ i, rowSeller K σ a i ∂μ := by
  rcases hδ.1.eq_or_lt with hz|hpos
  · subst δ
    simpa using secureKernel_initial_exact ν μ C K σ hμ L hL u a H hH ha hb
      (hs.mono fun i hi p hp => by simpa using hi p hp) hS
  · let η := Real.sqrt δ
    have hη : 0 < η := Real.sqrt_pos.2 hpos
    have he : η^2 = δ := Real.sq_sqrt hpos.le
    have hη1 : η ≤ 1 := by
      exact Real.sqrt_le_one.mpr hδ.2
    have hδη : δ ≤ η := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
    have hdiv : δ/η = η := (div_eq_iff hη.ne').2 (by nlinarith [he])
    have hi : Integrable (conditionalSecure H (K ∘ₖ C) L) ν := by
      apply Integrable.of_bound (conditionalSecure_measurable H hH (K ∘ₖ C) L hL).aestronglyMeasurable H
      filter_upwards [] with j
      rw [Real.norm_eq_abs,abs_of_nonneg (conditionalSecure_bounds H hH (K ∘ₖ C) L j).1]
      exact (conditionalSecure_bounds H hH (K ∘ₖ C) L j).2
    have hcap : (∫ j, conditionalSecure H (K ∘ₖ C) L j ∂ν) ≤ H := by
      simpa using integral_mono_ae hi (integrable_const H)
        (Eventually.of_forall fun j => (conditionalSecure_bounds H hH (K ∘ₖ C) L j).2)
    have hh := secureKernel_initial_bound ν μ C K σ hμ L hL u a H η δ hH hη hδη ha hb hs hS
    rw [hdiv] at hh
    change (∫ j, conditionalSecure H (K ∘ₖ C) L j ∂ν) - (H+1)*η ≤ _
    nlinarith only [hh,he,mul_le_mul_of_nonneg_right hcap hη.le]

end
end ResearchNotes.DistributivePower
