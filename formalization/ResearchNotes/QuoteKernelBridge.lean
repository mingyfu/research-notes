import ResearchNotes.UninformedOuter
import ResearchNotes.SecureKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! The price kernel preserves the state conditional mean once both
observations are fixed. In particular, Bayes updating of cell means is
Bayes updating of actual match value. No finite price support or
integrability of the posted quote itself is required. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace ResearchNotes.DistributivePower
noncomputable section

variable {Ω O P : Type*} [mΩ : MeasurableSpace Ω]
    [mO : MeasurableSpace O] [mP : MeasurableSpace P]

theorem integrable_fst_quote (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Kernel Ω P) [IsMarkovKernel K] (F : Ω → ℝ) (hF : Integrable F μ) :
    Integrable (fun x : Ω × P => F x.1) (μ ⊗ₘ K) := by
  have hm : Measure.map Prod.fst (μ ⊗ₘ K) = μ := Measure.fst_compProd μ K
  exact (integrable_map_measure (by rw [hm]; exact hF.aestronglyMeasurable)
    measurable_fst.aemeasurable).mp (by rw [hm]; exact hF)

/-- Fubini with a bounded observation/quote test; the conditional
expected test is measurable in the observation. -/
theorem quote_test_integral
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (obs : Ω → O) (ho : Measurable obs)
    (K : Kernel O P) [IsMarkovKernel K]
    (A : O × P → ℝ) (hA : Measurable A)
    (hbound : ∀ x, ‖A x‖ ≤ 1) (F : Ω → ℝ)
    (hF : Integrable F μ) (hFm : Measurable F) :
    let g := fun x : O => ∫ p, A (x,p) ∂K x
    Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
    (∫ x : Ω × P, A (obs x.1,x.2) * F x.1 ∂(μ ⊗ₘ K.comap obs ho)) =
      ∫ x, g (obs x) * F x ∂μ := by
  let g := fun x : O => ∫ p, A (x,p) ∂K x
  have hg : Measurable g :=
    (hA.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    have hAx : Measurable (fun p => A (x,p)) :=
      hA.comp measurable_prodMk_left
    have hi : Integrable (fun p => A (x,p)) (K x) :=
      (integrable_const (1:ℝ)).mono' hAx.aestronglyMeasurable
        (Eventually.of_forall fun p => by simpa using hbound (x,p))
    calc
      ‖g x‖ ≤ ∫ p, ‖A (x,p)‖ ∂K x := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : P, (1:ℝ) ∂K x := integral_mono hi.norm (integrable_const _)
        (fun p => hbound (x,p))
      _ = 1 := by simp
  have hfJoint : Integrable (fun x : Ω × P => F x.1) (μ ⊗ₘ K.comap obs ho) := integrable_fst_quote μ (K.comap obs ho) F hF
  have hI : Integrable (fun x : Ω × P => A (obs x.1,x.2)*F x.1)
      (μ ⊗ₘ K.comap obs ho) := by
    apply hfJoint.norm.mono' ((hA.comp ((ho.comp measurable_fst).prodMk measurable_snd)).mul
      (hFm.comp measurable_fst)).aestronglyMeasurable
    filter_upwards [] with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg (F x.1)) (hbound (obs x.1,x.2))
  refine ⟨hg,hg1,?_⟩
  rw [Measure.integral_compProd hI]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← integral_mul_const]

/-- Conditional means are unchanged by a conditionally independent
quote, expressed by the actual composition-product measure. The
observation can itself be the pair of seller and buyer observations;
the kernel may depend only on the seller component. -/
theorem quote_preserves_condExp
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (obs : Ω → O) (ho : Measurable obs)
    (K : Kernel O P) [IsMarkovKernel K]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hiZ : Integrable Z μ) :
    let ν := μ ⊗ₘ K.comap obs ho
    let m := mO.comap obs
    let m' := (mO.prod mP).comap (fun x : Ω × P => (obs x.1,x.2))
    ν[(fun x : Ω × P => Z x.1) | m'] =ᵐ[ν]
      fun x => μ[Z | m] x.1 := by
  let ν := μ ⊗ₘ K.comap obs ho
  let m := mO.comap obs
  let obs' := fun x : Ω × P => (obs x.1,x.2)
  let m' := (mO.prod mP).comap obs'
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (Ω × P) := mΩ.prod mP
  have hm : m ≤ mΩ := ho.comap_le
  have hobs' : Measurable[mΩ.prod mP] obs' := (ho.comp measurable_fst).prodMk measurable_snd
  have hm' : m' ≤ mΩ.prod mP := hobs'.comap_le
  let W := μ[Z | m]
  have hW : Measurable[m] W := stronglyMeasurable_condExp.measurable
  have hiW : Integrable W μ := integrable_condExp
  have hWfull : Measurable W := hW.mono hm le_rfl
  have hiW' : Integrable (fun x : Ω × P => W x.1) ν :=
    integrable_fst_quote μ (K.comap obs ho) W hiW
  have hiZ' : Integrable (fun x : Ω × P => Z x.1) ν :=
    integrable_fst_quote μ (K.comap obs ho) Z hiZ
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsFiniteMeasure (ν.trim hm') := isFiniteMeasure_trim (μ:=ν) hm'
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm' hiZ'
  · intro s hs hsfin
    exact hiW'.integrableOn
  · intro s hs hsfin
    obtain ⟨t,ht,heq⟩ := hs
    let A : O × P → ℝ := t.indicator (fun _ => 1)
    have hA : Measurable A := Measurable.indicator measurable_const ht
    have hA1 : ∀ x, ‖A x‖ ≤ 1 := by
      intro x
      by_cases hx : x ∈ t <;> simp [A,hx]
    obtain ⟨hg,hg1,hIZ⟩ := quote_test_integral μ obs ho K A hA hA1 Z hiZ hZ
    obtain ⟨_,_,hIW⟩ := quote_test_integral μ obs ho K A hA hA1 W hiW hWfull
    let g := fun x : Ω => ∫ p, A (obs x,p) ∂K (obs x)
    have hgm : Measurable[m] g := hg.comp (Measurable.of_comap_le le_rfl)
    have hgfull : Measurable g := hgm.mono hm le_rfl
    have hmul : Integrable (fun x => g x*Z x) μ := by
      apply hiZ.norm.mono' (hgfull.mul hZ).aestronglyMeasurable
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg1 (obs x))
    letI : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim (μ:=μ) hm
    have hpull := condExp_mul_of_aestronglyMeasurable_left
      hgm.aestronglyMeasurable hmul hiZ
    have he : (∫ x, g x*Z x ∂μ) = ∫ x, g x*W x ∂μ := by
      calc
        _ = ∫ x, μ[(fun x => g x*Z x) | m] x ∂μ := (integral_condExp hm).symm
        _ = _ := integral_congr_ae hpull
    have hs' : MeasurableSet s := hm' s ⟨t,ht,heq⟩
    have hfun (F : Ω → ℝ) : (fun x : Ω × P => A (obs x.1,x.2)*F x.1) =
        s.indicator (fun x => F x.1) := by
      funext x
      rw [← heq]
      change A (obs' x)*F x.1 = _
      by_cases hx : obs' x ∈ t <;> simp [A,hx]
    rw [hfun Z, integral_indicator hs'] at hIZ
    rw [hfun W, integral_indicator hs'] at hIW
    exact hIW.trans (he.symm.trans hIZ.symm)
  · have hfst : Measurable[m'] (fun x : Ω × P => obs x.1) :=
      measurable_fst.comp (Measurable.of_comap_le le_rfl)
    have hmF : @Measurable (Ω × P) Ω m' m Prod.fst := measurable_comap_iff.mpr hfst
    exact (hW.comp hmF).aestronglyMeasurable

/-- A seller prices using only his observation. Buyer Bayes' rule
for the prequote cell means is therefore Bayes' rule for actual
values at the realized quote. -/
theorem seller_quote_bayes {I T : Type*} [mI : MeasurableSpace I] [mT : MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (i : Ω → I) (t : Ω → T) (hi : Measurable i) (ht : Measurable t)
    (σ : Kernel I P) [IsMarkovKernel σ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hiZ : Integrable Z μ) (h : Ω × P → ℝ) :
    let ν := μ ⊗ₘ σ.comap i hi
    let m := (mI.prod mT).comap (fun x => (i x,t x))
    let bp := (mT.prod mP).comap (fun x : Ω × P => (t x.1,x.2))
    (ν[(fun x : Ω × P => μ[Z | m] x.1) | bp] =ᵐ[ν] h) →
    ν[(fun x : Ω × P => Z x.1) | bp] =ᵐ[ν] h := by
  dsimp only
  intro hBayes
  let all := fun x : Ω × P => ((i x.1,t x.1),x.2)
  let mAll := ((mI.prod mT).prod mP).comap all
  let bp := (mT.prod mP).comap (fun x : Ω × P => (t x.1,x.2))
  letI : MeasurableSpace (Ω × P) := mΩ.prod mP
  have ha : Measurable[mΩ.prod mP] all :=
    ((hi.prodMk ht).comp measurable_fst).prodMk measurable_snd
  have hmAll : mAll ≤ mΩ.prod mP := ha.comap_le
  have hh : Measurable[mAll] (fun x : Ω × P => (t x.1,x.2)) :=
    (measurable_fst.snd.prodMk measurable_snd).comp
      (Measurable.of_comap_le le_rfl : Measurable[mAll] all)
  have hsub : bp ≤ mAll := hh.comap_le
  have hpres := quote_preserves_condExp μ (fun x => (i x,t x)) (hi.prodMk ht)
    (σ.comap Prod.fst measurable_fst) Z hZ hiZ
  exact bayes_from_cell_mean _ _ _ _ mAll bp hmAll hsub hpres hBayes

/-- The actual seller payoff on an independent price/state product
conditional on each seller observation is the expected row payoff.
The hypothesis is integrability of realized payments, not a moment
bound on prices. -/
theorem seller_payment_fubini {I : Type*} [MeasurableSpace I]
    (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (d : ℝ → Ω → ℝ)
    (hI : Integrable (fun x : I × (Ω × ℝ) => x.2.2*d x.2.2 x.2.1)
      (μ ⊗ₘ K.prod σ)) :
    (∫ x : I × (Ω × ℝ), x.2.2*d x.2.2 x.2.1 ∂(μ ⊗ₘ K.prod σ)) =
      ∫ i, rowSeller K σ d i ∂μ := by
  rw [Measure.integral_compProd hI]
  have hr := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI
  apply integral_congr_ae
  filter_upwards [hr.1] with i hi
  rw [Kernel.prod_apply] at hi ⊢
  exact integral_prod_symm _ hi

/-- Conditional expectation of an integrable joint outcome given the
first coordinate of a composition product: the row integral is a
version of that conditional expectation. -/
theorem condExp_first_compProd {I X : Type*} [mI : MeasurableSpace I] [mX : MeasurableSpace X]
    (μ : Measure I) [IsProbabilityMeasure μ] (K : Kernel I X) [IsMarkovKernel K]
    (F : I × X → ℝ) (hF : Measurable F) (hI : Integrable F (μ ⊗ₘ K)) :
    let ν := μ ⊗ₘ K
    ν[F | mI.comap Prod.fst] =ᵐ[ν] fun x => ∫ y, F (x.1,y) ∂K x.1 := by
  let ν := μ ⊗ₘ K
  let m := mI.comap (Prod.fst : I × X → I)
  letI : MeasurableSpace (I × X) := mI.prod mX
  have hm : m ≤ mI.prod mX := measurable_fst.comap_le
  let g := fun x => ∫ y, F (x,y) ∂K x
  have hg : Measurable g := (hF.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have hgI : Integrable g μ := by
    have hnorm := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).2
    apply hnorm.mono' hg.aestronglyMeasurable
    exact ae_of_all _ fun x => norm_integral_le_integral_norm _
  have hgJ := integrable_fst_quote μ K g hgI
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsFiniteMeasure (ν.trim hm) := isFiniteMeasure_trim (μ:=ν) hm
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hI
  · intro s hs hsfin
    exact hgJ.integrableOn
  · intro s hs hsfin
    obtain ⟨t,ht,he⟩ := hs
    have hsprod : s = t ×ˢ (Set.univ : Set X) := by
      rw [← he]
      ext x
      simp
    rw [hsprod,Measure.setIntegral_compProd ht MeasurableSet.univ hgJ.integrableOn,
      Measure.setIntegral_compProd ht MeasurableSet.univ hI.integrableOn]
    simp [g]
  · exact (hg.comp (Measurable.of_comap_le le_rfl :
      @Measurable (I × X) I m mI Prod.fst)).aestronglyMeasurable

/-- Interim E2's row revenue is the conditional expectation of the
actual joint payment. The seller's quote may have unbounded support. -/
theorem seller_payment_condExp {I : Type*} [mI : MeasurableSpace I]
    (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (d : ℝ → Ω → ℝ) (hd : Measurable (fun x : Ω × ℝ => d x.2 x.1))
    (hI : Integrable (fun x : I × (Ω × ℝ) => x.2.2*d x.2.2 x.2.1)
      (μ ⊗ₘ K.prod σ)) :
    let ν := μ ⊗ₘ K.prod σ
    ν[(fun x : I × (Ω × ℝ) => x.2.2*d x.2.2 x.2.1) |
      mI.comap Prod.fst] =ᵐ[ν] fun x => rowSeller K σ d x.1 := by
  let ν := μ ⊗ₘ K.prod σ
  let F := fun x : I × (Ω × ℝ) => x.2.2*d x.2.2 x.2.1
  have hF : Measurable F := measurable_snd.snd.mul (hd.comp measurable_snd)
  have h := condExp_first_compProd μ (K.prod σ) F hF hI
  have hr := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI
  have he : ∀ᵐ i ∂μ, (∫ y : Ω × ℝ, y.2*d y.2 y.1 ∂(K.prod σ) i) =
      rowSeller K σ d i := by
    filter_upwards [hr.1] with i hi
    rw [Kernel.prod_apply] at hi ⊢
    exact integral_prod_symm _ hi
  have he' : ∀ᵐ x : I × (Ω × ℝ) ∂ν, (∫ y : Ω × ℝ, y.2*d y.2 y.1 ∂(K.prod σ) x.1) =
      rowSeller K σ d x.1 := by
    have hmap : ∀ᵐ i ∂Measure.map (Prod.fst : I × (Ω × ℝ) → I) ν,
        (∫ y : Ω × ℝ, y.2*d y.2 y.1 ∂(K.prod σ) i) = rowSeller K σ d i := by
      rw [show Measure.map Prod.fst ν = μ from Measure.fst_compProd μ (K.prod σ)]
      exact he
    exact ae_of_ae_map measurable_fst.aemeasurable hmap
  exact h.trans he'

/-- A deterministic seller deviation has the corresponding row
expectation on the same joint space, regardless of the realized
quote law. -/
theorem seller_deviation_condExp {I : Type*} [mI : MeasurableSpace I]
    (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (d : ℝ → Ω → ℝ) (q : ℝ) (hd : Measurable (d q))
    (hI : Integrable (fun x : I × (Ω × ℝ) => q*d q x.2.1)
      (μ ⊗ₘ K.prod σ)) :
    let ν := μ ⊗ₘ K.prod σ
    ν[(fun x : I × (Ω × ℝ) => q*d q x.2.1) |
      mI.comap Prod.fst] =ᵐ[ν] fun x => ∫ y, q*d q y ∂K x.1 := by
  let ν := μ ⊗ₘ K.prod σ
  let F := fun x : I × (Ω × ℝ) => q*d q x.2.1
  have hF : Measurable F := measurable_const.mul (hd.comp measurable_snd.fst)
  have h := condExp_first_compProd μ (K.prod σ) F hF hI
  have hr := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI
  have he : ∀ᵐ i ∂μ, (∫ y : Ω × ℝ, q*d q y.1 ∂(K.prod σ) i) =
      ∫ y, q*d q y ∂K i := by
    filter_upwards [hr.1] with i hi
    rw [Kernel.prod_apply] at hi ⊢
    rw [integral_prod _ hi]
    simp
  have he' : ∀ᵐ x : I × (Ω × ℝ) ∂ν, (∫ y : Ω × ℝ, q*d q y.1 ∂(K.prod σ) x.1) =
      ∫ y, q*d q y ∂K x.1 := by
    have hmap : ∀ᵐ i ∂Measure.map (Prod.fst : I × (Ω × ℝ) → I) ν,
        (∫ y : Ω × ℝ, q*d q y.1 ∂(K.prod σ) i) = ∫ y, q*d q y ∂K i := by
      rw [show Measure.map Prod.fst ν = μ from Measure.fst_compProd μ (K.prod σ)]
      exact he
    exact ae_of_ae_map measurable_fst.aemeasurable hmap
  exact h.trans he'

/-- The manuscript's interim E2 inequalities imply the joint
conditional-expectation inequalities used by the outer-bound proof. -/
theorem seller_e2_condExp {I : Type*} [mI : MeasurableSpace I]
    (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (d : ℝ → Ω → ℝ) (hd : Measurable (fun x : Ω × ℝ => d x.2 x.1))
    (q : ℝ) (hdq : Measurable (d q))
    (hP : Integrable (fun x : I × (Ω × ℝ) => x.2.2*d x.2.2 x.2.1)
      (μ ⊗ₘ K.prod σ))
    (hD : Integrable (fun x : I × (Ω × ℝ) => q*d q x.2.1)
      (μ ⊗ₘ K.prod σ))
    (hE2 : ∀ᵐ i ∂μ, (∫ y, q*d q y ∂K i) ≤ rowSeller K σ d i) :
    let ν := μ ⊗ₘ K.prod σ
    ν[(fun x : I × (Ω × ℝ) => q*d q x.2.1) | mI.comap Prod.fst] ≤ᵐ[ν]
    ν[(fun x : I × (Ω × ℝ) => x.2.2*d x.2.2 x.2.1) | mI.comap Prod.fst] := by
  let ν := μ ⊗ₘ K.prod σ
  have hmap : ∀ᵐ i ∂Measure.map (Prod.fst : I × (Ω × ℝ) → I) ν,
      (∫ y, q*d q y ∂K i) ≤ rowSeller K σ d i := by
    rw [show Measure.map Prod.fst ν = μ from Measure.fst_compProd μ (K.prod σ)]
    exact hE2
  have hrow : ∀ᵐ x : I × (Ω × ℝ) ∂ν, (∫ y, q*d q y ∂K x.1) ≤ rowSeller K σ d x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hmap
  filter_upwards [seller_deviation_condExp μ K σ d q hdq hD,
    seller_payment_condExp μ K σ d hd hP,hrow] with x h1 h2 h3
  rwa [h1,h2]

/-- Uninformed-buyer triangle bound directly in the actual seller
row-product model, with the interim E2 inequality rather than a
postulated conditional-payment inequality. Both payment integrability
and the deviation conditional expectations follow from obedience. -/
theorem uninformed_product_outer {I : Type*} [mI : MeasurableSpace I]
    (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Kernel I Ω) [IsMarkovKernel K] (σ : Kernel I ℝ) [IsMarkovKernel σ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (d h : ℝ → Ω → ℝ)
    (hdjoint : Measurable (fun y : Ω × ℝ => d y.2 y.1))
    (hhjoint : Measurable (fun y : Ω × ℝ => h y.2 y.1))
    (bPriceObs : MeasurableSpace (I × (Ω × ℝ)))
    (hbObs : bPriceObs ≤ mI.prod (mΩ.prod (borel ℝ)))
    {k H : ℝ} (hk : 0 ≤ k)
    (hval : ∀ᵐ x : I × (Ω × ℝ) ∂(μ ⊗ₘ K.prod σ), Z x.2.1 ∈ Icc k H)
    (hp0 : ∀ᵐ x : I × (Ω × ℝ) ∂(μ ⊗ₘ K.prod σ), 0 ≤ x.2.2)
    (hdP : Measurable[bPriceObs] (fun x : I × (Ω × ℝ) => d x.2.2 x.2.1))
    (hbuy : ∀ᵐ x : I × (Ω × ℝ) ∂(μ ⊗ₘ K.prod σ), ∀ q ≥ 0,
      d q x.2.1 ∈ Icc (0:ℝ) 1 ∧ h q x.2.1 ∈ Icc k H ∧
      max (h q x.2.1-q) 0 ≤ d q x.2.1*(h q x.2.1-q))
    (hBayes : (μ ⊗ₘ K.prod σ)[(fun x : I × (Ω × ℝ) => Z x.2.1) | bPriceObs]
      =ᵐ[μ ⊗ₘ K.prod σ] fun x => h x.2.2 x.2.1)
    (hE2 : ∀ q ≥ 0, ∀ᵐ i ∂μ, (∫ y, q*d q y ∂K i) ≤ rowSeller K σ d i) :
    let ν := μ ⊗ₘ K.prod σ
    (∫ x : I × (Ω × ℝ), d x.2.2 x.2.1*(Z x.2.1-x.2.2) ∂ν,
      ∫ x : I × (Ω × ℝ), x.2.2*d x.2.2 x.2.1 ∂ν) ∈
      surplusTriangle (∫ x : I × (Ω × ℝ), Z x.2.1 ∂ν) k := by
  let ν := μ ⊗ₘ K.prod σ
  letI : MeasurableSpace (I × (Ω × ℝ)) := mI.prod (mΩ.prod (borel ℝ))
  have hdq (q : ℝ) : Measurable (d q) :=
    hdjoint.comp (measurable_id.prodMk measurable_const)
  have hP : Integrable (fun x : I × (Ω × ℝ) => x.2.2*d x.2.2 x.2.1) ν := by
    apply (integrable_const H).mono' (measurable_snd.snd.mul (hdjoint.comp measurable_snd)).aestronglyMeasurable
    filter_upwards [hbuy,hp0] with x hb hp
    obtain ⟨ha,hm,ho⟩ := hb x.2.2 hp
    change ‖x.2.2*d x.2.2 x.2.1‖ ≤ H
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp ha.1)]
    have hl := mul_le_of_le_one_right (hk.trans hm.1) ha.2
    have hle : x.2.2*d x.2.2 x.2.1 ≤ h x.2.2 x.2.1*d x.2.2 x.2.1 := by
      nlinarith only [ho,le_max_right (h x.2.2 x.2.1-x.2.2) 0]
    exact hle.trans (hl.trans hm.2)
  have hD (q : ℝ) (hq : 0 ≤ q) :
      Integrable (fun x : I × (Ω × ℝ) => q*d q x.2.1) ν := by
    apply (integrable_const q).mono' (measurable_const.mul ((hdq q).comp measurable_snd.fst)).aestronglyMeasurable
    filter_upwards [hbuy] with x hb
    have ha := (hb q hq).1
    change ‖q*d q x.2.1‖ ≤ q
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hq ha.1)]
    exact mul_le_of_le_one_right hq ha.2
  exact uninformed_exact_outer ν (fun x => Z x.2.1) (fun x => x.2.2)
    (fun q x => d q x.2.1) (fun q x => h q x.2.1)
    (mI.comap Prod.fst) bPriceObs measurable_fst.comap_le hbObs hk
    (hZ.comp measurable_snd.fst) measurable_snd.snd hval hp0 hdP
    (hhjoint.comp measurable_snd) (fun q => (hdq q).comp measurable_snd.fst)
    hbuy hBayes
    (fun q hq => seller_e2_condExp μ K σ d hdjoint q (hdq q) hP (hD q hq) (hE2 q hq))

end
end ResearchNotes.DistributivePower
