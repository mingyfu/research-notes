import ResearchNotes.RectangularCarving
import ResearchNotes.QuoteKernelBridge

/-! Appendix D.1: public cells, actual observation tests and robust
high extraction. The seller and buyer both observe their own type
and the public label. A pooled price depends only on that label. -/

open MeasureTheory Set Classical
open scoped ENNReal Topology BigOperators Function
namespace ResearchNotes.DistributivePower.HighExtraction
noncomputable section
set_option maxHeartbeats 1000000

variable {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Finite and measurable public label partition. -/
theorem public_partition (μ : Measure Ω) (lab : Ω → J)
    (s : Finset J) (hl : Measurable lab) (hr : ∀ x, lab x ∈ s)
    (g : Ω → ℝ) (hg : Integrable g μ) :
    (∫ x, g x ∂μ) = ∑ j ∈ s, ∫ x in lab ⁻¹' {j}, g x ∂μ := by
  have hu : (⋃ j ∈ s, lab ⁻¹' {j}) = univ := by
    ext x
    simp only [mem_iUnion,mem_preimage,mem_singleton_iff,mem_univ,iff_true]
    exact ⟨lab x,hr x,rfl⟩
  have hp : Set.Pairwise (↑s : Set J) (Disjoint on fun j => lab ⁻¹' {j}) := by
    intro i hi j hj hij
    exact Set.disjoint_left.2 fun x hx hy => hij (hx.symm.trans hy)
  rw [← setIntegral_univ,← hu]
  exact integral_biUnion_finset s (fun j _ => hl (measurableSet_singleton j)) hp
    (fun j _ => hg.integrableOn)

/-- Constant deviations on every event of the seller's information
imply a measurable finite public-label deviation with the same δ.
In particular the error is not multiplied by the number of cells. -/
theorem labelled_deviation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lab : Ω → J) (s : Finset J) (hl : Measurable lab) (hr : ∀ x, lab x ∈ s)
    (P : J → ℝ) (d : ℝ → Ω → ℝ) (pay : Ω → ℝ) (δ : ℝ)
    (hP : ∀ j ∈ s, 0 ≤ P j) (hpay : Integrable pay μ)
    (hd : Integrable (fun x => P (lab x) * d (P (lab x)) x) μ)
    (hlocal : ∀ j ∈ s, ∀ p ≥ 0,
      (∫ x in lab ⁻¹' {j}, p*d p x ∂μ) ≤
      (∫ x in lab ⁻¹' {j}, pay x ∂μ) + δ*μ.real (lab ⁻¹' {j})) :
    (∫ x, P (lab x)*d (P (lab x)) x ∂μ) ≤ (∫ x, pay x ∂μ)+δ := by
  rw [public_partition μ lab s hl hr _ hd,public_partition μ lab s hl hr _ hpay]
  have hm := public_partition μ lab s hl hr (fun _ => 1) (integrable_const (1:ℝ))
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at hm
  have hl' (j : J) (hj : j ∈ s) :
      (∫ x in lab ⁻¹' {j}, P (lab x)*d (P (lab x)) x ∂μ) ≤
      (∫ x in lab ⁻¹' {j}, pay x ∂μ) + δ*μ.real (lab ⁻¹' {j}) := by
    rw [setIntegral_congr_fun (hl (measurableSet_singleton j)) (fun x hx => by
      have he : lab x = j := hx
      rw [he])]
    exact hlocal j hj (P j) (hP j hj)
  calc
    _ ≤ ∑ j ∈ s, ((∫ x in lab ⁻¹' {j}, pay x ∂μ) + δ*μ.real (lab ⁻¹' {j})) :=
      Finset.sum_le_sum hl'
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← hm,mul_one]

/-- Full buyer-observation event gluing for deterministic public quotes.
Every measurable event involving taste, label and quote has measurable
taste sections. Bayes on those sections suffices, without weakening E3
for arbitrary non-pooled profiles. -/
theorem pooled_bayes (μ : Measure Ω) [IsFiniteMeasure μ]
    {V : Type*} [MeasurableSpace V] (v : Ω → V) (hv : Measurable v)
    (lab : Ω → J) (s : Finset J) (hl : Measurable lab) (hr : ∀ x, lab x ∈ s)
    (P : J → ℝ) (hP : Measurable P) (Z m : Ω → ℝ)
    (hZ : Integrable Z μ) (hm : Integrable m μ)
    (hb : ∀ j ∈ s, ∀ A : Set V, MeasurableSet A →
      (∫ x in lab ⁻¹' {j} ∩ v ⁻¹' A, m x ∂μ) =
        ∫ x in lab ⁻¹' {j} ∩ v ⁻¹' A, Z x ∂μ)
    (A : Set (V × J × ℝ)) (hA : MeasurableSet A) :
    let obs := fun x => (v x,lab x,P (lab x))
    (∫ x in obs ⁻¹' A, m x ∂μ) = ∫ x in obs ⁻¹' A, Z x ∂μ := by
  dsimp
  let obs := fun x => (v x,lab x,P (lab x))
  have ho : Measurable obs := hv.prodMk (hl.prodMk (hP.comp hl))
  let ν := μ.restrict (obs ⁻¹' A)
  change (∫ x, m x ∂ν) = ∫ x, Z x ∂ν
  rw [public_partition ν lab s hl hr _ hm.integrableOn,
    public_partition ν lab s hl hr _ hZ.integrableOn]
  apply Finset.sum_congr rfl
  intro j hj
  let Aj := (fun w : V => (w,j,P j)) ⁻¹' A
  have hAj : MeasurableSet Aj := (measurable_id.prodMk (measurable_const.prodMk measurable_const)) hA
  rw [Measure.restrict_restrict (hl (measurableSet_singleton j))]
  have he : lab ⁻¹' {j} ∩ obs ⁻¹' A = lab ⁻¹' {j} ∩ v ⁻¹' Aj := by
    ext x
    constructor <;> intro hx
    · have h : lab x = j := hx.1
      exact ⟨hx.1,by simpa [obs,Aj,h] using hx.2⟩
    · have h : lab x = j := hx.1
      exact ⟨hx.1,by simpa [obs,Aj,h] using hx.2⟩
  rw [he]
  exact hb j hj Aj hAj


/-- Quantitative robust payoff guarantee on the actual joint law,
using only E2 tested locally on public events, not a postulated
global deviation against an endogenous price. -/
theorem finite_public_high_extraction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lab : Ω → J) (s : Finset J) (hl : Measurable lab) (hr : ∀ x, lab x ∈ s)
    (L : J → ℝ) (hL : Measurable L)
    (Z m p a : Ω → ℝ) {H δ η e : ℝ}
    (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hη : 0 < η) (hδη : δ ≤ η^2) (he : 0 ≤ e)
    (hZ : Measurable Z) (hm : Measurable m) (hp : Measurable p) (ha : Measurable a)
    (hb : ∀ᵐ x ∂μ, L (lab x) ∈ Icc 0 H ∧ Z x ∈ Icc (L (lab x)) H ∧
      m x ∈ Icc (L (lab x)) H ∧ 0 ≤ p x ∧ a x ∈ Icc (0:ℝ) 1 ∧ a x*(p x-m x) ≤ δ)
    (hgap : (∫ x, Z x-L (lab x) ∂μ) ≤ e)
    (hBayes : (∫ x, a x*Z x ∂μ) = ∫ x, a x*m x ∂μ)
    (d h : ℝ → Ω → ℝ)
    (hd : Measurable (fun x => d (max 0 (L (lab x)-η)) x))
    (hbuy : ∀ᵐ x ∂μ, ∀ q ≥ 0, d q x ∈ Icc (0:ℝ) 1 ∧ L (lab x) ≤ h q x ∧
      max (h q x-q) 0 ≤ d q x*(h q x-q)+δ)
    (hsell : ∀ j ∈ s, ∀ q ≥ 0, (∫ x in lab ⁻¹' {j}, q*d q x ∂μ) ≤
      (∫ x in lab ⁻¹' {j}, p x*a x ∂μ)+δ*μ.real (lab ⁻¹' {j})) :
    let W := ∫ x, Z x ∂μ
    let S := ∫ x, p x*a x ∂μ
    let B := ∫ x, a x*(Z x-p x) ∂μ
    let loss := e+(H+1)*η+δ
    |B| ≤ loss ∧ |S-W| ≤ loss+δ := by
  have ho := payoff_outer_bounds μ Z m p a H δ hH hδ hZ hm hp ha
    (hb.mono fun x hx => ⟨⟨hx.1.1.trans hx.2.1.1,hx.2.1.2⟩,
      ⟨hx.1.1.trans hx.2.2.1.1,hx.2.2.1.2⟩,hx.2.2.2⟩) hBayes
  let P := fun j => max 0 (L j-η)
  have hP0 (j : J) : 0 ≤ P j := le_max_left _ _
  have hP : Measurable (fun x => P (lab x)) :=
    measurable_const.max ((hL.comp hl).sub measurable_const)
  have hi : Integrable (fun x => P (lab x)*d (P (lab x)) x) μ := by
    apply Integrable.of_bound (hP.mul hd).aestronglyMeasurable H
    filter_upwards [hb,hbuy] with x hx hy
    have hqH : P (lab x) ≤ H := max_le hH (by linarith [hx.1.2])
    have hda := (hy (P (lab x)) (hP0 (lab x))).1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hP0 _) hda.1)]
    exact (mul_le_of_le_one_right (hP0 _) hda.2).trans hqH
  have hs := labelled_deviation μ lab s hl hr P d (fun x => p x*a x) δ
    (fun j _ => hP0 j) ho.1 hi hsell
  exact RectangularCarving.labelled_high_extraction μ Z m p a (L ∘ lab)
    hH hδ hη hδη he hZ hm hp ha (hL.comp hl) hb hgap hBayes d h hd hbuy hs


section Cells
variable {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]

/-- An exact pooled witness on a public label's actual (possibly
unnormalized) law. The two test-set properties are interim conditions,
not merely ex-ante comparisons. -/
structure PooledCell (μ : Measure (Q × V)) (Z : Q × V → ℝ) (H : ℝ) where
  price : ℝ
  price_nonneg : 0 ≤ price
  mean : V → ℝ
  belief : ℝ → V → ℝ
  accept : ℝ → V → ℝ
  mean_meas : Measurable mean
  belief_meas : ∀ x, Measurable (belief x)
  accept_meas : ∀ x, Measurable (accept x)
  belief_joint : Measurable (fun x : ℝ × V => belief x.1 x.2)
  accept_joint : Measurable (fun x : ℝ × V => accept x.1 x.2)
  onpath : belief price = mean
  mean_test : ∀ A : Set V, MeasurableSet A →
    (∫ x in (univ : Set Q) ×ˢ A, mean x.2 ∂μ) =
      ∫ x in (univ : Set Q) ×ˢ A, Z x ∂μ
  buyer : ∀ v p, 0 ≤ p → belief p v ∈ Icc 0 H ∧
    accept p v ∈ Icc 0 1 ∧
    max (belief p v-p) 0 = accept p v*(belief p v-p)
  support : ∀ (l u : V → ℝ), Measurable l → Measurable u →
    (∀ᵐ x ∂μ, Z x ∈ Icc (l x.2) (u x.2)) →
    ∀ᵐ x ∂μ, ∀ p, belief p x.2 ∈ Icc (l x.2) (u x.2)
  seller : ∀ B : Set Q, MeasurableSet B → ∀ p ≥ 0,
    (∫ x in B ×ˢ (univ : Set V), p*accept p x.2 ∂μ) ≤
      ∫ x in B ×ˢ (univ : Set V), price*accept price x.2 ∂μ

/-- Scaling preserves every exact interim test, including zero-mass
cells. This is why the witness need not normalize the entire market. -/
def PooledCell.smul {μ : Measure (Q × V)} {Z : Q × V → ℝ} {H : ℝ}
    (E : PooledCell μ Z H) (c : ℝ≥0∞) : PooledCell (c • μ) Z H where
  price := E.price
  price_nonneg := E.price_nonneg
  mean := E.mean
  belief := E.belief
  accept := E.accept
  mean_meas := E.mean_meas
  belief_meas := E.belief_meas
  accept_meas := E.accept_meas
  belief_joint := E.belief_joint
  accept_joint := E.accept_joint
  onpath := E.onpath
  mean_test := by
    intro A hA
    rw [Measure.restrict_smul,integral_smul_measure,integral_smul_measure,E.mean_test A hA]
  buyer := E.buyer
  support := by
    intro l u hl hu hb
    by_cases hc : c = 0
    · simp [hc]
    · have hb' : ∀ᵐ x ∂μ, Z x ∈ Icc (l x.2) (u x.2) := by
        rw [ae_iff] at hb ⊢
        rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hb
        exact hb.resolve_left hc
      exact Measure.ae_smul_measure (E.support l u hl hu hb') c
  seller := by
    intro B hB p hp
    simp only [Measure.restrict_smul,integral_smul_measure,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (E.seller B hB p hp) ENNReal.toReal_nonneg

/-- The residual's exact equilibrium, now stated on each actual
unnormalized public-label law, testing every taste and quality event. -/
theorem residual_cell [TopologicalSpace Q] [BorelSpace Q]
    (G : Measure Q) (F : Measure V) [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    [Measure.IsOpenPosMeasure G]
    (r Z : Q × V → ℝ) (ℓ m : V → ℝ) (hr : Measurable r) (hZ : Measurable Z)
    (hl : Measurable ℓ) (hm : Measurable m)
    {d D H : ℝ} (hd : 0 < d) (hD : d ≤ D) (hH : 0 ≤ H)
    (hrb : ∀ x, r x ∈ Icc d D) (hZb : ∀ x, Z x ∈ Icc 0 H)
    (hlb : ∀ v, ℓ v ∈ Icc 0 H) (hmb : ∀ v, m v ∈ Icc (ℓ v) H)
    (hpost : m = ResidualMarket.posterior G r Z)
    (hcont : ∀ v, Continuous (fun q => Z (q,v)))
    (hmin : ∀ v, ∃ q, Z (q,v) = ℓ v)
    (hlo : ∀ q v, ℓ v ≤ Z (q,v))
    (A : Set V) (hA : MeasurableSet A) (p : ℝ) (hp : 0 ≤ p)
    (hopt : ∀ q x, 0 ≤ x →
      ResidualMarket.rowRevenue F (fun v => r (q,v)) ℓ m A p x ≤
        ResidualMarket.rowRevenue F (fun v => r (q,v)) ℓ m A p p) :
    Nonempty (PooledCell ((ResidualMarket.residualLaw G F r).restrict ((univ : Set Q) ×ˢ A)) Z H) := by
  let M := ResidualMarket.residualLaw G F r
  refine ⟨{
    price := p
    price_nonneg := hp
    mean := m
    belief := fun x v => if x=p then m v else ℓ v
    accept := ResidualMarket.decision ℓ m p
    mean_meas := hm
    belief_meas := fun x => by by_cases h : x=p <;> simp [h,hm,hl]
    accept_meas := ResidualMarket.decision_measurable hl hm p
    belief_joint := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (hm.comp measurable_snd) (hl.comp measurable_snd)
    accept_joint := by
      unfold ResidualMarket.decision
      exact Measurable.ite (measurableSet_le measurable_fst
        (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
          (hm.comp measurable_snd) (hl.comp measurable_snd))) measurable_const measurable_const
    onpath := by funext v; simp
    mean_test := ?_
    buyer := ?_
    support := ?_
    seller := ?_ }⟩
  · intro B hB
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod hB)]
    simp only [Set.prod_inter_prod,inter_univ,univ_inter]
    rw [hpost]
    exact ResidualMarket.posterior_bayes_test G F r Z hr hZ hd hD hrb hZb hH (hB.inter hA)
  · intro y x hx
    refine ⟨?_,ResidualMarket.decision_range ℓ m p x y,
      ResidualMarket.decision_obedient ℓ m p x y⟩
    split_ifs
    · exact ⟨(hlb y).1.trans (hmb y).1,(hmb y).2⟩
    · exact hlb y
  · intro l u hl' hu' hb
    have heq : (ResidualMarket.residualLaw G F r).restrict ((univ : Set Q) ×ˢ A) =
        (G.prod (F.restrict A)).withDensity (fun x => ENNReal.ofReal (r x)) := by
      rw [ResidualMarket.residualLaw,restrict_withDensity (MeasurableSet.univ.prod hA),
        ← Measure.prod_restrict,Measure.restrict_univ]
    rw [heq,ae_withDensity_iff hr.ennreal_ofReal] at hb ⊢
    have hp : ∀ᵐ x ∂G.prod (F.restrict A), Z x ∈ Icc (l x.2) (u x.2) :=
      hb.mono fun x hx => hx ((ENNReal.ofReal_pos.mpr (hd.trans_le (hrb x).1)).ne')
    have hmset : MeasurableSet {x : Q × V | Z x ∈ Icc (l x.2) (u x.2)} :=
      (measurableSet_le (hl'.comp measurable_snd) hZ).inter
        (measurableSet_le hZ (hu'.comp measurable_snd))
    have hf := (Measure.ae_ae_comm (μ:=G) (ν:=F.restrict A) (p:=fun q v => Z (q,v) ∈ Icc (l v) (u v)) hmset).mp
      ((Measure.ae_prod_iff_ae_ae hmset).mp hp)
    have hc : ∀ᵐ v ∂F.restrict A, ℓ v ∈ Icc (l v) (u v) ∧ m v ∈ Icc (l v) (u v) := by
      filter_upwards [hf] with v hv
      have hminv : l v ≤ ℓ v := by
        by_contra! hlt
        obtain ⟨q,hq⟩ := hmin v
        let U := {q : Q | Z (q,v) < l v}
        have ho : IsOpen U := isOpen_lt (hcont v) continuous_const
        have hn : U.Nonempty := ⟨q,by simpa [U,hq] using hlt⟩
        have hpos := ho.measure_pos G hn
        have hz : G U = 0 := by
          apply measure_mono_null (show U ⊆ {q | ¬Z (q,v) ∈ Icc (l v) (u v)} from fun q hq' hq'' =>
            (not_lt_of_ge hq''.1) hq') (ae_iff.mp hv)
        exact hpos.ne' hz
      have hmaxv : ℓ v ≤ u v := by
        have h := hv.mono fun q hq => (hlo q v).trans hq.2
        exact (h.exists.choose_spec)
      have hri : Integrable (fun q => r (q,v)) G := ResidualMarket.bounded_integrable G (hr.comp (measurable_id.prodMk measurable_const))
        (fun q => ⟨hd.le.trans (hrb (q,v)).1,(hrb (q,v)).2⟩)
      have hzi : Integrable (fun q => r (q,v)*Z (q,v)) G := ResidualMarket.bounded_integrable G
        ((hr.mul hZ).comp (measurable_id.prodMk measurable_const)) (fun q =>
          ⟨mul_nonneg (hd.le.trans (hrb (q,v)).1) (hZb (q,v)).1,
            mul_le_mul (hrb (q,v)).2 (hZb (q,v)).2 (hZb (q,v)).1 (hd.le.trans hD)⟩)
      have hden : 0 < ∫ q, r (q,v) ∂G := hd.trans_le (by
        simpa using integral_mono (integrable_const d) hri (fun q => (hrb (q,v)).1))
      have hml : l v ≤ m v := by
        have h := integral_mono_ae (hri.const_mul (l v)) hzi
          (hv.mono fun q hq => by
            dsimp
            nlinarith [mul_le_mul_of_nonneg_left hq.1 (hd.le.trans (hrb (q,v)).1)])
        rw [integral_const_mul] at h
        rw [hpost,ResidualMarket.posterior]
        exact (le_div_iff₀ hden).2 h
      have hmu : m v ≤ u v := by
        have h := integral_mono_ae hzi (hri.const_mul (u v))
          (hv.mono fun q hq => by
            dsimp
            nlinarith [mul_le_mul_of_nonneg_left hq.2 (hd.le.trans (hrb (q,v)).1)])
        rw [integral_const_mul] at h
        rw [hpost,ResidualMarket.posterior]
        exact (div_le_iff₀ hden).2 (by nlinarith)
      exact ⟨⟨hminv,hmaxv⟩,⟨hml,hmu⟩⟩
    have hcomp : MeasurableSet {x : Q × V | ℓ x.2 ∈ Icc (l x.2) (u x.2) ∧ m x.2 ∈ Icc (l x.2) (u x.2)} :=
      ((measurableSet_le (hl'.comp measurable_snd) (hl.comp measurable_snd)).inter
        (measurableSet_le (hl.comp measurable_snd) (hu'.comp measurable_snd))).inter
      ((measurableSet_le (hl'.comp measurable_snd) (hm.comp measurable_snd)).inter
        (measurableSet_le (hm.comp measurable_snd) (hu'.comp measurable_snd)))
    have hboth := (Measure.ae_prod_iff_ae_ae hcomp).mpr (ae_of_all G fun _ => hc)
    filter_upwards [hboth] with x hx
    intro _ p
    split_ifs
    · exact hx.2
    · exact hx.1
  · intro B hB x hx
    rw [Measure.restrict_restrict (hB.prod MeasurableSet.univ)]
    simp only [Set.prod_inter_prod,inter_univ,univ_inter]
    rw [ResidualMarket.row_revenue_test G F r ℓ m hr hl hm (hd.le.trans hD)
      (fun x => ⟨hd.le.trans (hrb x).1,(hrb x).2⟩) hA hB p x hx,
      ResidualMarket.row_revenue_test G F r ℓ m hr hl hm (hd.le.trans hD)
      (fun x => ⟨hd.le.trans (hrb x).1,(hrb x).2⟩) hA hB p p hp]
    have hi (z : ℝ) (hz : 0 ≤ z) :
        Integrable (fun q => ResidualMarket.rowRevenue F (fun v => r (q,v)) ℓ m A p z) (G.restrict B) := by
      unfold ResidualMarket.rowRevenue
      have hmeas : Measurable (fun y : Q × V =>
          z * ResidualMarket.decision ℓ m p z y.2 * r y) :=
        (measurable_const.mul ((ResidualMarket.decision_measurable hl hm p z).comp measurable_snd)).mul hr
      have hmm := hmeas.stronglyMeasurable.integral_prod_right' (ν:=F.restrict A)
      apply Integrable.of_bound hmm.aestronglyMeasurable (z*D)
      filter_upwards [] with q
      have hf : Integrable (fun v => z*ResidualMarket.decision ℓ m p z v*r (q,v)) (F.restrict A) :=
        ResidualMarket.bounded_integrable _ (hmeas.comp (measurable_const.prodMk measurable_id))
          (fun v => ⟨mul_nonneg (mul_nonneg hz (ResidualMarket.decision_range ℓ m p z v).1) (hd.le.trans (hrb _).1),
            mul_le_mul (mul_le_of_le_one_right hz (ResidualMarket.decision_range ℓ m p z v).2)
              (hrb _).2 (hd.le.trans (hrb _).1) hz⟩)
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun v =>
        mul_nonneg (mul_nonneg hz (ResidualMarket.decision_range ℓ m p z v).1) (hd.le.trans (hrb _).1))]
      calc
        _ ≤ ∫ v : V, z*D ∂F.restrict A := integral_mono hf (integrable_const _) (fun v =>
          mul_le_mul (mul_le_of_le_one_right hz (ResidualMarket.decision_range ℓ m p z v).2)
            (hrb _).2 (hd.le.trans (hrb _).1) hz)
        _ ≤ z*D := by
          rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
          exact mul_le_of_le_one_left (mul_nonneg hz (hd.le.trans hD)) (by
            have h := measureReal_mono (μ:=F) (subset_univ A)
            simpa using h)
    exact integral_mono (hi x hx) (hi p hp) (fun q => hopt q x hx)


/-- Exact pooling in a product cell, with true Bayes on every taste
event and seller optimality on every quality event. -/
theorem product_cell (G : Measure Q) (F : Measure V)
    [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    (Z : Q × V → ℝ) (hZ : Measurable Z) {H : ℝ}
    (hH : 0 ≤ H) (hZb : ∀ x, Z x ∈ Icc 0 H) :
    Nonempty (PooledCell (G.prod F) Z H) := by
  let m := fun v => ∫ q, Z (q,v) ∂G
  have hm : Measurable m := hZ.stronglyMeasurable.integral_prod_left'.measurable
  have hmb (v : V) : m v ∈ Icc 0 H := by
    have hi := ResidualMarket.bounded_integrable G
      (hZ.comp (measurable_id.prodMk measurable_const)) (fun q => hZb (q,v))
    exact ⟨integral_nonneg (fun q => (hZb (q,v)).1),
      by simpa using integral_mono hi (integrable_const H) (fun q => (hZb (q,v)).2)⟩
  obtain ⟨p,hp,E⟩ := RectangularCarving.independent_cell_pool G F Z hZ hH hZb
  change SilentBuyerPricing.Equilibrium F m (SilentBuyerPricing.tieAccept m) (Measure.dirac p) 0 at E
  refine ⟨{
    price := p
    price_nonneg := hp.1
    mean := m
    belief := fun _ => m
    accept := fun x v => SilentBuyerPricing.tieAccept m v x
    mean_meas := hm
    belief_meas := fun _ => hm
    accept_meas := E.obey.measurable
    belief_joint := hm.comp measurable_snd
    accept_joint := by
      unfold SilentBuyerPricing.tieAccept
      exact Measurable.ite (measurableSet_le measurable_fst (hm.comp measurable_snd)) measurable_const measurable_const
    onpath := rfl
    mean_test := ?_
    buyer := ?_
    support := ?_
    seller := ?_ }⟩
  · intro A hA
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    have hi := ResidualMarket.bounded_integrable (G.prod (F.restrict A)) hZ hZb
    have hi' : Integrable (fun x : Q × V => m x.2) (G.prod (F.restrict A)) :=
      ResidualMarket.bounded_integrable (G.prod (F.restrict A))
      (hm.comp measurable_snd) (fun x => hmb x.2)
    rw [integral_prod_symm _ hi,integral_prod_symm _ hi']
    simp [m]
  · intro x q hq
    refine ⟨hmb _,E.obey.range _ _,?_⟩
    have hh := E.obey.regret x q hq
    rw [add_zero] at hh
    exact le_antisymm hh (by
      unfold SilentBuyerPricing.tieAccept
      split_ifs with h
      · simp [max_eq_left (sub_nonneg.mpr h)]
      · simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))])
  · intro l u hl hu hb
    have hset : MeasurableSet {x : Q × V | Z x ∈ Icc (l x.2) (u x.2)} :=
      (measurableSet_le (hl.comp measurable_snd) hZ).inter
        (measurableSet_le hZ (hu.comp measurable_snd))
    have hf := (Measure.ae_ae_comm (μ:=G) (ν:=F) (p:=fun q v => Z (q,v) ∈ Icc (l v) (u v)) hset).mp
      ((Measure.ae_prod_iff_ae_ae hset).mp hb)
    have hmean : ∀ᵐ v ∂F, m v ∈ Icc (l v) (u v) := by
      filter_upwards [hf] with v hv
      have hi := ResidualMarket.bounded_integrable G (hZ.comp (measurable_id.prodMk measurable_const))
        (fun q => hZb (q,v))
      exact ⟨by simpa using integral_mono_ae (integrable_const (l v)) hi (hv.mono fun q h => h.1),
        by simpa using integral_mono_ae hi (integrable_const (u v)) (hv.mono fun q h => h.2)⟩
    have hset' : MeasurableSet {x : Q × V | m x.2 ∈ Icc (l x.2) (u x.2)} :=
      (measurableSet_le (hl.comp measurable_snd) (hm.comp measurable_snd)).inter
        (measurableSet_le (hm.comp measurable_snd) (hu.comp measurable_snd))
    exact ((Measure.ae_prod_iff_ae_ae hset').mpr (ae_of_all G fun _ => hmean)).mono fun x hx _ => hx
  · intro B hB q hq
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    have hi (z : ℝ) (hz : 0 ≤ z) :
        Integrable (fun x : Q × V => z*SilentBuyerPricing.tieAccept m x.2 z) ((G.restrict B).prod F) :=
      ResidualMarket.bounded_integrable _ (measurable_const.mul ((E.obey.measurable z).comp measurable_snd))
      (fun x => ⟨mul_nonneg hz (E.obey.range x.2 z).1,
        mul_le_of_le_one_right hz (E.obey.range x.2 z).2⟩)
    rw [integral_prod _ (hi q hq),integral_prod _ (hi p hp.1)]
    have hh := E.deviations q hq
    unfold SilentBuyerPricing.seller at hh
    rw [integral_dirac,add_zero] at hh
    change (∫ _ : Q in B, SilentBuyerPricing.earn F (SilentBuyerPricing.tieAccept m) q ∂G) ≤
      ∫ _ : Q in B, SilentBuyerPricing.earn F (SilentBuyerPricing.tieAccept m) p ∂G
    exact integral_mono (integrable_const _) (integrable_const _) (fun _ => hh)


/-- Every finite product cell, including empty cells, has a pooled
witness. Normalization is local; the original submeasure is unchanged. -/
theorem finite_product_cell (G : Measure Q) (F : Measure V)
    [IsFiniteMeasure G] [IsFiniteMeasure F]
    (Z : Q × V → ℝ) (hZ : Measurable Z) {H : ℝ}
    (hH : 0 ≤ H) (hZb : ∀ x, Z x ∈ Icc 0 H) :
    Nonempty (PooledCell (G.prod F) Z H) := by
  by_cases hG : G univ = 0
  · have hg : G = 0 := Measure.measure_univ_eq_zero.mp hG
    rw [hg,Measure.zero_prod]
    exact ⟨{
      price := 0
      price_nonneg := le_rfl
      mean := fun _ => 0
      belief := fun _ _ => 0
      accept := fun _ _ => 0
      mean_meas := measurable_const
      belief_meas := fun _ => measurable_const
      accept_meas := fun _ => measurable_const
      belief_joint := measurable_const
      accept_joint := measurable_const
      onpath := rfl
      mean_test := by simp
      buyer := by intro v p hp; simp [hH,max_eq_right (neg_nonpos.mpr hp)]
      support := by simp
      seller := by simp }⟩
  by_cases hF : F univ = 0
  · have hf : F = 0 := Measure.measure_univ_eq_zero.mp hF
    rw [hf,Measure.prod_zero]
    exact ⟨{
      price := 0
      price_nonneg := le_rfl
      mean := fun _ => 0
      belief := fun _ _ => 0
      accept := fun _ _ => 0
      mean_meas := measurable_const
      belief_meas := fun _ => measurable_const
      accept_meas := fun _ => measurable_const
      belief_joint := measurable_const
      accept_joint := measurable_const
      onpath := rfl
      mean_test := by simp
      buyer := by intro v p hp; simp [hH,max_eq_right (neg_nonpos.mpr hp)]
      support := by simp
      seller := by simp }⟩
  let Gn := (G univ)⁻¹ • G
  let Fn := (F univ)⁻¹ • F
  letI : IsProbabilityMeasure Gn := ⟨by
    simp [Gn,Measure.smul_apply,ENNReal.inv_mul_cancel hG (measure_ne_top G _)]⟩
  letI : IsProbabilityMeasure Fn := ⟨by
    simp [Fn,Measure.smul_apply,ENNReal.inv_mul_cancel hF (measure_ne_top F _)]⟩
  have hGn : G univ • Gn = G := by
    dsimp [Gn]
    rw [smul_smul,ENNReal.mul_inv_cancel hG (measure_ne_top G _),one_smul]
  have hFn : F univ • Fn = F := by
    dsimp [Fn]
    rw [smul_smul,ENNReal.mul_inv_cancel hF (measure_ne_top F _),one_smul]
  obtain ⟨E⟩ := product_cell Gn Fn Z hZ hH hZb
  rw [← hGn,← hFn,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  exact ⟨E.smul _⟩

end Cells

section Design
variable {Q V : Type*}
    [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V] [Nonempty V]
    [BorelSpace (Q × V)]

abbrev Tag (Q V : Type*) := (Q × V) ⊕ ResidualMarket.Label

local instance : MeasurableSingletonClass (Tag Q V) where
  measurableSet_singleton x := by
    cases x with
    | inl y =>
      rw [measurableSet_sum_iff]
      constructor
      · convert measurableSet_singleton y using 1
        ext z; simp
      · convert MeasurableSet.empty using 1
        ext z; simp
    | inr y =>
      rw [measurableSet_sum_iff]
      constructor
      · convert MeasurableSet.empty using 1
        ext z; simp
      · convert measurableSet_singleton y using 1
        ext z; simp

def tag (s : Q → Q) (t : V → V) (r : V → ResidualMarket.Label)
    (x : Bool × (Q × V)) : Tag Q V :=
  if x.1 then Sum.inl (s x.2.1,t x.2.2) else Sum.inr (r x.2.2)

theorem tag_measurable (s : Q → Q) (t : V → V) (r : V → ResidualMarket.Label)
    (hs : Measurable s) (ht : Measurable t) (hr : Measurable r) :
    Measurable (tag s t r) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true))
    (measurable_inl.comp ((hs.comp (measurable_fst.comp measurable_snd)).prodMk
      (ht.comp (measurable_snd.comp measurable_snd))))
    (measurable_inr.comp (hr.comp (measurable_snd.comp measurable_snd)))

/-- Actual law on the tagged cells, preserving the original matching. -/
def cellLaw (μ : Measure (Bool × (Q × V))) (lab : Bool × (Q × V) → Tag Q V)
    (j : Tag Q V) : Measure (Q × V) :=
  (μ.restrict (lab ⁻¹' {j})).map Prod.snd

theorem retained_law (G : Measure Q) (F : Measure V)
    (f h : Q × V → ℝ) (s : Q → Q) (t : V → V) (r : V → ResidualMarket.Label)
    (hs : Measurable s) (ht : Measurable t) (hr : Measurable r) (q : Q) (v : V) :
    cellLaw (RectangularCarving.carvedLaw (G.prod F) f h) (tag s t r) (Sum.inl (q,v)) =
      (RectangularCarving.densityLaw (G.prod F) h).restrict ((s ⁻¹' {q}) ×ˢ (t ⁻¹' {v})) := by
  have hm := tag_measurable s t r hs ht hr
  have htmap : Measurable (fun x : Q × V => (true,x)) := measurable_const.prodMk measurable_id
  have hfmap : Measurable (fun x : Q × V => (false,x)) := measurable_const.prodMk measurable_id
  ext A hA
  rw [cellLaw,Measure.map_apply measurable_snd hA,
    Measure.restrict_apply (measurable_snd hA),RectangularCarving.carvedLaw,
    Measure.add_apply,Measure.map_apply htmap
      ((measurable_snd hA).inter (hm (measurableSet_singleton _))),
    Measure.map_apply hfmap
      ((measurable_snd hA).inter (hm (measurableSet_singleton _))),
    Measure.restrict_apply hA]
  have he : (fun x : Q × V => (true,x)) ⁻¹' (Prod.snd ⁻¹' A ∩ tag s t r ⁻¹' {Sum.inl (q,v)}) =
      A ∩ ((s ⁻¹' {q}) ×ˢ (t ⁻¹' {v})) := by
    ext x
    simp [tag,Set.mem_prod,Prod.mk.injEq]
  have hz : (fun x : Q × V => (false,x)) ⁻¹' (Prod.snd ⁻¹' A ∩ tag s t r ⁻¹' {Sum.inl (q,v)}) = ∅ := by
    ext x; simp [tag]
  rw [he,hz,measure_empty,add_zero]

theorem residual_law (G : Measure Q) (F : Measure V)
    (f h : Q × V → ℝ) (s : Q → Q) (t : V → V) (r : V → ResidualMarket.Label)
    (hs : Measurable s) (ht : Measurable t) (hr : Measurable r) (a : ResidualMarket.Label) :
    cellLaw (RectangularCarving.carvedLaw (G.prod F) f h) (tag s t r) (Sum.inr a) =
      (ResidualMarket.residualLaw G F (fun x => f x-h x)).restrict ((univ : Set Q) ×ˢ (r ⁻¹' {a})) := by
  have hm := tag_measurable s t r hs ht hr
  have htmap : Measurable (fun x : Q × V => (true,x)) := measurable_const.prodMk measurable_id
  have hfmap : Measurable (fun x : Q × V => (false,x)) := measurable_const.prodMk measurable_id
  ext A hA
  rw [cellLaw,Measure.map_apply measurable_snd hA,
    Measure.restrict_apply (measurable_snd hA),RectangularCarving.carvedLaw,
    Measure.add_apply,Measure.map_apply htmap
      ((measurable_snd hA).inter (hm (measurableSet_singleton _))),
    Measure.map_apply hfmap
      ((measurable_snd hA).inter (hm (measurableSet_singleton _))),
    Measure.restrict_apply hA]
  have hz : (fun x : Q × V => (true,x)) ⁻¹' (Prod.snd ⁻¹' A ∩ tag s t r ⁻¹' {Sum.inr a}) = ∅ := by
    ext x; simp [tag]
  have he : (fun x : Q × V => (false,x)) ⁻¹' (Prod.snd ⁻¹' A ∩ tag s t r ⁻¹' {Sum.inr a}) =
      A ∩ ((univ : Set Q) ×ˢ (r ⁻¹' {a})) := by
    ext x; simp [tag,Set.mem_prod]
  rw [he,hz,measure_empty,zero_add]
  rfl

/-- D.1 public-tag construction on the fixed continuous positive-density
matching, with verified pooled witnesses on each positive or zero mass
cell and integrated loss from public floors arbitrarily small. -/
theorem high_vertex_public_cells
    (G : Measure Q) (F : Measure V)
    [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    [Measure.IsOpenPosMeasure G] [Measure.IsOpenPosMeasure F]
    [Measure.InnerRegularCompactLTTop F]
    (f Z : Q × V → ℝ) (ℓ : V → ℝ)
    (hf : Continuous f) (hZ : Continuous Z) (hl : Continuous ℓ)
    [IsProbabilityMeasure (RectangularCarving.densityLaw (G.prod F) f)]
    {c C H ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hε : 0 < ε)
    (hfb : ∀ x, f x ∈ Icc c C) (hℓ : ∀ v, ℓ v ∈ Icc 0 H)
    (hZb : ∀ q v, Z (q,v) ∈ Icc (ℓ v) H)
    (hgap : ∀ᵐ v ∂F, ∃ q, ℓ v < Z (q,v))
    (hmin : ∀ v, ∃ q, Z (q,v) = ℓ v) :
    ∃ (μ : Measure (Bool × (Q × V))) (lab : Bool × (Q × V) → Tag Q V)
      (js : Finset (Tag Q V)) (L : Tag Q V → ℝ),
      IsProbabilityMeasure μ ∧ μ.map Prod.snd = RectangularCarving.densityLaw (G.prod F) f ∧
      Measurable lab ∧ (∀ x, lab x ∈ js) ∧ Measurable L ∧
      (∀ x, L (lab x) ∈ Icc 0 (Z x.2)) ∧
      (∫ x, Z x.2-L (lab x) ∂μ) ≤ ε ∧
      ∀ j ∈ js, Nonempty (PooledCell (cellLaw μ lab j) Z H) := by
  have hz (x : Q × V) : Z x ∈ Icc 0 H := ⟨(hℓ x.2).1.trans (hZb x.1 x.2).1,(hZb x.1 x.2).2⟩
  obtain ⟨s,t,qs,vs,σ,e,hσ,he,hs,ht,hsr,htr,hh,hL,hret,hfloor,hprob,hmatch,hg⟩ :=
    RectangularCarving.high_vertex_design_arbitrary_accuracy G F f Z hf hZ hc hC hH hε hfb hz
  let h := RectangularCarving.retained f s t c σ e
  let u := fun x => f x-h x
  have hu : Measurable u := hf.measurable.sub hh
  have hdb : 0 < σ*c := mul_pos hσ.1 hc
  have hDb : σ*c ≤ σ*C+2*e := by
    obtain ⟨q⟩ := ‹Nonempty Q›
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ((hret (q,v)).2.1).trans (hret (q,v)).2.2
  have hub (x : Q × V) : u x ∈ Icc (σ*c) (σ*C+2*e) := (hret x).2
  obtain ⟨r,ls,hr,hrr,hvalid,hmkt⟩ :=
    ResidualMarket.residual_market_uniform G F hZ hl hdb hDb hH hℓ hZb hgap
  obtain ⟨hmb,hm,hopt⟩ := hmkt u hu hub
  let μ := RectangularCarving.carvedLaw (G.prod F) f h
  let lab := tag s t r
  let js : Finset (Tag Q V) :=
    (qs.toFinset.product vs.toFinset).map ⟨Sum.inl,Sum.inl_injective⟩ ∪
      ls.toFinset.map ⟨Sum.inr,Sum.inr_injective⟩
  let L : Tag Q V → ℝ := Sum.elim (fun p => max 0 (Z p-e)) (fun _ => 0)
  have hlabel : Measurable lab := tag_measurable s t r hs ht hr
  have hj (x : Bool × (Q × V)) : lab x ∈ js := by
    cases x with | mk b y =>
      cases b <;> simp [lab,tag,js,hsr,htr,hrr]
  have hLm : Measurable L :=
    (measurable_const.max (hZ.measurable.sub measurable_const)).sumElim measurable_const
  have hLid (x : Bool × (Q × V)) :
      L (lab x) = if x.1 then RectangularCarving.cellFloor Z s t e x.2 else 0 := by
    cases x with | mk b y => cases b <;> rfl
  refine ⟨μ,lab,js,L,hprob,hmatch,hlabel,hj,hLm,?_,?_,?_⟩
  · intro x
    rw [hLid]
    split_ifs
    · exact ⟨(hfloor x.2).1,(hfloor x.2).2.1⟩
    · exact ⟨le_rfl,(hz x.2).1⟩
  · simpa only [hLid] using hg
  · intro j hj'
    cases j with
    | inl y =>
      obtain ⟨q,v⟩ := y
      rw [retained_law G F f h s t r hs ht hr q v]
      rw [RectangularCarving.retained_rectangle_product G F f s t hs ht c σ e q v]
      obtain ⟨E⟩ := finite_product_cell (G.restrict (s ⁻¹' {q})) (F.restrict (t ⁻¹' {v})) Z hZ.measurable hH hz
      exact ⟨E.smul _⟩
    | inr a =>
      rw [residual_law G F f h s t r hs ht hr a]
      have ha : a ∈ ls := by simpa [js] using hj'
      exact residual_cell G F u Z ℓ _ hu hZ.measurable hl.measurable hm hdb hDb hH
        hub hz hℓ hmb rfl (fun v => hZ.comp (continuous_id.prodMk continuous_const)) hmin
        (fun q v => (hZb q v).1) _ (hr (measurableSet_singleton _)) a.2
        ((hvalid a ha).1.trans (hvalid a ha).2.le) (fun q x hx => hopt q a ha x hx)

end Design


section Gluing
variable {Q V I : Type*} [MeasurableSpace Q] [MeasurableSpace V]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]

/-- Actual pure pooled profile glued on a finite public-label law.
Both observations are explicit; the quote is measurable in the label.
E3 is tested against every measurable taste/label/quote event. -/
theorem glue_pooled_bayes (μ : Measure Ω) [IsFiniteMeasure μ]
    (pair : Ω → Q × V) (hp : Measurable pair) (lab : Ω → I) (hl : Measurable lab)
    (Z : Q × V → ℝ) (hZ : Measurable Z) {H : ℝ} (hZb : ∀ x, Z x ∈ Icc 0 H)
    (E : ∀ j : I, PooledCell ((μ.restrict (lab ⁻¹' {j})).map pair) Z H) :
    let P := fun j => (E j).price
    let m := fun x => (E (lab x)).mean (pair x).2
    let obs := fun x => ((pair x).2,lab x,P (lab x))
    Measurable P ∧ Measurable m ∧
    (∀ A : Set (V × I × ℝ), MeasurableSet A →
      (∫ x in obs ⁻¹' A, m x ∂μ) = ∫ x in obs ⁻¹' A, Z (pair x) ∂μ) := by
  dsimp
  let P := fun j => (E j).price
  let m := fun x => (E (lab x)).mean (pair x).2
  have hP : Measurable P := measurable_of_countable _
  have hm' : Measurable (fun y : I × V => (E y.1).mean y.2) :=
    measurable_from_prod_countable_right (fun j => (E j).mean_meas)
  have hm : Measurable m := hm'.comp (hl.prodMk (measurable_snd.comp hp))
  have hmb (x : Ω) : m x ∈ Icc 0 H := by
    have h := ((E (lab x)).buyer (pair x).2 (E (lab x)).price (E (lab x)).price_nonneg).1
    rw [(E (lab x)).onpath] at h
    exact h
  refine ⟨hP,hm,?_⟩
  apply pooled_bayes μ (fun x => (pair x).2) (measurable_snd.comp hp) lab Finset.univ hl
    (fun _ => Finset.mem_univ _) P hP (Z ∘ pair) m
    (ResidualMarket.bounded_integrable μ (hZ.comp hp) (fun x => hZb (pair x)))
    (ResidualMarket.bounded_integrable μ hm hmb)
  intro j hj A hA
  have hAj : MeasurableSet ((univ : Set Q) ×ˢ A) := MeasurableSet.univ.prod hA
  have hpre : pair ⁻¹' ((univ : Set Q) ×ˢ A) = (fun x => (pair x).2) ⁻¹' A := by
    ext x; simp [Set.mem_prod]
  have htest := (E j).mean_test A hA
  have hme : Measurable (fun x : Q × V => (E j).mean x.2) := (E j).mean_meas.comp measurable_snd
  rw [setIntegral_map hAj hme.aestronglyMeasurable hp.aemeasurable,
    setIntegral_map hAj hZ.aestronglyMeasurable hp.aemeasurable,hpre] at htest
  have hpre' : MeasurableSet ((fun x : Ω => (pair x).2) ⁻¹' A) := (measurable_snd.comp hp) hA
  rw [Measure.restrict_restrict hpre',inter_comm ((fun x : Ω => (pair x).2) ⁻¹' A)] at htest
  have heq : EqOn m (fun x => (E j).mean (pair x).2) (lab ⁻¹' {j} ∩ (fun x : Ω => (pair x).2) ⁻¹' A) := by
    intro x hx
    have he : lab x = j := hx.1
    exact congrArg (fun k => (E k).mean (pair x).2) he
  change (∫ x in lab ⁻¹' {j} ∩ (fun x : Ω => (pair x).2) ⁻¹' A, m x ∂μ) = _
  rw [setIntegral_congr_fun ((hl (measurableSet_singleton j)).inter hpre') heq]
  exact htest

/-- The exact pooled pricing witness satisfies the seller deviation
inequality on every measurable seller observation event, including
arbitrary measurable quality sets sectioned by the public label. -/
theorem glue_pooled_seller (μ : Measure Ω) [IsFiniteMeasure μ]
    (pair : Ω → Q × V) (hp : Measurable pair) (lab : Ω → I) (hl : Measurable lab)
    (Z : Q × V → ℝ) {H : ℝ}
    (E : ∀ j : I, PooledCell ((μ.restrict (lab ⁻¹' {j})).map pair) Z H)
    (A : Set (Q × I)) (hA : MeasurableSet A) (q : ℝ) (hq : 0 ≤ q) :
    let obs := fun x => ((pair x).1,lab x)
    let P := fun x => (E (lab x)).price
    let d := fun x z => (E (lab x)).accept z (pair x).2
    (∫ x in obs ⁻¹' A, q*d x q ∂μ) ≤ ∫ x in obs ⁻¹' A, P x*d x (P x) ∂μ := by
  dsimp
  let obs := fun x => ((pair x).1,lab x)
  let ν := μ.restrict (obs ⁻¹' A)
  let P := fun x => (E (lab x)).price
  let d := fun x z => (E (lab x)).accept z (pair x).2
  have hobs : Measurable obs := (measurable_fst.comp hp).prodMk hl
  have hP' : Measurable (fun j : I => (E j).price) := measurable_of_countable _
  have hP : Measurable P := hP'.comp hl
  have hd (z : ℝ) : Measurable (fun x => d x z) := by
    have h : Measurable (fun y : I × V => (E y.1).accept z y.2) :=
      measurable_from_prod_countable_right (fun j => (E j).accept_meas z)
    exact h.comp (hl.prodMk (measurable_snd.comp hp))
  have hdp : Measurable (fun x => d x (P x)) := by
    have h : Measurable (fun y : I × V => (E y.1).accept (E y.1).price y.2) :=
      measurable_from_prod_countable_right (fun j => (E j).accept_meas (E j).price)
    exact h.comp (hl.prodMk (measurable_snd.comp hp))
  have hi : Integrable (fun x => q*d x q) μ := ResidualMarket.bounded_integrable μ
    (measurable_const.mul (hd q)) (fun x => by
      have h := ((E (lab x)).buyer (pair x).2 q hq).2.1
      exact ⟨mul_nonneg hq h.1,mul_le_of_le_one_right hq h.2⟩)
  have hpi : Integrable (fun x => P x*d x (P x)) μ := ResidualMarket.bounded_integrable μ
    (hP.mul hdp) (fun x => by
      have h0 : 0 ≤ P x := (E (lab x)).price_nonneg
      obtain ⟨hm,ha,he⟩ := (E (lab x)).buyer (pair x).2 (P x) h0
      have hh := le_max_right ((E (lab x)).belief (P x) (pair x).2 - P x) 0
      have hb : d x (P x) * (E (lab x)).belief (P x) (pair x).2 ≤ H :=
        (mul_le_of_le_one_left hm.1 ha.2).trans hm.2
      exact ⟨mul_nonneg h0 ha.1,by dsimp [d] at *; nlinarith only [he,hh,hb]⟩)
  change (∫ x, q*d x q ∂ν) ≤ ∫ x, P x*d x (P x) ∂ν
  rw [public_partition ν lab Finset.univ hl (fun _ => Finset.mem_univ _) _ hi.integrableOn,
    public_partition ν lab Finset.univ hl (fun _ => Finset.mem_univ _) _ hpi.integrableOn]
  apply Finset.sum_le_sum
  intro j hj
  let Aj := (fun w : Q => (w,j)) ⁻¹' A
  have hAj : MeasurableSet Aj := (measurable_id.prodMk measurable_const) hA
  have hpre : pair ⁻¹' (Aj ×ˢ (univ : Set V)) = (fun x => (pair x).1) ⁻¹' Aj := by
    ext x; simp [Set.mem_prod]
  have hme (z : ℝ) : Measurable (fun x : Q × V => z*(E j).accept z x.2) :=
    measurable_const.mul ((E j).accept_meas z |>.comp measurable_snd)
  have htest := (E j).seller Aj hAj q hq
  rw [setIntegral_map (hAj.prod MeasurableSet.univ) (hme q).aestronglyMeasurable hp.aemeasurable,
    setIntegral_map (hAj.prod MeasurableSet.univ) (hme (E j).price).aestronglyMeasurable hp.aemeasurable,
    hpre] at htest
  have hpa : MeasurableSet ((fun x : Ω => (pair x).1) ⁻¹' Aj) := (measurable_fst.comp hp) hAj
  rw [Measure.restrict_restrict hpa,inter_comm ((fun x : Ω => (pair x).1) ⁻¹' Aj)] at htest
  change (∫ x in lab ⁻¹' {j}, q*d x q ∂μ.restrict (obs ⁻¹' A)) ≤
    ∫ x in lab ⁻¹' {j}, P x*d x (P x) ∂μ.restrict (obs ⁻¹' A)
  rw [Measure.restrict_restrict (hl (measurableSet_singleton j))]
  have he : lab ⁻¹' {j} ∩ obs ⁻¹' A = lab ⁻¹' {j} ∩ (fun x : Ω => (pair x).1) ⁻¹' Aj := by
    ext x
    constructor <;> intro hx
    · have hx' : lab x = j := hx.1
      exact ⟨hx.1,by simpa [obs,Aj,hx'] using hx.2⟩
    · have hx' : lab x = j := hx.1
      exact ⟨hx.1,by simpa [obs,Aj,hx'] using hx.2⟩
  have heq1 : EqOn (fun x => q*d x q) (fun x => q*(E j).accept q (pair x).2)
      (lab ⁻¹' {j} ∩ (fun x : Ω => (pair x).1) ⁻¹' Aj) := by
    intro x hx
    have hx' : lab x = j := hx.1
    exact congrArg (fun j => q*(E j).accept q (pair x).2) hx'
  have heq2 : EqOn (fun x => P x*d x (P x)) (fun x => (E j).price*(E j).accept (E j).price (pair x).2)
      (lab ⁻¹' {j} ∩ (fun x : Ω => (pair x).1) ⁻¹' Aj) := by
    intro x hx
    have hx' : lab x = j := hx.1
    exact congrArg (fun j => (E j).price*(E j).accept (E j).price (pair x).2) hx'
  rw [he,setIntegral_congr_fun ((hl (measurableSet_singleton j)).inter hpa) heq1,
    setIntegral_congr_fun ((hl (measurableSet_singleton j)).inter hpa) heq2]
  exact htest

/-- With both types observed privately, the cell value is Z itself.
Every measurable lower/upper bound conditional on buyer taste and
public label remains a bound on the off-path posterior. This is
the E4 support condition when its measurable essential bounds are
used as l and u. The exception set is common to all quotes. -/
theorem glue_pooled_support (μ : Measure Ω)
    (pair : Ω → Q × V) (hp : Measurable pair) (lab : Ω → I) (hl : Measurable lab)
    (Z : Q × V → ℝ) (hZ : Measurable Z) {H : ℝ}
    (E : ∀ j : I, PooledCell ((μ.restrict (lab ⁻¹' {j})).map pair) Z H)
    (l u : V × I → ℝ) (hl' : Measurable l) (hu : Measurable u)
    (hb : ∀ᵐ x ∂μ, Z (pair x) ∈ Icc (l ((pair x).2,lab x)) (u ((pair x).2,lab x))) :
    ∀ᵐ x ∂μ, ∀ p, (E (lab x)).belief p (pair x).2 ∈ Icc (l ((pair x).2,lab x)) (u ((pair x).2,lab x)) := by
  have hloc (j : I) : ∀ᵐ x ∂μ, lab x = j → ∀ p,
      (E j).belief p (pair x).2 ∈ Icc (l ((pair x).2,j)) (u ((pair x).2,j)) := by
    let ν := μ.restrict (lab ⁻¹' {j})
    have hlj : Measurable (fun v => l (v,j)) := hl'.comp (measurable_id.prodMk measurable_const)
    have huj : Measurable (fun v => u (v,j)) := hu.comp (measurable_id.prodMk measurable_const)
    have hv : ∀ᵐ x ∂ν, Z (pair x) ∈ Icc (l ((pair x).2,j)) (u ((pair x).2,j)) := by
      filter_upwards [ae_restrict_mem (hl (measurableSet_singleton j)),ae_mono Measure.restrict_le_self hb] with x hx hy
      have he : lab x = j := hx
      simpa only [he] using hy
    have hset : MeasurableSet {y : Q × V | Z y ∈ Icc (l (y.2,j)) (u (y.2,j))} :=
      (measurableSet_le (hlj.comp measurable_snd) hZ).inter
        (measurableSet_le hZ (huj.comp measurable_snd))
    have hvm := (ae_map_iff (μ:=ν) hp.aemeasurable hset).mpr hv
    have hh := (E j).support _ _ hlj huj hvm
    have hh' := ae_of_ae_map (μ:=ν) hp.aemeasurable hh
    exact (ae_restrict_iff' (hl (measurableSet_singleton j))).mp hh'
  filter_upwards [ae_all_iff.2 hloc] with x hx
  exact hx (lab x) rfl


/-- A complete pure pooled profile in the event-test representation.
The seller's strategy is the Dirac quote determined by the public
label. Buyer strategies and beliefs are functions of her observation
and price, not the hidden quality. -/
structure ExactPublicProfile (μ : Measure Ω) (pair : Ω → Q × V) (lab : Ω → I)
    (Z : Q × V → ℝ) (H : ℝ) where
  price : I → ℝ
  belief : I → ℝ → V → ℝ
  accept : I → ℝ → V → ℝ
  price_nonneg : ∀ j, 0 ≤ price j
  price_meas : Measurable price
  belief_meas : Measurable (fun x : I × (ℝ × V) => belief x.1 x.2.1 x.2.2)
  accept_meas : Measurable (fun x : I × (ℝ × V) => accept x.1 x.2.1 x.2.2)
  buyer : ∀ j v p, 0 ≤ p → belief j p v ∈ Icc 0 H ∧ accept j p v ∈ Icc 0 1 ∧
    max (belief j p v-p) 0 = accept j p v*(belief j p v-p)
  bayes : ∀ A : Set (V × I × ℝ), MeasurableSet A →
    let obs := fun x => ((pair x).2,lab x,price (lab x))
    (∫ x in obs ⁻¹' A, belief (lab x) (price (lab x)) (pair x).2 ∂μ) =
      ∫ x in obs ⁻¹' A, Z (pair x) ∂μ
  seller : ∀ A : Set (Q × I), MeasurableSet A → ∀ p ≥ 0,
    let obs := fun x => ((pair x).1,lab x)
    (∫ x in obs ⁻¹' A, p*accept (lab x) p (pair x).2 ∂μ) ≤
      ∫ x in obs ⁻¹' A, price (lab x)*accept (lab x) (price (lab x)) (pair x).2 ∂μ
  support : ∀ l u : V × I → ℝ, Measurable l → Measurable u →
    (∀ᵐ x ∂μ, Z (pair x) ∈ Icc (l ((pair x).2,lab x)) (u ((pair x).2,lab x))) →
    ∀ᵐ x ∂μ, ∀ p, belief (lab x) p (pair x).2 ∈ Icc (l ((pair x).2,lab x)) (u ((pair x).2,lab x))

/-- Gluing preserves the actual buyer/seller information and every
observation test; no quote or hidden quality is supplied to the buyer
except through the explicitly specified observation. -/
def exact_public_profile (μ : Measure Ω) [IsFiniteMeasure μ]
    (pair : Ω → Q × V) (hp : Measurable pair) (lab : Ω → I) (hl : Measurable lab)
    (Z : Q × V → ℝ) (hZ : Measurable Z) {H : ℝ} (hZb : ∀ x, Z x ∈ Icc 0 H)
    (E : ∀ j : I, PooledCell ((μ.restrict (lab ⁻¹' {j})).map pair) Z H) :
    ExactPublicProfile μ pair lab Z H where
  price := fun j => (E j).price
  belief := fun j => (E j).belief
  accept := fun j => (E j).accept
  price_nonneg := fun j => (E j).price_nonneg
  price_meas := measurable_of_countable _
  belief_meas := measurable_from_prod_countable_right (fun j => (E j).belief_joint)
  accept_meas := measurable_from_prod_countable_right (fun j => (E j).accept_joint)
  buyer := fun j => (E j).buyer
  bayes := by
    intro A hA
    have h := (glue_pooled_bayes μ pair hp lab hl Z hZ hZb E).2.2 A hA
    have he (x : Ω) : (E (lab x)).belief (E (lab x)).price (pair x).2 =
        (E (lab x)).mean (pair x).2 := congrFun (E (lab x)).onpath _
    simpa only [he] using h
  seller := glue_pooled_seller μ pair hp lab hl Z E
  support := glue_pooled_support μ pair hp lab hl Z hZ E


/-- The full observation test implies the acceptance-weighted
Bayesian moment even for fractional decisions. -/
theorem ExactPublicProfile.bayes_weighted (μ : Measure Ω) [IsFiniteMeasure μ]
    {pair : Ω → Q × V} (hp : Measurable pair) {lab : Ω → I} (hl : Measurable lab)
    {Z : Q × V → ℝ} (hZ : Measurable Z) {H : ℝ} (hZb : ∀ x, Z x ∈ Icc 0 H)
    (E : ExactPublicProfile μ pair lab Z H) :
    let a := fun x => E.accept (lab x) (E.price (lab x)) (pair x).2
    (∫ x, a x*Z (pair x) ∂μ) =
      ∫ x, a x*E.belief (lab x) (E.price (lab x)) (pair x).2 ∂μ := by
  dsimp
  let obs := fun x => ((pair x).2,lab x,E.price (lab x))
  have ho : Measurable obs := (measurable_snd.comp hp).prodMk (hl.prodMk (E.price_meas.comp hl))
  let mΩ : MeasurableSpace Ω := inferInstance
  let mObs := MeasurableSpace.comap obs inferInstance
  have hmObs : mObs ≤ mΩ := ho.comap_le
  letI : MeasurableSpace Ω := mΩ
  letI : IsFiniteMeasure (μ.trim hmObs) := isFiniteMeasure_trim (μ:=μ) hmObs
  have hObs : Measurable[mObs] obs := Measurable.of_comap_le le_rfl
  let a := fun x => E.accept (lab x) (E.price (lab x)) (pair x).2
  let M := fun x => E.belief (lab x) (E.price (lab x)) (pair x).2
  have hme : Measurable (fun y : V × I × ℝ => E.belief y.2.1 y.2.2 y.1) :=
    E.belief_meas.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  have hae : Measurable (fun y : V × I × ℝ => E.accept y.2.1 y.2.2 y.1) :=
    E.accept_meas.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  have hM : Measurable[mObs] M := hme.comp hObs
  have ham : Measurable[mObs] a := hae.comp hObs
  have hiZ := ResidualMarket.bounded_integrable μ (hZ.comp hp) (fun x => hZb (pair x))
  have hiM : Integrable M μ := ResidualMarket.bounded_integrable μ (hM.mono hmObs le_rfl)
    (fun x => (E.buyer (lab x) (pair x).2 (E.price (lab x)) (E.price_nonneg (lab x))).1)
  have hiAZ : Integrable (fun x => a x*Z (pair x)) μ :=
    ResidualMarket.bounded_integrable μ ((ham.mono hmObs le_rfl).mul (hZ.comp hp))
      (fun x => by
        have h := (E.buyer (lab x) (pair x).2 (E.price (lab x)) (E.price_nonneg (lab x))).2.1
        exact ⟨mul_nonneg h.1 (hZb (pair x)).1,
          (mul_le_of_le_one_left (hZb (pair x)).1 h.2).trans (hZb (pair x)).2⟩)
  have hce : M =ᵐ[μ] μ[(Z ∘ pair) | mObs] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hmObs hiZ
    · intro s hs hfin; exact hiM.integrableOn
    · intro s hs hfin
      obtain ⟨A,hA,he⟩ := hs
      rw [← he]
      exact E.bayes A hA
    · exact hM.aestronglyMeasurable
  have he := condExp_mul_of_aestronglyMeasurable_left ham.aestronglyMeasurable hiAZ hiZ
  calc
    _ = ∫ x, μ[(fun x => a x*Z (pair x)) | mObs] x ∂μ := (integral_condExp hmObs).symm
    _ = ∫ x, a x*M x ∂μ := integral_congr_ae (he.trans
      (hce.symm.mono fun x hx => congrArg (fun z => a x*z) hx))


end Gluing


/-- Robustness for arbitrary realized quote spaces above the public
policy. The prior state marginal is an actual measure-map equality.
The error tolerance is selected strictly positive before the profile.
The floor constraint is implied by E4; Bayes is required at the actual
quoted prices even when a seller uses an unbounded randomized quote. -/
theorem public_high_tolerance (ν : Measure Ω) [IsProbabilityMeasure ν]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (state : Ω → X)
    (hs : Measurable state) (hstate : ν.map state = μ)
    (lab : X → J) (js : Finset J) (hl : Measurable lab) (hr : ∀ x, lab x ∈ js)
    (L : J → ℝ) (hL : Measurable L)
    (Z : X → ℝ) (hZ : Measurable Z) {H ε : ℝ}
    (hH : 0 ≤ H) (hε : 0 < ε)
    (hgap : (∫ x, Z x - L (lab x) ∂μ) ≤ ε/3)
    (p m a : Ω → ℝ) (hp : Measurable p) (hm : Measurable m) (ha : Measurable a)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (min ((ε/(6*(H+1)))^2) (ε/6)))
    (hb : ∀ᵐ x ∂ν, L (lab (state x)) ∈ Icc 0 H ∧
      Z (state x) ∈ Icc (L (lab (state x))) H ∧ m x ∈ Icc (L (lab (state x))) H ∧
      0 ≤ p x ∧ a x ∈ Icc (0:ℝ) 1 ∧ a x*(p x-m x) ≤ δ)
    (hBayes : (∫ x, a x*Z (state x) ∂ν) = ∫ x, a x*m x ∂ν)
    (d h : ℝ → Ω → ℝ)
    (hd : Measurable (fun x => d (max 0 (L (lab (state x))-ε/(6*(H+1)))) x))
    (hbuy : ∀ᵐ x ∂ν, ∀ q ≥ 0, d q x ∈ Icc (0:ℝ) 1 ∧ L (lab (state x)) ≤ h q x ∧
      max (h q x-q) 0 ≤ d q x*(h q x-q)+δ)
    (hsell : ∀ j ∈ js, ∀ q ≥ 0,
      (∫ x in (lab ∘ state) ⁻¹' {j}, q*d q x ∂ν) ≤
      (∫ x in (lab ∘ state) ⁻¹' {j}, p x*a x ∂ν)+δ*ν.real ((lab ∘ state) ⁻¹' {j})) :
    |∫ x, a x*(Z (state x)-p x) ∂ν| ≤ ε ∧
    |(∫ x, p x*a x ∂ν) - (∫ x, Z x ∂μ)| ≤ ε := by
  let η := ε/(6*(H+1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hηeq : (H+1)*η = ε/6 := by
    dsimp [η]; field_simp
  have hgap' : (∫ x, Z (state x)-L (lab (state x)) ∂ν) ≤ ε/3 := by
    rw [← hstate] at hgap
    have hme : Measurable (fun x => Z x - L (lab x)) := hZ.sub (hL.comp hl)
    rw [integral_map hs.aemeasurable hme.aestronglyMeasurable] at hgap
    exact hgap
  have hh := finite_public_high_extraction ν (lab ∘ state) js (hl.comp hs)
    (fun x => hr (state x)) L hL (Z ∘ state) m p a hH hδ.1 hη (hδ.2.trans (min_le_left _ _))
    (show 0 ≤ ε/3 by positivity) (hZ.comp hs) hm hp ha hb hgap' hBayes d h hd hbuy hsell
  dsimp only at hh
  have hδ6 := hδ.2.trans (min_le_right _ _)
  have hW : (∫ x, Z x ∂μ) = ∫ x, Z (state x) ∂ν := by
    rw [← hstate,integral_map hs.aemeasurable hZ.aestronglyMeasurable]
  rw [hW]
  exact ⟨hh.1.trans (by linarith),hh.2.trans (by linarith)⟩


/-- Any approximate equilibrium realization on a public policy:
the state projection recovers the policy's actual matching-and-message
law. Prices can be arbitrarily distributed, including without a finite
first moment. The E2 test is on each public event (which the seller
observes); E3 is tested against the actual purchase probability; E4
implies the public floor at every price. These are necessary conditions
for a δ-PBE, so the robust bound applies to every such PBE. -/
structure PublicRealization {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (lab : X → J) (js : Finset J) (L : J → ℝ) (Z : X → ℝ)
    (H δ : ℝ) (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  state : Ω → X
  state_meas : Measurable state
  state_law : law.map state = μ
  price : Ω → ℝ
  mean : Ω → ℝ
  accept : Ω → ℝ
  price_meas : Measurable price
  mean_meas : Measurable mean
  accept_meas : Measurable accept
  deviation : ℝ → Ω → ℝ
  belief : ℝ → Ω → ℝ
  deviation_meas : Measurable (fun x : ℝ × Ω => deviation x.1 x.2)
  obey : ∀ᵐ x ∂law, L (lab (state x)) ∈ Icc 0 H ∧
    Z (state x) ∈ Icc (L (lab (state x))) H ∧ mean x ∈ Icc (L (lab (state x))) H ∧
    0 ≤ price x ∧ accept x ∈ Icc (0:ℝ) 1 ∧ accept x*(price x-mean x) ≤ δ
  bayes : (∫ x, accept x*Z (state x) ∂law) = ∫ x, accept x*mean x ∂law
  buyer : ∀ᵐ x ∂law, ∀ q ≥ 0,
    deviation q x ∈ Icc (0:ℝ) 1 ∧ L (lab (state x)) ≤ belief q x ∧
    max (belief q x-q) 0 ≤ deviation q x*(belief q x-q)+δ
  seller : ∀ j ∈ js, ∀ q ≥ 0,
    (∫ x in (lab ∘ state) ⁻¹' {j}, q*deviation q x ∂law) ≤
      (∫ x in (lab ∘ state) ⁻¹' {j}, price x*accept x ∂law)+δ*law.real ((lab ∘ state) ⁻¹' {j})

theorem PublicRealization.high_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {lab : X → J} {js : Finset J} {L : J → ℝ} {Z : X → ℝ} {H δ ε : ℝ}
    (A : PublicRealization μ lab js L Z H δ Ω)
    (hl : Measurable lab) (hr : ∀ x, lab x ∈ js) (hL : Measurable L) (hZ : Measurable Z)
    (hH : 0 ≤ H) (hε : 0 < ε) (hgap : (∫ x, Z x-L (lab x) ∂μ) ≤ ε/3)
    (hδ : δ ∈ Icc 0 (min ((ε/(6*(H+1)))^2) (ε/6))) :
    |∫ x, A.accept x*(Z (A.state x)-A.price x) ∂A.law| ≤ ε ∧
    |(∫ x, A.price x*A.accept x ∂A.law) - ∫ x, Z x ∂μ| ≤ ε := by
  letI := A.prob
  have hdev : Measurable (fun x => A.deviation (max 0 (L (lab (A.state x))-ε/(6*(H+1)))) x) :=
    A.deviation_meas.comp ((measurable_const.max
      (((hL.comp hl).comp A.state_meas).sub measurable_const)).prodMk measurable_id)
  exact public_high_tolerance A.law μ A.state A.state_meas A.state_law lab js hl hr L hL Z hZ
    hH hε hgap A.price A.mean A.accept A.price_meas A.mean_meas A.accept_meas hδ A.obey A.bayes
    A.deviation A.belief hdev A.buyer A.seller

/-- An exact public profile is itself a realization of the policy,
so the robust payoff guarantee is non-vacuous at zero tolerance.
The actual state is the policy state, with the deterministic quote
recoverable from the public label. -/
def exact_realization {X Q V : Type*} [MeasurableSpace X] [MeasurableSpace Q] [MeasurableSpace V]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (pair : X → Q × V) (hp : Measurable pair) (Z : Q × V → ℝ) (hZ : Measurable Z)
    {H : ℝ} (hZb : ∀ x, Z x ∈ Icc 0 H)
    (lab : X → J) (js : Finset J) (hl : Measurable lab) (hr : ∀ x, lab x ∈ js)
    (L : J → ℝ) (hL : Measurable L) (hf : ∀ x, L (lab x) ∈ Icc 0 (Z (pair x)))
    (E : ExactPublicProfile μ pair (fun x => (⟨lab x,hr x⟩ : js)) Z H) :
    PublicRealization μ lab js L (Z ∘ pair) H 0 X := by
  let lab' : X → js := fun x => ⟨lab x,hr x⟩
  have hl' : Measurable lab' := hl.subtype_mk
  let p := fun x => E.price (lab' x)
  let d := fun q x => E.accept (lab' x) q (pair x).2
  let h := fun q x => E.belief (lab' x) q (pair x).2
  have hp' : Measurable p := E.price_meas.comp hl'
  have hdjoint : Measurable (fun y : ℝ × X => d y.1 y.2) :=
    E.accept_meas.comp ((hl'.comp measurable_snd).prodMk
      (measurable_fst.prodMk ((measurable_snd.comp hp).comp measurable_snd)))
  have hhjoint : Measurable (fun y : ℝ × X => h y.1 y.2) :=
    E.belief_meas.comp ((hl'.comp measurable_snd).prodMk
      (measurable_fst.prodMk ((measurable_snd.comp hp).comp measurable_snd)))
  have hsup : ∀ᵐ x ∂μ, ∀ q, h q x ∈ Icc (L (lab x)) H := by
    exact E.support (fun y => L y.2.1) (fun _ => H)
      (hL.comp (measurable_subtype_coe.comp measurable_snd)) measurable_const
      (ae_of_all _ fun x => ⟨(hf x).2,(hZb (pair x)).2⟩)
  refine {
    law := μ
    prob := inferInstance
    state := id
    state_meas := measurable_id
    state_law := Measure.map_id
    price := p
    mean := fun x => h (p x) x
    accept := fun x => d (p x) x
    price_meas := hp'
    mean_meas := hhjoint.comp (hp'.prodMk measurable_id)
    accept_meas := hdjoint.comp (hp'.prodMk measurable_id)
    deviation := d
    belief := h
    deviation_meas := hdjoint
    obey := ?_
    bayes := E.bayes_weighted μ hp hl' hZ hZb
    buyer := ?_
    seller := ?_ }
  · filter_upwards [hsup] with x hx
    have hpx := E.price_nonneg (lab' x)
    obtain ⟨hval,hacc,hob⟩ := E.buyer (lab' x) (pair x).2 (p x) hpx
    exact ⟨⟨(hf x).1,(hf x).2.trans (hZb (pair x)).2⟩,
      ⟨(hf x).2,(hZb (pair x)).2⟩,hx (p x),hpx,hacc,
      by dsimp [p,d,h] at *; linarith [le_max_right (E.belief (lab' x) (E.price (lab' x)) (pair x).2-E.price (lab' x)) 0]⟩
  · filter_upwards [hsup] with x hx
    intro q hq
    obtain ⟨_,hacc,hob⟩ := E.buyer (lab' x) (pair x).2 q hq
    exact ⟨hacc,(hx q).1,by rw [add_zero]; exact hob.le⟩
  · intro j hj q hq
    let j' : js := ⟨j,hj⟩
    let A := (univ : Set Q) ×ˢ ({j'} : Set js)
    have hA : MeasurableSet A := MeasurableSet.univ.prod (measurableSet_singleton j')
    have he : (fun x : X => ((pair x).1,lab' x)) ⁻¹' A = lab ⁻¹' {j} := by
      ext x; simp [A,lab',j',Subtype.ext_iff,Set.mem_prod]
    have hh := E.seller A hA q hq
    dsimp only at hh
    rw [he] at hh
    simpa [Function.comp_def,p,d] using hh


section Final
variable {Q V : Type*}
    [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V] [Nonempty V]
    [BorelSpace (Q × V)]

local instance : MeasurableSingletonClass (Tag Q V) where
  measurableSet_singleton x := by
    cases x with
    | inl y =>
      rw [measurableSet_sum_iff]
      constructor
      · convert measurableSet_singleton y using 1
        ext z; simp
      · convert MeasurableSet.empty using 1
        ext z; simp
    | inr y =>
      rw [measurableSet_sum_iff]
      constructor
      · convert MeasurableSet.empty using 1
        ext z; simp
      · convert measurableSet_singleton y using 1
        ext z; simp

/-- D.1 high-extraction vertex at the original matching: a finite public
signal policy has a measurable exact pooled profile (in observation
test form) and every approximate realization, with arbitrary quote
laws, is ε-close to (0,W) for one common positive tolerance.
The policy preserves the original joint matching, not just marginals. -/
theorem high_vertex_implementation
    (G : Measure Q) (F : Measure V)
    [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    [Measure.IsOpenPosMeasure G] [Measure.IsOpenPosMeasure F]
    [Measure.InnerRegularCompactLTTop F]
    (f Z : Q × V → ℝ) (ℓ : V → ℝ)
    (hf : Continuous f) (hZ : Continuous Z) (hl : Continuous ℓ)
    [IsProbabilityMeasure (RectangularCarving.densityLaw (G.prod F) f)]
    {c C H ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hε : 0 < ε)
    (hfb : ∀ x, f x ∈ Icc c C) (hℓ : ∀ v, ℓ v ∈ Icc 0 H)
    (hZb : ∀ q v, Z (q,v) ∈ Icc (ℓ v) H)
    (hgap : ∀ᵐ v ∂F, ∃ q, ℓ v < Z (q,v))
    (hmin : ∀ v, ∃ q, Z (q,v) = ℓ v) :
    ∃ (μ : Measure (Bool × (Q × V))) (lab : Bool × (Q × V) → Tag Q V)
      (js : Finset (Tag Q V)) (L : Tag Q V → ℝ) (τ : ℝ)
      (hr : ∀ x, lab x ∈ js),
      IsProbabilityMeasure μ ∧ μ.map Prod.snd = RectangularCarving.densityLaw (G.prod F) f ∧
      Measurable lab ∧ Measurable L ∧ 0 < τ ∧
      Nonempty (ExactPublicProfile μ Prod.snd (fun x => (⟨lab x,hr x⟩ : js)) Z H) ∧
      Nonempty (PublicRealization μ lab js L (Z ∘ Prod.snd) H 0 (Bool × (Q × V))) ∧
      ∀ δ ∈ Icc 0 τ, ∀ A : PublicRealization μ lab js L (Z ∘ Prod.snd) H δ Ω,
        |∫ x, A.accept x*(Z (A.state x).2-A.price x) ∂A.law| ≤ ε ∧
        |(∫ x, A.price x*A.accept x ∂A.law) -
          ∫ x, Z x ∂RectangularCarving.densityLaw (G.prod F) f| ≤ ε := by
  obtain ⟨μ,lab,js,L,hprob,hmatch,hm,hr,hL,hfloor,hg,hcells⟩ :=
    high_vertex_public_cells G F f Z ℓ hf hZ hl hc hC hH (show 0 < ε/3 by positivity)
      hfb hℓ hZb hgap hmin
  letI := hprob
  let lab' : Bool × (Q × V) → js := fun x => ⟨lab x,hr x⟩
  have hl' : Measurable lab' := hm.subtype_mk
  have hcells' (j : js) : Nonempty (PooledCell ((μ.restrict (lab' ⁻¹' {j})).map Prod.snd) Z H) := by
    have he : lab' ⁻¹' {j} = lab ⁻¹' {j.1} := by
      ext x
      simp [lab',Subtype.ext_iff]
    rw [he]
    exact hcells j.1 j.2
  have hz (x : Q × V) : Z x ∈ Icc 0 H :=
    ⟨(hℓ x.2).1.trans (hZb x.1 x.2).1,(hZb x.1 x.2).2⟩
  let τ := min ((ε/(6*(H+1)))^2) (ε/6)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  let E := exact_public_profile μ Prod.snd measurable_snd lab' hl' Z hZ.measurable hz
      (fun j => Classical.choice (hcells' j))
  refine ⟨μ,lab,js,L,τ,hr,hprob,hmatch,hm,hL,hτ,⟨E⟩,
    ⟨exact_realization μ Prod.snd measurable_snd Z hZ.measurable hz lab js hm hr L hL hfloor E⟩,?_⟩
  intro δ hδ A
  have hg' : (∫ x, (Z ∘ Prod.snd) x-L (lab x) ∂μ) ≤ ε/3 := hg
  have hh := A.high_bound hm hr hL (hZ.measurable.comp measurable_snd) hH hε hg' hδ
  have hW : (∫ x, Z x ∂RectangularCarving.densityLaw (G.prod F) f) =
      ∫ x, Z x.2 ∂μ := by
    rw [← hmatch,integral_map measurable_snd.aemeasurable hZ.measurable.aestronglyMeasurable]
  rw [hW]
  exact hh

end Final
end
end ResearchNotes.DistributivePower.HighExtraction
