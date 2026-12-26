import ResearchNotes.ValueConcavity
import ResearchNotes.ProbabilityPricing

/-! Economic upper bound at a public workload cell. Separate-quote
deviations need only earn revenue on strict acceptance; arbitrary menus
and arbitrary tie choices are covered. The posterior rows are not assumed
independent. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I

theorem separate_quote_lower_bound {ι : Type*} [Fintype ι] (Q : ι → P)
    (profit : ℝ)
    (hsep : ∀ p : ι → ℝ, (∀ i, p i ∈ Icc 0 (max H 0)) →
      (∑ i, Pricing.quoteRevenue (Pricing.strictTail (Q i : Measure I) Subtype.val) (p i)) ≤ profit) :
    (∑ i, scalarPosted (Q i)) ≤ profit := by
  classical
  by_contra! hbad
  let e := ((∑ i, scalarPosted (Q i)) - profit) / ((Fintype.card ι : ℝ)+1)
  have he : 0 < e := div_pos (sub_pos.mpr hbad) (by positivity)
  have hex (i : ι) : ∃ p ∈ Icc 0 (max H 0),
      scalarPosted (Q i) - e < Pricing.quoteRevenue
        (Pricing.strictTail (Q i : Measure I) Subtype.val) p := by
    by_contra! hn
    have hv := Pricing.value_le (le_max_right H 0) hn
    rw [← Pricing.value_weakTail_eq_strictTail (Q i : Measure I) Subtype.val (le_max_right H 0)] at hv
    change scalarPosted (Q i) ≤ scalarPosted (Q i)-e at hv
    linarith
  choose p hp hclose using hex
  have hs := hsep p hp
  have hsum : (∑ i, (scalarPosted (Q i) - e)) ≤
      ∑ i, Pricing.quoteRevenue (Pricing.strictTail (Q i : Measure I) Subtype.val) (p i) :=
    Finset.sum_le_sum fun i _ => (hclose i).le
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have heq : e * ((Fintype.card ι : ℝ)+1) = (∑ i, scalarPosted (Q i)) - profit := by
    dsimp [e]
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith only [hs,hsum,heq,he]

/-- The first bound of Theorem 1, at a fixed public cell with finitely many
active services. Actual utility equals allocated value minus payment.
The law of each posterior mean is induced by the same private type space. -/
theorem portfolio_surplus_upper {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F Q : ι → P)
    (X : ι → Ω → I) (q : ι → Ω → ℝ) (u p : Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hQ : ∀ i, μ.map (X i) = (Q i : Measure I))
    (hcx : ∀ i, ScalarConvexOrder (Q i) (F i))
    (hq : ∀ i, ∀ᵐ ω ∂μ, q i ω ∈ Icc (0:ℝ) 1)
    (hw : ∀ i, Integrable (fun ω => (X i ω).1 * q i ω) μ)
    (hu : Integrable u μ) (hp : Integrable p μ)
    (hpay : ∀ᵐ ω ∂μ, u ω + p ω = ∑ i, (X i ω).1 * q i ω)
    (hsep : ∀ a : ι → ℝ, (∀ i, a i ∈ Icc 0 (max H 0)) →
      (∑ i, Pricing.quoteRevenue (Pricing.strictTail (Q i : Measure I) Subtype.val) (a i)) ≤
        ∫ ω, p ω ∂μ) :
    (∫ ω, u ω ∂μ) ≤ ∑ i, scalarValue (F i) := by
  have hrev := separate_quote_lower_bound Q _ hsep
  have hwi (i : ι) : (∫ ω, (X i ω).1 * q i ω ∂μ) ≤
      ∫ x : I, max x.1 0 ∂(Q i : Measure I) := by
    have hc : Continuous (fun x : I => max x.1 0) := continuous_subtype_val.max continuous_const
    have hci : Integrable (fun x : I => max x.1 0) (Q i : Measure I) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : (∫ x : I, max x.1 0 ∂(Q i : Measure I)) =
        ∫ ω, max (X i ω).1 0 ∂μ := by
      rw [← hQ i]
      exact integral_map (hX i).aemeasurable hc.aestronglyMeasurable
    rw [he]
    have hi : Integrable (fun ω => max (X i ω).1 0) μ := by
      rw [← hQ i] at hci
      exact (integrable_map_measure hc.aestronglyMeasurable (hX i).aemeasurable).mp hci
    apply integral_mono_ae (hw i) hi
    filter_upwards [hq i] with ω hh
    by_cases hx : 0 ≤ (X i ω).1
    · exact (mul_le_of_le_one_right hx hh.2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hh.1).trans (le_max_right _ _)
  have htotal : (∫ ω, u ω ∂μ) + (∫ ω, p ω ∂μ) =
      ∑ i, ∫ ω, (X i ω).1 * q i ω ∂μ := by
    rw [← integral_add hu hp,integral_congr_ae hpay, integral_finset_sum]
    exact fun i _ => hw i
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hwi i)
  have hv := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    scalarSurplus_le_value (F i) (Q i) (hcx i))
  simp only [scalarSurplus,Finset.sum_sub_distrib] at hv
  linarith

/-- Integrability of the scalar value in a measurable family of prior rows:
use an actual selected optimizing law, not an assumed measurable maximum. -/
theorem row_value_integrable {Y : Type*} [MeasurableSpace Y]
    (hLH : L ≤ H) (lam : ProbabilityMeasure Y) (F : Kernel Y I) [IsMarkovKernel F] :
    Integrable (fun y => scalarValue (rowLaw F y)) (lam : Measure Y) := by
  obtain ⟨Q,hQ,hm⟩ := conditional_optimal_laws hLH F
  letI := hQ
  have hc : Continuous (fun x : I => max x.1 0) := continuous_subtype_val.max continuous_const
  have hi := (row_integral_integrable lam Q _ hc).sub (row_revenue_integrable lam Q)
  apply hi.congr
  exact Eventually.of_forall fun y => (hm y).2

/-- Averaging a public-cell surplus bound cannot beat the aggregate sorted
prior's scalar optimum. In particular, one can mix subcells of a category
with their active-slot-weighted probability measure. -/
theorem aggregate_cell_surplus_upper {Y : Type*} [MeasurableSpace Y]
    (hLH : L ≤ H) (lam : ProbabilityMeasure Y) (F : Kernel Y I) [IsMarkovKernel F]
    (u : Y → ℝ) (hu : Integrable u (lam : Measure Y))
    (hcell : ∀ᵐ y ∂(lam : Measure Y), u y ≤ scalarValue (rowLaw F y)) :
    (∫ y, u y ∂(lam : Measure Y)) ≤ scalarValue (mixedLaw lam F) :=
  (integral_mono_ae hu (row_value_integrable hLH lam F) hcell).trans
    (scalarValue_measurable_mixture_ge hLH lam F)

/-- Jensen for a finite list of prior rows with arbitrary nonnegative
weights. The aggregate prior is required to have the indicated normalized
measure, not merely the same mean. This is the category aggregation in
Theorem 1(i), with weights given by workload shares for each active slot. -/
theorem finite_weighted_value_upper {J : Type*} [Fintype J]
    (hLH : L ≤ H) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (F : J → P) (prior : P)
    (hmix : (∑ j, ENNReal.ofReal (w j) • (F j : Measure I)) =
      ENNReal.ofReal (∑ j, w j) • (prior : Measure I)) :
    (∑ j, w j*scalarValue (F j)) ≤ (∑ j, w j)*scalarValue prior := by
  classical
  let N := ∑ j, w j
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => hw j
  by_cases hz : N = 0
  · have hwz (j : J) : w j = 0 := le_antisymm
      ((Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j)).trans (le_of_eq hz)) (hw j)
    simp [hwz]
  have hNp := lt_of_le_of_ne hN (Ne.symm hz)
  letI : MeasurableSpace J := ⊤
  letI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  let mu : Measure J := ∑ j, ENNReal.ofReal (w j/N) • Measure.dirac j
  have hnorm : (∑ j, w j/N) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hz
  have hprob : IsProbabilityMeasure mu := by
    constructor
    unfold mu
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hw j) hN),hnorm,ENNReal.ofReal_one]
  let lam : ProbabilityMeasure J := ⟨mu,hprob⟩
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let K := weakLawKernel F (measurable_of_finite F)
  have hrow (j : J) : rowLaw K j = F j := ProbabilityMeasure.toMeasure_injective rfl
  have hcomp : (mixedLaw lam K : Measure I) = ∑ j, ENNReal.ofReal (w j/N) • (F j : Measure I) := by
    ext B hB
    change (K ∘ₘ mu) B = _
    rw [Measure.bind_apply hB K.aemeasurable,Measure.finset_sum_apply]
    unfold mu
    rw [lintegral_finset_sum_measure]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_smul_measure,lintegral_dirac' _ (Kernel.measurable_coe K hB)]
    rfl
  have he : mixedLaw lam K = prior := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hcomp]
    have hsmul : (∑ j, ENNReal.ofReal (w j/N) • (F j : Measure I)) =
        (ENNReal.ofReal N)⁻¹ • (∑ j, ENNReal.ofReal (w j) • (F j : Measure I)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul,ENNReal.ofReal_div_of_pos hNp,ENNReal.div_eq_inv_mul]
    rw [hsmul,hmix,smul_smul]
    change ((ENNReal.ofReal N)⁻¹ * ENNReal.ofReal N) • (prior : Measure I) = _
    rw [ENNReal.inv_mul_cancel (by exact ne_of_gt (ENNReal.ofReal_pos.mpr hNp)) ENNReal.ofReal_ne_top,one_smul]
  have hJ := scalarValue_measurable_mixture_ge hLH lam K
  rw [he] at hJ
  simp_rw [hrow] at hJ
  change (∫ j, scalarValue (F j) ∂mu) ≤ _ at hJ
  unfold mu at hJ
  have hi (j : J) : Integrable (fun k => scalarValue (F k)) (ENNReal.ofReal (w j/N) • Measure.dirac j) := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact integrable_dirac (f := fun k => scalarValue (F k)) (by simp)
  rw [integral_finset_sum_measure (fun j _ => hi j)] at hJ
  simp_rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (hw _) hN),smul_eq_mul] at hJ
  have hm := mul_le_mul_of_nonneg_left hJ hN
  rw [Finset.mul_sum] at hm
  have heq : (∑ j, N*(w j/N*scalarValue (F j))) = ∑ j, w j*scalarValue (F j) := by
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hz]
  rwa [heq] at hm


end
end ResearchNotes.CountervailingPower
