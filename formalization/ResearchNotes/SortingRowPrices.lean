import ResearchNotes.SortingCompact

/-! Recovery of true monopoly revenue constraints from countable
continuous quote ramp tests. No discretization of prices, even at atoms. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Domination by continuous tests implies domination of nonnegative
densities almost everywhere. -/
theorem ae_le_of_continuous_tests (μ : Measure Z) [IsFiniteMeasure μ]
    {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hif : Integrable f μ) (hig : Integrable g μ)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x)
    (ht : ∀ χ : C(Z,ℝ), (∀ x, 0 ≤ χ x) →
      (∫ x, χ x * f x ∂μ) ≤ ∫ x, χ x * g x ∂μ) :
    f ≤ᵐ[μ] g := by
  let a := fun x => ENNReal.ofReal (f x)
  let b := fun x => ENNReal.ofReal (g x)
  letI : IsFiniteMeasure (μ.withDensity a) := isFiniteMeasure_withDensity_ofReal hif.2
  letI : IsFiniteMeasure (μ.withDensity b) := isFiniteMeasure_withDensity_ofReal hig.2
  have ha : Measurable a := hf.ennreal_ofReal
  have hb : Measurable b := hg.ennreal_ofReal
  have hat : ∀ᵐ x ∂μ, a x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hbt : ∀ᵐ x ∂μ, b x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hd : μ.withDensity a ≤ μ.withDensity b := by
    apply (measure_le_continuous_test ⟨μ.withDensity a,inferInstance⟩
      ⟨μ.withDensity b,inferInstance⟩).mpr
    intro χ hχ
    change (∫ x, χ x ∂μ.withDensity a) ≤ ∫ x, χ x ∂μ.withDensity b
    rw [integral_withDensity_eq_integral_toReal_smul ha hat,
      integral_withDensity_eq_integral_toReal_smul hb hbt]
    simpa [a,b,ENNReal.toReal_ofReal (hnf _),ENNReal.toReal_ofReal (hng _),smul_eq_mul,mul_comm]
      using ht χ hχ
  apply ae_le_of_forall_setIntegral_le hif hig
  intro S hS hfin
  have hmass := hd S
  rw [withDensity_apply _ hS,withDensity_apply _ hS] at hmass
  have hfa : (∫ x in S, f x ∂μ) = (∫⁻ x in S, a x ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnf) hf.aestronglyMeasurable
  have hgb : (∫ x in S, g x ∂μ) = (∫⁻ x in S, b x ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hng) hg.aestronglyMeasurable
  rw [hfa,hgb]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top (μ.withDensity b) S)
    (by rw [withDensity_apply _ hS])) hmass

variable {L H : ℝ}
local notation "I" => Icc L H

/-- A row satisfying every rational ramp constraint satisfies each real
inclusive-tail constraint. For p>q, taking n with n(p-q)≥1 makes the
ramp equal q on the entire inclusive tail at p. -/
theorem row_ramps_imply_price (Q : ProbabilityMeasure I) (r : ℝ)
    (hr : 0 ≤ r)
    (h : ∀ q : ℚ, 0 ≤ q → ∀ n : ℕ, (∫ x : I, quoteRamp q n x.1 ∂(Q : Measure I)) ≤ r) :
    ∀ p ≥ 0, Pricing.quoteRevenue (Pricing.weakTail (Q : Measure I) Subtype.val) p ≤ r := by
  intro p hp
  unfold Pricing.quoteRevenue
  let T := Pricing.weakTail (Q : Measure I) Subtype.val p
  change p*T ≤ r
  by_contra! hb
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hT' : 0 < T := by
    rcases hT.eq_or_lt with hz | hz
    · rw [← hz,mul_zero] at hb; linarith
    · exact hz
  have hrt : r/T < p := (div_lt_iff₀ hT').mpr hb
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hrt
  have hq0r : 0 < (q : ℝ) := (div_nonneg hr hT).trans_lt hq1
  have hq0 : 0 ≤ q := by exact_mod_cast hq0r.le
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(p-(q:ℝ)))
  have hn' : 1 ≤ (n : ℝ)*(p-(q:ℝ)) :=
    ((div_lt_iff₀ (sub_pos.mpr hq2)).mp hn).le
  let S : Set I := {x | p ≤ x.1}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
  have hmono : (∫ x : I, S.indicator (fun _ => (q:ℝ)) x ∂(Q : Measure I)) ≤
      ∫ x : I, quoteRamp q n x.1 ∂(Q : Measure I) := by
    apply integral_mono
    · exact (integrable_const _).indicator hS
    · exact ((quoteRamp_continuous q n).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        unfold quoteRamp
        change (q : ℝ) ≤ (q : ℝ) * min 1 ((n : ℝ) * max (x.1-q) 0)
        rw [max_eq_left (sub_nonneg.mpr (hq2.le.trans hx)), min_eq_left
          (hn'.trans (mul_le_mul_of_nonneg_left
            (sub_le_sub_right (show p ≤ x.1 from hx) _) (Nat.cast_nonneg _))),mul_one]
      · rw [indicator_of_notMem hx]
        exact quoteRamp_nonneg hq0r.le n x.1
  rw [integral_indicator_const _ hS] at hmono
  change T • (q : ℝ) ≤ _ at hmono
  have hqr : (q : ℝ)*T ≤ r := by simpa [smul_eq_mul,mul_comm] using hmono.trans (h q hq0 n)
  linarith [(div_lt_iff₀ hT').mp hq1]

theorem row_ramps_imply_revenue (Q : ProbabilityMeasure I) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ q : ℚ, 0 ≤ q → ∀ n : ℕ, (∫ x : I, quoteRamp q n x.1 ∂(Q : Measure I)) ≤ r) :
    scalarPosted Q ≤ r :=
  Pricing.value_le (le_max_right H 0) (fun p hp => row_ramps_imply_price Q r hr h p hp.1)

/-- The countable family of continuous-test cap inequalities is enough
on one common full-measure set, including atomic priors. -/
theorem tagged_ramps_imply_revenue (μ : Measure Z) [IsFiniteMeasure μ]
    (Q : Kernel Z I) [IsMarkovKernel Q] (r : Z → ℝ)
    (hr : Measurable r) (hir : Integrable r μ) (hr0 : ∀ z, 0 ≤ r z)
    (h : ∀ (q : ℚ) (_ : 0 ≤ q) (n : ℕ) (χ : C(Z,ℝ)), (∀ z, 0 ≤ χ z) →
      (∫ z, χ z * (∫ x : I, quoteRamp q n x.1 ∂Q z) ∂μ) ≤ ∫ z, χ z*r z ∂μ) :
    ∀ᵐ z ∂μ, scalarPosted (rowLaw Q z) ≤ r z := by
  have hrow (q : ℚ) (hq : 0 ≤ q) (n : ℕ) :
      ∀ᵐ z ∂μ, (∫ x : I, quoteRamp q n x.1 ∂Q z) ≤ r z := by
    have hc : Continuous (fun x : I => quoteRamp q n x.1) :=
      (quoteRamp_continuous q n).comp continuous_subtype_val
    have hm := hc.stronglyMeasurable.integral_kernel (κ := Q)
    apply ae_le_of_continuous_tests μ hm.measurable hr _ hir _ hr0 (h q hq n)
    · obtain ⟨b,hb⟩ := (isCompact_range hc.norm).bddAbove
      apply Integrable.of_bound hm.aestronglyMeasurable b
      exact Eventually.of_forall fun z => by
        simpa using (norm_integral_le_of_norm_le_const (μ := Q z)
          (Filter.Eventually.of_forall fun x => hb (mem_range_self x)))
    · intro z
      exact integral_nonneg fun x => quoteRamp_nonneg (by exact_mod_cast hq) n x.1
  have hall : ∀ᵐ z ∂μ, ∀ q : ℚ, ∀ n : ℕ, 0 ≤ q →
      (∫ x : I, quoteRamp q n x.1 ∂Q z) ≤ r z := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro n
    by_cases hq : 0 ≤ q
    · exact (hrow q hq n).mono fun z hz _ => hz
    · exact Eventually.of_forall fun _ h' => (hq h').elim
  filter_upwards [hall] with z hz
  exact row_ramps_imply_revenue (rowLaw Q z) (r z) (hr0 z) (fun q hq n => hz q n hq)

end
end ResearchNotes.CountervailingPower
