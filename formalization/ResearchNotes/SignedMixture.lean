import ResearchNotes.SignedService

/-! Two-component mixtures of bounded posterior laws. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology NNReal

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H

def mixProb (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (q₁ q₂ : ProbabilityMeasure I) :
    ProbabilityMeasure I :=
  ⟨ENNReal.ofReal a • (q₁ : Measure I) + ENNReal.ofReal (1-a) • (q₂ : Measure I), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr ha.2)]
    simp⟩

theorem integral_mixProb (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (q₁ q₂ : ProbabilityMeasure I)
    (f : I → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂(mixProb a ha q₁ q₂ : Measure I)) =
      a * (∫ x, f x ∂(q₁ : Measure I)) + (1-a) * (∫ x, f x ∂(q₂ : Measure I)) := by
  have hi (q : ProbabilityMeasure I) : Integrable f (q : Measure I) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  change (∫ x, f x ∂(ENNReal.ofReal a • (q₁ : Measure I) +
    ENNReal.ofReal (1-a) • (q₂ : Measure I))) = _
  rw [integral_add_measure ((hi q₁).smul_measure ENNReal.ofReal_ne_top)
    ((hi q₂).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]
  rfl

theorem weakTail_mixProb (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (q₁ q₂ : ProbabilityMeasure I)
    (p : ℝ) : Pricing.weakTail (mixProb a ha q₁ q₂ : Measure I) Subtype.val p =
      a * Pricing.weakTail (q₁ : Measure I) Subtype.val p +
        (1-a) * Pricing.weakTail (q₂ : Measure I) Subtype.val p := by
  unfold Pricing.weakTail mixProb Measure.real
  dsimp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

/-- Conditioning on a measurable partition, with arbitrary fallback on a
zero-mass side. Both components reconstruct the original law exactly. -/
theorem splitProb (q : ProbabilityMeasure I) (A : Set I) (hA : MeasurableSet A)
    (x₀ : I) :
    ∃ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (q₁ q₂ : ProbabilityMeasure I),
      a = (q : Measure I).real A ∧ q = mixProb a ha q₁ q₂ ∧
      (0 < a → ∀ᵐ x ∂(q₁ : Measure I), x ∈ A) ∧
      (a < 1 → ∀ᵐ x ∂(q₂ : Measure I), x ∈ Aᶜ) := by
  letI : Nonempty I := ⟨x₀⟩
  let f₁ := q.toFiniteMeasure.restrict A
  let f₂ := q.toFiniteMeasure.restrict Aᶜ
  let a := (q : Measure I).real A
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hb : (q : Measure I).real Aᶜ = 1-a := by
    have h := measureReal_add_measureReal_compl (μ := (q : Measure I)) hA
    rw [probReal_univ] at h
    dsimp [a]
    linarith
  have hmass (B : Set I) : ENNReal.ofReal ((q : Measure I).real B) =
      ↑(q.toFiniteMeasure.restrict B).mass := by
    rw [ofReal_measureReal, FiniteMeasure.ennreal_mass,
      FiniteMeasure.restrict_measure_eq,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rfl
  have hdecomp (B : Set I) :
      (q : Measure I).restrict B = ENNReal.ofReal ((q : Measure I).real B) •
        ((q.toFiniteMeasure.restrict B).normalize : Measure I) := by
    rw [hmass]
    have h := congrArg FiniteMeasure.toMeasure
      ((q.toFiniteMeasure.restrict B).self_eq_mass_smul_normalize)
    rw [FiniteMeasure.toMeasure_smul] at h
    exact h
  refine ⟨a,ha,f₁.normalize,f₂.normalize,rfl, ?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    change (q : Measure I) = ENNReal.ofReal a • (f₁.normalize : Measure I) +
      ENNReal.ofReal (1-a) • (f₂.normalize : Measure I)
    rw [← hb, ← hdecomp Aᶜ, ← hdecomp A]
    exact (Measure.restrict_add_restrict_compl hA).symm
  · intro h
    have hn : f₁ ≠ 0 := by
      intro hz
      have he := hmass A
      change ENNReal.ofReal a = ↑f₁.mass at he
      rw [hz, FiniteMeasure.zero_mass, ENNReal.coe_zero] at he
      exact (ENNReal.ofReal_ne_zero_iff.mpr h) he
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
    exact Measure.ae_smul_measure (ae_restrict_mem hA) _
  · intro h
    have hn : f₂ ≠ 0 := by
      intro hz
      have he := hmass Aᶜ
      rw [hb] at he
      change ENNReal.ofReal (1-a) = ↑f₂.mass at he
      rw [hz, FiniteMeasure.zero_mass, ENNReal.coe_zero] at he
      exact (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h)) he
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
    exact Measure.ae_smul_measure (ae_restrict_mem hA.compl) _

theorem convexOrder_mixProb (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    {q₁ q₂ f₁ f₂ : ProbabilityMeasure I}
    (h₁ : ScalarConvexOrder q₁ f₁) (h₂ : ScalarConvexOrder q₂ f₂) :
    ScalarConvexOrder (mixProb a ha q₁ q₂) (mixProb a ha f₁ f₂) := by
  intro f hf
  have hc : Continuous (fun x : I => f x.1) :=
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)).comp continuous_subtype_val
  rw [integral_mixProb _ _ _ _ _ hc, integral_mixProb _ _ _ _ _ hc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ f hf) ha.1)
    (mul_le_mul_of_nonneg_left (h₂ f hf) (sub_nonneg.mpr ha.2))

theorem scalarPosted_mix_le (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (q₁ q₂ : ProbabilityMeasure I) :
    scalarPosted (mixProb a ha q₁ q₂) ≤
      a * scalarPosted q₁ + (1-a) * scalarPosted q₂ := by
  apply Pricing.value_le (le_max_right H 0)
  intro p hp
  unfold Pricing.quoteRevenue
  rw [weakTail_mixProb]
  have h1 := Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one (q₁ : Measure I) Subtype.val) hp
  have h2 := Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one (q₂ : Measure I) Subtype.val) hp
  change p * Pricing.weakTail (q₁ : Measure I) Subtype.val p ≤ scalarPosted q₁ at h1
  change p * Pricing.weakTail (q₂ : Measure I) Subtype.val p ≤ scalarPosted q₂ at h2
  calc
    _ = a * (p * Pricing.weakTail (q₁ : Measure I) Subtype.val p) +
      (1-a) * (p * Pricing.weakTail (q₂ : Measure I) Subtype.val p) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 ha.1)
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha.2))

/-- A nonpositive component (or a component with zero weight) adds no
revenue to a mixture at any nonnegative quote. -/
theorem scalarPosted_mix_nonpositive (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (q₁ q₂ : ProbabilityMeasure I)
    (hn : a < 1 → ∀ᵐ x ∂(q₂ : Measure I), x.1 ≤ 0) :
    scalarPosted (mixProb a ha q₁ q₂) = a * scalarPosted q₁ := by
  have hp (p : ℝ) (hp0 : 0 ≤ p) :
      Pricing.quoteRevenue (Pricing.weakTail (mixProb a ha q₁ q₂ : Measure I) Subtype.val) p =
        a * Pricing.quoteRevenue (Pricing.weakTail (q₁ : Measure I) Subtype.val) p := by
    unfold Pricing.quoteRevenue
    rw [weakTail_mixProb]
    by_cases hz : p = 0
    · simp [hz]
    by_cases ha1 : a = 1
    · simp [ha1]
    have ht : Pricing.weakTail (q₂ : Measure I) Subtype.val p = 0 := by
      unfold Pricing.weakTail
      have he : {x : I | p ≤ x.1} =ᵐ[(q₂ : Measure I)] (∅ : Set I) := by
        filter_upwards [hn (lt_of_le_of_ne ha.2 ha1)] with x hx
        change (p ≤ x.1) = False
        simp [not_le_of_gt (hx.trans_lt (lt_of_le_of_ne hp0 (Ne.symm hz)))]
      rw [measureReal_congr he, measureReal_empty]
    rw [ht]
    ring
  apply le_antisymm
  · apply Pricing.value_le (le_max_right H 0)
    intro p h
    rw [hp p h.1]
    exact mul_le_mul_of_nonneg_left
      (Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one _ _) h) ha.1
  · by_cases hz : a = 0
    · have h0 : a * scalarPosted q₁ = 0 := by simp [hz]
      rw [h0]
      exact Pricing.value_nonneg (le_max_right H 0) (Pricing.weakTail_le_one _ _)
    have ha' : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hz)
    rw [mul_comm a]
    apply (le_div_iff₀ ha').mp
    apply Pricing.value_le (le_max_right H 0)
    intro p h
    apply (le_div_iff₀ ha').2
    rw [mul_comm, ← hp p h.1]
    exact Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one _ _) h

/-- The positive part of welfare also scales exactly when the second
component is nonpositive. -/
theorem positive_mean_mix_nonpositive (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (q₁ q₂ : ProbabilityMeasure I)
    (hn : a < 1 → ∀ᵐ x ∂(q₂ : Measure I), x.1 ≤ 0) :
    (∫ x : I, max x.1 0 ∂(mixProb a ha q₁ q₂ : Measure I)) =
      a * ∫ x : I, max x.1 0 ∂(q₁ : Measure I) := by
  rw [integral_mixProb _ _ _ _ _ (continuous_subtype_val.max continuous_const)]
  by_cases h : a = 1
  · simp [h]
  · have he : (∫ x : I, max x.1 0 ∂(q₂ : Measure I)) = 0 := by
      rw [integral_congr_ae ((hn (lt_of_le_of_ne ha.2 h)).mono fun _ hx => max_eq_right hx)]
      simp
    simp [he]

/-- Pooling a law at its own mean is a convex-order contraction. -/
theorem mean_dirac_contraction (q : ProbabilityMeasure I) :
    ∃ n : I, n.1 = ∫ x : I, x.1 ∂(q : Measure I) ∧
      ScalarConvexOrder (⟨Measure.dirac n, inferInstance⟩ : ProbabilityMeasure I) q := by
  let n := ∫ x : I, x.1 ∂(q : Measure I)
  have hi : Integrable (fun x : I => x.1) (q : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : L ≤ n := by
    simpa [n] using integral_mono (integrable_const L) hi (fun x : I => x.2.1)
  have hh : n ≤ H := by
    simpa [n] using integral_mono hi (integrable_const H) (fun x : I => x.2.2)
  let z : I := ⟨n, hl, hh⟩
  refine ⟨z,rfl,?_⟩
  apply scalar_convex_order_of_truncated_mean
  · change (∫ x : I, x.1 ∂Measure.dirac z) = n
    simp [z]
  · intro t
    change (∫ x : I, min x.1 t ∂(q : Measure I)) ≤ ∫ x : I, min x.1 t ∂Measure.dirac z
    rw [integral_dirac]
    apply le_min
    · exact integral_mono (hi.inf (integrable_const t)) hi (fun _ => min_le_left _ _)
    · simpa using integral_mono (hi.inf (integrable_const t)) (integrable_const t)
        (fun _ : I => min_le_right _ _)

/-- A positive conditional law has an exact capped equal-revenue
replacement on the same signed interval, with unchanged positive mean and
monopoly revenue. -/
theorem positive_capped_replacement (hL : L ≤ 0) (hH : 0 ≤ H)
    (q : ProbabilityMeasure I) (hpos : ∀ᵐ x ∂(q : Measure I), 0 < x.1) :
    ∃ (r b : ℝ) (Q : ProbabilityMeasure I),
      0 < r ∧ r ≤ b ∧ b ≤ H ∧ ScalarConvexOrder Q q ∧
      (∀ᵐ x ∂(Q : Measure I), r ≤ x.1) ∧
      (∀ p, Pricing.weakTail (Q : Measure I) Subtype.val p = cappedTail r b p) ∧
      scalarPosted Q = scalarPosted q ∧ scalarPosted Q = r ∧
      (∫ x : I, max x.1 0 ∂(Q : Measure I)) =
        ∫ x : I, max x.1 0 ∂(q : Measure I) := by
  have hi : Integrable (fun x : I => x.1) (q : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := hpos.mono (fun _ hx => hx.le)
  have hm : 0 < ∫ x : I, x.1 ∂(q : Measure I) := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp he.symm
    have hfalse : ∀ᵐ x ∂(q : Measure I), False := by
      filter_upwards [hpos,hz] with x hx he
      change x.1 = 0 at he
      linarith
    have hz : (q : Measure I) = 0 := by simpa using hfalse
    have hh : (q : Measure I) Set.univ = 1 := measure_univ
    simp [hz] at hh
  obtain ⟨r,b,hrv,hr,hrb,hbH,hmean,htrunc,hrev⟩ :=
    capped_replacement_at_own_revenue (q : Measure I) Subtype.val hi continuous_subtype_val.measurable
      hH hp (Filter.Eventually.of_forall fun x => x.2.2) hm
  let Y : ℝ → I := fun u => ⟨max L (min H (cappedDraw r b u)),
    ⟨le_max_left _ _, max_le (hL.trans hH) (min_le_left _ _)⟩⟩
  have hY : Measurable Y := (measurable_const.max
    (measurable_const.min (measurable_cappedDraw r b))).subtype_mk
  have hYae : ∀ᵐ u ∂uniformUnit, (Y u).1 = cappedDraw r b u := by
    filter_upwards [cappedDraw_mem_ae hr.le hrb] with u hu
    change max L (min H (cappedDraw r b u)) = cappedDraw r b u
    rw [min_eq_right (hu.2.trans hbH), max_eq_right (hL.trans (hr.le.trans hu.1))]
  let uni : ProbabilityMeasure ℝ := ⟨uniformUnit, inferInstance⟩
  let Q := uni.map hY.aemeasurable
  have hQ : (Q : Measure I) = uniformUnit.map Y := rfl
  have hmQ : (∫ x : I, x.1 ∂(Q : Measure I)) = ∫ x : I, x.1 ∂(q : Measure I) := by
    rw [hQ, integral_map hY.aemeasurable continuous_subtype_val.aestronglyMeasurable,
      integral_congr_ae hYae, hmean]
  have hc : ScalarConvexOrder Q q := by
    apply scalar_convex_order_of_truncated_mean Q q hmQ
    intro t
    rw [hQ, integral_map hY.aemeasurable
      (continuous_subtype_val.min continuous_const).aestronglyMeasurable]
    exact (htrunc t).trans_eq (integral_congr_ae
      (hYae.mono fun _ he => congrArg (fun x => min x t) he)).symm
  have hQr : ∀ᵐ x ∂(Q : Measure I), r ≤ x.1 := by
    rw [hQ, ae_map_iff hY.aemeasurable (measurableSet_le measurable_const continuous_subtype_val.measurable)]
    filter_upwards [hYae, cappedDraw_mem_ae hr.le hrb] with x hx hx'
    rw [hx]
    exact hx'.1
  have htail (p : ℝ) : Pricing.weakTail (Q : Measure I) Subtype.val p =
      Pricing.weakTail uniformUnit (cappedDraw r b) p := by
    unfold Pricing.weakTail
    rw [hQ, Measure.real, Measure.map_apply hY (measurableSet_le measurable_const continuous_subtype_val.measurable)]
    change uniformUnit.real {u | p ≤ (Y u).1} = uniformUnit.real {u | p ≤ cappedDraw r b u}
    apply measureReal_congr
    filter_upwards [hYae] with u hu
    change (p ≤ (Y u).1) = (p ≤ cappedDraw r b u)
    rw [hu]
  have hrevQ : scalarPosted Q = r := by
    unfold scalarPosted
    rw [max_eq_left hH, funext htail, hrev]
  refine ⟨r,b,Q,hr,hrb,hbH,hc,hQr,fun p => (htail p).trans (weakTail_cappedDraw hr.le hrb p),
    ?_,hrevQ,?_⟩
  · rw [hrevQ, hrv, scalarPosted, max_eq_left hH]
  · rw [integral_congr_ae (hQr.mono fun _ hx => max_eq_left (hr.le.trans hx)),
      integral_congr_ae (hpos.mono fun _ hx => max_eq_left hx.le), hmQ]

set_option maxHeartbeats 1000000 in
/-- The two-component form of Lemma 1(i), for intervals containing zero.
Every feasible law has a contraction of the specified form preserving both
posted revenue and positive-part value. Zero positive mass is included. -/
theorem signed_mixture_replacement (hL : L ≤ 0) (hH : 0 ≤ H) (q : ProbabilityMeasure I) :
    ∃ Q : ProbabilityMeasure I, ScalarConvexOrder Q q ∧ scalarSurplus Q = scalarSurplus q ∧
      ((∃ n : I, n.1 ≤ 0 ∧ (Q : Measure I) = Measure.dirac n ∧
          scalarSurplus Q = 0) ∨
       (∃ (a r b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (n : I) (P : ProbabilityMeasure I),
          0 < a ∧ n.1 ≤ 0 ∧ 0 < r ∧ r ≤ b ∧ b ≤ H ∧
          Q = mixProb a ha P ⟨Measure.dirac n, inferInstance⟩ ∧
          (∀ p, Pricing.weakTail (P : Measure I) Subtype.val p = cappedTail r b p) ∧
          (∀ᵐ x ∂(P : Measure I), r ≤ x.1) ∧ scalarPosted Q = a*r)) := by
  let z : I := ⟨0,hL,hH⟩
  let A : Set I := {x | 0 < x.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_subtype_val.measurable
  obtain ⟨a,ha,q₁,q₂,haq,hq,hpos,hn⟩ := splitProb q A hA z
  have hn' (h : a < 1) : ∀ᵐ x ∂(q₂ : Measure I), x.1 ≤ 0 :=
    (hn h).mono (fun x hx => le_of_not_gt hx)
  have hnonpos (P : ProbabilityMeasure I) (h : ∀ᵐ x ∂(P : Measure I), x.1 ≤ 0) :
      scalarSurplus P = 0 := by
    have hmean : (∫ x : I, max x.1 0 ∂(P : Measure I)) = 0 := by
      rw [integral_congr_ae (h.mono fun _ hx => max_eq_right hx)]
      simp
    have hrev : scalarPosted P = 0 := by
      apply le_antisymm _ (Pricing.value_nonneg (le_max_right H 0) (Pricing.weakTail_le_one _ _))
      apply Pricing.value_le (le_max_right H 0)
      intro p hp
      by_cases hz : p = 0
      · simp [hz, Pricing.quoteRevenue]
      · have ht : Pricing.weakTail (P : Measure I) Subtype.val p = 0 := by
          unfold Pricing.weakTail
          have he : {x : I | p ≤ x.1} =ᵐ[(P : Measure I)] (∅ : Set I) := by
            filter_upwards [h] with x hx
            change (p ≤ x.1) = False
            simp [not_le_of_gt (hx.trans_lt (lt_of_le_of_ne hp.1 (Ne.symm hz)))]
          rw [measureReal_congr he, measureReal_empty]
        simp [Pricing.quoteRevenue, ht]
    simp [scalarSurplus, hmean,hrev]
  by_cases hzero : a = 0
  · have hq2 : q = q₂ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [hq]
      change ENNReal.ofReal a • (q₁ : Measure I) + ENNReal.ofReal (1-a) • (q₂ : Measure I) = _
      simp [hzero]
    obtain ⟨n,hmean,hc⟩ := mean_dirac_contraction q₂
    have hneg := hn' (by linarith)
    have hn0 : n.1 ≤ 0 := hmean.trans_le (integral_nonpos_of_ae hneg)
    let Q : ProbabilityMeasure I := ⟨Measure.dirac n, inferInstance⟩
    have hQneg : ∀ᵐ x ∂(Q : Measure I), x.1 ≤ 0 := by
      change ∀ᵐ x : I ∂(Measure.dirac n : Measure I), x.1 ≤ 0
      exact (ae_dirac_iff (p := fun x : I => x.1 ≤ 0) (measurableSet_le continuous_subtype_val.measurable measurable_const)).2 hn0
    have hsQ := hnonpos Q hQneg
    refine ⟨Q, ?_, ?_, Or.inl ⟨n,hn0,rfl,hsQ⟩⟩
    · rwa [hq2]
    · rw [hsQ,hq2,hnonpos q₂ hneg]
  · have ha' : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hzero)
    obtain ⟨r,b,P,hr,hrb,hbH,hcx,hPr,htail,hrev,hrevP,hmeanP⟩ :=
      positive_capped_replacement hL hH q₁ (hpos ha')
    obtain ⟨n₀,hn₀,hcn₀⟩ := mean_dirac_contraction q₂
    let n := if a < 1 then n₀ else z
    have hn0 : n.1 ≤ 0 := by
      by_cases h : a < 1
      · dsimp [n]
        rw [if_pos h, hn₀]
        exact integral_nonpos_of_ae (hn' h)
      · simp [n,h,z]
    let D : ProbabilityMeasure I := ⟨Measure.dirac n, inferInstance⟩
    have hD : ∀ᵐ x ∂(D : Measure I), x.1 ≤ 0 := by
      change ∀ᵐ x : I ∂(Measure.dirac n : Measure I), x.1 ≤ 0
      exact (ae_dirac_iff (p := fun x : I => x.1 ≤ 0) (measurableSet_le continuous_subtype_val.measurable measurable_const)).2 hn0
    let Q := mixProb a ha P D
    have hcQ : ScalarConvexOrder Q q := by
      rw [hq]
      intro f hf
      have hc : Continuous (fun x : I => f x.1) :=
        (continuousOn_univ.mp (hf.continuousOn isOpen_univ)).comp continuous_subtype_val
      change (∫ x, f x.1 ∂(mixProb a ha P D : Measure I)) ≤ _
      rw [integral_mixProb _ _ _ _ _ hc, integral_mixProb _ _ _ _ _ hc]
      apply add_le_add (mul_le_mul_of_nonneg_left (hcx f hf) ha.1)
      by_cases h : a < 1
      · have he : D = (⟨Measure.dirac n₀, inferInstance⟩ : ProbabilityMeasure I) := by
          simp [D,n,h]
        rw [he]
        exact mul_le_mul_of_nonneg_left (hcn₀ f hf) (sub_nonneg.mpr ha.2)
      · have he : 1-a = 0 := by linarith [ha.2]
        simp [he]
    have hreQ : scalarPosted Q = a*r := by
      unfold Q
      rw [scalarPosted_mix_nonpositive a ha P D (fun _ => hD), hrevP]
    have hsQ : scalarSurplus Q = scalarSurplus q := by
      have heQ := positive_mean_mix_nonpositive a ha P D (fun _ => hD)
      have heq := positive_mean_mix_nonpositive a ha q₁ q₂ hn'
      have hrq := scalarPosted_mix_nonpositive a ha q₁ q₂ hn'
      unfold scalarSurplus
      change (∫ x : I, max x.1 0 ∂(mixProb a ha P D : Measure I)) - scalarPosted Q = _
      rw [heQ,hreQ,hmeanP,hq,heq,hrq,← hrev, hrevP]
    exact ⟨Q,hcQ,hsQ,Or.inr ⟨a,r,b,ha,n,P,ha',hn0,hr,hrb,hbH,rfl,htail,hPr,hreQ⟩⟩

/-- At the floor quote of the constructed mixture, exactly the positive
component purchases; the procurement surplus reaches the objective in (4).
The quote is optimal among arbitrary support-defined IC/IR menus. -/
theorem signed_mixture_price_optimal (hH : 0 ≤ H) (a r b : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (n : I) (P : ProbabilityMeasure I)
    (hn : n.1 ≤ 0) (hr : 0 < r)
    (htail : ∀ p, Pricing.weakTail (P : Measure I) Subtype.val p = cappedTail r b p)
    (hPr : ∀ᵐ x ∂(P : Measure I), r ≤ x.1)
    (hrev : scalarPosted (mixProb a ha P ⟨Measure.dirac n, inferInstance⟩) = a*r) :
    let Q := mixProb a ha P ⟨Measure.dirac n, inferInstance⟩
    Pricing.weakTail (Q : Measure I) Subtype.val r = a ∧
    (∫ x : I, max (x.1-r) 0 ∂(Q : Measure I)) = scalarSurplus Q ∧
    (∀ (T : Set ℝ) (q u : ℝ → ℝ), T ⊆ Icc L H →
      (∀ᵐ x ∂(Q : Measure I), x.1 ∈ T) → SupportIC T q u →
      (∀ x ∈ T, q x ∈ Icc (0 : ℝ) 1) → (∀ x ∈ T, 0 ≤ u x) →
      (∫ x : I, x.1 * q x.1 - u x.1 ∂(Q : Measure I)) ≤ a*r) := by
  let D : ProbabilityMeasure I := ⟨Measure.dirac n, inferInstance⟩
  let Q := mixProb a ha P D
  have htD : Pricing.weakTail (D : Measure I) Subtype.val r = 0 := by
    unfold Pricing.weakTail Measure.real
    change ((Measure.dirac n : Measure I) {x : I | r ≤ x.1}).toReal = 0
    rw [Measure.dirac_apply' _ (measurableSet_le measurable_const continuous_subtype_val.measurable)]
    simp [not_le_of_gt (hn.trans_lt hr)]
  have htrade : Pricing.weakTail (Q : Measure I) Subtype.val r = a := by
    change Pricing.weakTail (mixProb a ha P D : Measure I) Subtype.val r = a
    rw [weakTail_mixProb, htail, htD]
    simp [cappedTail]
  have hpmean : (∫ x : I, max x.1 0 ∂(P : Measure I)) = ∫ x : I, x.1 ∂(P : Measure I) :=
    integral_congr_ae (hPr.mono fun _ hx => max_eq_left (hr.le.trans hx))
  have hput : (∫ x : I, max (x.1-r) 0 ∂(P : Measure I)) = (∫ x : I, x.1 ∂(P : Measure I))-r := by
    rw [integral_congr_ae (hPr.mono fun _ hx => max_eq_left (sub_nonneg.mpr hx))]
    rw [integral_sub (continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const r)]
    simp
  have hdmean : (∫ x : I, max x.1 0 ∂(D : Measure I)) = 0 := by
    change (∫ x : I, max x.1 0 ∂Measure.dirac n) = 0
    simp [integral_dirac, hn]
  have hdput : (∫ x : I, max (x.1-r) 0 ∂(D : Measure I)) = 0 := by
    change (∫ x : I, max (x.1-r) 0 ∂Measure.dirac n) = 0
    simp [integral_dirac, sub_nonpos.mpr (hn.trans hr.le)]
  refine ⟨htrade, ?_, ?_⟩
  · change (∫ x : I, max (x.1-r) 0 ∂(mixProb a ha P D : Measure I)) = scalarSurplus Q
    unfold scalarSurplus
    change _ = (∫ x : I, max x.1 0 ∂(mixProb a ha P D : Measure I)) - scalarPosted Q
    rw [integral_mixProb _ _ _ _ _ ((continuous_subtype_val.sub continuous_const).max continuous_const),
      integral_mixProb _ _ _ _ _ (continuous_subtype_val.max continuous_const), hput,hpmean,
      hdmean,hdput, show scalarPosted Q = a*r from hrev]
    ring
  · intro T q u hT hQT hic hq hu
    have h := signed_support_menu_revenue_le_posted (Q : Measure I) continuous_subtype_val.measurable
      hH hT hQT hic hq hu
    have he : Pricing.revenueValue H (Pricing.weakTail (Q : Measure I) Subtype.val) = a*r := by
      have hh : scalarPosted Q = a*r := hrev
      rwa [scalarPosted, max_eq_left hH] at hh
    rwa [he] at h

/-- The optimum in (4) is concave under finite two-way mixtures of prior laws
(Lemma 2), using the already attained maximizers rather than approximate ones. -/
def scalarValue (prior : ProbabilityMeasure I) : ℝ :=
  sSup (scalarSurplus '' {q | ScalarConvexOrder q prior})

theorem scalarValue_eq_of_max (prior q : ProbabilityMeasure I)
    (hq : ScalarConvexOrder q prior)
    (hm : ∀ q', ScalarConvexOrder q' prior → scalarSurplus q' ≤ scalarSurplus q) :
    scalarValue prior = scalarSurplus q := by
  unfold scalarValue
  apply le_antisymm
  · apply csSup_le
    · exact ⟨scalarSurplus q, ⟨q,hq,rfl⟩⟩
    · rintro _ ⟨q',hq',rfl⟩
      exact hm q' hq'
  · apply le_csSup
    · refine ⟨scalarSurplus q, ?_⟩
      rintro _ ⟨q',hq',rfl⟩
      exact hm q' hq'
    · exact ⟨q,hq,rfl⟩

/-- There exists a maximizing law of the signed form with a genuine
implementing experiment (including the reverse posterior mean identity). -/
theorem signed_optimal_signal (hL : L ≤ 0) (hH : 0 ≤ H)
    (prior : ProbabilityMeasure I) :
    ∃ (Q : ProbabilityMeasure I) (K D : Kernel I I),
      ScalarConvexOrder Q prior ∧ scalarSurplus Q = scalarValue prior ∧
      IsMarkovKernel K ∧ IsMarkovKernel D ∧
      ((prior : Measure I) ⊗ₘ K).snd = (Q : Measure I) ∧
      (prior : Measure I) ⊗ₘ K = ((Q : Measure I) ⊗ₘ D).map Prod.swap ∧
      (∀ᵐ x ∂(Q : Measure I), (∫ y, y.1 ∂D x) = x.1) ∧
      ((∃ n : I, n.1 ≤ 0 ∧ (Q : Measure I) = Measure.dirac n ∧
          scalarSurplus Q = 0) ∨
        (∃ (a r b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (n : I) (P : ProbabilityMeasure I),
          0 < a ∧ n.1 ≤ 0 ∧ 0 < r ∧ r ≤ b ∧ b ≤ H ∧
          Q = mixProb a ha P ⟨Measure.dirac n, inferInstance⟩ ∧
          (∀ p, Pricing.weakTail (P : Measure I) Subtype.val p = cappedTail r b p) ∧
          (∀ᵐ x ∂(P : Measure I), r ≤ x.1) ∧ scalarPosted Q = a*r)) := by
  obtain ⟨q,hq,hmax⟩ := signed_surplus_attained prior
  obtain ⟨Q,hcx,hs,hshape⟩ := signed_mixture_replacement hL hH q
  have hcx' : ScalarConvexOrder Q prior := fun f hf => (hcx f hf).trans (hq f hf)
  obtain ⟨K,D,hK,hD,hm,hjoint,hpost⟩ := scalar_signal_of_convex_order (hL.trans hH) Q prior hcx'
  exact ⟨Q,K,D,hcx',hs.trans (scalarValue_eq_of_max prior q hq hmax).symm,
    hK,hD,hm,hjoint,hpost,hshape⟩

/-- Lemma 1(i): the optimum in (4) is achieved by a genuine single-service
experiment and an optimal posted-price response. The response uses weak
acceptance at the floor. In the zero-surplus degenerate case the price
excludes all types. -/
theorem signed_optimal_posted_signal (hL : L ≤ 0) (hH : 0 ≤ H)
    (prior : ProbabilityMeasure I) :
    ∃ (Q : ProbabilityMeasure I) (K D : Kernel I I) (p : ℝ),
      ScalarConvexOrder Q prior ∧ IsMarkovKernel K ∧ IsMarkovKernel D ∧
      ((prior : Measure I) ⊗ₘ K).snd = (Q : Measure I) ∧
      (prior : Measure I) ⊗ₘ K = ((Q : Measure I) ⊗ₘ D).map Prod.swap ∧
      (∀ᵐ x ∂(Q : Measure I), (∫ y, y.1 ∂D x) = x.1) ∧
      0 ≤ p ∧ Pricing.quoteRevenue (Pricing.weakTail (Q : Measure I) Subtype.val) p =
        scalarPosted Q ∧
      (∫ x : I, max (x.1-p) 0 ∂(Q : Measure I)) = scalarValue prior ∧
      (∀ (T : Set ℝ) (q u : ℝ → ℝ), T ⊆ Icc L H →
        (∀ᵐ x ∂(Q : Measure I), x.1 ∈ T) → SupportIC T q u →
        (∀ x ∈ T, q x ∈ Icc (0 : ℝ) 1) → (∀ x ∈ T, 0 ≤ u x) →
        (∫ x : I, x.1 * q x.1 - u x.1 ∂(Q : Measure I)) ≤ scalarPosted Q) := by
  obtain ⟨Q,K,D,hcx,hs,hK,hD,hm,hjoint,hpost,hshape⟩ :=
    signed_optimal_signal hL hH prior
  have hmenu (T : Set ℝ) (q u : ℝ → ℝ) (hT : T ⊆ Icc L H)
      (hQT : ∀ᵐ x ∂(Q : Measure I), x.1 ∈ T) (hic : SupportIC T q u)
      (hq : ∀ x ∈ T, q x ∈ Icc (0 : ℝ) 1) (hu : ∀ x ∈ T, 0 ≤ u x) :
      (∫ x : I, x.1 * q x.1 - u x.1 ∂(Q : Measure I)) ≤ scalarPosted Q := by
    rw [scalarPosted, max_eq_left hH]
    exact signed_support_menu_revenue_le_posted (Q : Measure I) continuous_subtype_val.measurable
      hH hT hQT hic hq hu
  rcases hshape with ⟨n,hn,hQ,hzero⟩ | ⟨a,r,b,ha,n,P,_,hn,hr,_,_,he,htail,hPr,hrev⟩
  · have hmean : (∫ x : I, max x.1 0 ∂(Q : Measure I)) = 0 := by
      rw [hQ, integral_dirac, max_eq_right hn]
    have hrev : scalarPosted Q = 0 := by
      unfold scalarSurplus at hzero
      linarith
    have htail : Pricing.weakTail (Q : Measure I) Subtype.val (H+1) = 0 := by
      unfold Pricing.weakTail
      have he : {x : I | H+1 ≤ x.1} = ∅ := by
        ext x
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        linarith [x.2.2]
      rw [he, measureReal_empty]
    refine ⟨Q,K,D,H+1,hcx,hK,hD,hm,hjoint,hpost,by linarith,?_,?_,hmenu⟩
    · simp [Pricing.quoteRevenue, htail,hrev]
    · rw [← hs, hzero]
      rw [integral_congr_ae (Filter.Eventually.of_forall fun x : I =>
        max_eq_right (show x.1 - (H+1) ≤ 0 by linarith [x.2.2]))]
      simp
  · have h := signed_mixture_price_optimal hH a r b ha n P hn hr htail hPr (by rw [← he]; exact hrev)
    have ht : Pricing.weakTail (Q : Measure I) Subtype.val r = a := by
      rw [he]; exact h.1
    refine ⟨Q,K,D,r,hcx,hK,hD,hm,hjoint,hpost,hr.le,?_,?_,hmenu⟩
    · rw [Pricing.quoteRevenue,ht,hrev,mul_comm]
    · rw [← hs, he]
      exact h.2.1

theorem scalarSurplus_le_value (prior q : ProbabilityMeasure I)
    (hq : ScalarConvexOrder q prior) : scalarSurplus q ≤ scalarValue prior := by
  obtain ⟨Q,hQ,hmax⟩ := signed_surplus_attained prior
  rw [scalarValue_eq_of_max prior Q hQ hmax]
  exact hmax q hq

/-- Any seller best response that can choose posted prices earns at least
the monopoly-price value. Its buyer surplus cannot exceed (4), since
pointwise allocated value is bounded by the positive part of the type.
The integrability of the allocation's value and utility is made explicit. -/
theorem signed_service_surplus_upper (prior Q : ProbabilityMeasure I)
    (hcx : ScalarConvexOrder Q prior) (q u : ℝ → ℝ)
    (hq : ∀ᵐ x ∂(Q : Measure I), q x.1 ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun x : I => x.1 * q x.1) (Q : Measure I))
    (hu : Integrable (fun x : I => u x.1) (Q : Measure I))
    (hbest : scalarPosted Q ≤ ∫ x : I, x.1 * q x.1 - u x.1 ∂(Q : Measure I)) :
    (∫ x : I, u x.1 ∂(Q : Measure I)) ≤ scalarValue prior := by
  have hw : (∫ x : I, x.1 * q x.1 ∂(Q : Measure I)) ≤
      ∫ x : I, max x.1 0 ∂(Q : Measure I) := by
    apply integral_mono_ae hi ((continuous_subtype_val.max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    filter_upwards [hq] with x hx
    by_cases h : 0 ≤ x.1
    · exact (mul_le_of_le_one_right h hx.2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx.1).trans (le_max_right _ _)
  rw [integral_sub hi hu] at hbest
  have hv := scalarSurplus_le_value prior Q hcx
  unfold scalarSurplus at hv
  linarith

/-- Bounded support plus IC/IR suffices for the upper bound without a
separate integrability assumption on the menu's unspecified extension. -/
theorem signed_service_surplus_upper_support (prior Q : ProbabilityMeasure I)
    (hcx : ScalarConvexOrder Q prior) (T : Set ℝ)
    (hQT : ∀ᵐ x ∂(Q : Measure I), x.1 ∈ T) (q u : ℝ → ℝ)
    (hic : SupportIC T q u) (hq : ∀ x ∈ T, q x ∈ Icc (0 : ℝ) 1)
    (hu : ∀ x ∈ T, 0 ≤ u x)
    (hbest : scalarPosted Q ≤ ∫ x : I, x.1 * q x.1 - u x.1 ∂(Q : Measure I)) :
    (∫ x : I, u x.1 ∂(Q : Measure I)) ≤ scalarValue prior := by
  obtain ⟨A,U,hA,hU,_,hAm,hUm,he⟩ := exists_support_menu_extension hic hq hu
  have ha : (fun x : I => x.1 * q x.1) =ᵐ[(Q : Measure I)] (fun x : I => x.1 * A x.1) := by
    filter_upwards [hQT] with x hx
    rw [(he _ hx).1]
  have huv : (fun x : I => u x.1) =ᵐ[(Q : Measure I)] (fun x : I => U x.1) := by
    filter_upwards [hQT] with x hx
    rw [(he _ hx).2]
  have hia : Integrable (fun x : I => x.1 * A x.1) (Q : Measure I) := by
    apply (integrable_const (max |L| |H|)).mono'
      (continuous_subtype_val.measurable.mul (hAm.measurable.comp continuous_subtype_val.measurable)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖x.1 * A x.1‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA x.1).1]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hA x.1).2).trans
    exact abs_le.mpr ⟨by linarith [neg_abs_le L, le_max_left |L| |H|, x.2.1],
      x.2.2.trans ((le_abs_self H).trans (le_max_right _ _))⟩
  have hiu : Integrable (fun x : I => U x.1) (Q : Measure I) := by
    apply (integrable_const (U H)).mono' (hUm.measurable.comp continuous_subtype_val.measurable).aestronglyMeasurable
    filter_upwards [] with x
    change ‖U x.1‖ ≤ U H
    rw [Real.norm_eq_abs, abs_of_nonneg (hU _)]
    exact hUm x.2.2
  exact signed_service_surplus_upper prior Q hcx q u
    (hQT.mono fun _ hx => hq _ hx) (hia.congr ha.symm) (hiu.congr huv.symm) hbest

theorem scalarValue_mix_ge (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (f₁ f₂ : ProbabilityMeasure I) :
    a * scalarValue f₁ + (1-a) * scalarValue f₂ ≤ scalarValue (mixProb a ha f₁ f₂) := by
  obtain ⟨q₁,h₁,hmax₁⟩ := signed_surplus_attained f₁
  obtain ⟨q₂,h₂,hmax₂⟩ := signed_surplus_attained f₂
  rw [scalarValue_eq_of_max f₁ q₁ h₁ hmax₁, scalarValue_eq_of_max f₂ q₂ h₂ hmax₂]
  apply le_trans _ (scalarSurplus_le_value _ _ (convexOrder_mixProb a ha h₁ h₂))
  unfold scalarSurplus
  rw [integral_mixProb _ _ _ _ _ (continuous_subtype_val.max continuous_const)]
  linarith [scalarPosted_mix_le a ha q₁ q₂]

end
end ResearchNotes.CountervailingPower
