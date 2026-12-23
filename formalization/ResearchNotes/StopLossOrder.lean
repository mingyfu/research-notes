import ResearchNotes.ScalarMartingale

/-! Truncated-mean comparisons characterize convex order on compact real
intervals. Approximate convex functions by convex linear splines with
nonnegative hinge weights. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace ResearchNotes.CountervailingPower
noncomputable section

private def knot (a d : ℝ) (k : ℕ) : ℝ := a + (k : ℝ) * d

private def segSlope (f : ℝ → ℝ) (a d : ℝ) (k : ℕ) : ℝ :=
  (f (knot a d (k+1)) - f (knot a d k)) / d

private def spline (f : ℝ → ℝ) (a d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  f a + segSlope f a d 0 * (x-a) +
    ∑ k ∈ Finset.range n, (segSlope f a d (k+1) - segSlope f a d k) *
      max (x - knot a d (k+1)) 0

private theorem knot_succ (a d : ℝ) (k : ℕ) : knot a d (k+1) = knot a d k + d := by
  simp [knot, Nat.cast_add]; ring

private theorem knot_mono {a d : ℝ} (hd : 0 ≤ d) : Monotone (knot a d) := by
  intro i j hij
  dsimp [knot]
  gcongr

private theorem segSlope_mul {f : ℝ → ℝ} {a d : ℝ} (hd : 0 < d) (k : ℕ) :
    segSlope f a d k * d = f (knot a d (k+1)) - f (knot a d k) :=
  div_mul_cancel₀ _ hd.ne'

private theorem spline_succ (f : ℝ → ℝ) (a d : ℝ) (n : ℕ) (x : ℝ) :
    spline f a d (n+1) x = spline f a d n x +
      (segSlope f a d (n+1) - segSlope f a d n) *
        max (x - knot a d (n+1)) 0 := by
  unfold spline
  rw [Finset.sum_range_succ]
  ring

private theorem spline_right {f : ℝ → ℝ} {a d : ℝ} (hd : 0 < d) (n : ℕ) (x : ℝ)
    (hx : knot a d n ≤ x) :
    spline f a d n x = f (knot a d n) + segSlope f a d n * (x-knot a d n) := by
  induction n with
  | zero => simp [spline, knot]
  | succ n ih =>
    have hprev : knot a d n ≤ x := (knot_mono hd.le (Nat.le_succ n)).trans hx
    rw [spline_succ, ih hprev, max_eq_left (sub_nonneg.mpr hx)]
    have hstep := segSlope_mul (f := f) (a := a) hd n
    have hk := knot_succ a d n
    rw [hk]
    rw [hk] at hstep
    -- The two affine lines meet at the next knot.
    nlinarith only [hstep]

private theorem spline_cell {f : ℝ → ℝ} {a d : ℝ} (hd : 0 < d)
    {k n : ℕ} (hkn : k ≤ n) (x : ℝ)
    (hlo : knot a d k ≤ x) (hhi : x ≤ knot a d (k+1)) :
    spline f a d n x = f (knot a d k) + segSlope f a d k * (x-knot a d k) := by
  induction n, hkn using Nat.le_induction with
  | base => exact spline_right hd k x hlo
  | succ n hkn ih =>
    rw [spline_succ, ih, max_eq_right]
    · ring
    · exact sub_nonpos.mpr (hhi.trans (knot_mono hd.le (Nat.succ_le_succ hkn)))

private theorem segSlope_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {a d : ℝ} (hd : 0 < d) (k : ℕ) :
    segSlope f a d k ≤ segSlope f a d (k+1) := by
  have h1 := knot_succ a d k
  have h2 := knot_succ a d (k+1)
  have hx : knot a d k < knot a d (k+1) := by linarith
  have hy : knot a d (k+1) < knot a d (k+1+1) := by linarith
  have h := hf.slope_mono_adjacent (mem_univ _) (mem_univ _) hx hy
  have ha : knot a d (k+1) - knot a d k = d := by linarith
  have hb : knot a d (k+1+1) - knot a d (k+1) = d := by linarith
  simpa [segSlope, ha, hb] using h

private theorem spline_continuous {f : ℝ → ℝ} (a d : ℝ) (n : ℕ) :
    Continuous (spline f a d n) := by
  unfold spline
  fun_prop

private theorem spline_approx {f : ℝ → ℝ} (hc : Continuous f)
    {L H ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, ∃ n : ℕ, 0 < d ∧ ∀ x ∈ Icc L H, |spline f L d n x - f x| ≤ ε := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc L (H+1)) hc.continuousOn) ε hε
  let d := min δ 1 / 2
  have hd : 0 < d := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have hdδ : d < δ := by
    dsimp [d]; linarith [min_le_left δ 1]
  have hd1 : d ≤ 1 := by
    dsimp [d]; linarith [min_le_right δ 1]
  obtain ⟨n, hn⟩ := exists_nat_gt ((H-L)/d)
  refine ⟨d, n, hd, fun x hx => ?_⟩
  let k := ⌊(x-L)/d⌋₊
  have hz : 0 ≤ (x-L)/d := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hklo : (k : ℝ) ≤ (x-L)/d := Nat.floor_le hz
  have hkhi : (x-L)/d < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n := by
    exact_mod_cast (hklo.trans ((div_le_div_of_nonneg_right (sub_le_sub_right hx.2 L) hd.le).trans hn.le))
  have hlo : knot L d k ≤ x := by
    dsimp [knot]
    have := (le_div_iff₀ hd).mp hklo
    linarith
  have hhi : x ≤ knot L d (k+1) := by
    rw [knot_succ]
    dsimp [knot]
    have := (div_lt_iff₀ hd).mp hkhi
    nlinarith
  have ha : knot L d k ∈ Icc L (H+1) := by
    refine ⟨?_, by linarith [hx.2]⟩
    dsimp [knot]
    linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) hd.le]
  have hb : knot L d (k+1) ∈ Icc L (H+1) := by
    rw [knot_succ]
    exact ⟨by linarith [ha.1], by linarith [hx.2]⟩
  have hxx : x ∈ Icc L (H+1) := ⟨hx.1, by linarith [hx.2]⟩
  have hda : dist (knot L d k) x < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo)]
    have := knot_succ L d k
    linarith
  have hdb : dist (knot L d (k+1)) x < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hhi)]
    have := knot_succ L d k
    linarith
  have hfa := huc _ ha _ hxx hda
  have hfb := huc _ hb _ hxx hdb
  rw [Real.dist_eq] at hfa hfb
  have hfa' := abs_le.mp hfa.le
  have hfb' := abs_le.mp hfb.le
  let w := (x - knot L d k)/d
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have hw1 : w ≤ 1 := by
    dsimp [w]
    apply (div_le_iff₀ hd).mpr
    have := knot_succ L d k
    linarith
  rw [spline_cell hd hkn x hlo hhi]
  have heq : f (knot L d k) + segSlope f L d k * (x-knot L d k) - f x =
      (1-w)*(f (knot L d k)-f x) + w*(f (knot L d (k+1))-f x) := by
    dsimp [w, segSlope]
    ring
  rw [heq]
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hfa'.1 (sub_nonneg.mpr hw1),
      mul_le_mul_of_nonneg_left hfb'.1 hw0]
  · nlinarith only [mul_le_mul_of_nonneg_left hfa'.2 (sub_nonneg.mpr hw1),
      mul_le_mul_of_nonneg_left hfb'.2 hw0]

variable {L H : ℝ}
local notation "I" => Set.Icc L H

private theorem spline_integral_le (μ ν : ProbabilityMeasure I)
    (hmean : (∫ x : I, x.1 ∂(μ : Measure I)) = ∫ x : I, x.1 ∂(ν : Measure I))
    (hstop : ∀ t : ℝ, (∫ x : I, max (x.1-t) 0 ∂(μ : Measure I)) ≤
      ∫ x : I, max (x.1-t) 0 ∂(ν : Measure I))
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ x : I, spline f L d n x.1 ∂(μ : Measure I)) ≤
      ∫ x : I, spline f L d n x.1 ∂(ν : Measure I) := by
  have integ (g : ℝ → ℝ) (hg : Continuous g) (m : ProbabilityMeasure I) :
      Integrable (fun x : I => g x.1) (m : Measure I) :=
    (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction n with
  | zero =>
    have he (m : ProbabilityMeasure I) :
        (∫ x : I, spline f L d 0 x.1 ∂(m : Measure I)) =
          f L + segSlope f L d 0 * ((∫ x : I, x.1 ∂(m : Measure I))-L) := by
      simp only [spline, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [integral_add (integrable_const _) (integ (fun x => segSlope f L d 0 * (x-L)) (by fun_prop) m),
        integral_const_mul, integral_sub (integ (fun x => x) continuous_id m) (integrable_const _)]
      simp
    rw [he μ, he ν, hmean]
  | succ n ih =>
    let c := segSlope f L d (n+1)-segSlope f L d n
    let t := knot L d (n+1)
    have hc : 0 ≤ c := sub_nonneg.mpr (segSlope_mono hf hd n)
    have he (m : ProbabilityMeasure I) :
        (∫ x : I, spline f L d (n+1) x.1 ∂(m : Measure I)) =
          (∫ x : I, spline f L d n x.1 ∂(m : Measure I)) +
            c * (∫ x : I, max (x.1-t) 0 ∂(m : Measure I)) := by
      simp_rw [spline_succ]
      change (∫ x : I, spline f L d n x.1 + c * max (x.1-t) 0 ∂(m : Measure I)) = _
      rw [integral_add (integ _ (spline_continuous L d n) _)
        (integ (fun x => c * max (x-t) 0) (by fun_prop) _), integral_const_mul]
    rw [he μ, he ν]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (hstop t) hc)

/-- Equal means and integrated upper-tail (call/stop-loss) comparisons
suffice for bounded-interval convex-test order, including atoms. -/
theorem scalar_convex_order_of_stop_loss (μ ν : ProbabilityMeasure I)
    (hmean : (∫ x : I, x.1 ∂(μ : Measure I)) = ∫ x : I, x.1 ∂(ν : Measure I))
    (hstop : ∀ t : ℝ, (∫ x : I, max (x.1-t) 0 ∂(μ : Measure I)) ≤
      ∫ x : I, max (x.1-t) 0 ∂(ν : Measure I)) :
    ScalarConvexOrder μ ν := by
  intro f hf
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨d, n, hd, ha⟩ := spline_approx hfc (L := L) (H := H) (half_pos hε)
  have hg := spline_integral_le μ ν hmean hstop hf hd n
  have hfi (m : ProbabilityMeasure I) : Integrable (fun x : I => f x.1) (m : Measure I) :=
    (hfc.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi (m : ProbabilityMeasure I) : Integrable (fun x : I => spline f L d n x.1) (m : Measure I) :=
    ((spline_continuous L d n).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo : (∫ x : I, f x.1 ∂(μ : Measure I)) ≤
      (∫ x : I, spline f L d n x.1 ∂(μ : Measure I)) + ε/2 := by
    have h := integral_mono (hfi μ) ((hgi μ).add (integrable_const (ε/2))) (fun x => by
      have hh := (abs_le.mp (ha x.1 x.2)).1
      change f x.1 ≤ spline f L d n x.1 + ε/2
      linarith)
    simp only [Pi.add_apply] at h
    rwa [integral_add (hgi μ) (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h
  have hhi : (∫ x : I, spline f L d n x.1 ∂(ν : Measure I)) ≤
      (∫ x : I, f x.1 ∂(ν : Measure I)) + ε/2 := by
    have h := integral_mono (hgi ν) ((hfi ν).add (integrable_const (ε/2))) (fun x => by
      have hh := (abs_le.mp (ha x.1 x.2)).2
      change spline f L d n x.1 ≤ f x.1 + ε/2
      linarith)
    simp only [Pi.add_apply] at h
    rwa [integral_add (hfi ν) (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h
  linarith

/-- Equation (13) of Countervailing Power: equal means plus the comparison
of every truncated mean give convex order, and hence an actual signal. -/
theorem scalar_convex_order_of_truncated_mean (μ ν : ProbabilityMeasure I)
    (hmean : (∫ x : I, x.1 ∂(μ : Measure I)) = ∫ x : I, x.1 ∂(ν : Measure I))
    (htrunc : ∀ t : ℝ, (∫ x : I, min x.1 t ∂(ν : Measure I)) ≤
      ∫ x : I, min x.1 t ∂(μ : Measure I)) :
    ScalarConvexOrder μ ν := by
  apply scalar_convex_order_of_stop_loss μ ν hmean
  intro t
  have he (m : ProbabilityMeasure I) :
      (∫ x : I, max (x.1-t) 0 ∂(m : Measure I)) =
        (∫ x : I, x.1 ∂(m : Measure I)) - ∫ x : I, min x.1 t ∂(m : Measure I) := by
    have hxi : Integrable (fun x : I => x.1) (m : Measure I) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hti : Integrable (fun x : I => min x.1 t) (m : Measure I) :=
      (continuous_subtype_val.min continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hxi hti]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x.1 ≤ t
    · rw [max_eq_right (sub_nonpos.mpr hx), min_eq_left hx, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hx)), min_eq_right (le_of_not_ge hx)]
  rw [he μ, he ν, hmean]
  exact sub_le_sub_left (htrunc t) _

/-- The reverse implication of (13) follows from affine and concave
truncation tests. -/
theorem scalar_convex_order_iff_truncated_mean (μ ν : ProbabilityMeasure I) :
    ScalarConvexOrder μ ν ↔
    ((∫ x : I, x.1 ∂(μ : Measure I)) = ∫ x : I, x.1 ∂(ν : Measure I)) ∧
    ∀ t : ℝ, (∫ x : I, min x.1 t ∂(ν : Measure I)) ≤
      ∫ x : I, min x.1 t ∂(μ : Measure I) := by
  constructor
  · intro h
    have h1 := h id (convexOn_id (convex_univ : Convex ℝ (univ : Set ℝ)))
    have h2 := h (fun x => -x) (by
      exact (concaveOn_id (convex_univ : Convex ℝ (univ : Set ℝ))).neg)
    refine ⟨?_, fun t => ?_⟩
    · simp only [id_eq] at h1
      rw [integral_neg, integral_neg] at h2
      linarith
    · have hc : ConcaveOn ℝ univ (fun x : ℝ => min x t) :=
        (concaveOn_id (convex_univ : Convex ℝ (univ : Set ℝ))).inf
          (concaveOn_const t convex_univ)
      have hh := h (fun x => -min x t) hc.neg
      rw [integral_neg, integral_neg] at hh
      linarith
  · rintro ⟨hmean, htrunc⟩
    exact scalar_convex_order_of_truncated_mean μ ν hmean htrunc

end
end ResearchNotes.CountervailingPower
