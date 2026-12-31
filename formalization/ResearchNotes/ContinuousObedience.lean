import ResearchNotes.SevenMenuLaw
import ResearchNotes.ContinuousSecure

/-! Detection of conditional obedience from continuous weak-limit tests on
a compact metric offer space (Supplement S1.2). -/
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace ResearchNotes
noncomputable section
set_option maxHeartbeats 1500000

variable {O : Type*} [MetricSpace O] [CompactSpace O] [MeasurableSpace O] [BorelSpace O]

/-- Continuous nonnegative tests against an integrable measurable real
function detect its a.e. sign. We approximate a compact subset of the
negative region by continuous distance ramps and use dominated
convergence; no continuity of the function being tested is assumed. -/
theorem ae_nonneg_of_continuous_tests (ν : Measure O) [IsFiniteMeasure ν]
    (F : O → ℝ) (hF : Measurable F) (hFi : Integrable F ν)
    (htest : ∀ a : C(O,ℝ), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      0 ≤ ∫ s, a s*F s ∂ν) :
    ∀ᵐ s ∂ν, 0 ≤ F s := by
  classical
  by_contra! h
  have hν : 0 < ν {s | F s < 0} := by
    by_contra! hz
    apply h
    rw [ae_iff]
    simpa [not_le] using (le_antisymm hz (zero_le _))
  have hSet : MeasurableSet {s | F s < 0} := measurableSet_lt hF measurable_const
  obtain ⟨C,hC,hcompact,hpos⟩ := hSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top ν _) hν
  have hclosed := hcompact.isClosed
  have hne : C.Nonempty := by
    by_contra! hn
    rw [hn,measure_empty] at hpos
    exact (lt_irrefl _ hpos)
  let a (n : ℕ) : C(O,ℝ) := ⟨fun s => max (1-(n:ℝ)*Metric.infDist s C) 0,
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt C))).max continuous_const⟩
  have hA (n : ℕ) (s : O) : a n s ∈ Icc (0:ℝ) 1 := by
    change 0 ≤ max (1-(n:ℝ)*Metric.infDist s C) 0 ∧ max (1-(n:ℝ)*Metric.infDist s C) 0 ≤ 1
    exact ⟨le_max_right _ _,max_le (by
      linarith [mul_nonneg (Nat.cast_nonneg n) (Metric.infDist_nonneg (x:=s) (s:=C))]) zero_le_one⟩
  have hlim (s : O) : Tendsto (fun n : ℕ => a n s*F s) atTop (𝓝 (C.indicator F s)) := by
    by_cases hs : s ∈ C
    · simp [a,Metric.infDist_zero_of_mem hs,hs,Set.indicator_of_mem]
    · have hp := (hclosed.notMem_iff_infDist_pos hne).mp hs
      obtain ⟨N,hN⟩ := exists_nat_gt (1/Metric.infDist s C)
      have he : (fun n : ℕ => a n s*F s) =ᶠ[atTop] fun _ => 0 := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have h' : 1 ≤ (n:ℝ)*Metric.infDist s C :=
          (div_le_iff₀ hp).mp (hN.le.trans (Nat.cast_le.mpr hn))
        simp [a,max_eq_right (sub_nonpos.mpr h')]
      rw [Set.indicator_of_notMem hs]
      exact tendsto_const_nhds.congr' he.symm
  have hi : Tendsto (fun n => ∫ s, a n s*F s ∂ν) atTop
      (𝓝 (∫ s, C.indicator F s ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun s => ‖F s‖)
    · intro n
      exact ((a n).continuous.measurable.mul hF).aestronglyMeasurable
    · exact hFi.norm
    · intro n
      filter_upwards [] with s
      rw [norm_mul,Real.norm_eq_abs (a n s),abs_of_nonneg (hA n s).1]
      simpa using mul_le_mul_of_nonneg_right (hA n s).2 (norm_nonneg (F s))
    · exact Eventually.of_forall hlim
  have hnon : 0 ≤ ∫ s, C.indicator F s ∂ν :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hi (fun n => htest (a n) (hA n))
  let G := C.indicator (fun s => -F s)
  have hGint : Integrable G ν := hFi.neg.indicator hclosed.measurableSet
  have hGnon : 0 ≤ G := by
    intro s
    by_cases hs : s ∈ C
    · simpa [G,Set.indicator_of_mem hs] using (neg_nonneg.mpr (le_of_lt (show F s < 0 from hC hs)))
    · simp [G,Set.indicator_of_notMem hs]
  have hsup : Function.support G = C := by
    ext s
    by_cases hs : s ∈ C
    · have hn : F s ≠ 0 := ne_of_lt (show F s < 0 from hC hs)
      simp [G,Function.mem_support,hs,hn]
    · simp [G,Function.mem_support,hs]
  have hI : 0 < ∫ s, G s ∂ν :=
    (integral_pos_iff_support_of_nonneg hGnon hGint).2 (by rwa [hsup])
  have he : G = fun s => -(C.indicator F s) := by
    ext s; by_cases hs : s ∈ C <;> simp [G,hs]
  rw [he,integral_neg] at hI
  linarith

/-- A version convenient for the purchase and rejection inequalities. -/
theorem ae_nonpos_of_continuous_tests (ν : Measure O) [IsFiniteMeasure ν]
    (F : O → ℝ) (hF : Measurable F) (hFi : Integrable F ν)
    (htest : ∀ a : C(O,ℝ), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      (∫ s, a s*F s ∂ν) ≤ 0) :
    ∀ᵐ s ∂ν, F s ≤ 0 := by
  have h := ae_nonneg_of_continuous_tests ν (fun s => -F s) hF.neg hFi.neg (by
    intro a ha
    simp only [mul_neg,integral_neg,neg_nonneg]
    exact htest a ha)
  simpa using h



namespace DistributivePower.SevenParameters

/-- A weighted sum of row densities tested against all continuous cutoffs
has nonnegative sign a.e. under the common reference law. -/
theorem ae_weighted_density_nonneg (σ : Fin 3 → Measure O)
    (hp : ∀ i, IsProbabilityMeasure (σ i)) (F : Fin 3 → C(O,ℝ))
    (htest : ∀ a : C(O,ℝ), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      0 ≤ ∑ i, ∫ s, a s*F i s ∂(σ i)) :
    ∀ᵐ s ∂(commonLaw σ), 0 ≤ ∑ i, F i s*rowDensity σ i s := by
  letI : ∀ i, IsProbabilityMeasure (σ i) := hp
  letI : IsFiniteMeasure (commonLaw σ) := by unfold commonLaw; infer_instance
  have hmul (G : Fin 3 → C(O,ℝ)) (i : Fin 3) :
      Integrable (fun s => G i s*rowDensity σ i s) (commonLaw σ) := by
    obtain ⟨r,hr⟩ := (isCompact_range (G i).continuous.norm).bddAbove
    apply ((rowDensity_laws σ hp i).2.2.1).bdd_mul (G i).continuous.measurable.aestronglyMeasurable
      (c:=r)
    exact Eventually.of_forall fun s => hr ⟨s,rfl⟩
  have he (a : C(O,ℝ)) :
      (∫ s, a s*(∑ i, F i s*rowDensity σ i s) ∂(commonLaw σ)) =
      ∑ i, ∫ s, a s*F i s ∂(σ i) := by
    simp_rw [Finset.mul_sum]
    have hI (i : Fin 3) : Integrable (fun s => a s*(F i s*rowDensity σ i s)) (commonLaw σ) := by
      simpa only [ContinuousMap.mul_apply,mul_assoc] using hmul (fun i => a*F i) i
    rw [integral_finset_sum _ (fun i _ => hI i)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_assoc] using ((rowDensity_laws σ hp i).2.2.2.2 (fun s => a s*F i s)).symm
  apply ae_nonneg_of_continuous_tests (commonLaw σ)
    (fun s => ∑ i, F i s*rowDensity σ i s)
  · exact Finset.measurable_sum _ fun i _ =>
      (F i).continuous.measurable.mul (rowDensity_laws σ hp i).1
  · exact integrable_finset_sum _ fun i _ => hmul F i
  · intro a ha
    rw [he]
    exact htest a ha

/-- A finite family of weakly convergent row laws preserves all continuous
buyer-obedience tests with vanishing errors. Combined with the previous
lemma, the resulting posterior-weighted inequality holds almost surely,
not just against continuous tests. -/
theorem weak_limit_weighted_obedience
    (σ : ℕ → Fin 3 → ProbabilityMeasure O) (σ₀ : Fin 3 → ProbabilityMeasure O)
    (hσ : ∀ i, Tendsto (fun n => σ n i) atTop (𝓝 (σ₀ i)))
    (F : Fin 3 → C(O,ℝ)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (htest : ∀ n (a : C(O,ℝ)), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      -δ n ≤ ∑ i, ∫ s, a s*F i s ∂(σ n i : Measure O)) :
    let μ : Fin 3 → Measure O := fun i => σ₀ i
    ∀ᵐ s ∂(commonLaw μ), 0 ≤ ∑ i, F i s*rowDensity μ i s := by
  dsimp only
  apply ae_weighted_density_nonneg (fun i => (σ₀ i : Measure O)) (fun _ => inferInstance)
  intro a ha
  have hlim (i : Fin 3) :
      Tendsto (fun n => ∫ s, a s*F i s ∂(σ n i : Measure O))
        atTop (𝓝 (∫ s, a s*F i s ∂(σ₀ i : Measure O))) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap (a*F i)).continuousAt.tendsto.comp (hσ i))
  have hs : Tendsto (fun n => ∑ i, ∫ s, a s*F i s ∂(σ n i : Measure O))
      atTop (𝓝 (∑ i, ∫ s, a s*F i s ∂(σ₀ i : Measure O))) :=
    tendsto_finset_sum _ fun i _ => hlim i
  have hh := le_of_tendsto_of_tendsto' hδ.neg hs (fun n => htest n a ha)
  simpa using hh



/-- S1.2, finite rows and columns: buyer obedience survives weak convergence
of the original row laws. Tests are written in joint payoff units. The
acceptance vector is part of the offer, so its coordinate functions are
continuous even when the original price-response graph is discontinuous. -/
theorem weak_limit_buyer_obedience
    (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (σ : ℕ → Fin 3 → ProbabilityMeasure O) (σ₀ : Fin 3 → ProbabilityMeasure O)
    (hσ : ∀ i, Tendsto (fun n => σ n i) atTop (𝓝 (σ₀ i)))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hbuy : ∀ n k (a : C(O,ℝ)), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      -δ n ≤ ∑ i, ∫ s, a s*(d k s*K.game.mass i k*(K.game.value i k-x s)) ∂(σ n i : Measure O))
    (hreject : ∀ n k (a : C(O,ℝ)), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      -δ n ≤ ∑ i, ∫ s, a s*((1-d k s)*K.game.mass i k*(x s-K.game.value i k)) ∂(σ n i : Measure O)) :
    let μ : Fin 3 → Measure O := fun i => σ₀ i
    (∀ k, ∀ᵐ s ∂(commonLaw μ), 0 < d k s →
      0 ≤ ∑ i, K.game.mass i k*rowDensity μ i s*(K.game.value i k-x s)) ∧
    (∀ k, ∀ᵐ s ∂(commonLaw μ), d k s < 1 →
      (∑ i, K.game.mass i k*rowDensity μ i s*(K.game.value i k-x s)) ≤ 0) := by
  let μ : Fin 3 → Measure O := fun i => σ₀ i
  constructor
  · intro k
    let F (i : Fin 3) : C(O,ℝ) := ⟨fun s => d k s*K.game.mass i k*(K.game.value i k-x s),
      ((d k).continuous.mul continuous_const).mul (continuous_const.sub x.continuous)⟩
    have he := weak_limit_weighted_obedience σ σ₀ hσ F δ hδ (hbuy · k)
    filter_upwards [he] with s hs hd
    have hh : (∑ i, F i s*rowDensity μ i s) =
      d k s*(∑ i, K.game.mass i k*rowDensity μ i s*(K.game.value i k-x s)) := by
      simp [F,Fin.sum_univ_three]
      ring
    change 0 ≤ ∑ i, F i s*rowDensity μ i s at hs
    rw [hh] at hs
    exact nonneg_of_mul_nonneg_right hs hd
  · intro k
    let F (i : Fin 3) : C(O,ℝ) := ⟨fun s => (1-d k s)*K.game.mass i k*(x s-K.game.value i k),
      ((continuous_const.sub (d k).continuous).mul continuous_const).mul (x.continuous.sub continuous_const)⟩
    have he := weak_limit_weighted_obedience σ σ₀ hσ F δ hδ (hreject · k)
    filter_upwards [he] with s hs hd
    have hh : (∑ i, F i s*rowDensity μ i s) =
      (1-d k s)*(-(∑ i, K.game.mass i k*rowDensity μ i s*(K.game.value i k-x s))) := by
      simp [F,Fin.sum_univ_three]
      ring
    change 0 ≤ ∑ i, F i s*rowDensity μ i s at hs
    rw [hh] at hs
    exact neg_nonneg.mp (nonneg_of_mul_nonneg_right hs (sub_pos.mpr hd))

end DistributivePower.SevenParameters
end
end ResearchNotes
