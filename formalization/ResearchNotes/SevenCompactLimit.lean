import ResearchNotes.ContinuousObedience
import ResearchNotes.CompactMenus
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Finite-observation compact-menu limit, Supplement S1.2.
The laws are arbitrary probability measures, not grid-supported. -/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BigOperators
namespace ResearchNotes
noncomputable section
set_option maxHeartbeats 1500000

variable {O : Type*} [MetricSpace O] [CompactSpace O] [Nonempty O]
  [MeasurableSpace O] [BorelSpace O]

/-- Simultaneous subsequence of menus and all three seller laws. -/
theorem compact_menu_rows_subsequence
    (G : ℕ → NonemptyCompacts O) (σ : ℕ → Fin 3 → ProbabilityMeasure O) :
    ∃ (G₀ : NonemptyCompacts O) (σ₀ : Fin 3 → ProbabilityMeasure O)
      (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => G (φ n)) atTop (𝓝 G₀) ∧
      ∀ i, Tendsto (fun n => σ (φ n) i) atTop (𝓝 (σ₀ i)) := by
  obtain ⟨a,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (fun n => (G n, σ n))
  refine ⟨a.1,a.2,φ,hφ,continuous_fst.continuousAt.tendsto.comp h,?_⟩
  intro i
  exact ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp h

private theorem c_integrable (f : C(O,ℝ)) (μ : ProbabilityMeasure O) :
    Integrable f (μ : Measure O) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Support on the moving closed menu is preserved in the weak limit. -/
theorem weak_limit_menu_support
    (G : ℕ → NonemptyCompacts O) (G₀ : NonemptyCompacts O)
    (σ : ℕ → ProbabilityMeasure O) (σ₀ : ProbabilityMeasure O)
    (hG : Tendsto G atTop (𝓝 G₀)) (hσ : Tendsto σ atTop (𝓝 σ₀))
    (hs : ∀ n, ∀ᵐ s ∂(σ n : Measure O), s ∈ G n) :
    ∀ᵐ s ∂(σ₀ : Measure O), s ∈ G₀ := by
  let f : C(O,ℝ) := ⟨fun s => Metric.infDist s (G₀ : Set O),
    Metric.continuous_infDist_pt _⟩
  have hlim := (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hσ
  have hdist : Tendsto (fun n => dist (G n) G₀) atTop (𝓝 0) := by
    simpa using (continuous_id.dist (continuous_const : Continuous (fun _ : NonemptyCompacts O => G₀))).continuousAt.tendsto.comp hG
  have hle (n : ℕ) : (∫ s, f s ∂(σ n : Measure O)) ≤ dist (G n) G₀ := by
    calc
      _ ≤ ∫ _ : O, dist (G n) G₀ ∂(σ n : Measure O) := by
        apply integral_mono_ae (c_integrable f _) (integrable_const _)
        filter_upwards [hs n] with s hS
        have h := (Metric.lipschitz_infDist_set s).dist_le_mul (G₀) (G n)
        rw [NNReal.coe_one,one_mul,Real.dist_eq,
          Metric.infDist_zero_of_mem hS,sub_zero,abs_of_nonneg Metric.infDist_nonneg,
          dist_comm] at h
        exact h
      _ = _ := by simp
  have hI : (∫ s, f s ∂(σ₀ : Measure O)) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' hlim hdist hle)
    (integral_nonneg fun _ => Metric.infDist_nonneg)
  have hz := (integral_eq_zero_iff_of_nonneg (fun s => show 0 ≤ f s from Metric.infDist_nonneg)
    (c_integrable f σ₀)).mp hI
  filter_upwards [hz] with s he
  exact (G₀.isCompact.isClosed.mem_iff_infDist_zero G₀.nonempty).mpr he

/-- Every price in the original full interval is still represented in the
limit, even when the response at that price has multiple distinct copies. -/
theorem weak_limit_menu_full (x : C(O,ℝ))
    (G : ℕ → NonemptyCompacts O) (G₀ : NonemptyCompacts O)
    (hG : Tendsto G atTop (𝓝 G₀)) (H : ℝ)
    (hfull : ∀ n r, r ∈ Icc (0:ℝ) H → ∃ s ∈ G n, x s = r) :
    ∀ r ∈ Icc (0:ℝ) H, ∃ s ∈ G₀, x s = r := by
  intro r hr
  let C : Set (NonemptyCompacts O) := {M | ∃ s ∈ M, x s = r}
  have hc : IsClosed C := by
    have hC : C = Prod.fst '' {a : NonemptyCompacts O × O | a.2 ∈ a.1 ∧ x a.2 = r} := by
      ext M
      constructor
      · rintro ⟨s,hs,he⟩
        exact ⟨(M,s),⟨hs,he⟩,rfl⟩
      · rintro ⟨⟨N,s⟩,⟨hs,he⟩,rfl⟩
        exact ⟨s,hs,he⟩
    rw [hC]
    exact isClosedMap_fst_of_compactSpace _ (compact_menu_graph_closed.inter
      (isClosed_eq (x.continuous.comp continuous_snd) continuous_const))
  exact hc.mem_of_tendsto hG (Eventually.of_forall fun n => hfull n r hr)

/-- Maximum of a fixed continuous offer payoff on a moving compact menu. -/
def offerMax (f : C(O,ℝ)) (G : NonemptyCompacts O) : ℝ :=
  menuUtility (fun p : Unit × O => f p.2) (f.continuous.comp continuous_snd) ((),G)

theorem offerMax_continuous (f : C(O,ℝ)) : Continuous (offerMax f) :=
  (menuUtility_continuous (fun p : Unit × O => f p.2)
    (f.continuous.comp continuous_snd)).comp (continuous_const.prodMk continuous_id)

theorem offerMax_spec (f : C(O,ℝ)) (G : NonemptyCompacts O) :
    (∃ s ∈ G, f s = offerMax f G) ∧ ∀ s ∈ G, f s ≤ offerMax f G := by
  obtain ⟨s,hs,he,hm⟩ := menuUtility_max (fun p : Unit × O => f p.2)
    (f.continuous.comp continuous_snd) ((),G)
  exact ⟨⟨s,hs,he⟩,hm⟩

/-- Uniform continuous graph inequalities survive Hausdorff limits. -/
theorem weak_limit_menu_bound (f : C(O,ℝ)) (G : ℕ → NonemptyCompacts O)
    (G₀ : NonemptyCompacts O) (hG : Tendsto G atTop (𝓝 G₀))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n s, s ∈ G n → f s ≤ δ n) :
    ∀ s ∈ G₀, f s ≤ 0 := by
  have hmax := (offerMax_continuous f).continuousAt.tendsto.comp hG
  have hle (n : ℕ) : offerMax f (G n) ≤ δ n := by
    obtain ⟨s,hs,he⟩ := (offerMax_spec f (G n)).1
    rw [← he]
    exact hb n s hs
  exact fun s hs => ((offerMax_spec f G₀).2 s hs).trans
    (le_of_tendsto_of_tendsto' hmax hδ hle)

/-- The limiting seller law is concentrated on exact maximizers, provided
its expected revenue loss relative to all menu deviations tends to zero. -/
theorem weak_limit_menu_optimal (f : C(O,ℝ)) (G : ℕ → NonemptyCompacts O)
    (G₀ : NonemptyCompacts O) (σ : ℕ → ProbabilityMeasure O) (σ₀ : ProbabilityMeasure O)
    (hG : Tendsto G atTop (𝓝 G₀)) (hσ : Tendsto σ atTop (𝓝 σ₀))
    (hs : ∀ n, ∀ᵐ s ∂(σ n : Measure O), s ∈ G n)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hregret : ∀ n, offerMax f (G n) - (∫ s, f s ∂(σ n : Measure O)) ≤ δ n) :
    ∀ᵐ s ∂(σ₀ : Measure O), f s = offerMax f G₀ := by
  have hR := (offerMax_continuous f).continuousAt.tendsto.comp hG
  have hI := (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hσ
  have hle := le_of_tendsto_of_tendsto' (hR.sub hI) hδ hregret
  have hg := weak_limit_menu_support G G₀ σ σ₀ hG hσ hs
  let g : O → ℝ := fun s => offerMax f G₀ - f s
  have hnon : 0 ≤ᵐ[(σ₀ : Measure O)] g := by
    filter_upwards [hg] with s hS
    exact sub_nonneg.mpr ((offerMax_spec f G₀).2 s hS)
  have hgi : Integrable g (σ₀ : Measure O) := (integrable_const _).sub (c_integrable f _)
  have he : ∫ s, g s ∂(σ₀ : Measure O) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnon)
    simpa only [g,integral_sub (integrable_const _) (c_integrable f σ₀),
      integral_const,probReal_univ,smul_eq_mul,one_mul] using hle
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnon hgi).mp he] with s h
  exact (sub_eq_zero.mp h).symm

end
end ResearchNotes

namespace ResearchNotes.DistributivePower.SevenParameters
noncomputable section
set_option maxHeartbeats 1500000
variable {O : Type*} [MetricSpace O] [CompactSpace O] [Nonempty O]
  [MeasurableSpace O] [BorelSpace O]

def copyRevenue (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (i : Fin 3) : C(O,ℝ) :=
  ⟨fun s => x s*(∑ k, K.game.mass i k*d k s),
    x.continuous.mul (continuous_finset_sum _ fun k _ => continuous_const.mul (d k).continuous)⟩

def copySurplus (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (i k : Fin 3) : C(O,ℝ) :=
  ⟨fun s => K.game.mass i k*d k s*(K.game.value i k-x s),
    (continuous_const.mul (d k).continuous).mul (continuous_const.sub x.continuous)⟩

def copyBuyError (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (k : Fin 3) : C(O,ℝ) :=
  ⟨fun s => max ((if k = 1 then K.b else K.p)-x s) 0*(1-d k s),
    ((continuous_const.sub x.continuous).max continuous_const).mul
      (continuous_const.sub (d k).continuous)⟩

def copyRejectError (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (k : Fin 3) : C(O,ℝ) :=
  ⟨fun s => max (x s-(if k = 1 then K.b else K.v)) 0*d k s,
    ((x.continuous.sub continuous_const).max continuous_const).mul (d k).continuous⟩

/-- The clipped, closed-graph representation of a finite-observation
approximate equilibrium. All deviations remain available. The error
conditions are in joint payoff units, with one bound for each row or column.
The actual pre-clipping strategies must still be shown to yield this representation. -/
structure CopyApprox (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (H δ : ℝ) where
  G : NonemptyCompacts O
  σ : Fin 3 → ProbabilityMeasure O
  full : ∀ r ∈ Icc (0:ℝ) H, ∃ s ∈ G, x s = r
  support : ∀ i, ∀ᵐ s ∂(σ i : Measure O), s ∈ G
  min_err : ∀ k s, s ∈ G → copyBuyError K x d k s ≤ δ
  max_err : ∀ k s, s ∈ G → copyRejectError K x d k s ≤ δ
  regret : ∀ i, offerMax (copyRevenue K x d i) G -
    (∫ s, copyRevenue K x d i s ∂(σ i : Measure O)) ≤ δ
  buy : ∀ k (a : C(O,ℝ)), (∀ s, a s ∈ Icc (0:ℝ) 1) →
    -δ ≤ ∑ i, ∫ s, a s*(d k s*K.game.mass i k*(K.game.value i k-x s)) ∂(σ i : Measure O)
  reject : ∀ k (a : C(O,ℝ)), (∀ s, a s ∈ Icc (0:ℝ) 1) →
    -δ ≤ ∑ i, ∫ s, a s*((1-d k s)*K.game.mass i k*(x s-K.game.value i k)) ∂(σ i : Measure O)

def copySellerPayoff (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (σ : Fin 3 → ProbabilityMeasure O) : ℝ :=
  ∑ i, ∫ s, copyRevenue K x d i s ∂(σ i : Measure O)

def copyBuyerPayoff (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (σ : Fin 3 → ProbabilityMeasure O) : ℝ :=
  ∑ k, ∑ i, ∫ s, copySurplus K x d i k s ∂(σ i : Measure O)

/-- S1.2 for the clipped copy representation: the limiting graph and row
laws yield an actual RowLawMenu (no extra off-menu deviations).
Instead of transporting the laws to the subtype, send every unused
ambient offer to a fixed element of the compact menu. The laws are unchanged. -/
theorem copy_approx_limit
    (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (H : ℝ) (hx : ∀ s, x s ∈ Icc (0:ℝ) H) (hd : ∀ k s, d k s ∈ Icc (0:ℝ) 1)
    (hH : K.v ≤ H) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (A : ∀ n, CopyApprox K x d H (δ n)) :
    ∃ (φ : ℕ → ℕ) (M : K.RowLawMenu O), StrictMono φ ∧
      Tendsto (fun n => copySellerPayoff K x d (A (φ n)).σ) atTop (𝓝 M.sellerPayoff) ∧
      Tendsto (fun n => copyBuyerPayoff K x d (A (φ n)).σ) atTop (𝓝 M.buyerPayoff) := by
  classical
  obtain ⟨G₀,σ₀,φ,hφ,hG,hσ⟩ := compact_menu_rows_subsequence
    (fun n => (A n).G) (fun n => (A n).σ)
  let G := fun n => (A (φ n)).G
  let σ := fun n => (A (φ n)).σ
  let μ : Fin 3 → Measure O := fun i => σ₀ i
  let e := δ ∘ φ
  have he : Tendsto e atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hs (i : Fin 3) : ∀ᵐ s ∂(μ i), s ∈ G₀ :=
    weak_limit_menu_support G G₀ (fun n => σ n i) (σ₀ i) hG (hσ i)
      (fun n => (A (φ n)).support i)
  have hcommon : ∀ᵐ s ∂(commonLaw μ), s ∈ G₀ := by
    simp only [commonLaw,ae_add_measure_iff]
    exact ⟨⟨hs 0,hs 1⟩,hs 2⟩
  have hfull := weak_limit_menu_full x G G₀ hG H (fun n => (A (φ n)).full)
  have hmin (k : Fin 3) (s : O) (hS : s ∈ G₀) : copyBuyError K x d k s ≤ 0 :=
    weak_limit_menu_bound (copyBuyError K x d k) G G₀ hG e he
      (fun n s h => (A (φ n)).min_err k s h) s hS
  have hmax (k : Fin 3) (s : O) (hS : s ∈ G₀) : copyRejectError K x d k s ≤ 0 :=
    weak_limit_menu_bound (copyRejectError K x d k) G G₀ hG e he
      (fun n s h => (A (φ n)).max_err k s h) s hS
  have hopt (i : Fin 3) : ∀ᵐ s ∂(μ i), copyRevenue K x d i s = offerMax (copyRevenue K x d i) G₀ :=
    weak_limit_menu_optimal (copyRevenue K x d i) G G₀ (fun n => σ n i) (σ₀ i) hG (hσ i)
      (fun n => (A (φ n)).support i) e he (fun n => (A (φ n)).regret i)
  have hobs := weak_limit_buyer_obedience K x d σ σ₀ hσ e he
    (fun n k a ha => (A (φ n)).buy k a ha)
    (fun n k a ha => (A (φ n)).reject k a ha)
  obtain ⟨s₀,hs₀⟩ := G₀.nonempty
  let w : O → O := fun s => if s ∈ G₀ then s else s₀
  have hw (s : O) : w s ∈ G₀ := by
    by_cases h : s ∈ G₀
    · simpa [w,h] using h
    · simpa [w,h] using hs₀
  have hwid (s : O) (h : s ∈ G₀) : w s = s := if_pos h
  have hwm : Measurable w := measurable_id.piecewise G₀.isCompact.isClosed.measurableSet measurable_const
  let M : K.RowLawMenu O := {
    x := fun s => x (w s)
    d := fun k s => d k (w s)
    σ := μ
    R := fun i => offerMax (copyRevenue K x d i) G₀
    H := H
    x_meas := x.continuous.measurable.comp hwm
    d_meas := fun k => (d k).continuous.measurable.comp hwm
    x_range := fun s => hx _
    d_range := fun k s => hd k _
    H_v := hH
    full := by
      intro r hr
      obtain ⟨s,hS,hsr⟩ := hfull r hr
      exact ⟨s,by simpa only [hwid s hS] using hsr⟩
    prob := fun i => inferInstanceAs (IsProbabilityMeasure (σ₀ i : Measure O))
    min_accept := by
      intro k s h
      have h' := hmin k (w s) (hw s)
      change max ((if k = 1 then K.b else K.p)-x (w s)) 0*(1-d k (w s)) ≤ 0 at h'
      rw [max_eq_left (sub_nonneg.mpr h.le)] at h'
      have h0 : 0 < (if k = 1 then K.b else K.p)-x (w s) := sub_pos.mpr h
      have hh := nonpos_of_mul_nonpos_right h' h0
      linarith [(hd k (w s)).2]
    max_reject := by
      intro k s h
      have h' := hmax k (w s) (hw s)
      change max (x (w s)-(if k = 1 then K.b else K.v)) 0*d k (w s) ≤ 0 at h'
      rw [max_eq_left (sub_nonneg.mpr h.le)] at h'
      have h0 : 0 < x (w s)-(if k = 1 then K.b else K.v) := sub_pos.mpr h
      have hh := nonpos_of_mul_nonpos_right h' h0
      linarith [(hd k (w s)).1]
    max_rev := fun i s => (offerMax_spec (copyRevenue K x d i) G₀).2 (w s) (hw s)
    opt_rev := by
      intro i
      filter_upwards [hs i,hopt i] with s hS hq
      change x (w s)*(∑ k, K.game.mass i k*d k (w s)) = _
      rw [hwid s hS]
      exact hq
    buyer_buy := by
      intro k
      filter_upwards [hcommon,hobs.1 k] with s hS hq
      change 0 < d k (w s) → 0 ≤ ∑ i, K.game.mass i k*rowDensity μ i s*(K.game.value i k-x (w s))
      rw [hwid s hS]
      exact hq
    buyer_reject := by
      intro k
      filter_upwards [hcommon,hobs.2 k] with s hS hq
      change d k (w s) < 1 → (∑ i, K.game.mass i k*rowDensity μ i s*(K.game.value i k-x (w s))) ≤ 0
      rw [hwid s hS]
      exact hq }
  refine ⟨φ,M,hφ,?_,?_⟩
  · have hpay : M.sellerPayoff = copySellerPayoff K x d σ₀ := by
      unfold RowLawMenu.sellerPayoff copySellerPayoff
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [hs i] with s hS
      change x (w s)*(∑ k, K.game.mass i k*d k (w s)) = copyRevenue K x d i s
      rw [hwid s hS]
      rfl
    rw [hpay]
    exact tendsto_finset_sum _ fun i _ =>
      (ProbabilityMeasure.continuous_integral_continuousMap (copyRevenue K x d i)).continuousAt.tendsto.comp (hσ i)
  · have hpay : M.buyerPayoff = copyBuyerPayoff K x d σ₀ := by
      rw [RowLawMenu.buyerPayoff_eq_rows]
      unfold copyBuyerPayoff
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [hs i] with s hS
      change K.game.mass i k*d k (w s)*(K.game.value i k-x (w s)) = copySurplus K x d i k s
      rw [hwid s hS]
      rfl
    rw [hpay]
    exact tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun i _ =>
      (ProbabilityMeasure.continuous_integral_continuousMap (copySurplus K x d i k)).continuousAt.tendsto.comp (hσ i)

end
end ResearchNotes.DistributivePower.SevenParameters

namespace ResearchNotes.DistributivePower.SevenParameters
noncomputable section
set_option maxHeartbeats 1500000
variable {O : Type*} [MetricSpace O] [CompactSpace O] [Nonempty O]
  [MeasurableSpace O] [BorelSpace O]

/-- S1.3: when all exact limiting menus meet a tighter error bound,
a strictly positive tolerance works uniformly over the approximate
copy representations, without restricting their quote laws. -/
theorem copy_positive_tolerance (K : SevenParameters)
    (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (H P B ε : ℝ) (hx : ∀ s, x s ∈ Icc (0:ℝ) H)
    (hd : ∀ k s, d k s ∈ Icc (0:ℝ) 1) (hH : K.v ≤ H)
    (hε : 0 < ε)
    (hexact : ∀ M : K.RowLawMenu O,
      |M.sellerPayoff-P| < ε/2 ∧ |M.buyerPayoff-B| < ε/2) :
    ∃ δ > 0, ∀ A : CopyApprox K x d H δ,
      |copySellerPayoff K x d A.σ-P| < ε ∧ |copyBuyerPayoff K x d A.σ-B| < ε := by
  classical
  by_contra! h
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
  have hpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose A hA using fun n => h (δ n) (hpos n)
  obtain ⟨φ,M,hφ,hP,hB⟩ := copy_approx_limit K x d H hx hd hH δ hδ A
  obtain ⟨hp,hb⟩ := hexact M
  have hP' : ∀ᶠ n in atTop, |copySellerPayoff K x d (A (φ n)).σ-M.sellerPayoff| < ε/2 := by
    have hh := (Metric.tendsto_atTop.mp hP) (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := hh
    exact eventually_atTop.mpr ⟨N,fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  have hB' : ∀ᶠ n in atTop, |copyBuyerPayoff K x d (A (φ n)).σ-M.buyerPayoff| < ε/2 := by
    obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp hB) (ε/2) (by positivity)
    exact eventually_atTop.mpr ⟨N,fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  have hc : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hP',hB'] with n hpn hbn
    have h1 := abs_sub_le (copySellerPayoff K x d (A (φ n)).σ) M.sellerPayoff P
    have h2 := abs_sub_le (copyBuyerPayoff K x d (A (φ n)).σ) M.buyerPayoff B
    have hf := hA (φ n)
    have hPsmall : |copySellerPayoff K x d (A (φ n)).σ-P| < ε := by linarith
    have hBlarge := hf hPsmall
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  exact hN N le_rfl

end
end ResearchNotes.DistributivePower.SevenParameters
