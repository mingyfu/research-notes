import ResearchNotes.CappedLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! One-dimensional incentive-compatible menu payments and posted prices. -/
open MeasureTheory Set Finset
open scoped BigOperators
namespace ResearchNotes.CountervailingPower

/-- Incentive compatibility in utility form. -/
def SingleIC (M : ℝ) (q u : ℝ → ℝ) : Prop :=
  ∀ v ∈ Set.Icc 0 M, ∀ w ∈ Set.Icc 0 M, u w + (v - w) * q w ≤ u v

theorem singleIC_monotone {M : ℝ} {q u : ℝ → ℝ} (h : SingleIC M q u) :
    MonotoneOn q (Set.Icc 0 M) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with he | he
  · simp [he]
  · by_contra! hn
    have hh := mul_pos (sub_pos.mpr he) (sub_pos.mpr hn)
    linarith [h a ha b hb, h b hb a ha, show
      (b - a) * (q a - q b) = (b - a) * q a + (a - b) * q b by ring]

/-- Approximate any payment using a finite mixture of weak-acceptance quotes
at the grid's left endpoints. The additive error is at most one mesh width. -/
theorem payment_le_grid {M δ : ℝ} {q u : ℝ → ℝ} (hic : SingleIC M q u)
    (hq : ∀ v ∈ Set.Icc 0 M, q v ∈ Set.Icc 0 1) (hu : 0 ≤ u 0)
    {x : ℕ → ℝ} (hx0 : x 0 = 0) (hxm : Monotone x) {n : ℕ} (hxn : x n = M)
    (hmesh : ∀ i < n, x (i+1) - x i ≤ δ) (hδ : 0 ≤ δ)
    {v : ℝ} {k : ℕ} (hkn : k < n) (hvk : x k ≤ v) (hvK : v ≤ x (k+1)) :
    v * q v - u v ≤ δ + ∑ i ∈ range n,
      (q (x (i+1)) - q (x i)) * (if x i ≤ v then x i else 0) := by
  let a := fun i => q (x (i+1)) - q (x i)
  have hmem : ∀ {i : ℕ}, i ≤ n → x i ∈ Set.Icc 0 M := by
    intro i hi
    exact ⟨hx0 ▸ hxm (Nat.zero_le i), hxn ▸ hxm hi⟩
  have hv : v ∈ Set.Icc 0 M := ⟨(hmem hkn.le).1.trans hvk,
    hvK.trans (hmem hkn).2⟩
  have hmono := singleIC_monotone hic
  have hnon : ∀ i < n, 0 ≤ a i := fun i hi => sub_nonneg.mpr
    (hmono (hmem hi.le) (hmem hi) (hxm (Nat.le_succ i)))
  have hprefix : ∀ j ≤ n, x j * q (x j) - u (x j) ≤
      ∑ i ∈ range j, a i * x (i+1) := by
    intro j
    induction j with
    | zero => intro _; simpa [hx0] using (neg_nonpos.mpr hu)
    | succ j ih =>
      intro hj
      have hstep := hic (x (j+1)) (hmem hj) (x j) (hmem (Nat.le_of_succ_le hj))
      have hp := ih (Nat.le_of_succ_le hj)
      rw [sum_range_succ]
      dsimp [a] at *
      linarith [show (x (j+1)-x j)*q (x j) =
        x (j+1)*q (x j)-x j*q (x j) by ring,
        show (q (x (j+1))-q (x j))*x (j+1) =
          x (j+1)*q (x (j+1))-x (j+1)*q (x j) by ring]
  have hlast := hic v hv (x k) (hmem hkn.le)
  have hq1 := hmono hv (hmem hkn) hvK
  have hb : v * q v - u v ≤ ∑ i ∈ range (k+1), a i * x (i+1) := by
    have hp := hprefix k hkn.le
    have hm := mul_le_mul_of_nonneg_left hq1 hv.1
    have hd := mul_le_mul_of_nonneg_right hvK (hnon k hkn)
    rw [sum_range_succ]
    dsimp [a] at *
    linarith [show v*(q (x (k+1))-q (x k)) =
      v*q (x (k+1))-v*q (x k) by ring,
      show x (k+1)*(q (x (k+1))-q (x k)) =
      (q (x (k+1))-q (x k))*x (k+1) by ring,
      show (v-x k)*q (x k) = v*q (x k)-x k*q (x k) by ring]
  have hsum : ∀ j : ℕ, ∑ i ∈ range j, a i = q (x j) - q (x 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih]; dsimp [a]; ring
  have hsum1 : ∑ i ∈ range (k+1), a i ≤ 1 := by
    rw [hsum]
    linarith [(hq _ (hmem hkn)).2, (hq _ (hmem (Nat.zero_le n))).1]
  have hgrid : (∑ i ∈ range (k+1), a i * x (i+1)) ≤
      (∑ i ∈ range (k+1), a i * (if x i ≤ v then x i else 0)) + δ := by
    calc
      _ ≤ ∑ i ∈ range (k+1), a i * ((if x i ≤ v then x i else 0) + δ) := by
        apply sum_le_sum
        intro i hi
        have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [if_pos ((hxm hik).trans hvk)]
        exact mul_le_mul_of_nonneg_left (by linarith [hmesh i (hik.trans_lt hkn)])
          (hnon i (hik.trans_lt hkn))
      _ = (∑ i ∈ range (k+1), a i * (if x i ≤ v then x i else 0)) +
            (∑ i ∈ range (k+1), a i) * δ := by simp [mul_add, sum_add_distrib, sum_mul]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsum1 hδ]
  have hexpand : (∑ i ∈ range (k+1), a i * (if x i ≤ v then x i else 0)) ≤
      ∑ i ∈ range n, a i * (if x i ≤ v then x i else 0) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hkn)
    intro i hi _
    have hi' := mem_range.mp hi
    exact mul_nonneg (hnon i hi') (by split_ifs <;> [exact (hmem hi'.le).1; exact le_rfl])
  exact hb.trans (by linarith)

/-- Any full-interval weak IC/IR single-service menu has expected revenue
no larger than the supremum of weak-acceptance posted-price revenues. -/
theorem single_menu_revenue_le_posted {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : 0 ≤ M) (hVM : ∀ᵐ w ∂μ, V w ∈ Set.Icc 0 M)
    {q u : ℝ → ℝ} (hic : SingleIC M q u)
    (hq : ∀ v ∈ Set.Icc 0 M, q v ∈ Set.Icc 0 1) (hu : 0 ≤ u 0)
    (hp : Integrable (fun w => V w * q (V w) - u (V w)) μ) :
    (∫ w, V w * q (V w) - u (V w) ∂μ) ≤
      Pricing.revenueValue M (Pricing.weakTail μ V) := by
  let R := Pricing.revenueValue M (Pricing.weakTail μ V)
  have hR : 0 ≤ R := by
    simpa [R, Pricing.quoteRevenue] using Pricing.quoteRevenue_le_value
      (Pricing.weakTail_le_one μ V) (show (0 : ℝ) ∈ Set.Icc 0 M from ⟨le_rfl, hM⟩)
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (M / δ)
  have hn0 : 0 < n := by
    by_contra! h
    have he : n = 0 := Nat.eq_zero_of_le_zero h
    exact (not_lt_of_ge (div_nonneg hM hδ.le)) (by simpa [he] using hn)
  let x : ℕ → ℝ := fun i => min M ((i : ℝ) * δ)
  have hx0 : x 0 = 0 := by simp [x, min_eq_right hM]
  have hxn : x n = M := min_eq_left ((div_lt_iff₀ hδ).mp hn).le
  have hx : Monotone x := fun _ _ h => min_le_min_left _
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ.le)
  have hmesh : ∀ i : ℕ, x (i+1) - x i ≤ δ := by
    intro i
    change min M (((i+1 : ℕ) : ℝ) * δ) - min M ((i : ℝ)*δ) ≤ δ
    rcases le_total M ((i : ℝ)*δ) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left M (((i+1 : ℕ) : ℝ)*δ)]
    · rw [min_eq_right h]
      have hm := min_le_right M (((i+1 : ℕ) : ℝ)*δ)
      push_cast at hm ⊢
      nlinarith
  have hcover : ∀ {v : ℝ}, 0 ≤ v → ∀ j : ℕ, 0 < j → v ≤ x j →
      ∃ k < j, x k ≤ v ∧ v ≤ x (k+1) := by
    intro v hv j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ hj
      by_cases h : x j ≤ v
      · exact ⟨j, Nat.lt_succ_self _, h, hj⟩
      · by_cases hj0 : j = 0
        · subst j; exact (h (by simpa [hx0] using hv)).elim
        · obtain ⟨k, hk, h1, h2⟩ := ih (Nat.pos_of_ne_zero hj0) (le_of_not_ge h)
          exact ⟨k, hk.trans (Nat.lt_succ_self _), h1, h2⟩
  let a := fun i => q (x (i+1)) - q (x i)
  have hmem : ∀ {i : ℕ}, i ≤ n → x i ∈ Set.Icc 0 M := by
    intro i hi
    exact ⟨hx0 ▸ hx (Nat.zero_le i), hxn ▸ hx hi⟩
  have ha : ∀ i ∈ range n, 0 ≤ a i := by
    intro i hi
    have h := mem_range.mp hi
    exact sub_nonneg.mpr (singleIC_monotone hic (hmem h.le) (hmem h) (hx (Nat.le_succ i)))
  have hasum : ∑ i ∈ range n, a i ≤ 1 := by
    have ht : ∀ j : ℕ, ∑ i ∈ range j, a i = q (x j) - q (x 0) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [sum_range_succ, ih]; dsimp [a]; ring
    rw [ht]
    linarith [(hq _ (hmem le_rfl)).2, (hq _ (hmem (Nat.zero_le n))).1]
  let z : ℕ → Ω → ℝ := fun i =>
    {w | x i ≤ V w}.indicator (fun _ => a i * x i)
  have hzmeas : ∀ i, MeasurableSet {w | x i ≤ V w} := fun i =>
    measurableSet_le measurable_const hV
  have hzint : ∀ i, Integrable (z i) μ := fun i =>
    (integrable_const _).indicator (hzmeas i)
  have hzb : ∀ i ∈ range n, (∫ w, z i w ∂μ) ≤ a i * R := by
    intro i hi
    have hquote := Pricing.quoteRevenue_le_value (Pricing.weakTail_le_one μ V)
      (hmem (mem_range.mp hi).le)
    unfold z
    rw [integral_indicator (hzmeas i), setIntegral_const]
    change Pricing.weakTail μ V (x i) * (a i * x i) ≤ a i * R
    calc
      _ = a i * Pricing.quoteRevenue (Pricing.weakTail μ V) (x i) := by
        unfold Pricing.quoteRevenue
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hquote (ha i hi)
  have hae : ∀ᵐ w ∂μ, V w * q (V w) - u (V w) ≤ δ + ∑ i ∈ range n, z i w := by
    filter_upwards [hVM] with w hw
    obtain ⟨k, hk, h1, h2⟩ := hcover hw.1 n hn0 (hxn.symm ▸ hw.2)
    have he : ∀ i, z i w = a i * (if x i ≤ V w then x i else 0) := by
      intro i
      by_cases hh : x i ≤ V w <;> simp [z, hh]
    simp_rw [he]
    exact payment_le_grid hic hq hu hx0 hx hxn (fun i _ => hmesh i) hδ.le hk h1 h2
  calc
    _ ≤ ∫ w, δ + ∑ i ∈ range n, z i w ∂μ :=
      integral_mono_ae hp ((integrable_const δ).add (integrable_finset_sum _ fun i _ => hzint i)) hae
    _ = δ + ∑ i ∈ range n, ∫ w, z i w ∂μ := by
      rw [integral_add (integrable_const δ) (integrable_finset_sum _ fun i _ => hzint i),
        integral_finset_sum _ fun i _ => hzint i]
      simp
    _ ≤ δ + (∑ i ∈ range n, a i) * R := by
      rw [Finset.sum_mul]
      exact add_le_add_right (sum_le_sum hzb) _
    _ ≤ R + δ := by linarith [mul_le_mul_of_nonneg_right hasum hR]

/-- The floor-price all-trade offer is optimal against every integrable
full-interval weak IC/IR menu for the capped equal-revenue law. -/
theorem cappedDraw_single_menu_bound {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b)
    {q u : ℝ → ℝ} (hic : SingleIC b q u)
    (hq : ∀ v ∈ Set.Icc 0 b, q v ∈ Set.Icc 0 1) (hu : 0 ≤ u 0)
    (hp : Integrable (fun w => cappedDraw r b w * q (cappedDraw r b w) -
      u (cappedDraw r b w)) uniformUnit) :
    (∫ w, cappedDraw r b w * q (cappedDraw r b w) - u (cappedDraw r b w) ∂uniformUnit)
      ≤ r ∧ Pricing.weakTail uniformUnit (cappedDraw r b) r = 1 := by
  have hsup := single_menu_revenue_le_posted uniformUnit (measurable_cappedDraw r b)
    (hr.trans hrb) ((cappedDraw_mem_ae hr hrb).mono fun _ hw => ⟨hr.trans hw.1, hw.2⟩)
    hic hq hu hp
  rw [cappedDraw_revenueValue hr hrb] at hsup
  exact ⟨hsup, by rw [weakTail_cappedDraw hr hrb]; simp [cappedTail]⟩

end ResearchNotes.CountervailingPower
