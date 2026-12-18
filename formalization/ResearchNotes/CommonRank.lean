import Mathlib.MeasureTheory.Integral.IntervalIntegral.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Revenue bounds along a common rank, without differentiating utility. -/
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace ResearchNotes.CountervailingPower

noncomputable section

/-- A one-sided bound on payments by secant slopes integrates to an endpoint bound. -/
theorem integral_le_endpoint_of_secants {p W : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 1)
    (hW : MonotoneOn W (Icc 0 1))
    (hs : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a < b →
      (b-a) * p b ≤ W b - W a) :
    (∫ x in (0:ℝ)..1, p x) ≤ W 1 - W 0 := by
  have hct := intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff').mp hp)
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hct
  have ht : Tendsto (fun d : ℝ => ∫ x in d..1, p x)
      (𝓝[>] 0) (𝓝 (∫ x in (0:ℝ)..1, p x)) :=
    (hct 0 (by simp)).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1))
        (fun _ hx => ⟨hx.1.le, hx.2⟩)))
  apply le_of_tendsto_of_tendsto ht tendsto_const_nhds
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with d hd
  have h0 : 0 < d := hd.1
  have h1 : d ≤ 1 := hd.2
  have hd' : 0 ≤ 1-d := by linarith
  have he : 1 - d + d = 1 := by ring
  have hm : MonotoneOn W (Icc 0 (1-d+d)) := by rw [he]; exact hW
  have hWi : IntervalIntegrable W volume 0 (1-d+d) := by
    rw [he]
    have hM : MonotoneOn W (uIcc (0:ℝ) 1) := by
      rwa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hM.intervalIntegrable (μ := volume)
  have hpi := hp.comp_add_right d

  have hpi' : IntervalIntegrable (fun x => p (x+d)) volume 0 (1-d) :=
    hpi.mono_set (by rw [uIcc_of_le hd', uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))
  calc
    (∫ x in d..1, p x) = ∫ x in (0:ℝ)..1-d, p (x+d) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, he]
    _ ≤ ∫ x in (0:ℝ)..1-d, slope W x (x+d) := by
      apply intervalIntegral.integral_mono_on hd' hpi'
        (hWi.intervalIntegrable_slope hd' h0.le)
      intro x hx
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have hxd : x+d ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [slope_def_field, show x+d-x=d by ring, le_div_iff₀ h0, mul_comm]
      simpa only [add_sub_cancel_left] using hs x hx' (x+d) hxd (by linarith)
    _ ≤ W 1 - W 0 := by
      simpa only [he] using hm.intervalIntegral_slope_le hd' h0.le

/-- The IC upper bound using an increasing budget for the scaled components
`h * Xᵢ(h)`. The nonnegative deficit is optional and can record inefficient
allocation on each service. Only the rank path must satisfy IC. -/
theorem commonRank_payment_deficit_bound {ι : Type*} [Fintype ι]
    {X q : ι → ℝ → ℝ} {u D B : ℝ → ℝ}
    (hx : ∀ i, AntitoneOn (X i) (Icc 0 1))
    (hB : MonotoneOn B (Icc 0 1))
    (hq : ∀ i t, t ∈ Icc 0 1 → 0 ≤ q i t)
    (hic : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1,
      u b + ∑ i, q i b * (X i a - X i b) ≤ u a)
    (hinc : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a < b →
      ∑ i, q i b * (b * X i b - a * X i a) + (b-a)*D b ≤ B b - B a)
    (hint : IntervalIntegrable (fun b => (∑ i, q i b * X i b) - u b + D b) volume 0 1) :
    (∫ b in (0:ℝ)..1, (∑ i, q i b * X i b) - u b + D b) ≤ B 1 - B 0 - u 1 := by
  let C := u 0
  let W := fun b => B b + b * (C - u b)
  let p := fun b => (∑ i, q i b * X i b) - u b + D b
  have hu : AntitoneOn u (Icc (0:ℝ) 1) := by
    intro a ha b hb hab
    have hs : 0 ≤ ∑ i, q i b * (X i a - X i b) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hq i b hb) (sub_nonneg.mpr (hx i ha hb hab))
    linarith [hic a ha b hb]
  have hW : MonotoneOn W (Icc 0 1) := by
    intro a ha b hb hab
    exact add_le_add (hB ha hb hab) (mul_le_mul hab (sub_le_sub_left (hu ha hb hab) C)
      (sub_nonneg.mpr (hu (by simp) ha ha.1)) hb.1)
  have hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a < b →
      (b-a) * (p b + C) ≤ W b - W a := by
    intro a ha b hb hab
    have h := mul_le_mul_of_nonneg_left (hic a ha b hb) ha.1
    have he : (b-a) * (∑ i, q i b * X i b) -
        a * (∑ i, q i b * (X i a - X i b)) =
        ∑ i, q i b * (b * X i b - a * X i a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    dsimp [W, p]
    nlinarith [hinc a ha b hb hab]
  have hm := integral_le_endpoint_of_secants (hint.add intervalIntegrable_const) hW hs
  change (∫ x in (0:ℝ)..1, p x + C) ≤ W 1 - W 0 at hm
  rw [intervalIntegral.integral_add hint intervalIntegrable_const, intervalIntegral.integral_const] at hm
  dsimp [p, W] at hm ⊢
  simp only [sub_zero, one_mul, zero_mul, add_zero] at hm
  linarith


/-- Capped reciprocal curve with a nonnegative shift and a nonpositive
continuation after the positive bloc. The special value at zero adds no mass. -/
def blocValue (A cap T K S n h : ℝ) : ℝ :=
  if h ≤ A then K * (if h ≤ 0 then cap else min cap (T / h)) + S else n

/-- Cumulative bound for the scaled valuation, frozen at the end of the bloc. -/
def blocBudget (A cap T K S h : ℝ) : ℝ :=
  K * min (cap*h) T + S * min h A

theorem blocValue_antitone {A cap T K S n : ℝ}
    (hc : 0 ≤ cap) (ht : 0 ≤ T) (hk : 0 ≤ K) (hs : 0 ≤ S) (hn : n ≤ 0) :
    AntitoneOn (blocValue A cap T K S n) (Icc 0 1) := by
  intro a ha b hb hab
  by_cases hB : b ≤ A
  · have hA : a ≤ A := hab.trans hB
    simp only [blocValue, if_pos hA, if_pos hB]
    apply add_le_add_left (mul_le_mul_of_nonneg_left _ hk)
    by_cases hzero : b ≤ 0
    · rw [if_pos hzero, if_pos (hab.trans hzero)]
    · rw [if_neg hzero]
      by_cases haz : a ≤ 0
      · rw [if_pos haz]
        exact min_le_left _ _
      · rw [if_neg haz]
        exact min_le_min_left _ (div_le_div_of_nonneg_left ht (lt_of_not_ge haz) hab)
  · rw [blocValue, if_neg hB]
    by_cases hA : a ≤ A
    · rw [blocValue, if_pos hA]
      have hinner : 0 ≤ (if a ≤ 0 then cap else min cap (T/a)) := by
        split
        · exact hc
        · exact le_min hc (div_nonneg ht ha.1)
      linarith [mul_nonneg hk hinner]
    · rw [blocValue, if_neg hA]

theorem bloc_scaled {A cap T K S n h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (ha : h ≤ A) :
    h * blocValue A cap T K S n h = blocBudget A cap T K S h := by
  rcases hh.eq_or_lt with rfl | hp
  · simp [blocValue, blocBudget, ha, min_eq_left ht]
  · have hmul : h * min cap (T/h) = min (cap*h) T := by
      have hx : h * (T / h) = T := by field_simp
      by_cases hcmp : cap ≤ T/h
      · rw [min_eq_left hcmp, min_eq_left (by
          simpa [mul_comm h cap, hx] using mul_le_mul_of_nonneg_left hcmp hp.le), mul_comm]
      · rw [min_eq_right (le_of_not_ge hcmp), hx, min_eq_right (by
          simpa [mul_comm h cap, hx] using mul_le_mul_of_nonneg_left (le_of_not_ge hcmp) hp.le)]
    simp only [blocValue, blocBudget, if_pos ha, if_neg (not_le.mpr hp), min_eq_left ha]
    calc
      h * (K * min cap (T / h) + S) = K * (h * min cap (T / h)) + S * h := by ring
      _ = _ := by rw [hmul]

theorem blocBudget_monotone {A cap T K S : ℝ} (hc : 0 ≤ cap) (hk : 0 ≤ K) (hs : 0 ≤ S) :
    Monotone (blocBudget A cap T K S) := by
  intro a b hab
  exact add_le_add
    (mul_le_mul_of_nonneg_left (min_le_min_right _ (mul_le_mul_of_nonneg_left hab hc)) hk)
    (mul_le_mul_of_nonneg_left (min_le_min_right _ hab) hs)

/-- Positive-bloc allocation deficits and negative-bloc excess allocation.
In the manuscript, `S = ε * m`, so the positive weight is strict when perturbed. -/
def blocDeficit (A S n q h : ℝ) : ℝ :=
  if h ≤ A then S * (1-q) else -n*q

theorem bloc_increment {A cap T K S n a b q : ℝ}
    (hc : 0 ≤ cap) (ht : 0 ≤ T) (hk : 0 ≤ K) (hs : 0 ≤ S) (hn : n ≤ 0)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (hq : q ∈ Icc (0:ℝ) 1) :
    q * (b * blocValue A cap T K S n b - a * blocValue A cap T K S n a) +
      (b-a) * blocDeficit A S n q b ≤ blocBudget A cap T K S b - blocBudget A cap T K S a := by
  by_cases hB : b ≤ A
  · have hA := hab.trans hB
    rw [bloc_scaled ht hb.1 hB, bloc_scaled ht ha.1 hA, blocDeficit, if_pos hB]
    have hinc : (b-a)*S ≤ blocBudget A cap T K S b - blocBudget A cap T K S a := by
      simp only [blocBudget, min_eq_left hA, min_eq_left hB]
      have h := mul_le_mul_of_nonneg_left
        (min_le_min_right T (mul_le_mul_of_nonneg_left hab hc)) hk
      linarith
    have h := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hinc)
    nlinarith
  · have hsv : n ≤ blocValue A cap T K S n a :=
      by simpa [blocValue, if_neg hB] using blocValue_antitone (A := A) hc ht hk hs hn ha hb hab
    rw [blocValue, if_neg hB, blocDeficit, if_neg hB]
    have h := mul_nonneg (mul_nonneg hq.1 ha.1) (sub_nonneg.mpr hsv)
    have hb' := blocBudget_monotone (A := A) (T := T) hc hk hs hab
    nlinarith

/-- The menu upper bound in Lemma A.2, with explicit integrated losses from
not serving the positive bloc or from serving a strictly negative bloc. -/
theorem commonRank_bloc_bound {ι : Type*} [Fintype ι]
    {A cap T K S n : ι → ℝ} {q : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hA : ∀ i, A i ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, 0 ≤ cap i) (ht : ∀ i, T i ∈ Icc 0 (cap i * A i))
    (hk : ∀ i, 0 ≤ K i) (hs : ∀ i, 0 ≤ S i) (hn : ∀ i, n i ≤ 0)
    (hq : ∀ i b, b ∈ Icc 0 1 → q i b ∈ Icc 0 1)
    (hic : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      u b + ∑ i, q i b *
        (blocValue (A i) (cap i) (T i) (K i) (S i) (n i) a -
          blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) ≤ u a)
    (hint : IntervalIntegrable (fun b => (∑ i, q i b *
        blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) - u b +
          ∑ i, blocDeficit (A i) (S i) (n i) (q i b) b) volume 0 1) :
    (∫ b in (0:ℝ)..1, (∑ i, q i b *
        blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) - u b +
          ∑ i, blocDeficit (A i) (S i) (n i) (q i b) b) ≤
      (∑ i, (K i * T i + S i * A i)) - u 1 := by
  let X := fun i => blocValue (A i) (cap i) (T i) (K i) (S i) (n i)
  let B := fun b => ∑ i, blocBudget (A i) (cap i) (T i) (K i) (S i) b
  let D := fun b => ∑ i, blocDeficit (A i) (S i) (n i) (q i b) b
  have h := commonRank_payment_deficit_bound (X := X) (B := B) (D := D) (q := q) (u := u)
    (fun i => blocValue_antitone (hc i) (ht i).1 (hk i) (hs i) (hn i))
    (fun _ _ _ _ hab => Finset.sum_le_sum fun i _ => blocBudget_monotone (hc i) (hk i) (hs i) hab)
    (fun i b hb => (hq i b hb).1) hic
    (by
      intro a ha b hb hab
      dsimp [X, B, D]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ =>
        bloc_increment (hc i) (ht i).1 (hk i) (hs i) (hn i) ha hb hab.le (hq i b hb)) hint
  have hB0 : B 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [blocBudget, min_eq_left (hA i).1, min_eq_left (ht i).1]
  have hB1 : B 1 = ∑ i, (K i * T i + S i * A i) := by
    apply Finset.sum_congr rfl
    intro i _
    have hit : T i ≤ cap i := (ht i).2.trans (by simpa using
      (mul_le_mul_of_nonneg_left (hA i).2 (hc i)))
    simp [blocBudget, min_eq_right hit, min_eq_right (hA i).2]
  simpa only [hB0, hB1, sub_zero] using h

/-- At a strictly positive floor quote, weak acceptance is exactly the
positive bloc. Here `T = A * r` for the floor parameter `r`. -/
theorem bloc_acceptance {A cap r K S n h : ℝ} (hr : 0 ≤ r)
    (hrc : r ≤ cap) (hk : 0 ≤ K) (hn : n ≤ 0) (hp : 0 < K*r+S) :
    K*r+S ≤ blocValue A cap (A*r) K S n h ↔ h ≤ A := by
  by_cases hb : h ≤ A
  · simp only [hb, iff_true, blocValue, if_true]
    apply add_le_add_left (mul_le_mul_of_nonneg_left _ hk)
    by_cases hh : h ≤ 0
    · simpa [hh] using hrc
    · rw [if_neg hh]
      exact le_min hrc ((le_div_iff₀ (lt_of_not_ge hh)).2 (by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hb hr))
  · simp only [hb, blocValue, if_false, iff_false]
    exact not_le_of_gt (hn.trans_lt hp)

/-- Expected revenue from a separate price for one bloc, with weak acceptance. -/
theorem bloc_posted_payment {A cap r K S n : ℝ} (hA : A ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hrc : r ≤ cap) (hk : 0 ≤ K) (hn : n ≤ 0)
    (hp : 0 < K*r+S) :
    (∫ h in (0:ℝ)..1, if K*r+S ≤ blocValue A cap (A*r) K S n h then K*r+S else 0) =
      K*(A*r) + S*A := by
  have he : (fun h : ℝ => if K*r+S ≤ blocValue A cap (A*r) K S n h then K*r+S else 0) =
      (Iic A).indicator (fun _ => K*r+S) := by
    funext h
    simp only [indicator, mem_Iic, bloc_acceptance hr hrc hk hn hp]
  rw [he]
  change (∫ h in (0:ℝ)..1, ({x | x ≤ A} : Set ℝ).indicator (fun _ => K*r+S) h) = _
  rw [intervalIntegral.integral_indicator hA, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring


/-- Every revenue-maximizing rank menu exhausts the positive and strictly
negative allocation constraints almost everywhere (Lemma A.2(ii)). -/
theorem commonRank_bloc_rigidity {ι : Type*} [Fintype ι]
    {A cap T K S n : ι → ℝ} {q : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hA : ∀ i, A i ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, 0 ≤ cap i) (ht : ∀ i, T i ∈ Icc 0 (cap i * A i))
    (hk : ∀ i, 0 ≤ K i) (hs : ∀ i, 0 ≤ S i) (hn : ∀ i, n i ≤ 0)
    (hq : ∀ i b, b ∈ Icc 0 1 → q i b ∈ Icc 0 1)
    (hic : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1,
      u b + ∑ i, q i b *
        (blocValue (A i) (cap i) (T i) (K i) (S i) (n i) a -
          blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) ≤ u a)
    (hir : 0 ≤ u 1)
    (hp : IntervalIntegrable (fun b => (∑ i, q i b *
        blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) - u b) volume 0 1)
    (hd : ∀ i, IntervalIntegrable (fun b =>
      blocDeficit (A i) (S i) (n i) (q i b) b) volume 0 1)
    (hopt : (∑ i, (K i * T i + S i * A i)) ≤
      ∫ b in (0:ℝ)..1, (∑ i, q i b *
        blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) - u b) :
    u 1 = 0 ∧ ∀ᵐ b ∂(volume.restrict (Ioc (0:ℝ) 1)), ∀ i,
      (0 < S i → b ≤ A i → q i b = 1) ∧
      (n i < 0 → A i < b → q i b = 0) := by
  let d := fun i b => blocDeficit (A i) (S i) (n i) (q i b) b
  let D := fun b => ∑ i, d i b
  have hD : IntervalIntegrable D volume 0 1 := by
    have he : D = ∑ i, d i := by
      funext b
      simp only [D, Finset.sum_apply]
    rw [he]
    exact
      (IntervalIntegrable.sum Finset.univ (f := d) (fun i _ => hd i))
  have hnn : ∀ b ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ d i b := by
    intro b hb i
    dsimp [d, blocDeficit]
    split
    · exact mul_nonneg (hs i) (sub_nonneg.mpr (hq i b hb).2)
    · exact mul_nonneg (neg_nonneg.mpr (hn i)) (hq i b hb).1
  have hbound := commonRank_bloc_bound hA hc ht hk hs hn hq hic (hp.add hD)
  change (∫ b in (0:ℝ)..1, ((∑ i, q i b *
    blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) - u b) + D b) ≤ _ at hbound
  rw [intervalIntegral.integral_add hp hD] at hbound
  have hdint : 0 ≤ ∫ b in (0:ℝ)..1, D b :=
    intervalIntegral.integral_nonneg (by norm_num) (fun b hb =>
      Finset.sum_nonneg fun i _ => hnn b hb i)
  have hzero : (∫ b in (0:ℝ)..1, D b) = 0 := by linarith
  refine ⟨by linarith, ?_⟩
  have hsupport : ∀ᵐ b ∂(volume.restrict (Ioc (0:ℝ) 1)), b ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hDae : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] D := by
    filter_upwards [hsupport] with b hb
    exact Finset.sum_nonneg fun i _ => hnn b ⟨hb.1.le, hb.2⟩ i
  have hDz := (integral_eq_zero_iff_of_nonneg_ae hDae hD.1).mp
    (by simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hzero)
  filter_upwards [hDz, hsupport] with b hbz hb i
  have hb0 : D b = 0 := hbz
  have hdi : d i b = 0 := le_antisymm
    ((Finset.single_le_sum (fun j _ => hnn b ⟨hb.1.le, hb.2⟩ j)
      (Finset.mem_univ i)).trans (le_of_eq hb0)) (hnn b ⟨hb.1.le, hb.2⟩ i)
  constructor
  · intro hsi hbi
    have he : S i * (1 - q i b) = 0 := by simpa [d, blocDeficit, hbi] using hdi
    rcases mul_eq_zero.mp he with he | he
    · exact (hsi.ne' he).elim
    · linarith
  · intro hni hbi
    have he : -n i * q i b = 0 := by simpa [d, blocDeficit, not_le.mpr hbi] using hdi
    rcases mul_eq_zero.mp he with he | he
    · linarith
    · exact he

/-- The unshifted full-bloc bundle achieves the sum of the floors, with weak
acceptance at every rank, even when some floor price is zero (Lemma A.2(iii)). -/
theorem commonRank_full_bundle_payment {ι : Type*} [Fintype ι]
    {cap r n : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hrc : ∀ i, r i ≤ cap i) :
    (∀ h ∈ Icc (0:ℝ) 1, (∑ i, r i) ≤
      ∑ i, blocValue 1 (cap i) (r i) 1 0 (n i) h) ∧
    (∫ h in (0:ℝ)..1, if (∑ i, r i) ≤
      (∑ i, blocValue 1 (cap i) (r i) 1 0 (n i) h)
      then ∑ i, r i else 0) = ∑ i, r i := by
  have hwin : ∀ h ∈ Icc (0:ℝ) 1, (∑ i, r i) ≤
      ∑ i, blocValue 1 (cap i) (r i) 1 0 (n i) h := by
    intro h hh
    apply Finset.sum_le_sum
    intro i _
    simp only [blocValue, if_pos hh.2, one_mul, add_zero]
    split
    · exact hrc i
    · rename_i hz
      exact le_min (hrc i) ((le_div_iff₀ (lt_of_not_ge hz)).2
        (by simpa using mul_le_mul_of_nonneg_left hh.2 (hr i)))
  refine ⟨hwin, ?_⟩
  calc
    _ = ∫ _h in (0:ℝ)..1, ∑ i, r i := by
      apply intervalIntegral.integral_congr
      intro h hh
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hh
      simp only [if_pos (hwin h hh)]
    _ = _ := by simp


end

end ResearchNotes.CountervailingPower
