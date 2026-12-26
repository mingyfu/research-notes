import ResearchNotes.CommonRank
import Mathlib.Topology.Order.Compact

/-! Extend a portfolio menu from its realized common-rank support, without
changing any selected contracts on that support (including ties). -/
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace ResearchNotes.CountervailingPower
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A finite-dimensional bounded menu can be completed on every synthetic
rank by taking the compact closure of the chosen contracts plus opt-out.
No continuity of the rank valuation or measurability of its support is needed. -/
theorem portfolio_support_extension {G : Set ℝ} {X q : ι → ℝ → ℝ} {u : ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ h (a : ι → ℝ), (∀ i, a i ∈ Icc (0:ℝ) 1) →
      |∑ i, a i * X i h| ≤ M)
    (hq : ∀ h ∈ G, ∀ i, q i h ∈ Icc (0:ℝ) 1)
    (hir : ∀ h ∈ G, 0 ≤ u h)
    (hic : ∀ a ∈ G, ∀ b ∈ G, u b + ∑ i, q i b * (X i a - X i b) ≤ u a) :
    ∃ Q : ι → ℝ → ℝ, ∃ U : ℝ → ℝ,
      (∀ h i, Q i h ∈ Icc (0:ℝ) 1) ∧ (∀ h, 0 ≤ U h) ∧
      (∀ a b, U b + ∑ i, Q i b * (X i a - X i b) ≤ U a) ∧
      (∀ h ∈ G, (∀ i, Q i h = q i h) ∧ U h = u h) := by
  classical
  by_cases hG : G.Nonempty
  · obtain ⟨h₀,hh₀⟩ := hG
    let C := (ι → ℝ) × ℝ
    let z : C := (fun _ => 0, 0)
    let c : ℝ → C := fun h => (fun i => q i h, (∑ i, q i h * X i h) - u h)
    let utility : ℝ → C → ℝ := fun h d => (∑ i, d.1 i * X i h) - d.2
    let menu : Set C := insert z (c '' G)
    let K := closure menu
    let box : Set C := Icc ((fun _ => 0), -M-u h₀) ((fun _ => 1), M)
    have hcont (h : ℝ) : Continuous (utility h) := by
      dsimp [utility,C]
      fun_prop
    have hzero (h : ℝ) : utility h z = 0 := by simp [utility,z]
    have he (h : ℝ) : utility h (c h) = u h := by simp [utility,c]
    have hdiff (a b : ℝ) :
        utility a (c b) = u b + ∑ i, q i b * (X i a - X i b) := by
      simp only [utility,c,mul_sub,Finset.sum_sub_distrib]
      ring
    have hbox : menu ⊆ box := by
      intro d hd
      rcases hd with rfl | ⟨h,hh,rfl⟩
      · change ((fun _ => (0:ℝ)), -M-u h₀) ≤ z ∧ z ≤ ((fun _ => 1), M)
        constructor
        · exact ⟨fun _ => le_rfl, by dsimp [z]; linarith [hir h₀ hh₀]⟩
        · exact ⟨fun _ => zero_le_one, hM⟩
      · have hv := abs_le.mp (hval h (fun i => q i h) (hq h hh))
        have hv₀ := abs_le.mp (hval h₀ (fun i => q i h) (hq h hh))
        have hdev : utility h₀ (c h) ≤ u h₀ := by
          rw [hdiff]; exact hic h₀ hh₀ h hh
        change ((fun _ => (0:ℝ)), -M-u h₀) ≤ c h ∧ c h ≤ ((fun _ => 1), M)
        constructor
        · refine ⟨fun i => (hq h hh i).1, ?_⟩
          change -M-u h₀ ≤ (∑ i, q i h * X i h)-u h
          dsimp [utility,c] at hdev
          linarith [hv₀.1]
        · refine ⟨fun i => (hq h hh i).2, ?_⟩
          change (∑ i, q i h * X i h)-u h ≤ M
          linarith [hv.2,hir h hh]
    have hKbox : K ⊆ box := closure_minimal hbox isClosed_Icc
    have hco : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_closure hKbox
    have hzK : z ∈ K := subset_closure (mem_insert _ _)
    have hcK (h : ℝ) (hh : h ∈ G) : c h ∈ K :=
      subset_closure (mem_insert_of_mem _ ⟨h,hh,rfl⟩)
    have oldmax (h : ℝ) (hh : h ∈ G) : IsMaxOn (utility h) K (c h) := by
      apply isMaxOn_iff.mpr
      have hle : K ⊆ {d | utility h d ≤ u h} := by
        apply closure_minimal _ (isClosed_le (hcont h) continuous_const)
        intro d hd
        change utility h d ≤ u h
        rcases hd with rfl | ⟨b,hb,rfl⟩
        · simpa [hzero] using hir h hh
        · rw [hdiff]; exact hic h hh b hb
      intro d hd
      rw [he]
      exact hle hd
    have hex (h : ℝ) : ∃ d ∈ K, IsMaxOn (utility h) K d :=
      hco.exists_isMaxOn ⟨z,hzK⟩ (hcont h).continuousOn
    let sel : ℝ → C := fun h => if h ∈ G then c h else Classical.choose (hex h)
    have hsel (h : ℝ) : sel h ∈ K ∧ IsMaxOn (utility h) K (sel h) := by
      by_cases hh : h ∈ G
      · simpa [sel,hh] using And.intro (hcK h hh) (oldmax h hh)
      · simpa [sel,hh] using Classical.choose_spec (hex h)
    let Q : ι → ℝ → ℝ := fun i h => (sel h).1 i
    let U : ℝ → ℝ := fun h => utility h (sel h)
    refine ⟨Q,U,?_,?_,?_,?_⟩
    · intro h i
      have hb := hKbox (hsel h).1
      exact ⟨hb.1.1 i,hb.2.1 i⟩
    · intro h
      have hm := isMaxOn_iff.mp (hsel h).2 z hzK
      simpa [U,hzero] using hm
    · intro a b
      have hm := isMaxOn_iff.mp (hsel a).2 (sel b) (hsel b).1
      change _ ≤ utility a (sel a)
      calc
        _ = utility a (sel b) := by
          simp only [U,Q,utility,mul_sub,Finset.sum_sub_distrib]
          ring
        _ ≤ _ := hm
    · intro h hh
      exact ⟨fun i => by simp [Q,sel,hh,c],by simp [U,sel,hh,he]⟩
  · have he : G = ∅ := Set.not_nonempty_iff_eq_empty.mp hG
    refine ⟨fun _ _ => 0,fun _ => 0,?_,?_,?_,?_⟩
    all_goals simp [he]

/-- A uniform bound on every component holds even on the synthetic ranks. -/
theorem blocValue_bounds {A cap T K S n h : ℝ}
    (hc : 0 ≤ cap) (ht : 0 ≤ T) (hk : 0 ≤ K) (hs : 0 ≤ S) (hn : n ≤ 0) :
    n ≤ blocValue A cap T K S n h ∧ blocValue A cap T K S n h ≤ K*cap+S := by
  unfold blocValue
  split
  · have hb : 0 ≤ (if h ≤ 0 then cap else min cap (T/h)) ∧
        (if h ≤ 0 then cap else min cap (T/h)) ≤ cap := by
      split
      · exact ⟨hc,le_rfl⟩
      · exact ⟨le_min hc (div_nonneg ht (le_of_not_ge ‹¬ h ≤ 0›)),min_le_left _ _⟩
    exact ⟨hn.trans (add_nonneg (mul_nonneg hk hb.1) hs),
      add_le_add_left (mul_le_mul_of_nonneg_left hb.2 hk) S⟩
  · exact ⟨le_rfl,hn.trans (add_nonneg (mul_nonneg hk hc) hs)⟩

theorem bloc_support_extension {G : Set ℝ} {A cap T K S n : ι → ℝ}
    {q : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hc : ∀ i, 0 ≤ cap i) (ht : ∀ i, 0 ≤ T i) (hk : ∀ i, 0 ≤ K i)
    (hs : ∀ i, 0 ≤ S i) (hn : ∀ i, n i ≤ 0)
    (hq : ∀ h ∈ G, ∀ i, q i h ∈ Icc (0:ℝ) 1)
    (hir : ∀ h ∈ G, 0 ≤ u h)
    (hic : ∀ a ∈ G, ∀ b ∈ G, u b + ∑ i, q i b *
      (blocValue (A i) (cap i) (T i) (K i) (S i) (n i) a -
       blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) ≤ u a) :
    ∃ Q : ι → ℝ → ℝ, ∃ U : ℝ → ℝ,
      (∀ h i, Q i h ∈ Icc (0:ℝ) 1) ∧ (∀ h, 0 ≤ U h) ∧
      (∀ a b, U b + ∑ i, Q i b *
        (blocValue (A i) (cap i) (T i) (K i) (S i) (n i) a -
         blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) ≤ U a) ∧
      (∀ h ∈ G, (∀ i, Q i h = q i h) ∧ U h = u h) := by
  let M := ∑ i, max (-n i) (K i*cap i+S i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (neg_nonneg.mpr (hn i)).trans (le_max_left _ _)
  apply portfolio_support_extension hM _ hq hir hic
  intro h a ha
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (ha i).1,mul_comm]
  apply (mul_le_of_le_one_right (abs_nonneg _) (ha i).2).trans
  have hb := blocValue_bounds (A := A i) (h := h) (hc i) (ht i) (hk i) (hs i) (hn i)
  exact abs_le.mpr ⟨by linarith [le_max_left (-n i) (K i*cap i+S i),hb.1],
    hb.2.trans (le_max_right _ _)⟩

/-- The revenue bound of Lemma A.2 holds when the original menu is IC and IR
on a common full-measure support, not necessarily at artificial endpoints.
The endpoint utility belongs to the extension and is nonnegative. -/
theorem commonRank_bloc_bound_support {G : Set ℝ} {A cap T K S n : ι → ℝ}
    {q : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hA : ∀ i, A i ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, 0 ≤ cap i) (ht : ∀ i, T i ∈ Icc 0 (cap i*A i))
    (hk : ∀ i, 0 ≤ K i) (hs : ∀ i, 0 ≤ S i) (hn : ∀ i, n i ≤ 0)
    (hG : ∀ᵐ h ∂(volume.restrict (Ioc (0:ℝ) 1)), h ∈ G)
    (hq : ∀ h ∈ G, ∀ i, q i h ∈ Icc (0:ℝ) 1)
    (hir : ∀ h ∈ G, 0 ≤ u h)
    (hic : ∀ a ∈ G, ∀ b ∈ G, u b + ∑ i, q i b *
      (blocValue (A i) (cap i) (T i) (K i) (S i) (n i) a -
       blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) ≤ u a)
    (hint : IntervalIntegrable (fun h => (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h +
        ∑ i, blocDeficit (A i) (S i) (n i) (q i h) h) volume 0 1) :
    (∫ h in (0:ℝ)..1, (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h +
        ∑ i, blocDeficit (A i) (S i) (n i) (q i h) h) ≤
      ∑ i, (K i*T i+S i*A i) := by
  obtain ⟨Q,U,hQ,hU,hIC,he⟩ :=
    bloc_support_extension hc (fun i => (ht i).1) hk hs hn hq hir hic
  have hae : (fun h => (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h +
        ∑ i, blocDeficit (A i) (S i) (n i) (q i h) h) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun h => (∑ i, Q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - U h +
        ∑ i, blocDeficit (A i) (S i) (n i) (Q i h) h) := by
    filter_upwards [hG] with h hh
    simp only [← (he h hh).1,← (he h hh).2]
  have hi : IntervalIntegrable (fun h => (∑ i, Q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - U h +
        ∑ i, blocDeficit (A i) (S i) (n i) (Q i h) h) volume 0 1 :=
    hint.congr_ae (by rwa [uIoc_of_le zero_le_one])
  have hb := commonRank_bloc_bound hA hc ht hk hs hn
    (fun i h _ => hQ h i) (fun a _ b _ => hIC a b) hi
  have heq := intervalIntegral.integral_congr_ae_restrict (a := (0:ℝ)) (b := 1)
    (by simpa only [uIoc_of_le zero_le_one] using hae)
  rw [heq]
  exact hb.trans (sub_le_self _ (hU 1))


/-- Revenue optimality and rigidity survive restriction to the realized
support. The menu need not assign any contract to a zero-probability rank. -/
theorem commonRank_bloc_optimal_support {G : Set ℝ} {A cap T K S n : ι → ℝ}
    {q : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hA : ∀ i, A i ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, 0 ≤ cap i) (ht : ∀ i, T i ∈ Icc 0 (cap i*A i))
    (hk : ∀ i, 0 ≤ K i) (hs : ∀ i, 0 ≤ S i) (hn : ∀ i, n i ≤ 0)
    (hG : ∀ᵐ h ∂(volume.restrict (Ioc (0:ℝ) 1)), h ∈ G)
    (hq : ∀ h ∈ G, ∀ i, q i h ∈ Icc (0:ℝ) 1)
    (hir : ∀ h ∈ G, 0 ≤ u h)
    (hic : ∀ a ∈ G, ∀ b ∈ G, u b + ∑ i, q i b *
      (blocValue (A i) (cap i) (T i) (K i) (S i) (n i) a -
       blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) ≤ u a)
    (hp : IntervalIntegrable (fun h => (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h) volume 0 1)
    (hd : ∀ i, IntervalIntegrable (fun h => blocDeficit (A i) (S i) (n i) (q i h) h) volume 0 1)
    (hopt : (∑ i, (K i*T i+S i*A i)) ≤ (∫ h in (0:ℝ)..1, (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h)) :
    (∫ h in (0:ℝ)..1, (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h) =
      (∑ i, (K i*T i+S i*A i)) ∧
      ∀ᵐ h ∂(volume.restrict (Ioc (0:ℝ) 1)), ∀ i,
        (0 < S i → h ≤ A i → q i h = 1) ∧ (n i < 0 → A i < h → q i h = 0) := by
  obtain ⟨Q,U,hQ,hU,hIC,he⟩ :=
    bloc_support_extension hc (fun i => (ht i).1) hk hs hn hq hir hic
  let X := fun i => blocValue (A i) (cap i) (T i) (K i) (S i) (n i)
  let p := fun h => (∑ i, q i h*X i h)-u h
  let P := fun h => (∑ i, Q i h*X i h)-U h
  let d := fun i h => blocDeficit (A i) (S i) (n i) (q i h) h
  let D := fun i h => blocDeficit (A i) (S i) (n i) (Q i h) h
  have hpEq : p =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] P := by
    filter_upwards [hG] with h hh
    simp only [p,P,← (he h hh).1,← (he h hh).2]
  have hdEq (i : ι) : d i =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] D i := by
    filter_upwards [hG] with h hh
    simp only [d,D,← (he h hh).1]
  have hp' : IntervalIntegrable P volume 0 1 := hp.congr_ae (by rwa [uIoc_of_le zero_le_one])
  have hd' (i : ι) : IntervalIntegrable (D i) volume 0 1 :=
    (hd i).congr_ae (by rw [uIoc_of_le zero_le_one]; exact hdEq i)
  have hpE := intervalIntegral.integral_congr_ae_restrict (a := (0:ℝ)) (b := 1)
    (by simpa only [uIoc_of_le zero_le_one] using hpEq)
  change _ ≤ ∫ h in (0:ℝ)..1, p h at hopt
  rw [hpE] at hopt
  obtain ⟨hU1,hrig⟩ := commonRank_bloc_rigidity hA hc ht hk hs hn
    (fun i h _ => hQ h i) (fun a _ b _ => hIC a b) (hU 1) hp' hd' hopt
  have hsum : IntervalIntegrable (fun h => ∑ i, D i h) volume 0 1 := by
    have heq : (fun h => ∑ i, D i h) = ∑ i, D i := by funext h; simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (f := D) (fun i _ => hd' i)
  have hb := commonRank_bloc_bound hA hc ht hk hs hn
    (fun i h _ => hQ h i) (fun a _ b _ => hIC a b) (hp'.add hsum)
  change (∫ h in (0:ℝ)..1, P h + ∑ i, D i h) ≤ _ at hb
  rw [intervalIntegral.integral_add hp' hsum,hU1,sub_zero] at hb
  have hnn : 0 ≤ ∫ h in (0:ℝ)..1, ∑ i, D i h := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro h _
    apply Finset.sum_nonneg
    intro i _
    unfold D blocDeficit
    split
    · exact mul_nonneg (hs i) (sub_nonneg.mpr (hQ h i).2)
    · exact mul_nonneg (neg_nonneg.mpr (hn i)) (hQ h i).1
  constructor
  · change (∫ h in (0:ℝ)..1, p h) = _
    rw [hpE]
    exact le_antisymm (by linarith) hopt
  · filter_upwards [hG,hrig] with h hh hr i
    simpa only [(he h hh).1] using hr i


/-- The unaugmented revenue ceiling for every realized-support menu,
without assuming that it is revenue-maximizing. -/
theorem commonRank_payment_bound_support {G : Set ℝ} {A cap T K S n : ι → ℝ}
    {q : ι → ℝ → ℝ} {u : ℝ → ℝ}
    (hA : ∀ i, A i ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, 0 ≤ cap i) (ht : ∀ i, T i ∈ Icc 0 (cap i*A i))
    (hk : ∀ i, 0 ≤ K i) (hs : ∀ i, 0 ≤ S i) (hn : ∀ i, n i ≤ 0)
    (hG : ∀ᵐ h ∂(volume.restrict (Ioc (0:ℝ) 1)), h ∈ G)
    (hq : ∀ h ∈ G, ∀ i, q i h ∈ Icc (0:ℝ) 1)
    (hir : ∀ h ∈ G, 0 ≤ u h)
    (hic : ∀ a ∈ G, ∀ b ∈ G, u b + ∑ i, q i b *
      (blocValue (A i) (cap i) (T i) (K i) (S i) (n i) a -
       blocValue (A i) (cap i) (T i) (K i) (S i) (n i) b) ≤ u a)
    (hp : IntervalIntegrable (fun h => (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h) volume 0 1)
    (hd : ∀ i, IntervalIntegrable (fun h => blocDeficit (A i) (S i) (n i) (q i h) h) volume 0 1) :
    (∫ h in (0:ℝ)..1, (∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h) ≤
      ∑ i, (K i*T i+S i*A i) := by
  let d := fun i h => blocDeficit (A i) (S i) (n i) (q i h) h
  have heq : (fun h => ∑ i, d i h) = ∑ i, d i := by funext h; simp only [Finset.sum_apply]
  have hi : IntervalIntegrable (fun h => ∑ i, d i h) volume 0 1 := by
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (f := d) (fun i _ => hd i)
  have hb := commonRank_bloc_bound_support hA hc ht hk hs hn hG hq hir hic (hp.add hi)
  change (∫ h in (0:ℝ)..1, ((∑ i, q i h *
      blocValue (A i) (cap i) (T i) (K i) (S i) (n i) h) - u h) + ∑ i, d i h) ≤ _ at hb
  rw [intervalIntegral.integral_add hp hi] at hb
  have hnn : 0 ≤ ∫ h in (0:ℝ)..1, ∑ i, d i h := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_nonneg_of_ae
    filter_upwards [hG] with h hh
    apply Finset.sum_nonneg
    intro i _
    unfold d blocDeficit
    split
    · exact mul_nonneg (hs i) (sub_nonneg.mpr (hq h hh i).2)
    · exact mul_nonneg (neg_nonneg.mpr (hn i)) (hq h hh i).1
  linarith


end
end ResearchNotes.CountervailingPower
