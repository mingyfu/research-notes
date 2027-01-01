import Mathlib.Tactic
import Mathlib.Data.Finset.Max

/-! Finite equal-revenue segmentation (DP Appendix D.2).
Masses are unnormalized. Every segment has constant revenue at its own
positive support and a common original monopoly price remains optimal.
-/
open Finset
namespace ResearchNotes.DistributivePower
noncomputable section

def discreteTail (s : Finset ℝ) (w : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑ x ∈ s, if p ≤ x then w x else 0

def discreteRevenue (s : Finset ℝ) (w : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * discreteTail s w p

theorem discreteTail_at_min (s : Finset ℝ) (w : ℝ → ℝ) (p : ℝ)
    (hp : ∀ x ∈ s, p ≤ x) :
    discreteTail s w p = ∑ x ∈ s, w x := by
  unfold discreteTail
  exact Finset.sum_congr rfl fun x hx => if_pos (hp x hx)

/-- Each positive finite support has a positive mass vector with unit
revenue at every support price. This does not require a minimum spacing. -/
theorem equalRevenue_vector (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ w : ℝ → ℝ, (∀ x ∈ s, 0 < w x) ∧
      (∀ p ∈ s, discreteRevenue s w p = 1) := by
  classical
  induction s using Finset.induction_on_min with
  | h0 => exact ⟨fun _ => 0, by simp, by simp⟩
  | @step a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have ha0 := hs a (mem_insert_self _ _)
    have hs0 : ∀ x ∈ s, 0 < x := fun x hx => hs x (mem_insert_of_mem hx)
    obtain ⟨w,hw,hr⟩ := ih hs0
    let M : ℝ := ∑ x ∈ s, w x
    have hM : M < 1/a := by
      by_cases hn : s.Nonempty
      · let b := s.min' hn
        have hb := s.min'_mem hn
        have hba := ha b hb
        have hbp : 0 < b := hs0 b hb
        have he : discreteTail s w b = M :=
          discreteTail_at_min s w b (fun x hx => s.min'_le x hx)
        have hR := hr b hb
        unfold discreteRevenue at hR
        rw [he] at hR
        have hMb : M = 1/b := (eq_div_iff hbp.ne').2 (by linarith)
        rw [hMb]
        exact one_div_lt_one_div_of_lt ha0 hba
      · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        simp [M,hempty,ha0]
    let v := fun x : ℝ => if x = a then 1/a-M else w x
    have hv : ∀ x ∈ s, v x = w x := fun x hx =>
      if_neg (ne_of_gt (ha x hx))
    refine ⟨v,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa only [v,if_pos rfl] using sub_pos.mpr hM
      · rw [hv x hx]; exact hw x hx
    · intro p hp
      have ht : discreteTail s v p = discreteTail s w p := by
        unfold discreteTail
        apply Finset.sum_congr rfl
        intro x hx
        rw [hv x hx]
      rcases mem_insert.mp hp with hpa | hp
      · subst p
        have htail : discreteTail (insert a s) v a = 1/a := by
          unfold discreteTail
          rw [Finset.sum_insert has, if_pos le_rfl]
          change v a + discreteTail s v a = _
          rw [ht,discreteTail_at_min s w a (fun x hx => (ha x hx).le)]
          simp [v,M]
        unfold discreteRevenue
        rw [htail]
        field_simp
      · have hpa := ha p hp
        unfold discreteRevenue
        unfold discreteTail
        rw [Finset.sum_insert has,if_neg (not_le.mpr hpa),zero_add]
        change p * discreteTail s v p = _
        rw [ht]
        exact hr p hp

/-- A price outside the support can never improve on the best support
price (including the empty-mass case). -/
theorem discreteRevenue_le_support (s : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (p r : ℝ) (_hp : 0 ≤ p) (hr : 0 ≤ r)
    (h : ∀ x ∈ s, discreteRevenue s w x ≤ r) :
    discreteRevenue s w p ≤ r := by
  classical
  let t := s.filter (fun x => p ≤ x)
  by_cases ht : t.Nonempty
  · let a := t.min' ht
    have ha := Finset.mem_filter.mp (t.min'_mem ht)
    have he : discreteTail s w p = discreteTail s w a := by
      unfold discreteTail
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hpx : p ≤ x
      · have hax := t.min'_le x (Finset.mem_filter.mpr ⟨hx,hpx⟩)
        rw [if_pos hpx,if_pos hax]
      · rw [if_neg hpx,if_neg (fun hax => hpx (ha.2.trans hax))]
    have hn : 0 ≤ discreteTail s w a := by
      unfold discreteTail
      apply Finset.sum_nonneg
      intro x hx
      split_ifs
      · exact hw x hx
      · exact le_rfl
    unfold discreteRevenue
    rw [he]
    exact (mul_le_mul_of_nonneg_right ha.2 hn).trans (h a ha.1)
  · have hz : discreteTail s w p = 0 := by
      unfold discreteTail
      apply Finset.sum_eq_zero
      intro x hx
      exact if_neg (fun hpx => ht ⟨x,Finset.mem_filter.mpr ⟨hx,hpx⟩⟩)
    simp [discreteRevenue,hz,hr]

theorem discreteRevenue_sub (s : Finset ℝ) (w v : ℝ → ℝ) (c p : ℝ) :
    discreteRevenue s (fun x => w x-c*v x) p =
      discreteRevenue s w p - c*discreteRevenue s v p := by
  unfold discreteRevenue discreteTail
  have he : (∑ x ∈ s, if p ≤ x then w x-c*v x else 0) =
      ∑ x ∈ s, ((if p ≤ x then w x else 0)-c*(if p ≤ x then v x else 0)) := by
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> ring
  rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem discreteRevenue_filter_pos (s : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (p : ℝ) :
    discreteRevenue (s.filter fun x => 0 < w x) w p = discreteRevenue s w p := by
  classical
  unfold discreteRevenue discreteTail
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs with h1 h2
  · rfl
  · simp
  · have hz : w x = 0 := le_antisymm (le_of_not_gt h1) (hw x hx)
    simp [hz]
  · rfl

/-- A positive equal-revenue submeasure: subtracting the largest feasible
multiple of the unit-revenue vector leaves a nonnegative residual and
removes at least one support point. -/
theorem peel_equalRevenue (s : Finset ℝ) (hne : s.Nonempty)
    (w : ℝ → ℝ) (hs : ∀ x ∈ s, 0 < x) (hw : ∀ x ∈ s, 0 < w x) :
    ∃ v : ℝ → ℝ, ∃ c : ℝ, 0 < c ∧
      (∀ x ∈ s, 0 < v x) ∧ (∀ p ∈ s, discreteRevenue s v p = 1) ∧
      (∀ x ∈ s, 0 ≤ w x-c*v x) ∧
      (∃ x ∈ s, w x-c*v x = 0) := by
  classical
  obtain ⟨v,hv,hr⟩ := equalRevenue_vector s hs
  let u := s.image fun x => w x / v x
  have hu : u.Nonempty := hne.image _
  let c := u.min' hu
  have hc := u.min'_mem hu
  obtain ⟨a,ha,haeq⟩ := Finset.mem_image.mp hc
  refine ⟨v,c,?_,hv,hr,?_,a,ha,?_⟩
  · change 0 < u.min' hu
    rw [← haeq]
    exact div_pos (hw a ha) (hv a ha)
  · intro x hx
    have hle := u.min'_le (w x/v x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    exact sub_nonneg.mpr ((le_div_iff₀ (hv x hx)).mp hle)
  · change w a - u.min' hu * v a = 0
    rw [← haeq]
    field_simp [ne_of_gt (hv a ha)]
    ring

/-- A submarket with a nonempty support, positive weights, and a
constant monopoly revenue attained at every support price. -/
structure ERSegment where
  support : Finset ℝ
  mass : ℝ → ℝ
  revenue : ℝ

def ERSegment.weight (g : ERSegment) (x : ℝ) : ℝ :=
  if x ∈ g.support then g.mass x else 0

def ERSegment.Valid (g : ERSegment) (s : Finset ℝ) : Prop :=
  g.support.Nonempty ∧ g.support ⊆ s ∧ 0 < g.revenue ∧
    (∀ x ∈ g.support, 0 < g.mass x) ∧
    (∀ x ∈ g.support, discreteRevenue g.support g.mass x = g.revenue)

theorem discreteRevenue_nonneg (s : Finset ℝ) (w : ℝ → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ x ∈ s, 0 ≤ w x) :
    0 ≤ discreteRevenue s w p := by
  unfold discreteRevenue discreteTail
  apply mul_nonneg hp
  apply Finset.sum_nonneg
  intro x hx
  split_ifs
  · exact hw x hx
  · exact le_rfl

theorem discreteRevenue_scale (s : Finset ℝ) (w : ℝ → ℝ) (c p : ℝ) :
    discreteRevenue s (fun x => c*w x) p = c*discreteRevenue s w p := by
  unfold discreteRevenue discreteTail
  have he : (∑ x ∈ s, if p ≤ x then c*w x else 0) =
      ∑ x ∈ s, c*(if p ≤ x then w x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> ring
  rw [he, ← Finset.mul_sum]
  ring

/-- Appendix D.2, the full finite decomposition: the original mass is
exactly the sum of positive equal-revenue markets and their monopoly
revenues add to the original optimum. No price-grid restriction is
imposed: the optimum is over all nonnegative real prices. -/
theorem finite_equalRevenue_split (s : Finset ℝ) (w : ℝ → ℝ)
    (hs : ∀ x ∈ s, 0 < x) (hw : ∀ x ∈ s, 0 < w x)
    (r : ℝ) (hbound : ∀ p ≥ 0, discreteRevenue s w p ≤ r)
    (hattain : ∃ p ≥ 0, discreteRevenue s w p = r) :
    ∃ gs : List ERSegment, (∀ g ∈ gs, g.Valid s) ∧
      (∀ x ∈ s, (gs.map fun g => g.weight x).sum = w x) ∧
      (gs.map ERSegment.revenue).sum = r ∧ gs.length ≤ s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing w r with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨v,c,hc,hv,hvRev,hres,⟨a,ha,ha0⟩⟩ :=
        peel_equalRevenue s hne w hs hw
      let u : ℝ → ℝ := fun x => w x-c*v x
      let t := s.filter fun x => 0 < u x
      have ht : t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.filter_subset _ _,?_⟩
        intro he
        have hh : a ∈ t := he ▸ ha
        have hp := (Finset.mem_filter.mp hh).2
        change 0 < w a-c*v a at hp
        linarith
      have htSub : t ⊆ s := ht.subset
      have htpos : ∀ x ∈ t, 0 < u x := fun x hx => (Finset.mem_filter.mp hx).2
      have htnonneg : ∀ x ∈ s, 0 ≤ u x := hres
      have hre (p : ℝ) : discreteRevenue t u p =
          discreteRevenue s w p - c*discreteRevenue s v p := by
        rw [discreteRevenue_filter_pos s u htnonneg,discreteRevenue_sub]
      have hrc0 : 0 ≤ r-c := by
        obtain ⟨a,ha⟩ := hne
        have h := discreteRevenue_nonneg t u a (hs a ha).le (fun x hx => (htpos x hx).le)
        rw [hre,hvRev a ha,mul_one] at h
        linarith [hbound a (hs a ha).le]
      have htb : ∀ p ≥ 0, discreteRevenue t u p ≤ r-c := by
        intro p hp
        apply discreteRevenue_le_support t u (fun x hx => (htpos x hx).le) p (r-c) hp hrc0
        intro x hx
        rw [hre,hvRev x (htSub hx),mul_one]
        linarith [hbound x (hs x (htSub hx)).le]
      obtain ⟨p,hp,hpr⟩ := hattain
      have hvt : discreteRevenue s v p ≤ 1 :=
        discreteRevenue_le_support s v (fun x hx => (hv x hx).le) p 1 hp (by norm_num)
          (fun x hx => (hvRev x hx).le)
      have htatt : discreteRevenue t u p = r-c := by
        apply le_antisymm (htb p hp)
        rw [hre,hpr]
        nlinarith [mul_le_mul_of_nonneg_left hvt hc.le]
      obtain ⟨gs,hgs,hweights,hrev,hlen⟩ := ih t ht u (fun x hx => hs x (htSub hx)) htpos
        (r-c) htb ⟨p,hp,htatt⟩
      let g : ERSegment := ⟨s,fun x => c*v x,c⟩
      refine ⟨g::gs,?_,?_,?_,?_⟩
      · intro h hh
        rcases List.mem_cons.mp hh with rfl | hh
        · refine ⟨hne,Finset.Subset.refl _,hc,fun x hx => mul_pos hc (hv x hx),?_⟩
          intro x hx
          change discreteRevenue s (fun x => c*v x) x = c
          rw [discreteRevenue_scale,hvRev x hx,mul_one]
        · obtain ⟨hn,hsub,hr,hpos,hconst⟩ := hgs h hh
          exact ⟨hn,hsub.trans htSub,hr,hpos,hconst⟩
      · intro x hx
        have hg : g.weight x = c*v x := if_pos hx
        simp only [List.map_cons,List.sum_cons,hg]
        by_cases hxt : x ∈ t
        · rw [hweights x hxt]
          change c*v x+(w x-c*v x) = w x
          ring
        · have hz : u x = 0 := by
            have hn : ¬ 0 < u x := fun h => hxt (Finset.mem_filter.mpr ⟨hx,h⟩)
            exact le_antisymm (le_of_not_gt hn) (htnonneg x hx)
          have hsum : (gs.map fun g => g.weight x).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hy
            exact if_neg (fun hmem => hxt ((hgs h hh).2.1 hmem))
          rw [hsum,add_zero]
          change w x-c*v x = 0 at hz
          linarith
      · simp only [List.map_cons,List.sum_cons,hrev]
        change c + (r-c) = r
        ring
      · simp only [List.length_cons]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hlen (Finset.card_lt_card ht))
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨p,hp,hpr⟩ := hattain
      have hr0 : r = 0 := by simpa [hempty,discreteRevenue,discreteTail] using hpr.symm
      refine ⟨[],by simp,?_,by simp [hr0],by simp⟩
      simp [hempty]

/-- A best price always exists for the finite positive support, so the
decomposition requires no external attainment assumption. -/
theorem finite_equalRevenue_split_exists (s : Finset ℝ) (w : ℝ → ℝ)
    (hs : ∀ x ∈ s, 0 < x) (hw : ∀ x ∈ s, 0 < w x) :
    ∃ r : ℝ, (∀ q ≥ 0, discreteRevenue s w q ≤ r) ∧
      (∃ q ≥ 0, discreteRevenue s w q = r) ∧
      ∃ gs : List ERSegment, (∀ g ∈ gs, g.Valid s) ∧
        (∀ x ∈ s, (gs.map fun g => g.weight x).sum = w x) ∧
        (gs.map ERSegment.revenue).sum = r ∧ gs.length ≤ s.card := by
  classical
  by_cases hn : s.Nonempty
  · let t := s.image (discreteRevenue s w)
    have ht := hn.image (discreteRevenue s w)
    let r := t.max' ht
    obtain ⟨p,hp,hpr⟩ := Finset.mem_image.mp (t.max'_mem ht)
    have hp0 := (hs p hp).le
    have hr0 : 0 ≤ r := by
      change 0 ≤ t.max' ht
      rw [← hpr]
      exact discreteRevenue_nonneg s w p hp0 (fun x hx => (hw x hx).le)
    have hb (q : ℝ) (hq : 0 ≤ q) : discreteRevenue s w q ≤ r :=
      discreteRevenue_le_support s w (fun x hx => (hw x hx).le) q r hq hr0
        (fun x hx => t.le_max' _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    exact ⟨r,hb,⟨p,hp0,hpr⟩,finite_equalRevenue_split s w hs hw r hb ⟨p,hp0,hpr⟩⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hb : ∀ q ≥ 0, discreteRevenue s w q ≤ 0 := by simp [he,discreteRevenue,discreteTail]
    have ha : ∃ q ≥ 0, discreteRevenue s w q = 0 := ⟨0,le_rfl,by simp [discreteRevenue]⟩
    exact ⟨0,hb,ha,finite_equalRevenue_split s w hs hw 0 hb ha⟩

/-- The weighted minimum of every segment is precisely its revenue,
and every quote outside its own support is no more profitable. -/
theorem ERSegment.minimum_full_trade (g : ERSegment) (s : Finset ℝ)
    (_hs : ∀ x ∈ s, 0 < x) (hg : g.Valid s) :
    let p := g.support.min' hg.1
    p * (∑ x ∈ g.support, g.mass x) = g.revenue ∧
    (∀ q ≥ 0, discreteRevenue g.support g.mass q ≤ g.revenue) := by
  dsimp
  constructor
  · have h := hg.2.2.2.2 _ (g.support.min'_mem hg.1)
    unfold discreteRevenue at h
    rwa [discreteTail_at_min _ _ _ (fun x hx => g.support.min'_le x hx)] at h
  · intro q hq
    exact discreteRevenue_le_support _ _ (fun x hx => (hg.2.2.2.1 x hx).le) q g.revenue
      hq hg.2.2.1.le (fun x hx => (hg.2.2.2.2 x hx).le)

/-- Removing the zero-valuation atom has no effect on any nonnegative
posted-price revenue. It may be assigned a separate free market. -/
theorem discreteRevenue_remove_zero (s : Finset ℝ) (w : ℝ → ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (p : ℝ) (hp : 0 ≤ p) :
    discreteRevenue (s.filter fun x => 0 < x) w p = discreteRevenue s w p := by
  classical
  rcases eq_or_lt_of_le hp with rfl | hp
  · simp [discreteRevenue]
  unfold discreteRevenue discreteTail
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hpx : p ≤ x
  · simp [if_pos (hp.trans_le hpx),hpx]
  · simp [hpx]

/-- Send a market label with probability equal to its share of the
mass at each valuation. The finite split is a feasible randomized
labeling rule at the original positive support. -/
theorem equalRevenue_label_weights (s : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ s, 0 < w x) (gs : List ERSegment)
    (hvalid : ∀ g ∈ gs, g.Valid s)
    (hsum : ∀ x ∈ s, (gs.map fun g => g.weight x).sum = w x) :
    (∀ x ∈ s, (gs.map fun g => g.weight x / w x).sum = 1) ∧
      (∀ x ∈ s, ∀ g ∈ gs, 0 ≤ g.weight x / w x) := by
  have hscale (xs : List ERSegment) (x : ℝ) :
      (xs.map fun g => g.weight x / w x).sum =
        (xs.map fun g => g.weight x).sum / w x := by
    induction xs with
    | nil => simp
    | cons g xs ih => simp only [List.map_cons,List.sum_cons,ih,add_div]
  constructor
  · intro x hx
    rw [hscale,hsum x hx,div_self (hw x hx).ne']
  · intro x hx g hg
    apply div_nonneg _ (hw x hx).le
    unfold ERSegment.weight
    split_ifs with h
    · exact ((hvalid g hg).2.2.2.1 x h).le
    · exact le_rfl

/-- The normalized tail of a segment is its minimum support price
divided by the target support price (equation 17). -/
theorem ERSegment.normalized_tail (g : ERSegment) (s : Finset ℝ)
    (hs : ∀ x ∈ s, 0 < x) (hg : g.Valid s)
    (p : ℝ) (hp : p ∈ g.support) :
    discreteTail g.support g.mass p / (∑ x ∈ g.support, g.mass x) =
      g.support.min' hg.1 / p := by
  have hmass : 0 < ∑ x ∈ g.support, g.mass x := by
    obtain ⟨a,ha⟩ := hg.1
    exact Finset.sum_pos' (fun x hx => ((hg.2.2.2.1 x hx)).le)
      ⟨a,ha,hg.2.2.2.1 a ha⟩
  have hp0 : 0 < p := hs p (hg.2.1 hp)
  have h1 := (g.minimum_full_trade s hs hg).1
  have h2 := hg.2.2.2.2 p hp
  unfold discreteRevenue at h2
  apply (div_eq_div_iff hmass.ne' hp0.ne').2
  nlinarith only [h1,h2]

end
end ResearchNotes.DistributivePower
