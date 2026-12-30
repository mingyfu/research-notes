import ResearchNotes.ThreeMessageEquilibrium

/-!
# Necessary conditions on every exact finite-support seven-cell equilibrium

The comparison of rows in Appendix A.3 does not assume that the two-price
witness is played. The quote support is arbitrary finite, and deviations
remain unrestricted real prices.
-/
open scoped BigOperators Topology
open Finset Set
open ResearchNotes.FiniteEquilibrium

namespace ResearchNotes.DistributivePower
noncomputable section
set_option maxHeartbeats 1200000

/-- All the inequalities used in the uniform reduced-game proof, with
an explicit lower bound T on the anchor row's price times acceptance. -/
structure SevenParameters where
  a : ℝ
  m : ℝ
  u : ℝ
  t : ℝ
  e : ℝ
  j : ℝ
  p : ℝ
  b : ℝ
  v : ℝ
  T : ℝ
  ha : 0 < a
  hm : 0 < m
  hu : 0 < u
  ht : 0 < t
  he : 0 < e
  hj : 0 < j
  hp : 0 < p
  hpT : p < T
  hTb : T ≤ b
  hbv : b < v
  hbig : b < p*(1+j)
  hanchor : v*(u+e) ≤ (b-T)*t
  hseparate : (m+u)*(v-T) < a*(T-p)
  hfrequency : e*(v-T) < j*u*(T-p)

namespace SevenParameters
variable (K : SevenParameters)
def game : Game (Fin 3) (Fin 3) :=
  sevenGame K.a K.m K.u K.t K.e K.j K.p K.b K.v
    K.ha.le K.hm.le K.hu.le K.ht.le K.he.le K.hj.le

private def lo : Fin 3 → ℝ := ![K.p,K.b,K.p]
private def hi : Fin 3 → ℝ := ![K.v,K.b,K.v]

variable {K}
private theorem row_pos (i : Fin 3) : 0 < K.game.rowMass i := by
  fin_cases i <;> simp [game,Game.rowMass,sevenGame,sevenMass,Fin.sum_univ_three]
  · exact K.ha
  · exact add_pos (add_pos K.hm K.hu) (mul_pos K.hj K.hu)
  · exact add_pos (add_pos K.hu K.ht) K.he

private theorem col_pos (k : Fin 3) : 0 < K.game.columnMass k := by
  fin_cases k <;> simp [game,Game.columnMass,sevenGame,sevenMass,Fin.sum_univ_three]
  · exact add_pos (add_pos K.ha K.hm) K.hu
  · exact add_pos K.hu K.ht
  · exact add_pos (mul_pos K.hj K.hu) K.he

private theorem cell_bounds (i k : Fin 3) (h : 0 < K.game.mass i k) :
    K.game.value i k ∈ Set.Icc (K.lo k) (K.hi k) := by
  have hpv : K.p ≤ K.v := K.hpT.le.trans (K.hTb.trans K.hbv.le)
  have hpb : K.p ≤ K.b := K.hpT.le.trans K.hTb
  fin_cases i <;> fin_cases k <;>
    simp_all [game,sevenGame,sevenMass,cellMean,lo,hi,hpv,hpb,K.hbv.le]

variable {P : Finset ℝ} {σ : Fin 3 → ℝ → ℝ} {d h : Fin 3 → ℝ → ℝ}
variable (E : K.game.Exact P σ d h)
include E
private theorem used_mem {i : Fin 3} {s : ℝ} (hs : 0 < σ i s) : s ∈ P := by
  by_contra hn
  rw [E.law_support i s hn] at hs
  exact (lt_irrefl _ hs)

private theorem used_nonneg {i : Fin 3} {s : ℝ} (hs : 0 < σ i s) : 0 ≤ s :=
  E.prices s (used_mem E hs)

private theorem has_use (i : Fin 3) : ∃ s ∈ P, 0 < σ i s := by
  by_contra! hn
  have hzero (s : ℝ) (hs : s ∈ P) : σ i s = 0 :=
    le_antisymm (hn s hs) (E.law_nonneg i s)
  have hz : ∑ s ∈ P, σ i s = 0 := Finset.sum_eq_zero hzero
  linarith [E.law_sum i]

private theorem all_XJ_le {s : ℝ} (hs : 0 ≤ s) (k : Fin 3) : s*d k s ≤ K.v := by
  have hV : h k s ≤ K.v := by
    have hb := E.no_signaling k s (K.lo k) (K.hi k) (col_pos k) hs
      (fun i hi => cell_bounds i k hi)
    fin_cases k <;> simp [hi] at hb
    · exact hb.2
    · exact hb.2.trans K.hbv.le
    · exact hb.2
  by_cases hv : s ≤ K.v
  · calc
      s*d k s ≤ s*1 := mul_le_mul_of_nonneg_left (E.accept_range k s).2 hs
      _ ≤ K.v := by simpa
  · rw [E.reject_of_lt (col_pos k) hs (hV.trans_lt (lt_of_not_ge hv)),mul_zero]
    exact K.hp.le.trans (K.hpT.le.trans (K.hTb.trans K.hbv.le))

private theorem A_belief {s : ℝ} (hs : 0 ≤ s) : h 1 s = K.b := by
  have hb := E.no_signaling 1 s (K.lo 1) (K.hi 1) (col_pos 1) hs
    (fun i hi => cell_bounds i 1 hi)
  simpa [lo,hi] using hb

private theorem A_le {s : ℝ} (hs : 0 ≤ s) : s*d 1 s ≤ K.b := by
  by_cases hb : s ≤ K.b
  · calc
      s*d 1 s ≤ s*1 := mul_le_mul_of_nonneg_left (E.accept_range 1 s).2 hs
      _ ≤ K.b := by simpa
  · have hh := A_belief E hs
    rw [E.reject_of_lt (col_pos 1) hs (hh.symm ▸ lt_of_not_ge hb),mul_zero]
    exact K.hp.le.trans (K.hpT.le.trans K.hTb)

omit E in
private theorem revL (s : ℝ) : K.game.revenue d 0 s = K.a*(s*d 0 s) := by
  simp [game,Game.revenue,sevenGame,sevenMass,Fin.sum_univ_three]
  ring
omit E in
private theorem revM (s : ℝ) :
    K.game.revenue d 1 s =
      K.m*(s*d 0 s)+K.u*(s*d 1 s)+K.j*K.u*(s*d 2 s) := by
  simp [game,Game.revenue,sevenGame,sevenMass,Fin.sum_univ_three]
  ring
omit E in
private theorem revG (s : ℝ) :
    K.game.revenue d 2 s =
      K.u*(s*d 0 s)+K.t*(s*d 1 s)+K.e*(s*d 2 s) := by
  simp [game,Game.revenue,sevenGame,sevenMass,Fin.sum_univ_three]
  ring

private theorem safeL : K.p*K.a ≤ K.game.realized P σ d 0 := by
  have hh := E.weak_cutoff_le (i := 0) K.lo K.hi K.hp
    (fun i k hi => cell_bounds i k hi)
  simpa [Game.cutoffMass,game,sevenGame,sevenMass,lo,Fin.sum_univ_three,
    K.hpT.le.trans K.hTb] using hh

private theorem safeM : K.p*(K.m+(1+K.j)*K.u) ≤ K.game.realized P σ d 1 := by
  have hh := E.weak_cutoff_le (i := 1) K.lo K.hi K.hp
    (fun i k hi => cell_bounds i k hi)
  simp [Game.cutoffMass,game,sevenGame,sevenMass,lo,Fin.sum_univ_three,
    K.hpT.le.trans K.hTb] at hh
  convert hh using 1 <;> ring
private theorem safeG : K.b*K.t ≤ K.game.realized P σ d 2 := by
  have hb : 0 < K.b := K.hp.trans (K.hpT.trans_le K.hTb)
  have hpb : K.p < K.b := K.hpT.trans_le K.hTb
  have hh := E.weak_cutoff_le (i := 2) K.lo K.hi hb
    (fun i k hi => cell_bounds i k hi)
  simpa [Game.cutoffMass,game,sevenGame,sevenMass,lo,Fin.sum_univ_three,
    not_le_of_gt hpb] using hh

/-- The anchor row can only use prices in [T,b], with its payment
from column A at least T, regardless of the equilibrium support. -/
theorem G_localized {s : ℝ} (hs : 0 < σ 2 s) :
    K.T ≤ s ∧ s ≤ K.b ∧ K.T ≤ s*d 1 s := by
  have hs0 := used_nonneg E hs
  have hopt := E.quote_optimal (row_pos 2) hs
  have hsecure := safeG E
  rw [← hopt,revG] at hsecure
  have hx := mul_le_mul_of_nonneg_left (all_XJ_le E hs0 0) K.hu.le
  have hj := mul_le_mul_of_nonneg_left (all_XJ_le E hs0 2) K.he.le
  have hT : K.T ≤ s*d 1 s := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn K.ht
    nlinarith only [hsecure,hx,hj,hh,K.hanchor]
  have hTpos : 0 < K.T := K.hp.trans K.hpT
  have hsle : s*d 1 s ≤ s := by
    simpa using mul_le_mul_of_nonneg_left (E.accept_range 1 s).2 hs0
  have hsb : s ≤ K.b := by
    by_contra! hn
    have hr := E.reject_of_lt (col_pos 1) hs0 ((A_belief E hs0).trans_lt hn)
    rw [hr,mul_zero] at hT
    exact (not_le_of_gt hTpos) hT
  exact ⟨hT.trans hsle,hsb,hT⟩

omit E in
private def qL : ℝ := K.game.realized P σ d 0 / K.a

private theorem qL_ge : K.p ≤ qL (K:=K) (P:=P) (σ:=σ) (d:=d) :=
  (le_div_iff₀ K.ha).2 (safeL E)

private theorem X_le_q {s : ℝ} (hs : 0 ≤ s) :
    s*d 0 s ≤ qL (K:=K) (P:=P) (σ:=σ) (d:=d) := by
  have hh := E.seller 0 s (row_pos 0) hs
  rw [revL] at hh
  exact (le_div_iff₀ K.ha).2 (by linarith [mul_comm K.a (s*d 0 s)])

private theorem X_eq_q {s : ℝ} (hs : 0 < σ 0 s) :
    s*d 0 s = qL (K:=K) (P:=P) (σ:=σ) (d:=d) := by
  have hh := E.quote_optimal (row_pos 0) hs
  rw [revL] at hh
  exact (eq_div_iff K.ha.ne').2 (by linarith [mul_comm K.a (s*d 0 s)])

private theorem J_only_M_reject {s : ℝ} (hs : K.p < s)
    (hm : 0 < σ 1 s) (hg : σ 2 s = 0) : d 2 s = 0 := by
  have hjoint : 0 < K.game.joint σ 2 s := by
    simpa [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three,hg] using
      mul_pos (mul_pos K.hj K.hu) hm
  have hb := E.bayes 2 s hjoint
  simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three,hg] at hb
  have hc : h 2 s = K.p := by simpa [K.hj.ne',K.hu.ne',hm.ne'] using hb
  exact E.reject_of_lt (col_pos 2) (K.hp.le.trans hs.le) (hc.trans_lt hs)

/-- The moment constraint forbids every L quote from being high.
It uses the entire strategy law, not a selected equilibrium. -/
private theorem not_all_L_high :
    ¬ (∀ s, 0 < σ 0 s → K.T ≤ s) := by
  intro HH
  have hineq (s : ℝ) :
      K.a*σ 0 s*(K.T-K.p) ≤ (K.m*σ 1 s+K.u*σ 2 s)*(K.v-K.T) := by
    by_cases huse : 0 < σ 0 s
    · have hsT := HH s huse
      have hs0 := used_nonneg E huse
      have hX := (qL_ge E).trans (X_eq_q E huse).ge
      have hpos : 0 < s*d 0 s := K.hp.trans_le hX
      have haccept : 0 < d 0 s := by
        by_contra! hn
        exact (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos hs0 hn)
      have hv : s ≤ h 0 s := by
        by_contra! hn
        rw [E.reject_of_lt (col_pos 0) hs0 hn] at haccept
        exact (lt_irrefl _ haccept)
      have hjoint : 0 < K.game.joint σ 0 s := by
        simp [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three]
        exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos K.ha huse)
          (mul_nonneg K.hm.le (E.law_nonneg 1 s))) (mul_nonneg K.hu.le (E.law_nonneg 2 s))
      have hb := E.bayes 0 s hjoint
      have hh := mul_le_mul_of_nonneg_left (hsT.trans hv) hjoint.le
      rw [hb] at hh
      simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hh
      nlinarith only [hh]
    · have hz : σ 0 s = 0 := le_antisymm (le_of_not_gt huse) (E.law_nonneg 0 s)
      rw [hz,mul_zero,zero_mul]
      exact mul_nonneg (add_nonneg (mul_nonneg K.hm.le (E.law_nonneg 1 s))
        (mul_nonneg K.hu.le (E.law_nonneg 2 s))) (sub_nonneg.mpr (K.hTb.trans K.hbv.le))
  have hs := Finset.sum_le_sum (fun s (_ : s ∈ P) => hineq s)
  simp only [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,E.law_sum,mul_one] at hs
  exact (not_le_of_gt K.hseparate) hs

private theorem qL_lt_T : qL (K:=K) (P:=P) (σ:=σ) (d:=d) < K.T := by
  by_contra! hn
  apply not_all_L_high E
  intro s hs
  have hh := X_eq_q E hs
  have hsd : s*d 0 s ≤ s := by
    simpa using mul_le_mul_of_nonneg_left (E.accept_range 0 s).2 (used_nonneg E hs)
  exact hn.trans (hh ▸ hsd)

private theorem G_implies_L {s : ℝ} (hs : 0 < σ 2 s) : 0 < σ 0 s := by
  have hloc := G_localized E hs
  have hs0 := used_nonneg E hs
  have hx := X_le_q E hs0
  have hq := qL_lt_T E
  have hac : d 0 s < 1 := by
    by_contra! hn
    have hd := le_antisymm (E.accept_range 0 s).2 hn
    rw [hd,mul_one] at hx
    exact (not_le_of_gt hq) (hloc.1.trans hx)
  have hv : h 0 s ≤ s := by
    by_contra! hn
    rw [E.accept_of_lt (col_pos 0) hs0 hn] at hac
    exact (lt_irrefl _ hac)
  by_contra! hn
  have hzero : σ 0 s = 0 := le_antisymm hn (E.law_nonneg 0 s)
  have hjoint : 0 < K.game.joint σ 0 s := by
    simp [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three,hzero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg K.hm.le (E.law_nonneg 1 s)) (mul_pos K.hu hs)
  have hb := E.bayes 0 s hjoint
  have hmul := mul_le_mul_of_nonneg_left hv hjoint.le
  rw [hb] at hmul
  have hbad : K.game.joint σ 0 s * K.v = K.game.moment σ 0 s := by
    simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three,hzero]
    ring
  rw [← hbad] at hmul
  have hh := le_of_mul_le_mul_left hmul hjoint
  exact (not_le_of_gt K.hbv) (hh.trans hloc.2.1)

private theorem M_deviation :
    K.m*qL (K:=K) (P:=P) (σ:=σ) (d:=d)+K.u*K.T ≤ K.game.realized P σ d 1 := by
  obtain ⟨s,_,hg⟩ := has_use E 2
  have hs0 := used_nonneg E hg
  have hX := X_eq_q E (G_implies_L E hg)
  have hA := (G_localized E hg).2.2
  have hn := mul_nonneg (mul_nonneg K.hj.le K.hu.le)
    (mul_nonneg hs0 (E.accept_range 2 s).1)
  have hs := E.seller 1 s (row_pos 1) hs0
  rw [revM,hX] at hs
  nlinarith only [hs,hn,mul_le_mul_of_nonneg_left hA K.hu.le]

private theorem M_no_intermediate {s : ℝ} (hp : K.p < s) (hT : s < K.T) :
    σ 1 s = 0 := by
  by_contra hn
  have hm : 0 < σ 1 s := lt_of_le_of_ne (E.law_nonneg 1 s) (Ne.symm hn)
  have hg : σ 2 s = 0 := by
    apply le_antisymm _ (E.law_nonneg 2 s)
    by_contra! hbad
    exact (not_le_of_gt hT) (G_localized E hbad).1
  have hJ := J_only_M_reject E hp hm hg
  have hs0 := used_nonneg E hm
  have hA : s*d 1 s ≤ s := by
    simpa using mul_le_mul_of_nonneg_left (E.accept_range 1 s).2 hs0
  have hopt := E.quote_optimal (row_pos 1) hm
  rw [revM,hJ,mul_zero,mul_zero,add_zero] at hopt
  have hdev := M_deviation E
  have hX := mul_le_mul_of_nonneg_left (X_le_q E hs0) K.hm.le
  have hAs := mul_lt_mul_of_pos_left (hA.trans_lt hT) K.hu
  linarith

/-- Revenue from the large column is exactly p in every exact finite
support equilibrium. This is not a property assumed of the witness. -/
theorem X_max_eq_p : qL (K:=K) (P:=P) (σ:=σ) (d:=d) = K.p := by
  apply le_antisymm _ (qL_ge E)
  by_contra! hn
  apply not_all_L_high E
  intro s hs
  by_contra! hT
  have hX := X_eq_q E hs
  have hs0 := used_nonneg E hs
  have hxs : s*d 0 s ≤ s := by
    simpa using mul_le_mul_of_nonneg_left (E.accept_range 0 s).2 hs0
  have hp : K.p < s := hn.trans_le (hX ▸ hxs)
  have hm := M_no_intermediate E hp hT
  have hg : σ 2 s = 0 := by
    apply le_antisymm _ (E.law_nonneg 2 s)
    by_contra! hbad
    exact (not_le_of_gt hT) (G_localized E hbad).1
  have hjoint : 0 < K.game.joint σ 0 s := by
    simpa [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three,hm,hg] using mul_pos K.ha hs
  have hb := E.bayes 0 s hjoint
  simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three,hm,hg] at hb
  have heq : h 0 s = K.p := by simpa [K.ha.ne',hs.ne'] using hb
  have hreject := E.reject_of_lt (col_pos 0) hs0 (heq.trans_lt hp)
  rw [hreject,mul_zero] at hX
  rw [← hX] at hn
  exact (not_lt_of_ge K.hp.le) hn

private theorem M_price_ge_p {s : ℝ} (hs : 0 < σ 1 s) : K.p ≤ s := by
  have hs0 := used_nonneg E hs
  have hopt := E.quote_optimal (row_pos 1) hs
  have hsec := safeM E
  rw [← hopt,revM] at hsec
  have hsq (k : Fin 3) : s*d k s ≤ s := by
    simpa using mul_le_mul_of_nonneg_left (E.accept_range k s).2 hs0
  by_contra! hn
  have h1 := mul_lt_mul_of_pos_left ((hsq 0).trans_lt hn) K.hm
  have h2 := mul_lt_mul_of_pos_left ((hsq 1).trans_lt hn) K.hu
  have h3 := mul_lt_mul_of_pos_left ((hsq 2).trans_lt hn) (mul_pos K.hj K.hu)
  nlinarith only [hsec,h1,h2,h3]

private theorem X_le_p {s : ℝ} (hs : 0 ≤ s) : s*d 0 s ≤ K.p := by
  have hh := X_le_q E hs
  rwa [X_max_eq_p E] at hh

private theorem M_high_J_positive {s : ℝ} (hp : K.p < s) (hm : 0 < σ 1 s) :
    0 < d 2 s := by
  by_contra! hn
  have hz : d 2 s = 0 := le_antisymm hn (E.accept_range 2 s).1
  have hs0 := used_nonneg E hm
  have hsec := safeM E
  rw [← E.quote_optimal (row_pos 1) hm,revM,hz,mul_zero,mul_zero,add_zero] at hsec
  have h1 := mul_le_mul_of_nonneg_left (X_le_p E hs0) K.hm.le
  have h2 := mul_le_mul_of_nonneg_left (A_le E hs0) K.hu.le
  have h3 := mul_lt_mul_of_pos_right K.hbig K.hu
  nlinarith only [hsec,h1,h2,h3]

private theorem M_high_G {s : ℝ} (hp : K.p < s) (hm : 0 < σ 1 s) : 0 < σ 2 s := by
  by_contra! hn
  have hz : σ 2 s = 0 := le_antisymm hn (E.law_nonneg 2 s)
  have hh := M_high_J_positive E hp hm
  rw [J_only_M_reject E hp hm hz] at hh
  exact (lt_irrefl _ hh)

private theorem J_bayes_ineq {s : ℝ} (hp : K.p < s) (hm : 0 < σ 1 s) :
    K.j*K.u*σ 1 s*(s-K.p) ≤ K.e*σ 2 s*(K.v-s) := by
  have hs0 := used_nonneg E hm
  have hjoint : 0 < K.game.joint σ 2 s := by
    simp [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos K.hj K.hu) hm)
      (mul_nonneg K.he.le (E.law_nonneg 2 s))
  have hac := M_high_J_positive E hp hm
  have hh : s ≤ h 2 s := by
    by_contra! hn
    rw [E.reject_of_lt (col_pos 2) hs0 hn] at hac
    exact (lt_irrefl _ hac)
  have hb := E.bayes 2 s hjoint
  have hi := mul_le_mul_of_nonneg_left hh hjoint.le
  rw [hb] at hi
  simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hi
  nlinarith only [hi]

omit E in
/-- Total probability that M prices strictly above p. -/
def highProbability : ℝ := ∑ s ∈ P, if K.p < s then σ 1 s else 0

/-- The upper frequency bound is uniform across every finite quote support. -/
theorem high_frequency_upper :
    K.j*K.u*(K.T-K.p)*highProbability (K:=K) (P:=P) (σ:=σ) ≤ K.e*(K.v-K.T) := by
  have hi (s : ℝ) :
      K.j*K.u*(K.T-K.p)*(if K.p < s then σ 1 s else 0) ≤
        K.e*(K.v-K.T)*σ 2 s := by
    have hright : 0 ≤ K.e*(K.v-K.T)*σ 2 s :=
      mul_nonneg (mul_nonneg K.he.le (sub_nonneg.mpr (K.hTb.trans K.hbv.le)))
        (E.law_nonneg 2 s)
    by_cases hp : K.p < s
    · simp only [if_pos hp]
      by_cases hm : 0 < σ 1 s
      · have hT := (G_localized E (M_high_G E hp hm)).1
        have hleft := mul_le_mul_of_nonneg_left (sub_le_sub_right hT K.p)
          (mul_nonneg (mul_nonneg K.hj.le K.hu.le) hm.le)
        have hright' := mul_le_mul_of_nonneg_left (sub_le_sub_left hT K.v)
          (mul_nonneg K.he.le (E.law_nonneg 2 s))
        nlinarith only [hleft,hright',J_bayes_ineq E hp hm]
      · have hz := le_antisymm (le_of_not_gt hm) (E.law_nonneg 1 s)
        rw [hz,mul_zero]
        exact hright
    · rw [if_neg hp,mul_zero]
      exact hright
  have hh := Finset.sum_le_sum (fun s (_ : s ∈ P) => hi s)
  simpa only [← Finset.mul_sum,highProbability,E.law_sum,mul_one] using hh

theorem high_frequency_lt_one :
    highProbability (K:=K) (P:=P) (σ:=σ) < 1 := by
  have hc : 0 < K.j*K.u*(K.T-K.p) :=
    mul_pos (mul_pos K.hj K.hu) (sub_pos.mpr K.hpT)
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn hc.le
  nlinarith only [hh,high_frequency_upper E,K.hfrequency]

private theorem M_uses_p : 0 < σ 1 K.p := by
  by_contra! hn
  have hh : highProbability (K:=K) (P:=P) (σ:=σ) = 1 := by
    unfold highProbability
    rw [← E.law_sum 1]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : K.p < s
    · simp [hs]
    · have hz : σ 1 s = 0 := by
        apply le_antisymm _ (E.law_nonneg 1 s)
        by_contra! hm
        have heq : s = K.p := le_antisymm (le_of_not_gt hs) (M_price_ge_p E hm)
        rw [heq] at hm
        exact (not_lt_of_ge hn) hm
      simp [hs,hz]
  linarith [high_frequency_lt_one E]

/-- The main row uses the low quote and earns exactly its secure payoff. -/
theorem M_realized_eq : K.game.realized P σ d 1 = K.p*(K.m+(1+K.j)*K.u) := by
  have hopt := E.quote_optimal (row_pos 1) (M_uses_p E)
  rw [revM] at hopt
  have hsq (k : Fin 3) : K.p*d k K.p ≤ K.p := by
    simpa using mul_le_mul_of_nonneg_left (E.accept_range k K.p).2 K.hp.le
  have ha := mul_le_mul_of_nonneg_left (hsq 0) K.hm.le
  have hb := mul_le_mul_of_nonneg_left (hsq 1) K.hu.le
  have hc := mul_le_mul_of_nonneg_left (hsq 2) (mul_nonneg K.hj.le K.hu.le)
  nlinarith only [hopt,ha,hb,hc,safeM E]

private theorem G_X_eq_p {s : ℝ} (hg : 0 < σ 2 s) : s*d 0 s = K.p :=
  (X_eq_q E (G_implies_L E hg)).trans (X_max_eq_p E)

private theorem G_J_lt_one {s : ℝ} (hg : 0 < σ 2 s) : d 2 s < 1 := by
  have hs0 := used_nonneg E hg
  by_contra! hn
  have hz : d 2 s = 1 := le_antisymm (E.accept_range 2 s).2 hn
  have hadd := E.seller 1 s (row_pos 1) hs0
  rw [revM,G_X_eq_p E hg,hz,mul_one,M_realized_eq E] at hadd
  have h1 := mul_lt_mul_of_pos_left (K.hpT.trans_le (G_localized E hg).2.2) K.hu
  have h2 := mul_lt_mul_of_pos_left (K.hpT.trans_le (G_localized E hg).1) (mul_pos K.hj K.hu)
  nlinarith only [hadd,h1,h2]

private theorem G_implies_M {s : ℝ} (hg : 0 < σ 2 s) : 0 < σ 1 s := by
  have hs0 := used_nonneg E hg
  have hh : h 2 s ≤ s := by
    by_contra! hn
    have ha := E.accept_of_lt (col_pos 2) hs0 hn
    exact (not_le_of_gt (G_J_lt_one E hg)) ha.ge
  by_contra! hn
  have hz : σ 1 s = 0 := le_antisymm hn (E.law_nonneg 1 s)
  have hjoint : 0 < K.game.joint σ 2 s := by
    simpa [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three,hz] using mul_pos K.he hg
  have hb := E.bayes 2 s hjoint
  simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three,hz] at hb
  have heq : h 2 s = K.v := by simpa [K.he.ne',hg.ne'] using hb
  exact (not_le_of_gt K.hbv) ((heq ▸ hh).trans (G_localized E hg).2.1)

/-- J is indifferent at all anchor quotes and the Bayes inequality binds. -/
theorem high_bayes_eq {s : ℝ} (hg : 0 < σ 2 s) :
    K.j*K.u*σ 1 s*(s-K.p) = K.e*σ 2 s*(K.v-s) := by
  have hm := G_implies_M E hg
  have hp := K.hpT.trans_le (G_localized E hg).1
  have hs0 := used_nonneg E hg
  have hac := M_high_J_positive E hp hm
  have hlt := G_J_lt_one E hg
  have hpos : s ≤ h 2 s := by
    by_contra! hn
    rw [E.reject_of_lt (col_pos 2) hs0 hn] at hac
    exact (lt_irrefl _ hac)
  have hneg : h 2 s ≤ s := by
    by_contra! hn
    rw [E.accept_of_lt (col_pos 2) hs0 hn] at hlt
    exact (lt_irrefl _ hlt)
  have hjoint : 0 < K.game.joint σ 2 s := by
    simp [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three]
    exact add_pos (mul_pos (mul_pos K.hj K.hu) hm) (mul_pos K.he hg)
  have hb := E.bayes 2 s hjoint
  rw [le_antisymm hneg hpos] at hb
  simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hb
  nlinarith only [hb]

theorem high_frequency_lower :
    K.e*(K.v-K.b) ≤ K.j*K.u*(K.b-K.p)*highProbability (K:=K) (P:=P) (σ:=σ) := by
  have hi (s : ℝ) :
      K.e*(K.v-K.b)*σ 2 s ≤
        K.j*K.u*(K.b-K.p)*(if K.p < s then σ 1 s else 0) := by
    have hright : 0 ≤ K.j*K.u*(K.b-K.p)*(if K.p < s then σ 1 s else 0) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg K.hj.le K.hu.le)
        (sub_nonneg.mpr (K.hpT.le.trans K.hTb)))
      split <;> simp [E.law_nonneg]
    by_cases hg : 0 < σ 2 s
    · have hp := K.hpT.trans_le (G_localized E hg).1
      have hsb := (G_localized E hg).2.1
      rw [if_pos hp]
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left hsb K.v)
        (mul_nonneg K.he.le hg.le)
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hsb K.p)
        (mul_nonneg (mul_nonneg K.hj.le K.hu.le) (E.law_nonneg 1 s))
      nlinarith only [h1,h2,high_bayes_eq E hg]
    · have hz := le_antisymm (le_of_not_gt hg) (E.law_nonneg 2 s)
      rwa [hz,mul_zero]
  have hh := Finset.sum_le_sum (fun s (_ : s ∈ P) => hi s)
  simpa only [← Finset.mul_sum,highProbability,E.law_sum,mul_one] using hh


/-- The seller payoff of each row is pinned up to the vanishing anchor mass. -/
theorem seller_bounds :
    K.game.realized P σ d 0 = K.a*K.p ∧
    K.game.realized P σ d 1 = K.p*(K.m+(1+K.j)*K.u) ∧
    K.b*K.t ≤ K.game.realized P σ d 2 ∧
    K.game.realized P σ d 2 ≤ K.b*(K.u+K.t+K.e) := by
  have hL := (div_eq_iff K.ha.ne').mp (X_max_eq_p E)
  refine ⟨by simpa [mul_comm] using hL,M_realized_eq E,safeG E,?_⟩
  obtain ⟨s,_,hs⟩ := has_use E 2
  have hopt := E.quote_optimal (row_pos 2) hs
  have hsb := (G_localized E hs).2.1
  have hs0 := used_nonneg E hs
  have hsq (k : Fin 3) : s*d k s ≤ K.b := by
    have hh := mul_le_mul_of_nonneg_left (E.accept_range k s).2 hs0
    simpa using hh.trans (by simpa using hsb)
  rw [revG] at hopt
  nlinarith only [hopt, mul_le_mul_of_nonneg_left (hsq 0) K.hu.le,
    mul_le_mul_of_nonneg_left (hsq 1) K.ht.le,
    mul_le_mul_of_nonneg_left (hsq 2) K.he.le]

private theorem L_price_ge_p {s : ℝ} (hs : 0 < σ 0 s) : K.p ≤ s := by
  have hX := (X_eq_q E hs).trans (X_max_eq_p E)
  have hh := mul_le_mul_of_nonneg_left (E.accept_range 0 s).2 (used_nonneg E hs)
  rw [hX,mul_one] at hh
  exact hh

private theorem L_high_G {s : ℝ} (hp : K.p < s) (hl : 0 < σ 0 s) : 0 < σ 2 s := by
  by_contra! hn
  have hg : σ 2 s = 0 := le_antisymm hn (E.law_nonneg 2 s)
  have hm : σ 1 s = 0 := by
    apply le_antisymm _ (E.law_nonneg 1 s)
    by_contra! hpos
    exact (not_lt_of_ge hn) (M_high_G E hp hpos)
  have hjoint : 0 < K.game.joint σ 0 s := by
    simpa [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three,hm,hg] using mul_pos K.ha hl
  have hb := E.bayes 0 s hjoint
  simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three,hm,hg] at hb
  have hv : h 0 s = K.p := by simpa [K.ha.ne',hl.ne'] using hb
  have hd := E.reject_of_lt (col_pos 0) (used_nonneg E hl) (hv.trans_lt hp)
  have hX := (X_eq_q E hl).trans (X_max_eq_p E)
  rw [hd,mul_zero] at hX
  exact (ne_of_gt K.hp) hX.symm

private theorem G_X_indifferent {s : ℝ} (hg : 0 < σ 2 s) : h 0 s = s := by
  have hX := G_X_eq_p E hg
  have hs0 := used_nonneg E hg
  have hp := K.hpT.trans_le (G_localized E hg).1
  have hpos : 0 < d 0 s := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hs0 hn
    rw [hX] at hh
    exact (not_le_of_gt K.hp) hh
  have hlt : d 0 s < 1 := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn hs0
    rw [hX,mul_one] at hh
    exact (not_le_of_gt hp) hh
  apply le_antisymm
  · by_contra! hn
    rw [E.accept_of_lt (col_pos 0) hs0 hn] at hlt
    exact (lt_irrefl _ hlt)
  · by_contra! hn
    rw [E.reject_of_lt (col_pos 0) hs0 hn] at hpos
    exact (lt_irrefl _ hpos)

omit E in
/-- Aggregate buyer surplus in a column, using the actual Bayesian joint
mass and first moment, not a hypothetical posterior distribution. -/
def columnPayoff (k : Fin 3) : ℝ :=
  ∑ s ∈ P, d k s * (K.game.moment σ k s - s*K.game.joint σ k s)

private theorem M_low_probability :
    σ 1 K.p = 1 - highProbability (K:=K) (P:=P) (σ:=σ) := by
  have hp : K.p ∈ P := used_mem E (M_uses_p E)
  have he (s : ℝ) : σ 1 s = (if K.p < s then σ 1 s else 0) +
      (if s = K.p then σ 1 K.p else 0) := by
    by_cases hs : s = K.p
    · subst s; simp
    · by_cases hsp : K.p < s
      · simp [hs,hsp]
      · have hz : σ 1 s = 0 := by
          apply le_antisymm _ (E.law_nonneg 1 s)
          by_contra! hh
          exact hs (le_antisymm (le_of_not_gt hsp) (M_price_ge_p E hh))
        simp [hs,hsp,hz]
  have hall := E.law_sum 1
  calc
    σ 1 K.p = (∑ s ∈ P, if s = K.p then σ 1 K.p else 0) := by simp [hp]
    _ = 1 - highProbability (K:=K) (P:=P) (σ:=σ) := by
      rw [show (∑ s ∈ P, σ 1 s) = highProbability (K:=K) (P:=P) (σ:=σ) +
          (∑ s ∈ P, if s = K.p then σ 1 K.p else 0) by
        unfold highProbability
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun s _ => he s)] at hall
      linarith

/-- All of the large column's buyer surplus is earned at the low quote. -/
theorem X_buyer_payoff :
    columnPayoff (K:=K) (P:=P) (σ:=σ) (d:=d) 0 =
      K.m*(1-highProbability (K:=K) (P:=P) (σ:=σ))*(K.v-K.p) := by
  have hp : K.p ∈ P := used_mem E (M_uses_p E)
  have hg : σ 2 K.p = 0 := by
    apply le_antisymm _ (E.law_nonneg 2 K.p)
    by_contra! hn
    exact (not_le_of_gt K.hpT) (G_localized E hn).1
  have hnet : K.game.moment σ 0 K.p - K.p*K.game.joint σ 0 K.p =
      K.m*σ 1 K.p*(K.v-K.p) := by
    simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three,hg]
    ring
  have hjoint : 0 < K.game.joint σ 0 K.p := by
    simp [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three,hg]
    exact add_pos_of_nonneg_of_pos (mul_nonneg K.ha.le (E.law_nonneg 0 K.p))
      (mul_pos K.hm (M_uses_p E))
  have hnetpos : 0 < K.game.moment σ 0 K.p - K.p*K.game.joint σ 0 K.p := by
    rw [hnet]
    exact mul_pos (mul_pos K.hm (M_uses_p E))
      (sub_pos.mpr (K.hpT.trans_le (K.hTb.trans K.hbv.le)))
  have hv : K.p < h 0 K.p := by
    have hb := E.bayes 0 K.p hjoint
    rw [← hb] at hnetpos
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn hjoint.le
    nlinarith only [hh,hnetpos]
  have hd := E.accept_of_lt (col_pos 0) K.hp.le hv
  have hterm (s : ℝ) (hs : s ∈ P) :
      d 0 s*(K.game.moment σ 0 s-s*K.game.joint σ 0 s) =
      if s = K.p then K.m*σ 1 K.p*(K.v-K.p) else 0 := by
    by_cases heq : s = K.p
    · subst s; simp [hd,hnet]
    · rw [if_neg heq]
      by_cases hg' : 0 < σ 2 s
      · have hj : 0 < K.game.joint σ 0 s := by
          simp [game,Game.joint,sevenGame,sevenMass,Fin.sum_univ_three]
          exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg K.ha.le (E.law_nonneg 0 s))
            (mul_nonneg K.hm.le (E.law_nonneg 1 s))) (mul_pos K.hu hg')
        have hb := E.bayes 0 s hj
        rw [G_X_indifferent E hg'] at hb
        rw [← hb, mul_comm (K.game.joint σ 0 s) s,sub_self,mul_zero]
      · have hzG := le_antisymm (le_of_not_gt hg') (E.law_nonneg 2 s)
        have hzM : σ 1 s = 0 := by
          apply le_antisymm _ (E.law_nonneg 1 s)
          by_contra! hM
          have hp' : K.p < s := lt_of_le_of_ne (M_price_ge_p E hM) (Ne.symm heq)
          exact (not_lt_of_ge (le_of_not_gt hg')) (M_high_G E hp' hM)
        have hzL : σ 0 s = 0 := by
          apply le_antisymm _ (E.law_nonneg 0 s)
          by_contra! hL
          have hp' : K.p < s := lt_of_le_of_ne (L_price_ge_p E hL) (Ne.symm heq)
          exact (not_lt_of_ge (le_of_not_gt hg')) (L_high_G E hp' hL)
        simp [game,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,Fin.sum_univ_three,hzG,hzM,hzL]
  unfold columnPayoff
  rw [Finset.sum_congr rfl hterm]
  simp [hp,M_low_probability E]


/-- Each buyer column's net surplus is between zero and its total value.
This uses Bayes, obedience and the actual mass of the cells. -/
theorem columnPayoff_bounds (k : Fin 3) :
    0 ≤ columnPayoff (K:=K) (P:=P) (σ:=σ) (d:=d) k ∧
    columnPayoff (K:=K) (P:=P) (σ:=σ) (d:=d) k ≤
      ∑ i, K.game.mass i k * K.game.value i k := by
  have hval (i : Fin 3) : 0 ≤ K.game.value i k := by
    have hv := K.hp.le.trans (K.hpT.le.trans (K.hTb.trans K.hbv.le))
    have hb := K.hp.le.trans (K.hpT.le.trans K.hTb)
    fin_cases i <;> fin_cases k <;> simp [game,sevenGame,cellMean,K.hp.le,hv,hb]
  have hmass (i : Fin 3) (s : ℝ) : 0 ≤ K.game.mass i k * σ i s :=
    mul_nonneg (K.game.mass_nonneg i k) (E.law_nonneg i s)
  have hj (s : ℝ) : 0 ≤ K.game.joint σ k s :=
    Finset.sum_nonneg (fun i _ => hmass i s)
  have hm (s : ℝ) : 0 ≤ K.game.moment σ k s :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hmass i s) (hval i))
  have hterm (s : ℝ) (hs : s ∈ P) :
      0 ≤ d k s*(K.game.moment σ k s-s*K.game.joint σ k s) ∧
      d k s*(K.game.moment σ k s-s*K.game.joint σ k s) ≤ K.game.moment σ k s := by
    constructor
    · by_cases hpos : 0 < K.game.joint σ k s
      · have hh := mul_nonneg hpos.le
          ((le_max_right (h k s-s) 0).trans (E.buyer k s (col_pos k) (E.prices s hs)))
        rw [← E.bayes k s hpos]
        nlinarith only [hh]
      · have hz : K.game.joint σ k s = 0 := le_antisymm (le_of_not_gt hpos) (hj s)
        have hi (i : Fin 3) : K.game.mass i k*σ i s = 0 := by
          apply le_antisymm _ (hmass i s)
          have hh := Finset.single_le_sum (fun r (_ : r ∈ Finset.univ) => hmass r s)
            (Finset.mem_univ i)
          exact hh.trans (le_of_eq hz)
        simp [Game.moment,hi,hz]
    · have hd := E.accept_range k s
      have h1 := mul_nonneg hd.1 (mul_nonneg (E.prices s hs) (hj s))
      have h2 := mul_le_mul_of_nonneg_right hd.2 (hm s)
      nlinarith only [h1,h2]
  constructor
  · exact Finset.sum_nonneg (fun s hs => (hterm s hs).1)
  · calc
      columnPayoff (K:=K) (P:=P) (σ:=σ) (d:=d) k ≤ ∑ s ∈ P, K.game.moment σ k s :=
        Finset.sum_le_sum (fun s hs => (hterm s hs).2)
      _ = ∑ i, K.game.mass i k*K.game.value i k := by
        unfold Game.moment
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ s ∈ P, (K.game.mass i k*K.game.value i k)*σ i s := by
            apply Finset.sum_congr rfl
            intro s _
            ring
          _ = _ := by rw [← Finset.mul_sum,E.law_sum,mul_one]

/-- All exact finite-support equilibria satisfy the paper's buyer-surplus
formula up to the total value of the two thin columns. -/
theorem buyer_bounds :
    let H := highProbability (K:=K) (P:=P) (σ:=σ)
    let B := ∑ k, columnPayoff (K:=K) (P:=P) (σ:=σ) (d:=d) k
    K.m*(1-H)*(K.v-K.p) ≤ B ∧
    B ≤ K.m*(1-H)*(K.v-K.p)+K.b*(K.u+K.t)+K.p*K.j*K.u+K.v*K.e := by
  dsimp only
  rw [Fin.sum_univ_three,X_buyer_payoff E]
  have hA := columnPayoff_bounds E 1
  have hJ := columnPayoff_bounds E 2
  simp [game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hA hJ
  constructor
  · linarith [hA.1,hJ.1]
  · nlinarith only [hA.2,hJ.2]


omit E in
/-- The hypotheses of the support-independent comparison hold for the
actual Appendix A.2 masses for all sufficiently small positive τ. -/
theorem paper_parameters {w p b v j f : ℝ}
    (hp : 0 < p) (hpw : p < w) (hwb : w < b) (hbv : b < v)
    (hjbig : (b-p)/p < j) (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    let c := f*((b-p)/(v-b))*j
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∃ K : SevenParameters,
        K.a = lowMass w p b v (t^2) t (c*t^2) j ∧
        K.m = mainMass w p b v (t^2) t (c*t^2) ∧
        K.u = t^2 ∧ K.t = t ∧ K.e = c*t^2 ∧ K.j = j ∧
        K.p = p ∧ K.b = b ∧ K.v = v ∧ K.T = b-v*(1+c)*t ∧
        K.game.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
        K.game.value = cellMean p b v := by
  let c := f*((b-p)/(v-b))*j
  let M := fun t : ℝ => mainMass w p b v (t^2) t (c*t^2)
  let L := fun t : ℝ => lowMass w p b v (t^2) t (c*t^2) j
  let T := fun t : ℝ => b-v*(1+c)*t
  have hpb := hpw.trans hwb
  have hpv := hpb.trans hbv
  have hj : 0 < j := (div_pos (sub_pos.mpr hpb) hp).trans hjbig
  have hc : 0 < c := mul_pos (mul_pos hf.1 (div_pos (sub_pos.mpr hpb) (sub_pos.mpr hbv))) hj
  have hbig : b < p*(1+j) := by
    have hh := (div_lt_iff₀ hp).mp hjbig
    nlinarith only [hh]
  have hcontM : Continuous M := by dsimp [M,mainMass]; fun_prop
  have hcontL : Continuous L := by dsimp [L,lowMass,mainMass]; fun_prop
  have hcontT : Continuous T := by dsimp [T]; fun_prop
  have hM0 : M 0 = (w-p)/(v-p) := by simp [M,mainMass]
  have hL0 : L 0 = (v-w)/(v-p) := by
    simp [L,lowMass,mainMass]
    field_simp [sub_ne_zero.mpr hpv.ne']
    <;> ring
  have ht0 : T 0 = b := by simp [T]
  have hTpos : ∀ᶠ t : ℝ in 𝓝[>] 0, p < T t := by
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), p < T t :=
      (isOpen_lt continuous_const hcontT).mem_nhds (by change p < T 0; rw [ht0]; exact hpb)
    exact hh.filter_mono nhdsWithin_le_nhds
  have hsep : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (M t+t^2)*(v-T t) < L t*(T t-p) := by
    have h1 : Continuous (fun t : ℝ => (M t+t^2)*(v-T t)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => L t*(T t-p)) := by fun_prop
    have hh : L 0*(b-p)-M 0*(v-b) = b-w := by
      rw [hL0,hM0]
      field_simp [sub_ne_zero.mpr hpv.ne']
      <;> ring
    have h0 : (M 0+0^2)*(v-T 0) < L 0*(T 0-p) := by
      rw [ht0]; norm_num; linarith
    have hev : ∀ᶠ t in 𝓝 (0:ℝ), (M t+t^2)*(v-T t) < L t*(T t-p) :=
      (isOpen_lt h1 h2).mem_nhds h0
    exact hev.filter_mono nhdsWithin_le_nhds
  have hfreq : ∀ᶠ t : ℝ in 𝓝[>] 0, c*(v-T t) < j*(T t-p) := by
    have h1 : Continuous (fun t : ℝ => c*(v-T t)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => j*(T t-p)) := by fun_prop
    have hcancel : c*(v-b) = f*j*(b-p) := by
      dsimp [c]
      field_simp [sub_ne_zero.mpr hbv.ne']
      <;> ring
    have hh := mul_lt_mul_of_pos_right hf.2 (mul_pos hj (sub_pos.mpr hpb))
    have h0 : c*(v-T 0) < j*(T 0-p) := by rw [ht0,hcancel]; nlinarith only [hh]
    have hev : ∀ᶠ t in 𝓝 (0:ℝ), c*(v-T t) < j*(T t-p) :=
      (isOpen_lt h1 h2).mem_nhds h0
    exact hev.filter_mono nhdsWithin_le_nhds
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [positive_large_cells (pbar:=b) (c:=c) (j:=j) hpw (hwb.trans hbv),
    hTpos,hsep,hfreq,htpos] with t hmass hpt hsep hfq ht
  have hu : 0 < t^2 := by positivity
  have he : 0 < c*t^2 := mul_pos hc hu
  have hTb : T t ≤ b := by
    dsimp [T]
    have hh : 0 ≤ v*(1+c)*t := mul_nonneg (mul_nonneg (hp.trans hpv).le (by linarith)) ht.le
    linarith
  have hfq' : c*t^2*(v-T t) < j*t^2*(T t-p) := by
    have hh := mul_lt_mul_of_pos_right hfq hu
    nlinarith only [hh]
  have hanchor : v*(t^2+c*t^2) ≤ (b-T t)*t := by
    dsimp [T]
    ring_nf <;> exact le_rfl
  let K : SevenParameters := ⟨L t,M t,t^2,t,c*t^2,j,p,b,v,T t,
    hmass.2,hmass.1,hu,ht,he,hj,hp,hpt,hTb,hbv,hbig,hanchor,hsep,hfq'⟩
  exact ⟨K,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


omit E in
private theorem same_game {g1 g2 : Game (Fin 3) (Fin 3)}
    (hm : g1.mass = g2.mass) (hv : g1.value = g2.value) : g1 = g2 := by
  cases g1
  cases g2
  simp_all

omit E in
/-- The interior payoff target is approached uniformly by ALL exact
finite-support equilibria of the actual seven-cell game. There is at
least one exact equilibrium at every sufficiently small τ. This stops
short of the manuscript's compactness step for approximate and diffuse
quote laws. -/
theorem paper_exact_uniform_payoffs {w p b v j f ε : ℝ}
    (hp : 0 < p) (hpw : p < w) (hwb : w < b) (hbv : b < v)
    (hjbig : (b-p)/p < j) (hf : f ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    let c := f*((b-p)/(v-b))*j
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∃ g : Game (Fin 3) (Fin 3),
        g.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
        g.value = cellMean p b v ∧
        (∃ σ d h, g.Exact {p,b} σ d h) ∧
        ∀ (P : Finset ℝ) (σ d h : Fin 3 → ℝ → ℝ), g.Exact P σ d h →
          |(∑ i, g.realized P σ d i)-p| < ε ∧
          |(∑ k, ∑ s ∈ P, d k s*(g.moment σ k s-s*g.joint σ k s)) -
            (w-p)*(1-f)| < ε := by
  let c := f*((b-p)/(v-b))*j
  let M := fun t : ℝ => mainMass w p b v (t^2) t (c*t^2)
  let L := fun t : ℝ => lowMass w p b v (t^2) t (c*t^2) j
  let T := fun t : ℝ => b-v*(1+c)*t
  let U := fun t : ℝ => c*(v-T t)/(j*(T t-p))
  let BL := fun t : ℝ => M t*(1-U t)*(v-p)
  let BU := fun t : ℝ => M t*(1-f)*(v-p)+b*(t^2+t)+p*j*t^2+v*c*t^2
  let SL := fun t : ℝ => p*(L t+M t+(1+j)*t^2)+b*t
  let SU := fun t : ℝ => p*(L t+M t+(1+j)*t^2)+b*(t^2+t+c*t^2)
  have hpb := hpw.trans hwb
  have hpv := hpb.trans hbv
  have hj : 0 < j := (div_pos (sub_pos.mpr hpb) hp).trans hjbig
  have hcancel : c*(v-b) = f*j*(b-p) := by
    dsimp [c]
    field_simp [sub_ne_zero.mpr hbv.ne']
    <;> ring
  have hM : Continuous M := by dsimp [M,mainMass]; fun_prop
  have hL : Continuous L := by dsimp [L,lowMass,mainMass]; fun_prop
  have hT : Continuous T := by dsimp [T]; fun_prop
  have hM0 : M 0 = (w-p)/(v-p) := by simp [M,mainMass]
  have hL0 : L 0 = (v-w)/(v-p) := by
    simp [L,lowMass,mainMass]
    field_simp [sub_ne_zero.mpr hpv.ne']
    <;> ring
  have hT0 : T 0 = b := by simp [T]
  have hD0 : j*(T 0-p) ≠ 0 := by rw [hT0]; exact (mul_pos hj (sub_pos.mpr hpb)).ne'
  have hU : ContinuousAt U 0 := by
    have h1 : Continuous (fun t : ℝ => c*(v-T t)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => j*(T t-p)) := by fun_prop
    exact h1.continuousAt.div h2.continuousAt hD0
  have hU0 : U 0 = f := by
    dsimp only [U]
    rw [hT0,hcancel]
    field_simp [hj.ne',sub_ne_zero.mpr hpb.ne']
  have hBL : ContinuousAt BL 0 := by dsimp [BL]; fun_prop
  have hBU : ContinuousAt BU 0 := by dsimp [BU]; fun_prop
  have hSL : ContinuousAt SL 0 := by dsimp [SL]; fun_prop
  have hSU : ContinuousAt SU 0 := by dsimp [SU]; fun_prop
  have hBL0 : BL 0 = (w-p)*(1-f) := by
    dsimp only [BL]
    rw [hM0,hU0]
    field_simp [sub_ne_zero.mpr hpv.ne']
  have hBU0 : BU 0 = (w-p)*(1-f) := by
    dsimp only [BU]; rw [hM0]
    norm_num
    field_simp [sub_ne_zero.mpr hpv.ne']
  have hSL0 : SL 0 = p := by
    dsimp only [SL]; rw [hM0,hL0]
    norm_num
    field_simp [sub_ne_zero.mpr hpv.ne']
    <;> ring
  have hSU0 : SU 0 = p := by
    dsimp only [SU]; rw [hM0,hL0]
    norm_num
    field_simp [sub_ne_zero.mpr hpv.ne']
    <;> ring
  have hBLnear : ∀ᶠ t : ℝ in 𝓝[>] 0, (w-p)*(1-f)-ε < BL t := by
    have hev := (continuousAt_const.eventually_lt hBL
      (show (w-p)*(1-f)-ε < BL 0 by rw [hBL0]; linarith))
    exact hev.filter_mono nhdsWithin_le_nhds
  have hBUnear : ∀ᶠ t : ℝ in 𝓝[>] 0, BU t < (w-p)*(1-f)+ε := by
    have hev := hBU.eventually_lt continuousAt_const
      (show BU 0 < (w-p)*(1-f)+ε by rw [hBU0]; linarith)
    exact hev.filter_mono nhdsWithin_le_nhds
  have hSLnear : ∀ᶠ t : ℝ in 𝓝[>] 0, p-ε < SL t := by
    have hev := continuousAt_const.eventually_lt hSL (show p-ε < SL 0 by rw [hSL0]; linarith)
    exact hev.filter_mono nhdsWithin_le_nhds
  have hSUnear : ∀ᶠ t : ℝ in 𝓝[>] 0, SU t < p+ε := by
    have hev := hSU.eventually_lt continuousAt_const (show SU 0 < p+ε by rw [hSU0]; linarith)
    exact hev.filter_mono nhdsWithin_le_nhds
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [paper_parameters hp hpw hwb hbv hjbig hf,
    three_message_exact_exists hp hpw hwb hbv hjbig hf,
    hBLnear,hBUnear,hSLnear,hSUnear,htpos] with t hK hex hBLn hBUn hSLn hSUn ht
  obtain ⟨K,ha,hm,hu,htK,he,hjK,hpK,hbK,hvK,hTK,hgm,hgv⟩ := hK
  obtain ⟨g,hgm',hgv',hex⟩ := hex
  have hsame : g = K.game := same_game (hgm'.trans hgm.symm) (hgv'.trans hgv.symm)
  subst g
  refine ⟨K.game,hgm,hgv,hex,?_⟩
  intro P σ d h E
  let H := highProbability (K:=K) (P:=P) (σ:=σ)
  have hlow := high_frequency_lower E
  have hupp := high_frequency_upper E
  change K.e*(K.v-K.b) ≤ K.j*K.u*(K.b-K.p)*H at hlow
  change K.j*K.u*(K.T-K.p)*H ≤ K.e*(K.v-K.T) at hupp
  change K.T = T t at hTK
  rw [he,hvK,hbK,hjK,hu,hpK] at hlow
  rw [hjK,hu,hTK,hpK,he,hvK] at hupp
  have ht2 : 0 < t^2 := by positivity
  have hden : 0 < j*(T t-p) := by
    have hh := K.hpT
    rw [hpK,hTK] at hh
    exact mul_pos hj (sub_pos.mpr hh)
  have hfeq : c*t^2*(v-b) = (j*t^2*(b-p))*f := by
    calc
      _ = t^2*(c*(v-b)) := by ring
      _ = _ := by rw [hcancel]; ring
  have hHF : f ≤ H := by
    rw [hfeq] at hlow
    exact le_of_mul_le_mul_left hlow (mul_pos (mul_pos hj ht2) (sub_pos.mpr hpb))
  have hHU : H ≤ U t := by
    change H ≤ c*(v-T t)/(j*(T t-p))
    apply (le_div_iff₀ hden).2
    have hh : t^2*(H*(j*(T t-p))) ≤ t^2*(c*(v-T t)) := by nlinarith only [hupp]
    exact le_of_mul_le_mul_left hh ht2
  have hS := seller_bounds E
  have hSlo : SL t ≤ ∑ i, K.game.realized P σ d i := by
    rw [Fin.sum_univ_three,hS.1,hS.2.1,ha,hm,hpK,hjK,hu]
    change _ + _ + _ ≥ SL t
    dsimp [SL,L,M]
    have hh := hS.2.2.1
    rw [hbK,htK] at hh
    nlinarith only [hh]
  have hShi : (∑ i, K.game.realized P σ d i) ≤ SU t := by
    rw [Fin.sum_univ_three,hS.1,hS.2.1,ha,hm,hpK,hjK,hu]
    dsimp [SU,L,M]
    have hh := hS.2.2.2
    rw [hbK,hu,htK,he] at hh
    nlinarith only [hh]
  let B := ∑ k, columnPayoff (K:=K) (P:=P) (σ:=σ) (d:=d) k
  have hB := buyer_bounds E
  change K.m*(1-H)*(K.v-K.p) ≤ B ∧
    B ≤ K.m*(1-H)*(K.v-K.p)+K.b*(K.u+K.t)+K.p*K.j*K.u+K.v*K.e at hB
  rw [hm,hvK,hpK,hbK,hu,htK,hjK,he] at hB
  have hmpos : 0 < M t := by change K.m = M t at hm; rw [← hm]; exact K.hm
  have hBlo : BL t ≤ B := by
    dsimp only [BL]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hHU 1) hmpos.le) (sub_nonneg.mpr hpv.le)
    exact hh.trans hB.1
  have hBhi : B ≤ BU t := by
    dsimp only [BU]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hHF 1) hmpos.le) (sub_nonneg.mpr hpv.le)
    nlinarith only [hh,hB.2]
  constructor
  · exact abs_lt.mpr ⟨by linarith [hSLn.trans_le hSlo],by linarith [hShi.trans_lt hSUn]⟩
  · change |B-(w-p)*(1-f)| < ε
    exact abs_lt.mpr ⟨by linarith [hBLn.trans_le hBlo],by linarith [hBhi.trans_lt hBUn]⟩


open MeasureTheory

omit E in
/-- At a fixed prior, the actual three-by-three message policy has an
exact equilibrium and uniformly approximates any interior target
(p, (w-p)(1-f)) over all reduced exact finite-support equilibria.
The tolerances for choosing v close to w and for the payoffs can be
chosen independently. This is a finite-support exact implementation
theorem, not yet small-error robustness in the full model. -/
theorem fixed_prior_exact_implementation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : Integrable Z μ)
    {p f ε η : ℝ} (hp0 : 0 < p) (hp : p < ∫ x, Z x ∂μ)
    (hf : f ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hlpos : 0 < μ.real {x | Z x < p}) (hupos : 0 < μ.real {x | Z x < p}ᶜ) :
    let w := ∫ x, Z x ∂μ
    ∃ b v j c : ℝ, w < b ∧ b < v ∧ v < w+η ∧
      (b-p)/p < j ∧ c = f*((b-p)/(v-b))*j ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∃ g : Game (Fin 3) (Fin 3),
          g.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
          g.value = cellMean p b v ∧
          (∃ σ d h, g.Exact {p,b} σ d h) ∧
          (∃ rule : (Fin 3 × Fin 3) → Ω → ℝ,
            (∀ i, Measurable (rule i)) ∧ (∀ i x, 0 ≤ rule i x) ∧
            (∀ x, ∑ i, rule i x = 1) ∧
            ∀ i, (∫ x, rule i x ∂μ) = g.mass i.1 i.2 ∧
              (∫ x, Z x * rule i x ∂μ) = g.mass i.1 i.2*g.value i.1 i.2) ∧
          ∀ (P : Finset ℝ) (σ d h : Fin 3 → ℝ → ℝ), g.Exact P σ d h →
            |(∑ i, g.realized P σ d i)-p| < ε ∧
            |(∑ k, ∑ s ∈ P, d k s*(g.moment σ k s-s*g.joint σ k s)) -
              (w-p)*(1-f)| < ε := by
  obtain ⟨b,v,j,c,hb,hv,hvη,hj,hc,hrule⟩ :=
    exists_three_message_rule_at_cut μ Z hZm hZ hp0 hp hf hη hlpos hupos
  refine ⟨b,v,j,c,hb,hv,hvη,hj,hc,?_⟩
  have hU := paper_exact_uniform_payoffs hp0 hp hb hv hj hf hε
  dsimp only at hU
  rw [← hc] at hU
  filter_upwards [hrule,hU] with t hR hU
  obtain ⟨g,hm,hv,hex,hU⟩ := hU
  refine ⟨g,hm,hv,hex,?_,hU⟩
  rw [hm,hv]
  exact hR


end SevenParameters
end
end ResearchNotes.DistributivePower
