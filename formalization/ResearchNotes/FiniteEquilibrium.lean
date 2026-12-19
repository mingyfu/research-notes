import Mathlib.Tactic

/-!
# Finite observations, finite-support pricing, unrestricted deviations

Rows and columns carry joint masses, not conditional probabilities. This avoids
dividing by zero: optimality is required only at occupied observations.
Quoted prices have finite support; a deviation can be any nonnegative real.
-/

open scoped BigOperators
open Finset

namespace ResearchNotes.FiniteEquilibrium

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

structure Game (I J : Type*) where
  mass : I → J → ℝ
  value : I → J → ℝ
  mass_nonneg : ∀ i j, 0 ≤ mass i j

namespace Game

variable (g : Game I J)

def rowMass (i : I) : ℝ := ∑ j, g.mass i j

def columnMass (j : J) : ℝ := ∑ i, g.mass i j

def joint (σ : I → ℝ → ℝ) (j : J) (p : ℝ) : ℝ :=
  ∑ i, g.mass i j * σ i p

def moment (σ : I → ℝ → ℝ) (j : J) (p : ℝ) : ℝ :=
  ∑ i, (g.mass i j * σ i p) * g.value i j

def revenue (d : J → ℝ → ℝ) (i : I) (p : ℝ) : ℝ :=
  p * ∑ j, g.mass i j * d j p

def realized (P : Finset ℝ) (σ : I → ℝ → ℝ) (d : J → ℝ → ℝ) (i : I) : ℝ :=
  ∑ p ∈ P, σ i p * g.revenue d i p

/-- Exact E1–E4 at the level of posterior means. E2 is multiplied by the
seller's marginal mass, and E3 is in unnormalized form. E4 is phrased as
preservation of every interval containing the occupied cell means. -/
structure Exact (P : Finset ℝ) (σ : I → ℝ → ℝ) (d h : J → ℝ → ℝ) : Prop where
  prices : ∀ p ∈ P, 0 ≤ p
  law_nonneg : ∀ i p, 0 ≤ σ i p
  law_support : ∀ i p, p ∉ P → σ i p = 0
  law_sum : ∀ i, ∑ p ∈ P, σ i p = 1
  accept_range : ∀ j p, d j p ∈ Set.Icc (0 : ℝ) 1
  buyer : ∀ j p, 0 < g.columnMass j → 0 ≤ p →
    max (h j p - p) 0 ≤ d j p * (h j p - p)
  seller : ∀ i p, 0 < g.rowMass i → 0 ≤ p →
    g.revenue d i p ≤ g.realized P σ d i
  bayes : ∀ j p, 0 < g.joint σ j p →
    g.joint σ j p * h j p = g.moment σ j p
  no_signaling : ∀ j p a b, 0 < g.columnMass j → 0 ≤ p →
    (∀ i, 0 < g.mass i j → g.value i j ∈ Set.Icc a b) → h j p ∈ Set.Icc a b

namespace Exact

variable {g} {P : Finset ℝ} {σ : I → ℝ → ℝ} {d h : J → ℝ → ℝ}

omit [Fintype J] in
private theorem column_pos {i : I} {j : J} (hm : 0 < g.mass i j) :
    0 < g.columnMass j :=
  hm.trans_le (Finset.single_le_sum (fun k _ => g.mass_nonneg k j) (mem_univ i))

theorem accept_of_lt (e : g.Exact P σ d h) {j : J} {p : ℝ}
    (hj : 0 < g.columnMass j) (hp : 0 ≤ p) (hlt : p < h j p) : d j p = 1 := by
  have hb := e.buyer j p hj hp
  rw [max_eq_left (sub_nonneg.mpr hlt.le)] at hb
  have hb' : 1 * (h j p - p) ≤ d j p * (h j p - p) := by simpa using hb
  refine le_antisymm (e.accept_range j p).2 ?_
  by_contra hn
  exact (not_lt_of_ge hb') (mul_lt_mul_of_pos_right (lt_of_not_ge hn) (sub_pos.mpr hlt))

theorem reject_of_lt (e : g.Exact P σ d h) {j : J} {p : ℝ}
    (hj : 0 < g.columnMass j) (hp : 0 ≤ p) (hlt : h j p < p) : d j p = 0 := by
  have hb := (le_max_right (h j p - p) 0).trans (e.buyer j p hj hp)
  exact le_antisymm (nonpos_of_mul_nonneg_left hb (sub_neg.mpr hlt))
    (e.accept_range j p).1

/-- Strictly positive on-path net value, computed without a posterior quotient,
forces trade. -/
theorem accept_of_positive_moment (e : g.Exact P σ d h) {i : I} {j : J} {p : ℝ}
    (hm : 0 < g.mass i j) (hp : 0 ≤ p) (hj : 0 < g.joint σ j p)
    (hv : g.joint σ j p * p < g.moment σ j p) : d j p = 1 := by
  rw [← e.bayes j p hj] at hv
  apply e.accept_of_lt (column_pos hm) hp
  by_contra hn
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hn) hj.le)) hv

/-- Strictly negative on-path net value forces rejection. -/
theorem reject_of_negative_moment (e : g.Exact P σ d h) {i : I} {j : J} {p : ℝ}
    (hm : 0 < g.mass i j) (hp : 0 ≤ p) (hj : 0 < g.joint σ j p)
    (hv : g.moment σ j p < g.joint σ j p * p) : d j p = 0 := by
  rw [← e.bayes j p hj] at hv
  apply e.reject_of_lt (column_pos hm) hp
  by_contra hn
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hn) hj.le)) hv

/-- A buyer must accept a price strictly below all compatible cell means.
The upper endpoint may be any bound on the column. -/
theorem accept_below_column (e : g.Exact P σ d h) {i : I} {j : J} {p lo hi : ℝ}
    (hm : 0 < g.mass i j) (hp : 0 ≤ p) (hlt : p < lo)
    (hb : ∀ k, 0 < g.mass k j → g.value k j ∈ Set.Icc lo hi) :
    d j p = 1 :=
  e.accept_of_lt (column_pos hm) hp
    (hlt.trans_le (e.no_signaling j p lo hi (column_pos hm) hp hb).1)

/-- Safe deviation bound for every real nonnegative quote, including quotes
outside the equilibrium support. No separate deviation hypothesis is needed. -/
theorem safe_revenue (e : g.Exact P σ d h) {i : I} {p : ℝ} (lo hi : J → ℝ)
    (hp : 0 ≤ p)
    (hb : ∀ k j, 0 < g.mass k j → g.value k j ∈ Set.Icc (lo j) (hi j)) :
    p * (∑ j, if p < lo j then g.mass i j else 0) ≤ g.realized P σ d i := by
  classical
  by_cases hr : 0 < g.rowMass i
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hp).trans (e.seller i p hr hp)
    intro j _
    split_ifs with hj
    · by_cases hm : 0 < g.mass i j
      · rw [e.accept_below_column hm hp hj (fun k hk => hb k j hk), mul_one]
      · simp [le_antisymm (le_of_not_gt hm) (g.mass_nonneg i j)]
    · exact mul_nonneg (g.mass_nonneg i j) (e.accept_range j p).1
  · have hz : ∀ j, g.mass i j = 0 := by
      intro j
      apply le_antisymm _ (g.mass_nonneg i j)
      exact (Finset.single_le_sum (fun k _ => g.mass_nonneg i k) (mem_univ j)).trans
        (le_of_not_gt hr)
    simp [realized, revenue, hz]

/-- Different seller observations may use different safe deviations. -/
theorem total_safe_revenue (e : g.Exact P σ d h) (quote : I → ℝ) (lo hi : J → ℝ)
    (hp : ∀ i, 0 ≤ quote i)
    (hb : ∀ i j, 0 < g.mass i j → g.value i j ∈ Set.Icc (lo j) (hi j)) :
    (∑ i, quote i * (∑ j, if quote i < lo j then g.mass i j else 0)) ≤
      ∑ i, g.realized P σ d i :=
  sum_le_sum fun i _ => e.safe_revenue lo hi (hp i) hb

/-- Exact E2 implies every quote used with positive probability is individually
optimal, even though E2 only compares its mixture with pure deviations. -/
theorem quote_optimal (e : g.Exact P σ d h) {i : I} {p : ℝ}
    (hi : 0 < g.rowMass i) (huse : 0 < σ i p) :
    g.revenue d i p = g.realized P σ d i := by
  classical
  have hmem : p ∈ P := by
    by_contra hn
    rw [e.law_support i p hn] at huse
    exact (lt_irrefl _ huse)
  let loss : ℝ → ℝ := fun x => σ i x * (g.realized P σ d i - g.revenue d i x)
  have hnonneg : ∀ x ∈ P, 0 ≤ loss x := fun x hx =>
    mul_nonneg (e.law_nonneg i x) (sub_nonneg.mpr (e.seller i x hi (e.prices x hx)))
  have hsum : ∑ x ∈ P, loss x = 0 := by
    simp only [loss, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      e.law_sum i, one_mul, realized, sub_self]
  have hzero : loss p = 0 :=
    le_antisymm ((Finset.single_le_sum hnonneg hmem).trans_eq hsum) (hnonneg p hmem)
  have hd : g.realized P σ d i - g.revenue d i p = 0 :=
    (mul_eq_zero.mp hzero).resolve_left huse.ne'
  exact (sub_eq_zero.mp hd).symm

end Exact
end Game
end
end ResearchNotes.FiniteEquilibrium
