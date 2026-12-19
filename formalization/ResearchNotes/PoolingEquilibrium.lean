import ResearchNotes.FiniteEquilibrium

/-!
# An exact finite test for pooled pricing

A proposed common quote can be checked against finitely many column minima
even when any real price is a permissible deviation. This is an existence
criterion, not a result about all equilibrium outcomes.
-/
open Finset
open scoped BigOperators

namespace ResearchNotes.FiniteEquilibrium.Game
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable (g : Game I J)

def cutoffMass (cut : J → ℝ) (i : I) (b : ℝ) : ℝ :=
  ∑ j, if b ≤ cut j then g.mass i j else 0

def poolLaw (p : ℝ) (_ : I) (q : ℝ) : ℝ := if q = p then 1 else 0

omit [Fintype I] in
/-- Every strict-threshold deviation is bounded by a weak-threshold quote at
one of the finitely many cutoff values, or by zero. -/
theorem strict_deviation_le_of_cutoffs {i : I} (lo : J → ℝ) {q R : ℝ}
    (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hcut : ∀ j, 0 < lo j → lo j * g.cutoffMass lo i (lo j) ≤ R) :
    q * (∑ j, if q < lo j then g.mass i j else 0) ≤ R := by
  classical
  let S := (univ.filter fun j : J => q < lo j).image lo
  by_cases hS : S.Nonempty
  · obtain ⟨k, hk, he⟩ := mem_image.mp (min'_mem S hS)
    have hqk : q < lo k := (mem_filter.mp hk).2
    have hsub : (∑ j, if q < lo j then g.mass i j else 0) ≤
        g.cutoffMass lo i (lo k) := by
      apply sum_le_sum
      intro j _
      by_cases hj : q < lo j
      · have hm : lo k ≤ lo j := by
          rw [he]
          exact min'_le S _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩)
        simp [hj, hm]
      · simp [hj, apply_ite (fun x : ℝ => 0 ≤ x), g.mass_nonneg]
    have hn : 0 ≤ ∑ j, if q < lo j then g.mass i j else 0 :=
      sum_nonneg fun j _ => by split <;> simp [g.mass_nonneg]
    exact ((mul_le_mul_of_nonneg_right hqk.le hn).trans
      (mul_le_mul_of_nonneg_left hsub (hq.trans hqk.le))).trans
        (hcut k (hq.trans_lt hqk))
  · have hn (j : J) : ¬ q < lo j := by
      intro hj
      exact hS ⟨lo j, mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩⟩
    simpa [hn] using hR

namespace Exact
variable {g} {P : Finset ℝ} {σ : I → ℝ → ℝ} {d h : J → ℝ → ℝ}

/-- A seller can approach a feasible cutoff from below; no assumption about
acceptance at indifference is needed for this equilibrium lower bound. -/
theorem weak_cutoff_le (e : g.Exact P σ d h) {i : I} {b : ℝ} (lo hi : J → ℝ)
    (hb : 0 < b)
    (hbounds : ∀ k j, 0 < g.mass k j → g.value k j ∈ Set.Icc (lo j) (hi j)) :
    b * g.cutoffMass lo i b ≤ g.realized P σ d i := by
  classical
  let A := g.cutoffMass lo i b
  let R := g.realized P σ d i
  change b * A ≤ R
  have hn : 0 ≤ R := by simpa using e.safe_revenue (i := i) lo hi (p := 0) le_rfl hbounds
  by_contra h
  have hh : R < b * A := lt_of_not_ge h
  have ha : 0 < A := by
    by_contra hA
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hA)))
      (hn.trans_lt hh)
  let q := (R / A + b) / 2
  have hdiv : R / A < b := (div_lt_iff₀ ha).2 hh
  have hq : 0 ≤ q := div_nonneg (add_nonneg (div_nonneg hn ha.le) hb.le) (by norm_num)
  have hqb : q < b := by dsimp [q]; linarith
  have hsub : A ≤ ∑ j, if q < lo j then g.mass i j else 0 := by
    apply sum_le_sum
    intro j _
    by_cases hj : b ≤ lo j
    · simp [hj, hqb.trans_le hj]
    · simp [hj, apply_ite (fun x : ℝ => 0 ≤ x), g.mass_nonneg]
  have hs := (mul_le_mul_of_nonneg_left hsub hq).trans (e.safe_revenue lo hi hq hbounds)
  have hqa : q * A = (R + b * A) / 2 := by
    dsimp [q]
    rw [div_mul_eq_mul_div₀, add_mul, div_mul_cancel₀ _ ha.ne']
  change q * A ≤ R at hs
  linarith

end Exact

private def pooledAccept (v lo : J → ℝ) (p : ℝ) (j : J) (q : ℝ) : ℝ :=
  if q = p then (if p ≤ v j then 1 else 0) else (if q < lo j then 1 else 0)

private def pooledBelief (v lo : J → ℝ) (p : ℝ) (j : J) (q : ℝ) : ℝ :=
  if q = p then v j else lo j

variable {g}

omit [Fintype J] in
private theorem pooled_mean_mem (v : J → ℝ)
    (hBayes : ∀ j, g.columnMass j * v j = ∑ i, g.mass i j * g.value i j)
    (j : J) (a b : ℝ) (hj : 0 < g.columnMass j)
    (hb : ∀ i, 0 < g.mass i j → g.value i j ∈ Set.Icc a b) :
    v j ∈ Set.Icc a b := by
  have h (i : I) : g.mass i j * a ≤ g.mass i j * g.value i j ∧
      g.mass i j * g.value i j ≤ g.mass i j * b := by
    by_cases hm : 0 < g.mass i j
    · exact ⟨mul_le_mul_of_nonneg_left (hb i hm).1 hm.le,
        mul_le_mul_of_nonneg_left (hb i hm).2 hm.le⟩
    · simp [le_antisymm (le_of_not_gt hm) (g.mass_nonneg i j)]
  have hleft : g.columnMass j * a ≤ g.columnMass j * v j := by
    rw [hBayes, columnMass, Finset.sum_mul]
    exact sum_le_sum fun i _ => (h i).1
  have hright : g.columnMass j * v j ≤ g.columnMass j * b := by
    rw [hBayes, columnMass, Finset.sum_mul]
    exact sum_le_sum fun i _ => (h i).2
  constructor
  · by_contra hn
    exact (not_lt_of_ge hleft) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hj)
  · by_contra hn
    exact (not_lt_of_ge hright) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hj)

/-- With pessimistic off-path means and rejection at off-path ties, checking
the finitely many column cutoffs suffices to construct a pooling equilibrium. -/
theorem pooling_exists_of_cutoffs {p : ℝ} (v lo : J → ℝ) (hp : 0 ≤ p)
    (hBayes : ∀ j, g.columnMass j * v j = ∑ i, g.mass i j * g.value i j)
    (hlo : ∀ j, 0 < g.columnMass j → ∃ i, 0 < g.mass i j ∧ lo j = g.value i j)
    (hcut : ∀ i, 0 < g.rowMass i → ∀ j, 0 < lo j →
      lo j * g.cutoffMass lo i (lo j) ≤ p * g.cutoffMass v i p) :
    ∃ d h, g.Exact {p} (poolLaw p) d h := by
  classical
  refine ⟨pooledAccept v lo p, pooledBelief v lo p, ?_⟩
  constructor
  · intro q hq
    simpa [mem_singleton.mp hq] using hp
  · intro i q
    simp [poolLaw, apply_ite (fun x : ℝ => 0 ≤ x)]
  · intro i q hq
    have hne : q ≠ p := fun he => hq (mem_singleton.mpr he)
    simp [poolLaw, hne]
  · simp [poolLaw]
  · intro j q
    unfold pooledAccept
    split <;> split <;> norm_num
  · intro j q _ _
    by_cases hq : q = p
    · subst q
      by_cases hv : p ≤ v j
      · simp [pooledBelief, pooledAccept, hv]
      · simp [pooledBelief, pooledAccept, hv, max_eq_right (sub_nonpos.mpr (le_of_not_ge hv))]
    · by_cases hv : q < lo j
      · simp [pooledBelief, pooledAccept, hq, hv, max_eq_left (sub_nonneg.mpr hv.le)]
      · simp [pooledBelief, pooledAccept, hq, hv, max_eq_right (sub_nonpos.mpr (le_of_not_gt hv))]
  · intro i q hi hq
    have he : g.realized {p} (poolLaw p) (pooledAccept v lo p) i =
        p * g.cutoffMass v i p := by
      simp [realized, revenue, poolLaw, pooledAccept, cutoffMass, mul_ite]
    by_cases heq : q = p
    · subst q
      simp [realized, poolLaw]
    · rw [he]
      simpa [revenue, pooledAccept, heq, mul_ite] using
        g.strict_deviation_le_of_cutoffs lo hq
          (mul_nonneg hp (sum_nonneg (fun j _ => by split <;> simp [g.mass_nonneg])))
          (hcut i hi)
  · intro j q hj
    by_cases hq : q = p
    · subst q
      simpa [joint, moment, poolLaw, pooledBelief, columnMass] using hBayes j
    · simp [joint, poolLaw, hq] at hj
  · intro j q a b hj _ hb
    by_cases he : q = p
    · simpa [pooledBelief, he] using pooled_mean_mem v hBayes j a b hj hb
    · obtain ⟨i, hi, hli⟩ := hlo j hj
      simpa [pooledBelief, he, hli] using hb i hi

/-- The test is necessary even with arbitrary on- and off-path tie-breaking. -/
theorem pooling_cutoffs_of_exists {p : ℝ} {d h : J → ℝ → ℝ}
    (e : g.Exact {p} (poolLaw p) d h) (v lo hi : J → ℝ) (hp : 0 ≤ p)
    (hBayes : ∀ j, g.columnMass j * v j = ∑ i, g.mass i j * g.value i j)
    (hbounds : ∀ i j, 0 < g.mass i j → g.value i j ∈ Set.Icc (lo j) (hi j))
    (i : I) (j : J) (hj : 0 < lo j) :
    lo j * g.cutoffMass lo i (lo j) ≤ p * g.cutoffMass v i p := by
  classical
  refine (e.weak_cutoff_le lo hi hj hbounds).trans ?_
  simp only [realized, sum_singleton, poolLaw, ite_true, one_mul, revenue, cutoffMass]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) hp
  intro k _
  by_cases hv : p ≤ v k
  · rw [if_pos hv]
    exact mul_le_of_le_one_right (g.mass_nonneg i k) (e.accept_range k p).2
  · rw [if_neg hv]
    by_cases hm : 0 < g.mass i k
    · have hc : 0 < g.columnMass k :=
        hm.trans_le (Finset.single_le_sum (fun l _ => g.mass_nonneg l k) (mem_univ i))
      have hbay := e.bayes k p (by simpa [joint, poolLaw, columnMass] using hc)
      have he : g.columnMass k * h k p = g.columnMass k * v k := by
        rw [hBayes]
        simpa [joint, moment, poolLaw, columnMass] using hbay
      have heq : h k p = v k := mul_left_cancel₀ hc.ne' he
      have hlt : h k p < p := by rw [heq]; exact lt_of_not_ge hv
      rw [e.reject_of_lt hc hp hlt, mul_zero]
    · simp [le_antisymm (le_of_not_gt hm) (g.mass_nonneg i k)]

/-- A finite list of inequalities characterizes existence of a pooled exact
equilibrium at the proposed quote, in the posterior-mean game. -/
theorem pooling_iff {p : ℝ} (v lo hi : J → ℝ) (hp : 0 ≤ p)
    (hBayes : ∀ j, g.columnMass j * v j = ∑ i, g.mass i j * g.value i j)
    (hlo : ∀ j, 0 < g.columnMass j → ∃ i, 0 < g.mass i j ∧ lo j = g.value i j)
    (hbounds : ∀ i j, 0 < g.mass i j → g.value i j ∈ Set.Icc (lo j) (hi j)) :
    (∃ d h, g.Exact {p} (poolLaw p) d h) ↔
      ∀ i, 0 < g.rowMass i → ∀ j, 0 < lo j →
        lo j * g.cutoffMass lo i (lo j) ≤ p * g.cutoffMass v i p := by
  constructor
  · rintro ⟨d, h, e⟩ i _ j hj
    exact pooling_cutoffs_of_exists e v lo hi hp hBayes hbounds i j hj
  · exact pooling_exists_of_cutoffs v lo hp hBayes hlo

end
end ResearchNotes.FiniteEquilibrium.Game
