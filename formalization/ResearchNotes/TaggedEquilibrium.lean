import ResearchNotes.FiniteEquilibrium

/-!
# Observed public tags in the finite equilibrium model

Positive branch weights scale joint masses but do not change any interim
condition. Giving the tag to both sides forms a block-diagonal game.
Prices and deviations are still real; the two branch supports can differ.
-/

open scoped BigOperators
open Finset

namespace ResearchNotes.FiniteEquilibrium.Game

noncomputable section

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Scale the mass, retaining all cell means. -/
def scaled (g : Game I J) (t : ℝ) (ht : 0 ≤ t) : Game I J :=
  ⟨fun i j => t * g.mass i j, g.value, fun i j => mul_nonneg ht (g.mass_nonneg i j)⟩

omit [Fintype I] in
@[simp] theorem scaled_rowMass (g : Game I J) (t : ℝ) (ht : 0 ≤ t) (i : I) :
    (g.scaled t ht).rowMass i = t * g.rowMass i := by simp [rowMass, scaled, mul_sum]

omit [Fintype J] in
@[simp] theorem scaled_columnMass (g : Game I J) (t : ℝ) (ht : 0 ≤ t) (j : J) :
    (g.scaled t ht).columnMass j = t * g.columnMass j := by simp [columnMass, scaled, mul_sum]

omit [Fintype J] in
@[simp] theorem scaled_joint (g : Game I J) (t : ℝ) (ht : 0 ≤ t) (σ) (j : J) (p : ℝ) :
    (g.scaled t ht).joint σ j p = t * g.joint σ j p := by
  simp [joint, scaled, mul_sum, mul_assoc]

omit [Fintype J] in
@[simp] theorem scaled_moment (g : Game I J) (t : ℝ) (ht : 0 ≤ t) (σ) (j : J) (p : ℝ) :
    (g.scaled t ht).moment σ j p = t * g.moment σ j p := by
  simp [moment, scaled, mul_sum, mul_assoc]

omit [Fintype I] in
@[simp] theorem scaled_revenue (g : Game I J) (t : ℝ) (ht : 0 ≤ t) (d) (i : I) (p : ℝ) :
    (g.scaled t ht).revenue d i p = t * g.revenue d i p := by
  simp only [revenue, scaled, mul_assoc, ← mul_sum]
  ring

omit [Fintype I] in
@[simp] theorem scaled_realized (g : Game I J) (t : ℝ) (ht : 0 ≤ t) (P σ d) (i : I) :
    (g.scaled t ht).realized P σ d i = t * g.realized P σ d i := by
  simp only [realized, scaled_revenue, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem exact_scaled_iff (g : Game I J) {t : ℝ} (ht : 0 < t) (P σ d h) :
    (g.scaled t ht.le).Exact P σ d h ↔ g.Exact P σ d h := by
  have pos (a : ℝ) : 0 < t * a ↔ 0 < a := by
    constructor
    · intro ha
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le hn)) ha
    · exact mul_pos ht
  constructor <;> intro e
  · refine ⟨e.prices, e.law_nonneg, e.law_support, e.law_sum, e.accept_range, ?_, ?_, ?_, ?_⟩
    · intro j p hj hp
      apply e.buyer j p _ hp
      simpa [pos] using hj
    · intro i p hi hp
      have hi' : 0 < (g.scaled t ht.le).rowMass i := by simpa [pos] using hi
      have hh := e.seller i p hi' hp
      rw [scaled_revenue, scaled_realized] at hh
      exact le_of_mul_le_mul_left hh ht
    · intro j p hj
      have hj' : 0 < (g.scaled t ht.le).joint σ j p := by simpa [pos] using hj
      have hh := e.bayes j p hj'
      rw [scaled_joint, scaled_moment, mul_assoc] at hh
      exact mul_left_cancel₀ ht.ne' hh
    · intro j p a b hj hp hab
      have hj' : 0 < (g.scaled t ht.le).columnMass j := by simpa [pos] using hj
      exact e.no_signaling j p a b hj' hp fun i hi => hab i ((pos _).1 hi)
  · refine ⟨e.prices, e.law_nonneg, e.law_support, e.law_sum, e.accept_range, ?_, ?_, ?_, ?_⟩
    · intro j p hj hp
      exact e.buyer j p (by simpa [pos] using hj) hp
    · intro i p hi hp
      rw [scaled_revenue, scaled_realized]
      exact mul_le_mul_of_nonneg_left (e.seller i p (by simpa [pos] using hi) hp) ht.le
    · intro j p hj
      rw [scaled_joint, scaled_moment, mul_assoc,
        e.bayes j p (by simpa [pos] using hj)]
    · intro j p a b hj hp hab
      exact e.no_signaling j p a b (by simpa [pos] using hj) hp
        fun i hi => hab i ((pos _).2 hi)

/-- Two separate games with a public tag on each side's observation.
The means in zero-mass cross-tag cells are immaterial. -/
def tagged (g : Game I J) (f : Game K L) : Game (I ⊕ K) (J ⊕ L) where
  mass
    | .inl i, .inl j => g.mass i j
    | .inr i, .inr j => f.mass i j
    | _, _ => 0
  value
    | .inl i, .inl j => g.value i j
    | .inr i, .inr j => f.value i j
    | _, _ => 0
  mass_nonneg := fun i j => by
    cases i <;> cases j
    · exact g.mass_nonneg _ _
    · exact le_rfl
    · exact le_rfl
    · exact f.mass_nonneg _ _

variable (g : Game I J) (f : Game K L)

omit [Fintype I] [Fintype K] in
@[simp] theorem tagged_row_left (i : I) :
    (g.tagged f).rowMass (.inl i) = g.rowMass i := by simp [rowMass, Fintype.sum_sum_type, tagged]

omit [Fintype I] [Fintype K] in
@[simp] theorem tagged_row_right (i : K) :
    (g.tagged f).rowMass (.inr i) = f.rowMass i := by simp [rowMass, Fintype.sum_sum_type, tagged]

omit [Fintype J] [Fintype L] in
@[simp] theorem tagged_column_left (j : J) :
    (g.tagged f).columnMass (.inl j) = g.columnMass j := by
  simp [columnMass, Fintype.sum_sum_type, tagged]

omit [Fintype J] [Fintype L] in
@[simp] theorem tagged_column_right (j : L) :
    (g.tagged f).columnMass (.inr j) = f.columnMass j := by
  simp [columnMass, Fintype.sum_sum_type, tagged]

omit [Fintype J] [Fintype L] in
@[simp] theorem tagged_joint_left (σ : I ⊕ K → ℝ → ℝ) (j : J) (p : ℝ) :
    (g.tagged f).joint σ (.inl j) p = g.joint (σ ∘ Sum.inl) j p := by
  simp [joint, Fintype.sum_sum_type, tagged]

omit [Fintype J] [Fintype L] in
@[simp] theorem tagged_joint_right (σ : I ⊕ K → ℝ → ℝ) (j : L) (p : ℝ) :
    (g.tagged f).joint σ (.inr j) p = f.joint (σ ∘ Sum.inr) j p := by
  simp [joint, Fintype.sum_sum_type, tagged]

omit [Fintype J] [Fintype L] in
@[simp] theorem tagged_moment_left (σ : I ⊕ K → ℝ → ℝ) (j : J) (p : ℝ) :
    (g.tagged f).moment σ (.inl j) p = g.moment (σ ∘ Sum.inl) j p := by
  simp [moment, Fintype.sum_sum_type, tagged]

omit [Fintype J] [Fintype L] in
@[simp] theorem tagged_moment_right (σ : I ⊕ K → ℝ → ℝ) (j : L) (p : ℝ) :
    (g.tagged f).moment σ (.inr j) p = f.moment (σ ∘ Sum.inr) j p := by
  simp [moment, Fintype.sum_sum_type, tagged]

omit [Fintype I] [Fintype K] in
@[simp] theorem tagged_revenue_left (d : J ⊕ L → ℝ → ℝ) (i : I) (p : ℝ) :
    (g.tagged f).revenue d (.inl i) p = g.revenue (d ∘ Sum.inl) i p := by
  simp [revenue, Fintype.sum_sum_type, tagged]

omit [Fintype I] [Fintype K] in
@[simp] theorem tagged_revenue_right (d : J ⊕ L → ℝ → ℝ) (i : K) (p : ℝ) :
    (g.tagged f).revenue d (.inr i) p = f.revenue (d ∘ Sum.inr) i p := by
  simp [revenue, Fintype.sum_sum_type, tagged]

omit [Fintype I] [Fintype K] in
@[simp] theorem tagged_realized_left (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ)
    (d : J ⊕ L → ℝ → ℝ) (i : I) :
    (g.tagged f).realized P σ d (.inl i) = g.realized P (σ ∘ Sum.inl) (d ∘ Sum.inl) i := by
  simp [realized]

omit [Fintype I] [Fintype K] in
@[simp] theorem tagged_realized_right (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ)
    (d : J ⊕ L → ℝ → ℝ) (i : K) :
    (g.tagged f).realized P σ d (.inr i) = f.realized P (σ ∘ Sum.inr) (d ∘ Sum.inr) i := by
  simp [realized]

/-- Exact E1–E4 decompose if both players see the same public tag. -/
theorem exact_tagged_iff (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ)
    (d h : J ⊕ L → ℝ → ℝ) :
    (g.tagged f).Exact P σ d h ↔
      g.Exact P (σ ∘ Sum.inl) (d ∘ Sum.inl) (h ∘ Sum.inl) ∧
      f.Exact P (σ ∘ Sum.inr) (d ∘ Sum.inr) (h ∘ Sum.inr) := by
  constructor
  · intro e
    constructor
    · refine ⟨e.prices, fun i => e.law_nonneg (.inl i),
        fun i => e.law_support (.inl i), fun i => e.law_sum (.inl i),
        fun j => e.accept_range (.inl j), ?_, ?_, ?_, ?_⟩
      · intro j p hj hp
        exact e.buyer (.inl j) p (by simpa using hj) hp
      · intro i p hi hp
        simpa using e.seller (.inl i) p (by simpa using hi) hp
      · intro j p hj
        simpa using e.bayes (.inl j) p (by simpa using hj)
      · intro j p a b hj hp hab
        apply e.no_signaling (.inl j) p a b (by simpa using hj) hp
        intro i hi
        cases i with
        | inl i => exact hab i hi
        | inr i => exact (lt_irrefl (0 : ℝ) hi).elim
    · refine ⟨e.prices, fun i => e.law_nonneg (.inr i),
        fun i => e.law_support (.inr i), fun i => e.law_sum (.inr i),
        fun j => e.accept_range (.inr j), ?_, ?_, ?_, ?_⟩
      · intro j p hj hp
        exact e.buyer (.inr j) p (by simpa using hj) hp
      · intro i p hi hp
        simpa using e.seller (.inr i) p (by simpa using hi) hp
      · intro j p hj
        simpa using e.bayes (.inr j) p (by simpa using hj)
      · intro j p a b hj hp hab
        apply e.no_signaling (.inr j) p a b (by simpa using hj) hp
        intro i hi
        cases i with
        | inl i => exact (lt_irrefl (0 : ℝ) hi).elim
        | inr i => exact hab i hi
  · rintro ⟨e, e'⟩
    refine ⟨e.prices, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i with
      | inl i => exact e.law_nonneg i
      | inr i => exact e'.law_nonneg i
    · intro i
      cases i with
      | inl i => exact e.law_support i
      | inr i => exact e'.law_support i
    · intro i
      cases i with
      | inl i => exact e.law_sum i
      | inr i => exact e'.law_sum i
    · intro j
      cases j with
      | inl j => exact e.accept_range j
      | inr j => exact e'.accept_range j
    · intro j p hj hp
      cases j with
      | inl j => exact e.buyer j p (by simpa using hj) hp
      | inr j => exact e'.buyer j p (by simpa using hj) hp
    · intro i p hi hp
      cases i with
      | inl i => simpa using e.seller i p (by simpa using hi) hp
      | inr i => simpa using e'.seller i p (by simpa using hi) hp
    · intro j p hj
      cases j with
      | inl j => simpa using e.bayes j p (by simpa using hj)
      | inr j => simpa using e'.bayes j p (by simpa using hj)
    · intro j p a b hj hp hab
      cases j with
      | inl j => exact e.no_signaling j p a b (by simpa using hj) hp fun i hi => hab (.inl i) hi
      | inr j => exact e'.no_signaling j p a b (by simpa using hj) hp fun i hi => hab (.inr i) hi

/-- Enlarging a finite support witness by unused nonnegative prices. -/
theorem exact_enlarge (g : Game I J) {P Q : Finset ℝ} {σ d h}
    (e : g.Exact P σ d h) (hsub : P ⊆ Q) (hn : ∀ p ∈ Q, 0 ≤ p) :
    g.Exact Q σ d h := by
  have hz (i : I) (p : ℝ) (hp : p ∉ P) : σ i p * g.revenue d i p = 0 := by
    rw [e.law_support i p hp, zero_mul]
  have hr (i : I) : g.realized P σ d i = g.realized Q σ d i :=
    Finset.sum_subset hsub fun p _ hp => hz i p hp
  refine ⟨hn, e.law_nonneg, fun i p hp => e.law_support i p fun hp' => hp (hsub hp'),
    ?_, e.accept_range, e.buyer, ?_, e.bayes, e.no_signaling⟩
  · intro i
    rw [← Finset.sum_subset hsub (fun p _ hp => e.law_support i p hp)]
    exact e.law_sum i
  · intro i p hi hp
    rw [← hr i]
    exact e.seller i p hi hp

/-- Restricting a lottery equilibrium to either positive branch recovers
the unscaled exact conditions; conversely these restrictions suffice. -/
theorem exact_public_mix_iff {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ) (d h : J ⊕ L → ℝ → ℝ) :
    ((g.scaled t ht.le).tagged (f.scaled (1 - t) (sub_nonneg.mpr hu.le))).Exact P σ d h ↔
      g.Exact P (σ ∘ Sum.inl) (d ∘ Sum.inl) (h ∘ Sum.inl) ∧
      f.Exact P (σ ∘ Sum.inr) (d ∘ Sum.inr) (h ∘ Sum.inr) := by
  rw [exact_tagged_iff, exact_scaled_iff g ht, exact_scaled_iff f (sub_pos.mpr hu)]

/-- Exact equilibrium gluing for two positive observable lottery branches;
the common finite price support is the union of the branch supports. -/
theorem exact_public_mix {t : ℝ} (ht : 0 < t) (hu : t < 1)
    {P Q : Finset ℝ} {σ υ d e h k}
    (hg : g.Exact P σ d h) (hf : f.Exact Q υ e k) :
    ((g.scaled t ht.le).tagged (f.scaled (1 - t) (sub_nonneg.mpr hu.le))).Exact
      (P ∪ Q) (Sum.elim σ υ) (Sum.elim d e) (Sum.elim h k) := by
  classical
  have hn : ∀ p ∈ P ∪ Q, 0 ≤ p := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hg.prices p) (hf.prices p)
  apply (exact_public_mix_iff g f ht hu _ _ _ _).2
  exact ⟨exact_enlarge g hg subset_union_left hn, exact_enlarge f hf subset_union_right hn⟩


/-- Ex-ante seller revenue with the original joint masses. -/
def sellerTotal (g : Game I J) (P : Finset ℝ) (σ : I → ℝ → ℝ) (d : J → ℝ → ℝ) : ℝ :=
  ∑ i, g.realized P σ d i

/-- Ex-ante buyer surplus, using joint cell means, not off-path beliefs. -/
def buyerTotal (g : Game I J) (P : Finset ℝ) (σ : I → ℝ → ℝ) (d : J → ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ p ∈ P, g.mass i j * (σ i p * (d j p * (g.value i j - p)))

theorem sellerTotal_public_mix {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ) (d : J ⊕ L → ℝ → ℝ) :
    ((g.scaled t ht).tagged (f.scaled (1 - t) (sub_nonneg.mpr hu))).sellerTotal P σ d =
      t * g.sellerTotal P (σ ∘ Sum.inl) (d ∘ Sum.inl) +
        (1 - t) * f.sellerTotal P (σ ∘ Sum.inr) (d ∘ Sum.inr) := by
  simp [sellerTotal, Fintype.sum_sum_type, Finset.mul_sum]

theorem buyerTotal_public_mix {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ) (d : J ⊕ L → ℝ → ℝ) :
    ((g.scaled t ht).tagged (f.scaled (1 - t) (sub_nonneg.mpr hu))).buyerTotal P σ d =
      t * g.buyerTotal P (σ ∘ Sum.inl) (d ∘ Sum.inl) +
        (1 - t) * f.buyerTotal P (σ ∘ Sum.inr) (d ∘ Sum.inr) := by
  simp [buyerTotal, Fintype.sum_sum_type, tagged, scaled, Finset.mul_sum, mul_assoc]

end
end ResearchNotes.FiniteEquilibrium.Game
