import ResearchNotes.TaggedEquilibrium
import ResearchNotes.PublicLottery

/-!
# Public tags with interim incentive tolerances

The seller's tolerance is multiplied by its observation mass. The buyer's
tolerance applies to utility conditional on its information and quote,
including deviations. Bayes and the support interval restriction stay exact.
-/

open scoped BigOperators
open Finset

namespace ResearchNotes.FiniteEquilibrium.Game

noncomputable section

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

structure Interim (g : Game I J) (δ : ℝ) (P : Finset ℝ) (σ : I → ℝ → ℝ) (d h : J → ℝ → ℝ) : Prop where
  prices : ∀ p ∈ P, 0 ≤ p
  law_nonneg : ∀ i p, 0 ≤ σ i p
  law_support : ∀ i p, p ∉ P → σ i p = 0
  law_sum : ∀ i, ∑ p ∈ P, σ i p = 1
  accept_range : ∀ j p, d j p ∈ Set.Icc (0 : ℝ) 1
  buyer : ∀ j p, 0 < g.columnMass j → 0 ≤ p →
    max (h j p - p) 0 ≤ d j p * (h j p - p) + δ
  seller : ∀ i p, 0 < g.rowMass i → 0 ≤ p →
    g.revenue d i p ≤ g.realized P σ d i + g.rowMass i * δ
  bayes : ∀ j p, 0 < g.joint σ j p →
    g.joint σ j p * h j p = g.moment σ j p
  no_signaling : ∀ j p a b, 0 < g.columnMass j → 0 ≤ p →
    (∀ i, 0 < g.mass i j → g.value i j ∈ Set.Icc a b) → h j p ∈ Set.Icc a b

theorem interim_scaled_iff (g : Game I J) {t : ℝ} (ht : 0 < t) (δ : ℝ) (P σ d h) :
    (g.scaled t ht.le).Interim δ P σ d h ↔ g.Interim δ P σ d h := by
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
      rw [scaled_revenue, scaled_realized, scaled_rowMass, mul_assoc, ← mul_add] at hh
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
      rw [scaled_revenue, scaled_realized, scaled_rowMass, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (e.seller i p (by simpa [pos] using hi) hp) ht.le
    · intro j p hj
      rw [scaled_joint, scaled_moment, mul_assoc,
        e.bayes j p (by simpa [pos] using hj)]
    · intro j p a b hj hp hab
      exact e.no_signaling j p a b (by simpa [pos] using hj) hp
        fun i hi => hab i ((pos _).2 hi)

theorem interim_zero_iff (g : Game I J) (P σ d h) :
    g.Interim 0 P σ d h ↔ g.Exact P σ d h := by
  constructor <;> intro e
  all_goals
    exact ⟨e.prices, e.law_nonneg, e.law_support, e.law_sum, e.accept_range,
      by simpa using e.buyer, by simpa using e.seller, e.bayes, e.no_signaling⟩

theorem interim_mono (g : Game I J) {P σ d h} {δ ε : ℝ}
    (eqm : g.Interim δ P σ d h) (hδ : δ ≤ ε) : g.Interim ε P σ d h := by
  refine ⟨eqm.prices, eqm.law_nonneg, eqm.law_support, eqm.law_sum, eqm.accept_range,
    ?_, ?_, eqm.bayes, eqm.no_signaling⟩
  · intro j p hj hp
    exact (eqm.buyer j p hj hp).trans (add_le_add_right hδ _)
  · intro i p hi hp
    exact (eqm.seller i p hi hp).trans (add_le_add_right (mul_le_mul_of_nonneg_left hδ hi.le) _)

variable (g : Game I J) (f : Game K L)

theorem interim_tagged_iff (δ : ℝ) (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ)
    (d h : J ⊕ L → ℝ → ℝ) :
    (g.tagged f).Interim δ P σ d h ↔
      g.Interim δ P (σ ∘ Sum.inl) (d ∘ Sum.inl) (h ∘ Sum.inl) ∧
      f.Interim δ P (σ ∘ Sum.inr) (d ∘ Sum.inr) (h ∘ Sum.inr) := by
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

theorem interim_enlarge (g : Game I J) {δ : ℝ} {P Q : Finset ℝ} {σ d h}
    (e : g.Interim δ P σ d h) (hsub : P ⊆ Q) (hn : ∀ p ∈ Q, 0 ≤ p) :
    g.Interim δ Q σ d h := by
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

theorem interim_public_mix_iff {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (δ : ℝ) (P : Finset ℝ) (σ : I ⊕ K → ℝ → ℝ) (d h : J ⊕ L → ℝ → ℝ) :
    ((g.scaled t ht.le).tagged (f.scaled (1 - t) (sub_nonneg.mpr hu.le))).Interim δ P σ d h ↔
      g.Interim δ P (σ ∘ Sum.inl) (d ∘ Sum.inl) (h ∘ Sum.inl) ∧
      f.Interim δ P (σ ∘ Sum.inr) (d ∘ Sum.inr) (h ∘ Sum.inr) := by
  rw [interim_tagged_iff, interim_scaled_iff g ht, interim_scaled_iff f (sub_pos.mpr hu)]

theorem interim_public_mix {t : ℝ} (ht : 0 < t) (hu : t < 1)
    {δ : ℝ} {P Q : Finset ℝ} {σ υ d e h k}
    (hg : g.Interim δ P σ d h) (hf : f.Interim δ Q υ e k) :
    ((g.scaled t ht.le).tagged (f.scaled (1 - t) (sub_nonneg.mpr hu.le))).Interim δ
      (P ∪ Q) (Sum.elim σ υ) (Sum.elim d e) (Sum.elim h k) := by
  classical
  have hn : ∀ p ∈ P ∪ Q, 0 ≤ p := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hg.prices p) (hf.prices p)
  apply (interim_public_mix_iff g f ht hu δ _ _ _ _).2
  exact ⟨interim_enlarge g hg subset_union_left hn, interim_enlarge f hf subset_union_right hn⟩

open ResearchNotes.DistributivePower

/-- Payoffs of finite-support interim equilibria, at unrestricted deviation prices. -/
def interimPayoffs (g : Game I J) (δ : ℝ) : Set Payoff :=
  {v | ∃ P σ d h, g.Interim δ P σ d h ∧ v = (g.buyerTotal P σ d, g.sellerTotal P σ d)}

theorem interimPayoffs_mono (g : Game I J) : Monotone g.interimPayoffs := by
  intro δ ε hδε v hv
  obtain ⟨P, σ, d, h, he, hv⟩ := hv
  exact ⟨P, σ, d, h, g.interim_mono he hδε, hv⟩

/-- Every joint payoff decomposes into branch payoffs at the *same* tolerance. -/
theorem interimPayoffs_public_restrict {t : ℝ} (ht : 0 < t) (hu : t < 1)
    {δ : ℝ} {v : Payoff}
    (hv : v ∈ ((g.scaled t ht.le).tagged
      (f.scaled (1-t) (sub_nonneg.mpr hu.le))).interimPayoffs δ) :
    ∃ x ∈ g.interimPayoffs δ, ∃ y ∈ f.interimPayoffs δ, v = payoffMix t x y := by
  obtain ⟨P, σ, d, h, he, rfl⟩ := hv
  obtain ⟨hg, hf⟩ := (g.interim_public_mix_iff f ht hu δ P σ d h).1 he
  refine ⟨_, ⟨P, _, _, _, hg, rfl⟩, _, ⟨P, _, _, _, hf, rfl⟩, ?_⟩
  apply Prod.ext
  · exact g.buyerTotal_public_mix f ht.le hu.le P σ d
  · exact g.sellerTotal_public_mix f ht.le hu.le P σ d

/-- Nonempty equilibrium payoff sets glue, including at zero tolerance. -/
theorem interimPayoffs_public_nonempty {t : ℝ} (ht : 0 < t) (hu : t < 1)
    {δ : ℝ} (hg : (g.interimPayoffs δ).Nonempty) (hf : (f.interimPayoffs δ).Nonempty) :
    (((g.scaled t ht.le).tagged
      (f.scaled (1-t) (sub_nonneg.mpr hu.le))).interimPayoffs δ).Nonempty := by
  obtain ⟨_, P, σ, d, h, eg, _⟩ := hg
  obtain ⟨_, Q, υ, e, k, ef, _⟩ := hf
  exact ⟨_, _, _, _, _, g.interim_public_mix f ht hu eg ef, rfl⟩

/-- A fixed policy's exact feasibility and all-equilibrium payoff guarantee
at a given precision and interim tolerance. -/
def guarantees (g : Game I J) (ε η : ℝ) (z : Payoff) : Prop :=
  (g.interimPayoffs 0).Nonempty ∧
    ∀ δ ∈ Set.Icc 0 η, ∀ v ∈ g.interimPayoffs δ, payoffClose ε v z

/-- The finite E1–E4 model verifies the public-mixing step for robust
implementation, with the minimum of the original tolerance cutoffs. -/
theorem guarantees_public_mix {t ε α β : ℝ} (ht : 0 < t) (hu : t < 1)
    {x y : Payoff} (hg : g.guarantees ε α x) (hf : f.guarantees ε β y) :
    ((g.scaled t ht.le).tagged
      (f.scaled (1-t) (sub_nonneg.mpr hu.le))).guarantees ε (min α β) (payoffMix t x y) := by
  refine ⟨g.interimPayoffs_public_nonempty f ht hu hg.1 hf.1, ?_⟩
  intro δ hδ v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := g.interimPayoffs_public_restrict f ht hu hv
  exact payoffClose_mix ⟨ht.le, hu.le⟩
    (hg.2 _ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ _ ha)
    (hf.2 _ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ _ hb)

/-- Direct Definition 2 closure for two families of finite games when the
platform publicly randomizes between their policies. -/
theorem robustlyImplements_public_interim {A B : Type*}
    (left : A → Game I J) (right : B → Game K L)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) {x y : Payoff}
    (hx : robustlyImplements (fun a => (left a).interimPayoffs) x)
    (hy : robustlyImplements (fun b => (right b).interimPayoffs) y) :
    robustlyImplements (fun ab : A × B =>
      (((left ab.1).scaled t ht.le).tagged
        ((right ab.2).scaled (1-t) (sub_nonneg.mpr hu.le))).interimPayoffs)
      (payoffMix t x y) := by
  intro ε hε
  obtain ⟨a, α, hα, ha₀, ha⟩ := hx ε hε
  obtain ⟨b, β, hβ, hb₀, hb⟩ := hy ε hε
  have hg : (left a).guarantees ε α x := ⟨ha₀, ha⟩
  have hf : (right b).guarantees ε β y := ⟨hb₀, hb⟩
  have he := (left a).guarantees_public_mix (right b) ht hu hg hf
  exact ⟨(a, b), min α β, lt_min hα hβ, he.1, he.2⟩

/-- Buyer tolerance bounds realized payment even for unbounded deviations. -/
theorem Interim.price_mul_accept_le {g : Game I J} {P σ d h} {δ V : ℝ}
    (e : g.Interim δ P σ d h) {j : J} {p : ℝ}
    (hj : 0 < g.columnMass j) (hp : 0 ≤ p) (hV : 0 ≤ V)
    (hb : h j p ≤ V) : p * d j p ≤ V + δ := by
  have hd := e.accept_range j p
  have hr := (le_max_right (h j p - p) 0).trans (e.buyer j p hj hp)
  have hv : d j p * h j p ≤ V :=
    (mul_le_mul_of_nonneg_left hb hd.1).trans (mul_le_of_le_one_left hV hd.2)
  nlinarith only [hr, hv]

/-- Under bounded compatible cell values, the payment bound follows from
E1 and E4, regardless of the price support of equilibrium play. -/
theorem Interim.price_mul_accept_le_of_bounds {g : Game I J} {P σ d h} {δ V : ℝ}
    (e : g.Interim δ P σ d h) {j : J} {p : ℝ}
    (hj : 0 < g.columnMass j) (hp : 0 ≤ p) (hV : 0 ≤ V)
    (hb : ∀ i, 0 < g.mass i j → g.value i j ∈ Set.Icc (0 : ℝ) V) :
    p * d j p ≤ V + δ :=
  e.price_mul_accept_le hj hp hV (e.no_signaling j p 0 V hj hp hb).2

/-- With a strict value cushion, approximate buyer obedience gives a
uniform acceptance floor. No assumption on whether the quote is on path. -/
theorem Interim.accept_of_margin {g : Game I J} {P σ d h} {δ m p : ℝ}
    (e : g.Interim δ P σ d h) {j : J} (hj : 0 < g.columnMass j)
    (hp : 0 ≤ p) (hm : 0 < m) (hv : p + m ≤ h j p) :
    1 - δ / m ≤ d j p := by
  have hg : m ≤ h j p - p := by linarith
  have hr := e.buyer j p hj hp
  rw [max_eq_left (le_of_lt (hm.trans_le hg))] at hr
  have hdd : 0 ≤ 1 - d j p := sub_nonneg.mpr (e.accept_range j p).2
  have h1 : m * (1 - d j p) ≤ (h j p - p) * (1 - d j p) :=
    mul_le_mul_of_nonneg_right hg hdd
  have h2 : m * (1 - d j p) ≤ δ := by nlinarith only [h1, hr]
  have h3 : 1 - d j p ≤ δ / m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using h2)
  linarith

/-- The finite-model secure-revenue lower bound with small mistakes. The
margin makes the guarantee uniform over buyer beliefs and quote support. -/
theorem Interim.safe_revenue_margin {g : Game I J} {P σ d h} {δ m p : ℝ}
    (e : g.Interim δ P σ d h) {i : I} (lo hi : J → ℝ)
    (hp : 0 ≤ p) (hm : 0 < m)
    (hb : ∀ k j, 0 < g.mass k j → g.value k j ∈ Set.Icc (lo j) (hi j)) :
    p * (∑ j, if p + m ≤ lo j then g.mass i j * (1 - δ / m) else 0) ≤
      g.realized P σ d i + g.rowMass i * δ := by
  classical
  by_cases hr : 0 < g.rowMass i
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hp).trans (e.seller i p hr hp)
    intro j _
    split_ifs with hj
    · by_cases hj' : 0 < g.mass i j
      · have hc : 0 < g.columnMass j :=
          hj'.trans_le (Finset.single_le_sum (fun k _ => g.mass_nonneg k j) (mem_univ i))
        have hbound := (e.no_signaling j p (lo j) (hi j) hc hp (fun k hk => hb k j hk)).1
        exact mul_le_mul_of_nonneg_left (e.accept_of_margin hc hp hm (hj.trans hbound)) hj'.le
      · simp [le_antisymm (le_of_not_gt hj') (g.mass_nonneg i j)]
    · exact mul_nonneg (g.mass_nonneg i j) (e.accept_range j p).1
  · have hz : ∀ j, g.mass i j = 0 := by
      intro j
      exact le_antisymm
        ((Finset.single_le_sum (fun k _ => g.mass_nonneg i k) (mem_univ j)).trans
          (le_of_not_gt hr)) (g.mass_nonneg i j)
    simp [realized, revenue, rowMass, hz]

end
end ResearchNotes.FiniteEquilibrium.Game
