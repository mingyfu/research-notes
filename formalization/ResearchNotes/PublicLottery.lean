import ResearchNotes.DistributiveRegions

/-!
# Public policy lotteries and robust implementation

The metric and quantifiers below are those of Definition 2. The interface
asks for restrictions and gluing of *payoff sets*, not closure of the
region of implementable targets. At this layer the proof neither
formalizes Bayesian consistency nor constructs the price/tag strategies.
-/

namespace ResearchNotes.DistributivePower

def payoffClose (ε : ℝ) (x y : Payoff) : Prop :=
  |x.1 - y.1| ≤ ε ∧ |x.2 - y.2| ≤ ε

def robustlyImplements {P : Type*} (E : P → ℝ → Set Payoff) (z : Payoff) : Prop :=
  ∀ ε > 0, ∃ p : P, ∃ η > 0, (E p 0).Nonempty ∧
    ∀ δ ∈ Set.Icc 0 η, ∀ v ∈ E p δ, payoffClose ε v z

private theorem abs_mix_le {t x y e : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : |x| ≤ e) (hy : |y| ≤ e) :
    |t * x + (1 - t) * y| ≤ e := by
  calc
    _ ≤ |t * x| + |(1 - t) * y| := abs_add_le _ _
    _ = t * |x| + (1 - t) * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    _ ≤ t * e + (1 - t) * e := add_le_add
      (mul_le_mul_of_nonneg_left hx ht.1)
      (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
    _ = e := by ring

theorem payoffClose_mix {t ε : ℝ} {v w x y : Payoff}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hv : payoffClose ε v x) (hw : payoffClose ε w y) :
    payoffClose ε (payoffMix t v w) (payoffMix t x y) := by
  constructor
  · change |t * v.1 + (1 - t) * w.1 - (t * x.1 + (1 - t) * y.1)| ≤ ε
    have h : t * v.1 + (1 - t) * w.1 - (t * x.1 + (1 - t) * y.1) =
        t * (v.1 - x.1) + (1 - t) * (w.1 - y.1) := by ring
    rw [h]
    exact abs_mix_le ht hv.1 hw.1
  · change |t * v.2 + (1 - t) * w.2 - (t * x.2 + (1 - t) * y.2)| ≤ ε
    have h : t * v.2 + (1 - t) * w.2 - (t * x.2 + (1 - t) * y.2) =
        t * (v.2 - x.2) + (1 - t) * (w.2 - y.2) := by ring
    rw [h]
    exact abs_mix_le ht hv.2 hw.2

/-- Publicly tagged branches glue at zero tolerance and restrict at the
same tolerance (interim obedience) or at worst the inverse branch weight
(ex-ante obedience). This conservative formulation suffices for both.
Excluding zero weights in the hypotheses avoids conditioning on null tags. -/
theorem robustlyImplements_public_mix {P : Type*} {E : P → ℝ → Set Payoff}
    (lottery : ℝ → P → P → P)
    (hglue : ∀ t : ℝ, 0 < t → t < 1 → ∀ p q : P,
      (E p 0).Nonempty → (E q 0).Nonempty → (E (lottery t p q) 0).Nonempty)
    (hrestrict : ∀ t : ℝ, 0 < t → t < 1 → ∀ (p q : P) (δ : ℝ), 0 ≤ δ →
      ∀ v ∈ E (lottery t p q) δ,
        ∃ a ∈ E p (δ / t), ∃ b ∈ E q (δ / (1 - t)), v = payoffMix t a b)
    {x y : Payoff} (hx : robustlyImplements E x) (hy : robustlyImplements E y)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    robustlyImplements E (payoffMix t x y) := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have h : t = 0 := h0.symm
    simpa [h, payoffMix] using hy
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · simpa [h1, payoffMix] using hx
  intro ε hε
  obtain ⟨p, ηp, hp, hp0, hpa⟩ := hx ε hε
  obtain ⟨q, ηq, hq, hq0, hqa⟩ := hy ε hε
  have htt : 0 < 1 - t := sub_pos.mpr h1
  refine ⟨lottery t p q, min (t * ηp) ((1 - t) * ηq),
    lt_min (mul_pos h0 hp) (mul_pos htt hq), hglue t h0 h1 p q hp0 hq0, ?_⟩
  intro δ hδ v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := hrestrict t h0 h1 p q δ hδ.1 v hv
  have hdp : δ / t ∈ Set.Icc 0 ηp := ⟨div_nonneg hδ.1 h0.le,
    (div_le_iff₀ h0).2 (by simpa [mul_comm] using hδ.2.trans (min_le_left _ _))⟩
  have hdq : δ / (1 - t) ∈ Set.Icc 0 ηq := ⟨div_nonneg hδ.1 htt.le,
    (div_le_iff₀ htt).2 (by simpa [mul_comm] using hδ.2.trans (min_le_right _ _))⟩
  exact payoffClose_mix ht (hpa _ hdp _ ha) (hqa _ hdq _ hb)

/-- For the manuscript's interim inequalities, each observed branch can be
restricted at the original tolerance. Enlarging the tolerance preserves
equilibria and gives the weaker restriction used above. -/
theorem public_lottery_weighted_restriction_of_interim
    {P : Type*} {E : P → ℝ → Set Payoff} (lottery : ℝ → P → P → P)
    (hmono : ∀ p, Monotone (E p))
    (hinterim : ∀ t : ℝ, 0 < t → t < 1 → ∀ (p q : P) (δ : ℝ), 0 ≤ δ →
      ∀ v ∈ E (lottery t p q) δ,
        ∃ a ∈ E p δ, ∃ b ∈ E q δ, v = payoffMix t a b)
    (t : ℝ) (ht : 0 < t) (h1 : t < 1) (p q : P) (δ : ℝ) (hδ : 0 ≤ δ)
    (v : Payoff) (hv₀ : v ∈ E (lottery t p q) δ) :
    ∃ a ∈ E p (δ / t), ∃ b ∈ E q (δ / (1 - t)), v = payoffMix t a b := by
  obtain ⟨a, ha, b, hb, hv⟩ := hinterim t ht h1 p q δ hδ v hv₀
  have hdp : δ ≤ δ / t := (le_div_iff₀ ht).2
    (mul_le_of_le_one_right hδ h1.le)
  have hdq : δ ≤ δ / (1 - t) := (le_div_iff₀ (sub_pos.mpr h1)).2
    (mul_le_of_le_one_right hδ (by linarith))
  exact ⟨a, hmono p hdp ha, b, hmono q hdq hb, hv⟩

/-- The geometric part of Theorem 1(c) composed with Definition 2.
Only edge implementation, vertex implementation, the outer bound and
the public-tag equilibrium properties remain hypotheses. -/
theorem theorem1c_of_public_lottery {P : Type*} {E : P → ℝ → Set Payoff}
    (lottery : ℝ → P → P → P)
    (hglue : ∀ t : ℝ, 0 < t → t < 1 → ∀ p q : P,
      (E p 0).Nonempty → (E q 0).Nonempty → (E (lottery t p q) 0).Nonempty)
    (hrestrict : ∀ t : ℝ, 0 < t → t < 1 → ∀ (p q : P) (δ : ℝ), 0 ≤ δ →
      ∀ v ∈ E (lottery t p q) δ,
        ∃ a ∈ E p (δ / t), ∃ b ∈ E q (δ / (1 - t)), v = payoffMix t a b)
    {w k : ℝ}
    (houter : {z | robustlyImplements E z} ⊆ surplusTriangle w k)
    (hedge : fullTradeEdge w k ⊆ {z | robustlyImplements E z})
    (hfloor : robustlyImplements E (0, k)) :
    {z | robustlyImplements E z} = surplusTriangle w k :=
  theorem1c_region_of_edge_and_vertex houter hedge hfloor
    (fun _ ht _ hx _ hy => robustlyImplements_public_mix lottery hglue hrestrict hx hy ht)

end ResearchNotes.DistributivePower
