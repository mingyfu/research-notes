import Mathlib.Tactic

/-!
# Surplus-region assembly for Distributive Power, Theorem 1

This file concerns Appendix B.2 of the manuscript at main commit `0a85b6b`.
The payoffs are pairs (buyer surplus, seller profit). The component
implementation results and the frontier existence statement enter as explicit
hypotheses. No construction of signals or equilibrium limit is assumed in the
definitions of a triangle, an edge, or a matching frontier.
-/

namespace ResearchNotes.DistributivePower

abbrev Payoff := ℝ × ℝ

def surplusTriangle (w k : ℝ) : Set Payoff :=
  {z | 0 ≤ z.1 ∧ k ≤ z.2 ∧ z.1 + z.2 ≤ w}

def fullTradeEdge (w k : ℝ) : Set Payoff :=
  {z | 0 ≤ z.1 ∧ k ≤ z.2 ∧ z.1 + z.2 = w}

def payoffMix (t : ℝ) (x y : Payoff) : Payoff :=
  (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2)

/-- Any point in the triangle is a mixture of the floor vertex and one
point on the efficient edge. Handles the zero-area case without division. -/
theorem exists_floor_edge_mix {w k : ℝ} {z : Payoff}
    (hz : z ∈ surplusTriangle w k) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ fullTradeEdge w k,
      z = payoffMix t y (0, k) := by
  rcases z with ⟨b, s⟩
  obtain ⟨hb, hs, hw⟩ := hz
  change 0 ≤ b at hb
  change k ≤ s at hs
  change b + s ≤ w at hw
  have hsum : 0 ≤ b + s - k := by linarith
  by_cases h : b + s = k
  · have hb0 : b = 0 := by linarith
    have hsk : s = k := by linarith
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, (0, w), ?_, ?_⟩
    · change 0 ≤ (0 : ℝ) ∧ k ≤ w ∧ 0 + w = w
      exact ⟨le_rfl, by linarith, zero_add _⟩
    · simp [payoffMix, hb0, hsk]
  · have hd : 0 < b + s - k := lt_of_le_of_ne hsum (by intro e; apply h; linarith)
    have hW : 0 < w - k := by linarith
    let t := (b + s - k) / (w - k)
    have ht : 0 < t := div_pos hd hW
    have ht1 : t ≤ 1 := (div_le_one hW).2 (by linarith)
    have hb' : 0 ≤ b / t := div_nonneg hb ht.le
    have hbt : b ≤ (w - k) * t := by
      dsimp [t]
      rw [mul_comm, div_mul_cancel₀ _ hW.ne']
      linarith
    have he : b / t ≤ w - k := (div_le_iff₀ ht).2 hbt
    refine ⟨t, ⟨ht.le, ht1⟩, (b / t, w - b / t), ?_, ?_⟩
    · change 0 ≤ b / t ∧ k ≤ w - b / t ∧ b / t + (w - b / t) = w
      exact ⟨hb', by linarith, by ring⟩
    · have hcancel : t * (b / t) = b := by
        rw [mul_comm, div_mul_cancel₀ _ ht.ne']
      have hmass : t * (w - k) = b + s - k := by
        dsimp [t]
        exact div_mul_cancel₀ _ hW.ne'
      apply Prod.ext
      · simp [payoffMix, hcancel]
      · change s = t * (w - b / t) + (1 - t) * k
        rw [mul_sub, hcancel]
        linarith [hmass]

/-- Theorem 1(c), geometric assembly: the near-efficient full-trade edge
and independent-matching floor vertex suffice under public mixing. -/
theorem theorem1c_region_of_edge_and_vertex {U : Set Payoff} {w k : ℝ}
    (houter : U ⊆ surplusTriangle w k)
    (hedge : fullTradeEdge w k ⊆ U) (hfloor : (0, k) ∈ U)
    (hmix : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ y ∈ U, payoffMix t x y ∈ U) :
    U = surplusTriangle w k := by
  apply Set.Subset.antisymm houter
  intro z hz
  obtain ⟨t, ht, y, hy, rfl⟩ := exists_floor_edge_mix hz
  exact hmix t ht y (hedge hy) (0, k) hfloor

/-- Parts (a) and (b): constant floor and an efficient matching with its
whole triangle implemented. The remaining hypotheses are not signal results. -/
theorem theorem1ab_region_of_efficient_triangle {M : Type*}
    {U : Set Payoff} {W : M → ℝ} {k : ℝ} {best : M}
    (hbest : ∀ m, W m ≤ W best)
    (houter : ∀ z ∈ U, ∃ m, z ∈ surplusTriangle (W m) k)
    (hinner : surplusTriangle (W best) k ⊆ U) :
    U = surplusTriangle (W best) k := by
  apply Set.Subset.antisymm _ hinner
  intro z hz
  obtain ⟨m, hm⟩ := houter z hz
  exact ⟨hm.1, hm.2.1, hm.2.2.trans (hbest m)⟩

/-- Theorem 1(d), geometric assembly. The attained maximum is needed
for the reverse inclusion at the frontier, not just a supremum bound. -/
theorem theorem1d_region_of_matching_triangles {M : Type*}
    {U : Set Payoff} {W K : M → ℝ} {k : ℝ} {frontier : ℝ → ℝ}
    (hmin : ∀ m, k ≤ K m)
    (hfrontier : ∀ s, k ≤ s →
      IsGreatest {w | ∃ m, K m ≤ s ∧ W m = w} (frontier s))
    (houter : ∀ z ∈ U, ∃ m, z ∈ surplusTriangle (W m) (K m))
    (hinner : ∀ m, surplusTriangle (W m) (K m) ⊆ U) :
    U = {z | 0 ≤ z.1 ∧ k ≤ z.2 ∧ z.1 + z.2 ≤ frontier z.2} := by
  ext z
  constructor
  · intro hz
    obtain ⟨m, hm⟩ := houter z hz
    have hs := (hmin m).trans hm.2.1
    exact ⟨hm.1, hs, hm.2.2.trans ((hfrontier z.2 hs).2 ⟨m, hm.2.1, rfl⟩)⟩
  · intro hz
    obtain ⟨m, hm, hW⟩ := (hfrontier z.2 hz.2.1).1
    exact hinner m ⟨hz.1, hm, hW.symm ▸ hz.2.2⟩

/-- Compact feasible matching sets and continuous welfare give an
attained frontier (Lemma 2). The sublevel compactness is separate from
the optimization and can follow from weak compactness and lower
semicontinuity of secure profit. -/
theorem exists_attained_frontier {M : Type*} [TopologicalSpace M]
    {W K : M → ℝ} {k : ℝ} {least : M}
    (hleast : K least ≤ k) (hW : Continuous W)
    (hcompact : ∀ s, IsCompact {m | K m ≤ s}) :
    ∃ F : ℝ → ℝ, ∀ s, k ≤ s →
      IsGreatest {w | ∃ m, K m ≤ s ∧ W m = w} (F s) := by
  classical
  have H (s : ℝ) (hs : k ≤ s) :
      ∃ w, IsGreatest {w | ∃ m, K m ≤ s ∧ W m = w} w := by
    obtain ⟨m, hm, hmax⟩ := (hcompact s).exists_isMaxOn
      ⟨least, hleast.trans hs⟩ hW.continuousOn
    refine ⟨W m, ⟨m, hm, rfl⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact hmax hn
  refine ⟨fun s => if h : k ≤ s then (H s h).choose else 0, ?_⟩
  intro s hs
  simp only [dif_pos hs]
  exact (H s hs).choose_spec

/-- Lemma 2: nested constraints give monotonicity; mixing two maximizing
matchings gives concavity. The mixture need only preserve feasibility of
the marginals, average welfare, and weakly reduce the averaged floor. -/
theorem frontier_mono_concave {M : Type*} {W K : M → ℝ} {k : ℝ}
    {F : ℝ → ℝ}
    (hF : ∀ s, k ≤ s → IsGreatest {w | ∃ m, K m ≤ s ∧ W m = w} (F s))
    (hmix : ∀ (x y : M) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ m, W m = a * W x + b * W y ∧ K m ≤ a * K x + b * K y) :
    MonotoneOn F (Set.Ici k) ∧ ConcaveOn ℝ (Set.Ici k) F := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨m, hm, hW⟩ := (hF x hx).1
    exact (hF y hy).2 ⟨m, hm.trans hxy, hW⟩
  · refine ⟨convex_Ici k, ?_⟩
    intro x hx y hy a b ha hb hab
    obtain ⟨mx, hxK, hxW⟩ := (hF x hx).1
    obtain ⟨my, hyK, hyW⟩ := (hF y hy).1
    obtain ⟨m, hW, hK⟩ := hmix mx my a b ha hb hab
    have hxy : k ≤ a * x + b * y := by
      change k ≤ x at hx
      change k ≤ y at hy
      calc
        k = a * k + b * k := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x + b * y := add_le_add
          (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    change a * F x + b * F y ≤ F (a * x + b * y)
    exact (hF _ hxy).2 ⟨m, hK.trans (add_le_add
      (mul_le_mul_of_nonneg_left hxK ha) (mul_le_mul_of_nonneg_left hyK hb)),
      by simpa only [hxW, hyW] using hW⟩

end ResearchNotes.DistributivePower
