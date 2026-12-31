import ResearchNotes.ThreeMessageBounds

/-!
# Appendix A.3: a menu of offers with arbitrary offer densities

The offer space is not a set of prices: two offers with the same price may
have different acceptance vectors. Row laws have densities with respect to
a common finite measure. This formulation makes the pointwise comparisons
separate from the weak-limit construction in Supplement S1.2.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace ResearchNotes.DistributivePower
namespace SevenParameters
noncomputable section
set_option maxHeartbeats 1500000

variable (K : SevenParameters) {O : Type*} [MeasurableSpace O] (ν : Measure O)

/-- Arbitrary (including diffuse) offer law on a menu, with an arbitrary
common reference measure. The laws need not have distinct prices.
Densities may be modified on a common null set so that all the on-path
conditions hold pointwise whenever a row is present. -/
structure OfferEquilibrium where
  x : O → ℝ
  d : Fin 3 → O → ℝ
  g : Fin 3 → O → ℝ
  R : Fin 3 → ℝ
  H : ℝ
  x_meas : Measurable x
  d_meas : ∀ k, Measurable (d k)
  x_range : ∀ s, x s ∈ Icc 0 H
  d_range : ∀ k s, d k s ∈ Icc 0 1
  H_v : K.v ≤ H
  full : ∀ r ∈ Icc (0:ℝ) H, ∃ s, x s = r
  g_nonneg : ∀ i s, 0 ≤ g i s
  g_int : ∀ i, Integrable (g i) ν
  g_one : ∀ i, (∫ s, g i s ∂ν) = 1
  min_accept : ∀ k s, x s < (if k = 1 then K.b else K.p) → d k s = 1
  max_reject : ∀ k s, (if k = 1 then K.b else K.v) < x s → d k s = 0
  L_max : ∀ s, K.a*(x s*d 0 s) ≤ R 0
  M_max : ∀ s, K.m*(x s*d 0 s)+K.u*(x s*d 1 s)+K.j*K.u*(x s*d 2 s) ≤ R 1
  G_max : ∀ s, K.u*(x s*d 0 s)+K.t*(x s*d 1 s)+K.e*(x s*d 2 s) ≤ R 2
  L_opt : ∀ s, 0 < g 0 s → K.a*(x s*d 0 s) = R 0
  M_opt : ∀ s, 0 < g 1 s → K.m*(x s*d 0 s)+K.u*(x s*d 1 s)+K.j*K.u*(x s*d 2 s) = R 1
  G_opt : ∀ s, 0 < g 2 s → K.u*(x s*d 0 s)+K.t*(x s*d 1 s)+K.e*(x s*d 2 s) = R 2
  X_buy : ∀ s, 0 < d 0 s →
    K.a*g 0 s*(x s-K.p) ≤ (K.m*g 1 s+K.u*g 2 s)*(K.v-x s)
  X_reject : ∀ s, d 0 s < 1 →
    (K.m*g 1 s+K.u*g 2 s)*(K.v-x s) ≤ K.a*g 0 s*(x s-K.p)
  J_buy : ∀ s, 0 < d 2 s →
    K.j*K.u*g 1 s*(x s-K.p) ≤ K.e*g 2 s*(K.v-x s)
  J_reject : ∀ s, d 2 s < 1 →
    K.e*g 2 s*(K.v-x s) ≤ K.j*K.u*g 1 s*(x s-K.p)

namespace OfferEquilibrium

variable {K ν} (E : OfferEquilibrium K ν)

def X (s : O) : ℝ := E.x s * E.d 0 s
def A (s : O) : ℝ := E.x s * E.d 1 s
def J (s : O) : ℝ := E.x s * E.d 2 s
def q : ℝ := E.R 0 / K.a

theorem pay_nonneg (k : Fin 3) (s : O) : 0 ≤ E.x s * E.d k s :=
  mul_nonneg (E.x_range s).1 (E.d_range k s).1

theorem pay_le_price (k : Fin 3) (s : O) : E.x s * E.d k s ≤ E.x s := by
  simpa using mul_le_mul_of_nonneg_left (E.d_range k s).2 (E.x_range s).1

theorem pay_le_v (k : Fin 3) (s : O) : E.x s * E.d k s ≤ K.v := by
  by_cases h : E.x s ≤ K.v
  · exact (E.pay_le_price k s).trans h
  · have hh : (if k = 1 then K.b else K.v) < E.x s := by
      split <;> linarith [K.hbv]
    rw [E.max_reject k s hh,mul_zero]
    linarith [K.hp,K.hpT,K.hTb,K.hbv]

theorem A_le_b (s : O) : E.A s ≤ K.b := by
  by_cases h : E.x s ≤ K.b
  · exact (E.pay_le_price 1 s).trans h
  · have hh : E.d 1 s = 0 := E.max_reject 1 s (by simpa using lt_of_not_ge h)
    simp [A,hh]; linarith [K.hp,K.hpT,K.hTb]

theorem use_exists (i : Fin 3) : ∃ s, 0 < E.g i s := by
  by_contra! h
  have hz : E.g i = 0 := funext fun s => le_antisymm (h s) (E.g_nonneg i s)
  have he := E.g_one i
  rw [hz] at he
  simp at he

theorem secure (r : ℝ) (hr : 0 < r) (hH : r ≤ E.H)
    (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ)
    (h : ∀ y ∈ Ico 0 r, f y ≤ c) : f r ≤ c := by
  have hcl : r ∈ closure (Ico 0 r) := by
    rw [closure_Ico (ne_of_lt hr)]
    exact ⟨hr.le,le_rfl⟩
  have hclosed : IsClosed {y | f y ≤ c} := isClosed_le hf continuous_const
  exact closure_minimal h hclosed hcl

theorem safeL : K.p*K.a ≤ E.R 0 := by
  apply E.secure K.p K.hp (by linarith [K.hpT,K.hTb,K.hbv,E.H_v])
    (fun y => y*K.a) (by fun_prop)
  intro y hy
  obtain ⟨s,hs⟩ := E.full y ⟨hy.1,by linarith [hy.2,K.hpT,K.hTb,K.hbv,E.H_v]⟩
  have hd : E.d 0 s = 1 := E.min_accept 0 s (by simp [hs,hy.2])
  simpa [hs,hd,mul_comm] using E.L_max s

theorem safeM : K.p*(K.m+(1+K.j)*K.u) ≤ E.R 1 := by
  apply E.secure K.p K.hp (by linarith [K.hpT,K.hTb,K.hbv,E.H_v])
    (fun y => y*(K.m+(1+K.j)*K.u)) (by fun_prop)
  intro y hy
  obtain ⟨s,hs⟩ := E.full y ⟨hy.1,by linarith [hy.2,K.hpT,K.hTb,K.hbv,E.H_v]⟩
  have hd0 : E.d 0 s = 1 := E.min_accept 0 s (by simp [hs,hy.2])
  have hd1 : E.d 1 s = 1 := E.min_accept 1 s (by simp [hs]; linarith [hy.2,K.hpT,K.hTb])
  have hd2 : E.d 2 s = 1 := E.min_accept 2 s (by simp [hs,hy.2])
  have hh := E.M_max s
  rw [hs,hd0,hd1,hd2] at hh
  nlinarith only [hh]

theorem safeG : K.b*K.t ≤ E.R 2 := by
  apply E.secure K.b (by linarith [K.hp,K.hpT,K.hTb]) (K.hbv.le.trans E.H_v)
    (fun y => y*K.t) (by fun_prop)
  intro y hy
  obtain ⟨s,hs⟩ := E.full y ⟨hy.1,hy.2.le.trans (K.hbv.le.trans E.H_v)⟩
  have hd1 : E.d 1 s = 1 := E.min_accept 1 s (by simpa [hs] using hy.2)
  have hh := E.G_max s
  rw [hs,hd1,mul_one] at hh
  have hx := mul_nonneg K.hu.le (E.pay_nonneg 0 s)
  have hj := mul_nonneg K.he.le (E.pay_nonneg 2 s)
  rw [hs] at hx hj
  nlinarith only [hh,hx,hj]

theorem G_localized {s : O} (hg : 0 < E.g 2 s) :
    K.T ≤ E.x s ∧ E.x s ≤ K.b ∧ K.T ≤ E.A s := by
  have ho := E.G_opt s hg
  have h1 := mul_le_mul_of_nonneg_left (E.pay_le_v 0 s) K.hu.le
  have h2 := mul_le_mul_of_nonneg_left (E.pay_le_v 2 s) K.he.le
  have hT : K.T ≤ E.A s := by
    by_contra! hn
    have ht := mul_lt_mul_of_pos_left hn K.ht
    unfold A at ht
    nlinarith only [E.safeG,ho,h1,h2,ht,K.hanchor]
  have hsb : E.x s ≤ K.b := by
    by_contra! hn
    have hd : E.d 1 s = 0 := E.max_reject 1 s (by simpa using hn)
    simp [A,hd] at hT
    linarith [K.hp,K.hpT]
  exact ⟨hT.trans (E.pay_le_price 1 s),hsb,hT⟩

theorem q_ge : K.p ≤ E.q := (le_div_iff₀ K.ha).2 E.safeL
theorem X_le_q (s : O) : E.X s ≤ E.q :=
  (le_div_iff₀ K.ha).2 (by simpa [X,mul_comm] using E.L_max s)
theorem X_eq_q {s : O} (hl : 0 < E.g 0 s) : E.X s = E.q :=
  (eq_div_iff K.ha.ne').2 (by simpa [X,mul_comm] using E.L_opt s hl)

/-- Integral of a constant multiple of a row density. -/
theorem int_const_g (i : Fin 3) (a : ℝ) :
    (∫ s, a*E.g i s ∂ν) = a := by
  rw [integral_const_mul,E.g_one,mul_one]

theorem not_all_L_high : ¬ (∀ s, 0 < E.g 0 s → K.T ≤ E.x s) := by
  intro h
  have hi (s : O) : (K.a*(K.T-K.p))*E.g 0 s ≤
      (K.m*E.g 1 s+K.u*E.g 2 s)*(K.v-K.T) := by
    by_cases hl : 0 < E.g 0 s
    · have hx := h s hl
      have hq := E.X_eq_q hl
      have hd : 0 < E.d 0 s := by
        by_contra! hn
        have he := mul_nonpos_of_nonneg_of_nonpos (E.x_range s).1 hn
        change E.X s ≤ 0 at he
        linarith [E.q_ge,K.hp]
      have hb := E.X_buy s hd
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hx K.p)
        (mul_nonneg K.ha.le hl.le)
      have hh := add_nonneg (mul_nonneg K.hm.le (E.g_nonneg 1 s))
        (mul_nonneg K.hu.le (E.g_nonneg 2 s))
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hx K.v) hh
      nlinarith only [hb,h1,h2]
    · have hz := le_antisymm (le_of_not_gt hl) (E.g_nonneg 0 s)
      rw [hz,mul_zero]
      exact mul_nonneg (add_nonneg (mul_nonneg K.hm.le (E.g_nonneg 1 s))
        (mul_nonneg K.hu.le (E.g_nonneg 2 s))) (by linarith [K.hTb,K.hbv])
  have hi' (s : O) : (K.a*(K.T-K.p))*E.g 0 s ≤
      (K.m*(K.v-K.T))*E.g 1 s+(K.u*(K.v-K.T))*E.g 2 s := by
    nlinarith only [hi s]
  have hI := integral_mono ((E.g_int 0).const_mul (K.a*(K.T-K.p)))
    (((E.g_int 1).const_mul (K.m*(K.v-K.T))).add ((E.g_int 2).const_mul (K.u*(K.v-K.T)))) hi'
  simp only [Pi.add_apply] at hI
  rw [E.int_const_g,integral_add ((E.g_int 1).const_mul _) ((E.g_int 2).const_mul _),
    E.int_const_g,E.int_const_g] at hI
  nlinarith only [hI,K.hseparate]

theorem q_lt_T : E.q < K.T := by
  by_contra! hq
  apply E.not_all_L_high
  intro s hl
  exact hq.trans ((E.X_eq_q hl) ▸ E.pay_le_price 0 s)

theorem G_L {s : O} (hg : 0 < E.g 2 s) : 0 < E.g 0 s := by
  have hx := E.G_localized hg
  have hX := E.X_le_q s
  have hd : E.d 0 s < 1 := by
    by_contra! hn
    have he := le_antisymm (E.d_range 0 s).2 hn
    simp [X,he] at hX
    linarith [E.q_lt_T,hx.1]
  have hb := E.X_reject s hd
  by_contra! hn
  have hz := le_antisymm hn (E.g_nonneg 0 s)
  have h1 : 0 < K.m*E.g 1 s + K.u*E.g 2 s :=
    add_pos_of_nonneg_of_pos (mul_nonneg K.hm.le (E.g_nonneg 1 s)) (mul_pos K.hu hg)
  have h2 : 0 < K.v-E.x s := by linarith [hx.2.1,K.hbv]
  have hh := mul_pos h1 h2
  rw [hz,mul_zero,zero_mul] at hb
  exact (not_lt_of_ge hb) hh

theorem M_deviation : K.m*E.q+K.u*K.T ≤ E.R 1 := by
  obtain ⟨s,hg⟩ := E.use_exists 2
  have hx := E.X_eq_q (E.G_L hg)
  have ha := (E.G_localized hg).2.2
  have hj := E.pay_nonneg 2 s
  have h := E.M_max s
  change E.x s * E.d 0 s = E.q at hx
  change K.T ≤ E.x s * E.d 1 s at ha
  rw [hx] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left ha K.hu.le,
    mul_nonneg (mul_nonneg K.hj.le K.hu.le) hj]

theorem J_only_M {s : O} (hp : K.p < E.x s) (hm : 0 < E.g 1 s)
    (hg : E.g 2 s = 0) : E.d 2 s = 0 := by
  by_contra hn
  have hd : 0 < E.d 2 s := lt_of_le_of_ne (E.d_range 2 s).1 (Ne.symm hn)
  have hb := E.J_buy s hd
  rw [hg,mul_zero,zero_mul] at hb
  have hh := mul_pos (mul_pos (mul_pos K.hj K.hu) hm) (sub_pos.mpr hp)
  exact (not_lt_of_ge hb) hh

theorem M_no_intermediate {s : O} (hp : K.p < E.x s) (hT : E.x s < K.T) :
    E.g 1 s = 0 := by
  by_contra hn
  have hm : 0 < E.g 1 s := lt_of_le_of_ne (E.g_nonneg 1 s) (Ne.symm hn)
  have hg : E.g 2 s = 0 := by
    apply le_antisymm _ (E.g_nonneg 2 s)
    by_contra! hh
    exact (not_le_of_gt hT) (E.G_localized hh).1
  have hj := E.J_only_M hp hm hg
  have ho := E.M_opt s hm
  rw [hj,mul_zero,mul_zero,add_zero] at ho
  have h1 := mul_le_mul_of_nonneg_left (E.X_le_q s) K.hm.le
  have h2 := mul_lt_mul_of_pos_left ((E.pay_le_price 1 s).trans_lt hT) K.hu
  dsimp [X] at h1
  linarith [E.M_deviation]

/-- No restriction on the number of offered prices or copies per price. -/
theorem X_max_eq_p : E.q = K.p := by
  apply le_antisymm _ E.q_ge
  by_contra! hq
  apply E.not_all_L_high
  intro s hl
  by_contra! hT
  have hh := E.X_eq_q hl
  have hp : K.p < E.x s := hq.trans_le (hh ▸ E.pay_le_price 0 s)
  have hm := E.M_no_intermediate hp hT
  have hg : E.g 2 s = 0 := by
    apply le_antisymm _ (E.g_nonneg 2 s)
    by_contra! hg
    exact (not_le_of_gt hT) (E.G_localized hg).1
  have hd : 0 < E.d 0 s := by
    by_contra! h
    have he := mul_nonpos_of_nonneg_of_nonpos (E.x_range s).1 h
    change E.X s ≤ 0 at he
    linarith [K.hp]
  have hb := E.X_buy s hd
  simp [hm,hg] at hb
  have hpos := mul_pos (mul_pos K.ha hl) (sub_pos.mpr hp)
  exact (not_lt_of_ge hb) hpos

theorem X_le_p (s : O) : E.X s ≤ K.p := by
  rw [← E.X_max_eq_p]; exact E.X_le_q s

theorem M_price_ge_p {s : O} (hm : 0 < E.g 1 s) : K.p ≤ E.x s := by
  by_contra! hn
  have h0 := mul_lt_mul_of_pos_left ((E.pay_le_price 0 s).trans_lt hn) K.hm
  have h1 := mul_lt_mul_of_pos_left ((E.pay_le_price 1 s).trans_lt hn) K.hu
  have h2 := mul_lt_mul_of_pos_left ((E.pay_le_price 2 s).trans_lt hn) (mul_pos K.hj K.hu)
  nlinarith only [E.M_opt s hm,E.safeM,h0,h1,h2]

theorem M_high_J {s : O} (hm : 0 < E.g 1 s) : 0 < E.d 2 s := by
  by_contra! h
  have hz := le_antisymm h (E.d_range 2 s).1
  have ho := E.M_opt s hm
  rw [hz,mul_zero,mul_zero,add_zero] at ho
  have h1 := mul_le_mul_of_nonneg_left (E.X_le_p s) K.hm.le
  have h2 := mul_le_mul_of_nonneg_left (E.A_le_b s) K.hu.le
  dsimp [X,A] at h1 h2
  have h3 := mul_lt_mul_of_pos_right K.hbig K.hu
  nlinarith only [E.safeM,ho,h1,h2,h3]

theorem M_high_G {s : O} (hp : K.p < E.x s) (hm : 0 < E.g 1 s) : 0 < E.g 2 s := by
  by_contra! hn
  have hz := le_antisymm hn (E.g_nonneg 2 s)
  have hh := E.M_high_J hm
  rw [E.J_only_M hp hm hz] at hh
  exact (lt_irrefl _ hh)

/-- Density of the high-price portion of the main row. -/
def highDensity (s : O) : ℝ := if K.p < E.x s then E.g 1 s else 0

def highProbability : ℝ := ∫ s, E.highDensity s ∂ν

theorem high_int : Integrable E.highDensity ν := by
  have hme : MeasurableSet {s | K.p < E.x s} := measurableSet_lt measurable_const E.x_meas
  have h : E.highDensity = {s | K.p < E.x s}.indicator (E.g 1) := by
    ext s; simp [highDensity,Set.indicator_apply]
  rw [h]; exact (E.g_int 1).indicator hme

theorem high_frequency_upper :
    K.j*K.u*(K.T-K.p)*E.highProbability ≤ K.e*(K.v-K.T) := by
  have h (s : O) : K.j*K.u*(K.T-K.p)*E.highDensity s ≤ K.e*(K.v-K.T)*E.g 2 s := by
    by_cases hp : K.p < E.x s
    · simp only [highDensity,if_pos hp]
      by_cases hm : 0 < E.g 1 s
      · have hT := (E.G_localized (E.M_high_G hp hm)).1
        have hb := E.J_buy s (E.M_high_J hm)
        have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hT K.p)
          (mul_nonneg (mul_nonneg K.hj.le K.hu.le) hm.le)
        have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hT K.v)
          (mul_nonneg K.he.le (E.g_nonneg 2 s))
        nlinarith only [h1,h2,hb]
      · rw [le_antisymm (le_of_not_gt hm) (E.g_nonneg 1 s),mul_zero]
        exact mul_nonneg (mul_nonneg K.he.le (by linarith [K.hTb,K.hbv])) (E.g_nonneg 2 s)
    · simp only [highDensity,if_neg hp,mul_zero]
      exact mul_nonneg (mul_nonneg K.he.le (by linarith [K.hTb,K.hbv])) (E.g_nonneg 2 s)
  have hi := integral_mono (E.high_int.const_mul (K.j*K.u*(K.T-K.p)))
    ((E.g_int 2).const_mul (K.e*(K.v-K.T))) h
  rw [integral_const_mul,E.int_const_g] at hi
  exact hi

theorem high_lt_one : E.highProbability < 1 := by
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg K.hj.le K.hu.le) (sub_nonneg.mpr K.hpT.le))
  nlinarith only [hh,E.high_frequency_upper,K.hfrequency]

theorem M_low_exists : ∃ s, E.x s = K.p ∧ 0 < E.g 1 s := by
  by_contra! h
  have he : E.highDensity = E.g 1 := by
    ext s
    by_cases hp : K.p < E.x s
    · simp [highDensity,hp]
    · have hz : E.g 1 s = 0 := by
        apply le_antisymm _ (E.g_nonneg 1 s)
        by_contra! hh
        have heq := le_antisymm (le_of_not_gt hp) (E.M_price_ge_p hh)
        exact (not_le_of_gt hh) (h s heq)
      simp [highDensity,hp,hz]
  have hi : E.highProbability = 1 := by rw [highProbability,he,E.g_one]
  linarith [E.high_lt_one]

theorem M_realized_eq : E.R 1 = K.p*(K.m+(1+K.j)*K.u) := by
  obtain ⟨s,hs,hm⟩ := E.M_low_exists
  have h0 := mul_le_mul_of_nonneg_left (E.pay_le_price 0 s) K.hm.le
  have h1 := mul_le_mul_of_nonneg_left (E.pay_le_price 1 s) K.hu.le
  have h2 := mul_le_mul_of_nonneg_left (E.pay_le_price 2 s) (mul_nonneg K.hj.le K.hu.le)
  rw [hs] at h0 h1 h2
  have ho := E.M_opt s hm
  rw [hs] at ho
  nlinarith only [ho,E.safeM,h0,h1,h2]

theorem G_X_eq_p {s : O} (hg : 0 < E.g 2 s) : E.X s = K.p :=
  (E.X_eq_q (E.G_L hg)).trans E.X_max_eq_p

theorem G_J_lt_one {s : O} (hg : 0 < E.g 2 s) : E.d 2 s < 1 := by
  by_contra! hn
  have hz := le_antisymm (E.d_range 2 s).2 hn
  have hh := E.M_max s
  have hx := E.G_X_eq_p hg
  change E.x s * E.d 0 s = K.p at hx
  rw [hx,hz,mul_one,E.M_realized_eq] at hh
  have h1 := mul_lt_mul_of_pos_left (K.hpT.trans_le (E.G_localized hg).2.2) K.hu
  have h2 := mul_lt_mul_of_pos_left (K.hpT.trans_le (E.G_localized hg).1) (mul_pos K.hj K.hu)
  dsimp [A] at h1
  nlinarith only [hh,h1,h2]

theorem G_M {s : O} (hg : 0 < E.g 2 s) : 0 < E.g 1 s := by
  by_contra! hn
  have hz := le_antisymm hn (E.g_nonneg 1 s)
  have hh := E.J_reject s (E.G_J_lt_one hg)
  rw [hz,mul_zero,zero_mul] at hh
  have hp : 0 < K.v-E.x s := by linarith [(E.G_localized hg).2.1,K.hbv]
  exact (not_lt_of_ge hh) (mul_pos (mul_pos K.he hg) hp)

/-- At high offers the two small rows pool and column J is indifferent;
(14) follows by integrating over the entire offer law. -/
theorem high_bayes_eq {s : O} (hg : 0 < E.g 2 s) :
    K.j*K.u*E.g 1 s*(E.x s-K.p) = K.e*E.g 2 s*(K.v-E.x s) :=
  le_antisymm (E.J_buy s (E.M_high_J (E.G_M hg))) (E.J_reject s (E.G_J_lt_one hg))

theorem high_frequency_lower :
    K.e*(K.v-K.b) ≤ K.j*K.u*(K.b-K.p)*E.highProbability := by
  have h (s : O) : K.e*(K.v-K.b)*E.g 2 s ≤
      K.j*K.u*(K.b-K.p)*E.highDensity s := by
    have hh : 0 ≤ E.highDensity s := by
      unfold highDensity
      split <;> simp [E.g_nonneg]
    by_cases hg : 0 < E.g 2 s
    · have hx := E.G_localized hg
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2.1 K.v)
        (mul_nonneg K.he.le hg.le)
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.1 K.p)
        (mul_nonneg (mul_nonneg K.hj.le K.hu.le) (E.g_nonneg 1 s))
      rw [highDensity,if_pos (K.hpT.trans_le hx.1)]
      nlinarith only [h1,h2,E.high_bayes_eq hg]
    · rw [le_antisymm (le_of_not_gt hg) (E.g_nonneg 2 s),mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg K.hj.le K.hu.le)
        (by linarith [K.hpT,K.hTb])) hh
  have hi := integral_mono ((E.g_int 2).const_mul (K.e*(K.v-K.b)))
    (E.high_int.const_mul (K.j*K.u*(K.b-K.p))) h
  rw [E.int_const_g,integral_const_mul] at hi
  exact hi

theorem seller_bounds :
    E.R 0 = K.a*K.p ∧ E.R 1 = K.p*(K.m+(1+K.j)*K.u) ∧
    K.b*K.t ≤ E.R 2 ∧ E.R 2 ≤ K.b*(K.u+K.t+K.e) := by
  have hl := (div_eq_iff K.ha.ne').mp E.X_max_eq_p
  refine ⟨by simpa [mul_comm] using hl,E.M_realized_eq,E.safeG,?_⟩
  obtain ⟨s,hg⟩ := E.use_exists 2
  have hsb := (E.G_localized hg).2.1
  have h0 := mul_le_mul_of_nonneg_left ((E.pay_le_price 0 s).trans hsb) K.hu.le
  have h1 := mul_le_mul_of_nonneg_left ((E.pay_le_price 1 s).trans hsb) K.ht.le
  have h2 := mul_le_mul_of_nonneg_left ((E.pay_le_price 2 s).trans hsb) K.he.le
  nlinarith only [E.G_opt s hg,h0,h1,h2]



theorem L_price_ge_p {s : O} (hl : 0 < E.g 0 s) : K.p ≤ E.x s := by
  have hq := (E.X_eq_q hl).trans E.X_max_eq_p
  exact hq ▸ E.pay_le_price 0 s

theorem L_high_G {s : O} (hp : K.p < E.x s) (hl : 0 < E.g 0 s) : 0 < E.g 2 s := by
  by_contra! hn
  have hg := le_antisymm hn (E.g_nonneg 2 s)
  have hm : E.g 1 s = 0 := by
    apply le_antisymm _ (E.g_nonneg 1 s)
    by_contra! h
    exact (not_lt_of_ge hn) (E.M_high_G hp h)
  have hd : 0 < E.d 0 s := by
    by_contra! hh
    have hi := mul_nonpos_of_nonneg_of_nonpos (E.x_range s).1 hh
    change E.X s ≤ 0 at hi
    rw [(E.X_eq_q hl).trans E.X_max_eq_p] at hi
    exact (not_le_of_gt K.hp) hi
  have hb := E.X_buy s hd
  simp [hm,hg] at hb
  exact (not_lt_of_ge hb) (mul_pos (mul_pos K.ha hl) (sub_pos.mpr hp))

theorem G_X_indifferent {s : O} (hg : 0 < E.g 2 s) :
    (K.m*E.g 1 s+K.u*E.g 2 s)*(K.v-E.x s) = K.a*E.g 0 s*(E.x s-K.p) := by
  have he := E.G_X_eq_p hg
  have hp := K.hpT.trans_le (E.G_localized hg).1
  have hd0 : 0 < E.d 0 s := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (E.x_range s).1 hn
    change E.X s ≤ 0 at hh
    rw [he] at hh
    exact (not_le_of_gt K.hp) hh
  have hd1 : E.d 0 s < 1 := by
    by_contra! hn
    have hh := le_antisymm (E.d_range 0 s).2 hn
    simp [X,hh] at he
    linarith
  exact le_antisymm (E.X_reject s hd1) (E.X_buy s hd0)

def Xnet (s : O) : ℝ :=
  (K.m*E.g 1 s+K.u*E.g 2 s)*(K.v-E.x s) - K.a*E.g 0 s*(E.x s-K.p)
def Anet (s : O) : ℝ :=
  (K.u*E.g 1 s+K.t*E.g 2 s)*(K.b-E.x s)
def Jnet (s : O) : ℝ :=
  K.e*E.g 2 s*(K.v-E.x s)-K.j*K.u*E.g 1 s*(E.x s-K.p)

/-- Pointwise exact formula even when several distinct offers share p. -/
theorem X_buyer_density (s : O) :
    E.d 0 s*E.Xnet s = K.m*(K.v-K.p)*(E.g 1 s-E.highDensity s) := by
  by_cases hp : K.p < E.x s
  · simp only [highDensity,if_pos hp,sub_self,mul_zero]
    by_cases hg : 0 < E.g 2 s
    · simp [Xnet,E.G_X_indifferent hg]
    · have hzG := le_antisymm (le_of_not_gt hg) (E.g_nonneg 2 s)
      have hzL : E.g 0 s = 0 := by
        apply le_antisymm _ (E.g_nonneg 0 s)
        by_contra! hh
        exact (not_lt_of_ge (le_of_not_gt hg)) (E.L_high_G hp hh)
      have hzM : E.g 1 s = 0 := by
        apply le_antisymm _ (E.g_nonneg 1 s)
        by_contra! hh
        exact (not_lt_of_ge (le_of_not_gt hg)) (E.M_high_G hp hh)
      simp [Xnet,hzG,hzL,hzM]
  · simp only [highDensity,if_neg hp,sub_zero]
    have hzG : E.g 2 s = 0 := by
      apply le_antisymm _ (E.g_nonneg 2 s)
      by_contra! hh
      exact hp (K.hpT.trans_le (E.G_localized hh).1)
    by_cases heq : E.x s = K.p
    · have he : E.Xnet s = K.m*E.g 1 s*(K.v-K.p) := by simp [Xnet,heq,hzG]
      by_cases hm : 0 < E.g 1 s
      · have hd : E.d 0 s = 1 := by
          refine le_antisymm (E.d_range 0 s).2 ?_
          by_contra! hh
          have hb := E.X_reject s hh
          rw [heq,hzG] at hb
          simp at hb
          have hpos := mul_pos (mul_pos K.hm hm)
            (by linarith [K.hpT,K.hTb,K.hbv] : 0 < K.v-K.p)
          exact (not_lt_of_ge hb) hpos
        rw [he,hd,mul_comm 1,mul_one]
        ring
      · rw [he,le_antisymm (le_of_not_gt hm) (E.g_nonneg 1 s)]
        ring
    · have hzM : E.g 1 s = 0 := by
        apply le_antisymm _ (E.g_nonneg 1 s)
        by_contra! hm
        exact heq (le_antisymm (le_of_not_gt hp) (E.M_price_ge_p hm))
      have hzL : E.g 0 s = 0 := by
        apply le_antisymm _ (E.g_nonneg 0 s)
        by_contra! hl
        exact heq (le_antisymm (le_of_not_gt hp) (E.L_price_ge_p hl))
      simp [Xnet,hzG,hzL,hzM]

/-- Exact integrated contribution of the large column. -/
theorem X_buyer_payoff :
    (∫ s, E.d 0 s*E.Xnet s ∂ν) =
      K.m*(1-E.highProbability)*(K.v-K.p) := by
  simp_rw [E.X_buyer_density]
  rw [integral_const_mul,integral_sub (E.g_int 1) E.high_int,E.g_one]
  unfold highProbability
  ring

theorem X_buyer_int : Integrable (fun s => E.d 0 s*E.Xnet s) ν := by
  simp_rw [E.X_buyer_density]
  exact ((E.g_int 1).sub E.high_int).const_mul _

theorem int_bounded_times_g (i : Fin 3) (f : O → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ s, |f s| ≤ C) : Integrable (fun s => f s*E.g i s) ν := by
  apply (E.g_int i).bdd_mul hf.aestronglyMeasurable
  filter_upwards [] with s
  simpa [Real.norm_eq_abs] using hC s

theorem d_net_cell_int (k i : Fin 3) (v₀ m₀ : ℝ) :
    Integrable (fun s => (E.d k s*(v₀-E.x s)*m₀)*E.g i s) ν := by
  apply E.int_bounded_times_g i _ ((E.d_meas k).mul (measurable_const.sub E.x_meas) |>.mul measurable_const)
    ((|v₀|+E.H)*|m₀|)
  intro s
  rw [abs_mul,abs_mul,abs_of_nonneg (E.d_range k s).1]
  have hh := abs_sub (v₀) (E.x s)
  rw [abs_of_nonneg (E.x_range s).1] at hh
  have h1 : |v₀-E.x s| ≤ |v₀|+E.H := hh.trans (by linarith [(E.x_range s).2])
  have h2 := mul_le_mul_of_nonneg_right (E.d_range k s).2 (abs_nonneg (v₀-E.x s))
  rw [one_mul] at h2
  exact mul_le_mul_of_nonneg_right (h2.trans h1) (abs_nonneg m₀)

theorem A_buyer_int : Integrable (fun s => E.d 1 s*E.Anet s) ν := by
  have h := (E.d_net_cell_int 1 1 K.b K.u).add (E.d_net_cell_int 1 2 K.b K.t)
  convert h using 1 <;> ext s <;> simp [Anet] <;> ring

theorem J_buyer_int : Integrable (fun s => E.d 2 s*E.Jnet s) ν := by
  have h := (E.d_net_cell_int 2 2 K.v K.e).add (E.d_net_cell_int 2 1 K.p (K.j*K.u))
  convert h using 1 <;> ext s <;> simp [Jnet] <;> ring

theorem A_buyer_bounds :
    0 ≤ (∫ s, E.d 1 s*E.Anet s ∂ν) ∧
    (∫ s, E.d 1 s*E.Anet s ∂ν) ≤ K.b*(K.u+K.t) := by
  have hnon (s : O) : 0 ≤ E.d 1 s*E.Anet s := by
    by_cases hx : E.x s ≤ K.b
    · exact mul_nonneg (E.d_range 1 s).1
        (mul_nonneg (add_nonneg (mul_nonneg K.hu.le (E.g_nonneg 1 s))
          (mul_nonneg K.ht.le (E.g_nonneg 2 s))) (sub_nonneg.mpr hx))
    · rw [E.max_reject 1 s (by simpa using lt_of_not_ge hx),zero_mul]
  have hup (s : O) : E.d 1 s*E.Anet s ≤ (K.b*K.u)*E.g 1 s+(K.b*K.t)*E.g 2 s := by
    have h1 := add_nonneg (mul_nonneg K.hu.le (E.g_nonneg 1 s))
      (mul_nonneg K.ht.le (E.g_nonneg 2 s))
    have h2 := mul_nonneg (E.x_range s).1 h1
    have hb : 0 ≤ K.b := by linarith [K.hp,K.hpT,K.hTb]
    have h3 := mul_le_mul_of_nonneg_right (E.d_range 1 s).2 (mul_nonneg hb h1)
    have h4 := mul_nonneg (E.d_range 1 s).1 h2
    unfold Anet
    nlinarith only [h3,h4]
  refine ⟨integral_nonneg hnon,?_⟩
  have hh := integral_mono E.A_buyer_int
    (((E.g_int 1).const_mul (K.b*K.u)).add ((E.g_int 2).const_mul (K.b*K.t))) hup
  simp only [Pi.add_apply] at hh
  rw [integral_add ((E.g_int 1).const_mul _) ((E.g_int 2).const_mul _),
    E.int_const_g,E.int_const_g] at hh
  linarith

theorem J_buyer_bounds :
    0 ≤ (∫ s, E.d 2 s*E.Jnet s ∂ν) ∧
    (∫ s, E.d 2 s*E.Jnet s ∂ν) ≤ K.p*K.j*K.u+K.v*K.e := by
  have hnon (s : O) : 0 ≤ E.d 2 s*E.Jnet s := by
    by_cases hd : 0 < E.d 2 s
    · exact mul_nonneg hd.le (sub_nonneg.mpr (E.J_buy s hd))
    · rw [le_antisymm (le_of_not_gt hd) (E.d_range 2 s).1,zero_mul]
  have hup (s : O) : E.d 2 s*E.Jnet s ≤ (K.p*K.j*K.u)*E.g 1 s+(K.v*K.e)*E.g 2 s := by
    have h1 := add_nonneg (mul_nonneg (mul_nonneg K.hj.le K.hu.le) (E.g_nonneg 1 s))
      (mul_nonneg K.he.le (E.g_nonneg 2 s))
    have h2 := mul_nonneg (E.x_range s).1 h1
    have hv : 0 ≤ K.v := by linarith [K.hp,K.hpT,K.hTb,K.hbv]
    have hV := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg K.hp.le K.hj.le) K.hu.le) (E.g_nonneg 1 s))
      (mul_nonneg (mul_nonneg hv K.he.le) (E.g_nonneg 2 s))
    have h3 := mul_le_mul_of_nonneg_right (E.d_range 2 s).2 hV
    have h4 := mul_nonneg (E.d_range 2 s).1 h2
    unfold Jnet
    nlinarith only [h3,h4]
  refine ⟨integral_nonneg hnon,?_⟩
  have hh := integral_mono E.J_buyer_int
    (((E.g_int 1).const_mul (K.p*K.j*K.u)).add ((E.g_int 2).const_mul (K.v*K.e))) hup
  simp only [Pi.add_apply] at hh
  rw [integral_add ((E.g_int 1).const_mul _) ((E.g_int 2).const_mul _),
    E.int_const_g,E.int_const_g] at hh
  linarith

def buyerPayoff : ℝ :=
  (∫ s, E.d 0 s*E.Xnet s ∂ν)+(∫ s, E.d 1 s*E.Anet s ∂ν)+(∫ s, E.d 2 s*E.Jnet s ∂ν)

theorem buyer_bounds :
    K.m*(1-E.highProbability)*(K.v-K.p) ≤ E.buyerPayoff ∧
    E.buyerPayoff ≤ K.m*(1-E.highProbability)*(K.v-K.p)+K.b*(K.u+K.t)+K.p*K.j*K.u+K.v*K.e := by
  unfold buyerPayoff
  rw [E.X_buyer_payoff]
  constructor <;> linarith [E.A_buyer_bounds.1,E.A_buyer_bounds.2,E.J_buyer_bounds.1,E.J_buyer_bounds.2]



/-- The row maximum equals realized revenue of its entire law. -/
theorem realized_eq_R (i : Fin 3) :
    (∫ s, E.g i s*(E.x s*∑ k, K.game.mass i k*E.d k s) ∂ν) = E.R i := by
  have h (s : O) :
      E.g i s*(E.x s*∑ k, K.game.mass i k*E.d k s) = E.R i*E.g i s := by
    by_cases hi : 0 < E.g i s
    · have hopt : E.x s*∑ k, K.game.mass i k*E.d k s = E.R i := by
        fin_cases i <;> simp [game,sevenGame,sevenMass,Fin.sum_univ_three]
        · linear_combination E.L_opt s hi
        · linear_combination E.M_opt s hi
        · linear_combination E.G_opt s hi
      rw [hopt,mul_comm]
    · rw [le_antisymm (le_of_not_gt hi) (E.g_nonneg i s),zero_mul,mul_zero]
  simp_rw [h]
  exact E.int_const_g i (E.R i)

/-- The explicit buyer payoff is the Bayesian joint-mass payoff of the
actual seven-cell game, not an auxiliary approximation. -/
theorem buyerPayoff_eq_joint :
    E.buyerPayoff = ∑ k, ∫ s, E.d k s*
      (∑ i, (K.game.mass i k*E.g i s)*K.game.value i k -
        E.x s*(∑ i, K.game.mass i k*E.g i s)) ∂ν := by
  have h0 (s : O) : E.Xnet s =
      (∑ i, (K.game.mass i 0*E.g i s)*K.game.value i 0) -
        E.x s*(∑ i, K.game.mass i 0*E.g i s) := by
    simp [Xnet,game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three]
    ring
  have h1 (s : O) : E.Anet s =
      (∑ i, (K.game.mass i 1*E.g i s)*K.game.value i 1) -
        E.x s*(∑ i, K.game.mass i 1*E.g i s) := by
    simp [Anet,game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three]
    ring
  have h2 (s : O) : E.Jnet s =
      (∑ i, (K.game.mass i 2*E.g i s)*K.game.value i 2) -
        E.x s*(∑ i, K.game.mass i 2*E.g i s) := by
    simp [Jnet,game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three]
    ring
  unfold buyerPayoff
  rw [Fin.sum_univ_three]
  simp_rw [h0,h1,h2]

end OfferEquilibrium

open ResearchNotes.FiniteEquilibrium
universe u

/-- All limiting offer menus of Appendix A.3 satisfy the interior target
uniformly for the actual masses as τ tends to zero. This theorem is
independent of the offer type, density, measure or menu multiplicity.
It includes exact equilibrium existence from the two-price witness. -/
theorem paper_menu_uniform_payoffs {w p b v j f ε : ℝ}
    (hp : 0 < p) (hpw : p < w) (hwb : w < b) (hbv : b < v)
    (hjbig : (b-p)/p < j) (hf : f ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    let c := f*((b-p)/(v-b))*j
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∃ K : SevenParameters,
        K.game.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
        K.game.value = cellMean p b v ∧
        (∃ σ d h, K.game.Exact {p,b} σ d h) ∧
        ∀ (O : Type u) [MeasurableSpace O] (ν : Measure O)
          (E : K.OfferEquilibrium ν),
          |(∑ i, E.R i)-p| < ε ∧ |E.buyerPayoff-(w-p)*(1-f)| < ε := by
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
  have hsame : g = K.game := by
    cases hg : K.game
    cases g
    simp_all
  subst g
  refine ⟨K,hgm,hgv,hex,?_⟩
  intro O _ ν E
  let H := E.highProbability
  have hlow := E.high_frequency_lower
  have hupp := E.high_frequency_upper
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
  have hS := E.seller_bounds
  have hSlo : SL t ≤ ∑ i, E.R i := by
    rw [Fin.sum_univ_three,hS.1,hS.2.1,ha,hm,hpK,hjK,hu]
    change _ + _ + _ ≥ SL t
    dsimp [SL,L,M]
    have hh := hS.2.2.1
    rw [hbK,htK] at hh
    nlinarith only [hh]
  have hShi : (∑ i, E.R i) ≤ SU t := by
    rw [Fin.sum_univ_three,hS.1,hS.2.1,ha,hm,hpK,hjK,hu]
    dsimp [SU,L,M]
    have hh := hS.2.2.2
    rw [hbK,hu,htK,he] at hh
    nlinarith only [hh]
  let B := E.buyerPayoff
  have hB := E.buyer_bounds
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


end
end SevenParameters
end ResearchNotes.DistributivePower
