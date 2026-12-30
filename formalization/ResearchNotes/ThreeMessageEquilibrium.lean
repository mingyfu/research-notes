import ResearchNotes.ThreeMessages
import ResearchNotes.PoolingEquilibrium

/-!
# Exact witness for the seven-cell construction

The two-price equilibrium below uses the actual cells of Appendix A.2.
All nonnegative real deviations are checked, not just the two offered prices.
The exact existence result is deliberately separate from the robustness of
limiting menus under small interim errors.
-/
open scoped BigOperators Topology
open Set Filter Finset
open ResearchNotes.FiniteEquilibrium

namespace ResearchNotes.DistributivePower
noncomputable section
set_option maxHeartbeats 1500000

/-- The local seven-cell game, written with the two large masses as parameters. -/
def sevenMass (a m u t e j : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![a,0,0], ![m,u,j*u], ![u,t,e]]

def sevenGame (a m u t e j p b v : ℝ)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (he : 0 ≤ e) (hj : 0 ≤ j) : Game (Fin 3) (Fin 3) where
  mass := sevenMass a m u t e j
  value := cellMean p b v
  mass_nonneg := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [sevenMass, ha, hm, hu, ht, he, mul_nonneg hj hu]

private def highLaw (l f : ℝ) : Fin 3 → ℝ := ![l,f,1]

private def twoLaw (p b l f : ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  if s = b then highLaw l f i else if s = p then 1-highLaw l f i else 0

private def highAccept (p b j : ℝ) : Fin 3 → ℝ :=
  ![p/b, 1, ((1+j)*(p/b)-1)/j]

private def columnLow (p b : ℝ) : Fin 3 → ℝ := ![p,b,p]

private def twoAccept (p b j : ℝ) (k : Fin 3) (s : ℝ) : ℝ :=
  if s = b then highAccept p b j k
  else if s ≤ p then 1 else if s < columnLow p b k then 1 else 0

private def lowXMean (a m p v l f : ℝ) : ℝ :=
  (a*(1-l)*p + m*(1-f)*v)/(a*(1-l)+m*(1-f))

private def twoBelief (a m p b v l f : ℝ) (k : Fin 3) (s : ℝ) : ℝ :=
  if s = b then b else if s = p ∧ k = 0 then lowXMean a m p v l f
  else columnLow p b k

/-- Exact existence with freely parameterized positive cell masses. The
two identities are the Bayesian indifference equations at the high quote. -/
theorem seven_exact_witness {a m u t e j p b v l f : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hu : 0 < u) (ht : 0 < t)
    (he : 0 < e) (hj : 0 < j) (hp : 0 < p) (hpb : p < b) (hbv : b < v)
    (hl : l ∈ Ioo (0 : ℝ) 1) (hf : f ∈ Ioo (0 : ℝ) 1)
    (hjbig : (b-p)/p < j)
    (hx : a*l*(b-p) = (u+m*f)*(v-b))
    (hJ : j*u*f*(b-p) = e*(v-b))
    (hG : e/j ≤ t) :
    let g := sevenGame a m u t e j p b v ha.le hm.le hu.le ht.le he.le hj.le
    g.Exact {p,b} (twoLaw p b l f) (twoAccept p b j) (twoBelief a m p b v l f) := by
  classical
  dsimp only
  let g := sevenGame a m u t e j p b v ha.le hm.le hu.le ht.le he.le hj.le
  change g.Exact {p,b} (twoLaw p b l f) (twoAccept p b j) (twoBelief a m p b v l f)
  have hb : 0 < b := hp.trans hpb
  have hpne : p ≠ b := hpb.ne
  have hbpne : b ≠ p := hpb.ne'
  have hbn : b ≠ 0 := hb.ne'
  have hjn : j ≠ 0 := hj.ne'
  have hbig : b < p*(1+j) := by
    have hh := (div_lt_iff₀ hp).mp hjbig
    nlinarith
  let r := p/b
  let z := ((1+j)*r-1)/j
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hp hb, (div_lt_one hb).2 hpb⟩
  have hz : z ∈ Ioo (0 : ℝ) 1 := by
    have hh : (1+j)*r > 1 := by
      dsimp [r]
      rw [← mul_div_assoc, gt_iff_lt, lt_div_iff₀ hb]
      nlinarith
    have hh' : (1+j)*r < 1+j := by
      have hh0 : 0 < 1+j := by linarith
      nlinarith [mul_lt_mul_of_pos_left hr.2 hh0]
    exact ⟨div_pos (sub_pos.mpr hh) hj, (div_lt_one hj).2 (by linarith)⟩
  have hrb : b*r = p := by dsimp [r]; field_simp
  have hzb : b*(1+j*z) = p*(1+j) := by
    dsimp [z,r]
    field_simp
    <;> ring
  have hGdiff : p*(u+t+e) ≤ b*(u*r+t+e*z) := by
    have heq : b*z = p - (b-p)/j := by
      dsimp [z,r]
      field_simp
      <;> ring
    have hdiff : b*(u*r+t+e*z)-p*(u+t+e) = (b-p)*(t-e/j) := by
      rw [show b*(u*r+t+e*z) = u*(b*r)+b*t+e*(b*z) by ring, hrb, heq]
      ring
    have hnon := mul_nonneg (sub_nonneg.mpr hpb.le) (sub_nonneg.mpr hG)
    linarith
  have hD : 0 < a*(1-l)+m*(1-f) :=
    add_pos (mul_pos ha (sub_pos.mpr hl.2)) (mul_pos hm (sub_pos.mpr hf.2))
  have hmean : lowXMean a m p v l f ∈ Icc p v := by
    constructor
    · unfold lowXMean
      apply (le_div_iff₀ hD).2
      have hh := mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hf.2.le)) (sub_nonneg.mpr (hpb.trans hbv).le)
      nlinarith only [hh]
    · unfold lowXMean
      apply (div_le_iff₀ hD).2
      have hh := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hl.2.le)) (sub_nonneg.mpr (hpb.trans hbv).le)
      nlinarith only [hh]
  have hhigh (i : Fin 3) : highLaw l f i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> simp [highLaw, hl.1.le, hl.2.le, hf.1.le,hf.2.le]
  have hacc (k : Fin 3) : highAccept p b j k ∈ Icc (0 : ℝ) 1 := by
    fin_cases k
    · exact ⟨hr.1.le,hr.2.le⟩
    · norm_num [highAccept]
    · exact ⟨hz.1.le,hz.2.le⟩
  have hbel (k : Fin 3) (s : ℝ) :
      twoBelief a m p b v l f k s ∈ Icc (columnLow p b k)
        ((![v,b,v] : Fin 3 → ℝ) k) := by
    by_cases hs : s = b
    · subst s
      fin_cases k <;> simp [twoBelief,columnLow,hpb.le,hbv.le]
    · by_cases hs' : s = p
      · subst s
        fin_cases k <;> simp [twoBelief,columnLow,hpne,hmean,hpb.le.trans hbv.le]
      · fin_cases k <;> simp [twoBelief,columnLow,hs,hs',hpb.le.trans hbv.le]
  have hpRevenue (i : Fin 3) : g.revenue (twoAccept p b j) i p =
      (![p*a,p*(m+(1+j)*u),p*(u+t+e)] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp [g, Game.revenue,sevenGame,sevenMass,twoAccept,hpne,hp.ne',Fin.sum_univ_three] <;> ring
  have hbRevenue (i : Fin 3) : g.revenue (twoAccept p b j) i b =
      (![p*a,p*(m+(1+j)*u),b*(u*r+t+e*z)] : Fin 3 → ℝ) i := by
    fin_cases i
    · simp [g, Game.revenue,sevenGame,sevenMass,twoAccept,highAccept,Fin.sum_univ_three,← show p/b = r from rfl]
      nlinarith [congrArg (fun x : ℝ => a*x) hrb]
    · simp [g, Game.revenue,sevenGame,sevenMass,twoAccept,highAccept,Fin.sum_univ_three,← show p/b = r from rfl,← show ((1+j)*r-1)/j = z from rfl]
      nlinarith [congrArg (fun x : ℝ => m*x) hrb,congrArg (fun x : ℝ => u*x) hzb]
    · simp [g, Game.revenue,sevenGame,sevenMass,twoAccept,highAccept,Fin.sum_univ_three,← show p/b = r from rfl,← show ((1+j)*r-1)/j = z from rfl]
  have hR (i : Fin 3) :
      g.realized {p,b} (twoLaw p b l f) (twoAccept p b j) i =
        (![p*a,p*(m+(1+j)*u),b*(u*r+t+e*z)] : Fin 3 → ℝ) i := by
    rw [Game.realized, Finset.sum_insert (by simp [hpne]),Finset.sum_singleton,
      hpRevenue,hbRevenue]
    fin_cases i <;> simp [twoLaw,highLaw,hpne] <;> ring
  have hRp (i : Fin 3) : g.revenue (twoAccept p b j) i p ≤
      g.realized {p,b} (twoLaw p b l f) (twoAccept p b j) i := by
    rw [hpRevenue,hR]
    fin_cases i <;> simp [hGdiff]
  have hRb (i : Fin 3) : g.revenue (twoAccept p b j) i b =
      g.realized {p,b} (twoLaw p b l f) (twoAccept p b j) i := by
    rw [hbRevenue,hR]
  constructor
  · intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> positivity
  · intro i s
    have hh := hhigh i
    unfold twoLaw
    split <;> rename_i hs
    · exact hh.1
    · split
      · linarith [hh.2]
      · norm_num
  · intro i s hs
    have hnp : s ≠ p := by intro h; subst s; simp at hs
    have hnb : s ≠ b := by intro h; subst s; simp at hs
    simp [twoLaw,hnp,hnb]
  · intro i
    rw [Finset.sum_insert (by simp [hpne]),Finset.sum_singleton]
    simp [twoLaw,hpne]
  · intro k s
    unfold twoAccept
    split
    · exact hacc k
    · split <;> try norm_num
      split <;> norm_num
  · intro k s _ _
    by_cases hb' : s = b
    · subst s
      simp [twoBelief,twoAccept]
    · by_cases hp' : s = p
      · subst s
        have hlow := (hbel k p).1
        have hpLow : p ≤ columnLow p b k := by fin_cases k <;> simp [columnLow,hpb.le]
        have hpBel := hpLow.trans hlow
        simp [twoAccept,hpne,max_eq_left (sub_nonneg.mpr hpBel)]
      · by_cases hsp : s ≤ p
        · have hh : s ≤ columnLow p b k := hsp.trans (by fin_cases k <;> simp [columnLow,hpb.le])
          simp [twoAccept,twoBelief,hb',hp',hsp,max_eq_left (sub_nonneg.mpr hh)]
        · by_cases hs : s < columnLow p b k
          · simp [twoAccept,twoBelief,hb',hp',hsp,hs,max_eq_left (sub_nonneg.mpr hs.le)]
          · simp [twoAccept,twoBelief,hb',hp',hsp,hs,max_eq_right (sub_nonpos.mpr (le_of_not_gt hs))]
  · intro i s _ hs
    by_cases hb' : s = b
    · subst s; exact (hRb i).le
    · by_cases hsp : s ≤ p
      · apply le_trans _ (hRp i)
        rw [hpRevenue]
        fin_cases i <;> simp [g, Game.revenue,sevenGame,sevenMass,twoAccept,hb',hsp,Fin.sum_univ_three]
        · exact mul_le_mul_of_nonneg_right hsp ha.le
        · nlinarith [mul_le_mul_of_nonneg_right hsp (show 0 ≤ m+u+j*u by positivity)]
        · exact mul_le_mul_of_nonneg_right hsp (by positivity)
      · by_cases hsb : s < b
        · have hRmid : g.revenue (twoAccept p b j) i s =
              (![0,s*u,s*t] : Fin 3 → ℝ) i := by
            fin_cases i <;> simp [g,Game.revenue,sevenGame,sevenMass,twoAccept,columnLow,hb',hsp,hsb,not_lt_of_ge (le_of_not_ge hsp),Fin.sum_univ_three]
          rw [hRmid,hR]
          fin_cases i
          · simp; positivity
          · simp
            have hh := mul_le_mul_of_nonneg_right hsb.le hu.le
            have hh' := mul_le_mul_of_nonneg_right hbig.le hu.le
            nlinarith [mul_pos hp hm]
          · simp
            have hh := mul_le_mul_of_nonneg_right hsb.le ht.le
            have hn : 0 ≤ u*r+e*z := add_nonneg (mul_nonneg hu.le hr.1.le) (mul_nonneg he.le hz.1.le)
            nlinarith [mul_nonneg hb.le hn]
        · have hRzero : g.revenue (twoAccept p b j) i s = 0 := by
            fin_cases i <;> simp [g,Game.revenue,sevenGame,sevenMass,twoAccept,columnLow,hb',hsp,not_lt_of_ge (le_of_not_ge hsp),hsb,Fin.sum_univ_three]
          rw [hRzero,hR]
          fin_cases i
          · simp; positivity
          · simp; positivity
          · simp
            exact mul_nonneg hb.le (add_nonneg (add_nonneg (mul_nonneg hu.le hr.1.le) ht.le) (mul_nonneg he.le hz.1.le))
  · intro k s hs
    by_cases hb' : s = b
    · subst s
      fin_cases k <;> simp [g,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,twoLaw,highLaw,twoBelief,Fin.sum_univ_three]
      · nlinarith only [hx]
      · ring
      · nlinarith only [hJ]
    · by_cases hp' : s = p
      · subst s
        fin_cases k <;> simp [g,Game.joint,Game.moment,sevenGame,sevenMass,cellMean,twoLaw,highLaw,twoBelief,columnLow,hpne,Fin.sum_univ_three]
        · unfold lowXMean
          field_simp [hD.ne']
          <;> ring
      · exfalso
        simpa [g,Game.joint,twoLaw,hb',hp'] using hs
  · intro k s A B _ _ hh
    have hmem := hbel k s
    have hlo : A ≤ columnLow p b k := by
      fin_cases k
      · exact (hh 0 (by simpa [g,sevenGame,sevenMass] using ha)).1
      · exact (hh 1 (by simpa [g,sevenGame,sevenMass] using hu)).1
      · exact (hh 1 (by simpa [g,sevenGame,sevenMass] using mul_pos hj hu)).1
    have hhi : (![v,b,v] : Fin 3 → ℝ) k ≤ B := by
      fin_cases k
      · exact (hh 1 (by simpa [g,sevenGame,sevenMass] using hm)).2
      · exact (hh 1 (by simpa [g,sevenGame,sevenMass] using hu)).2
      · exact (hh 2 (by simpa [g,sevenGame,sevenMass] using he)).2
    exact ⟨hlo.trans hmem.1,hmem.2.trans hhi⟩

/-- Exact existence for the paper's own parameters, for all sufficiently
small positive τ. No extra restriction on the target frequency f is
imposed. The masses and means agree with equation (13), not an
approximation to that table. -/
theorem three_message_exact_exists {w p b v j f : ℝ}
    (hp : 0 < p) (hpw : p < w) (hwb : w < b) (hbv : b < v)
    (hjbig : (b-p)/p < j) (hf : f ∈ Ioo (0 : ℝ) 1) :
    let c := f*((b-p)/(v-b))*j
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∃ g : Game (Fin 3) (Fin 3),
        g.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
        g.value = cellMean p b v ∧
        ∃ σ d h, g.Exact {p,b} σ d h := by
  let c := f*((b-p)/(v-b))*j
  let M := fun t : ℝ => mainMass w p b v (t^2) t (c*t^2)
  let L := fun t : ℝ => lowMass w p b v (t^2) t (c*t^2) j
  have hpb := hpw.trans hwb
  have hpv := hpb.trans hbv
  have hj : 0 < j := (div_pos (sub_pos.mpr hpb) hp).trans hjbig
  have hc : 0 < c := mul_pos (mul_pos hf.1 (div_pos (sub_pos.mpr hpb) (sub_pos.mpr hbv))) hj
  have hcontM : Continuous M := by dsimp [M,mainMass]; fun_prop
  have hcontL : Continuous L := by dsimp [L,lowMass,mainMass]; fun_prop
  have hM0 : M 0 = (w-p)/(v-p) := by simp [M,mainMass]
  have hL0 : L 0 = (v-w)/(v-p) := by
    simp [L,lowMass,mainMass]
    field_simp [sub_ne_zero.mpr hpv.ne']
    <;> ring
  have hl0 : (0^2+M 0*f)*(v-b) < L 0*(b-p) := by
    have hpos : 0 < M 0 := by rw [hM0]; exact div_pos (sub_pos.mpr hpw) (sub_pos.mpr hpv)
    have hh : L 0*(b-p)-M 0*(v-b) = b-w := by
      rw [hL0,hM0]
      field_simp [sub_ne_zero.mpr hpv.ne']
      <;> ring
    have hh' : M 0*f*(v-b) ≤ M 0*(v-b) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hf.2.le hpos.le]) (sub_nonneg.mpr hbv.le)
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add]
    linarith
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (t^2+M t*f)*(v-b) < L t*(b-p) := by
    have h1 : Continuous (fun t : ℝ => (t^2+M t*f)*(v-b)) := by fun_prop
    have h2 : Continuous (fun t : ℝ => L t*(b-p)) := by fun_prop
    have hEv : ∀ᶠ t in 𝓝 (0 : ℝ), (t^2+M t*f)*(v-b) < L t*(b-p) :=
      (isOpen_lt h1 h2).mem_nhds hl0
    exact hEv.filter_mono nhdsWithin_le_nhds
  have hsmallG : ∀ᶠ t : ℝ in 𝓝[>] 0, c/j*t < 1 := by
    have h1 : Continuous (fun t : ℝ => c/j*t) := by fun_prop
    have h0 : c/j*(0:ℝ) < 1 := by norm_num
    have hEv : ∀ᶠ t in 𝓝 (0 : ℝ), c/j*t < 1 :=
      (isOpen_lt h1 continuous_const).mem_nhds h0
    exact hEv.filter_mono nhdsWithin_le_nhds
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [positive_large_cells (pbar := b) (c := c) (j := j) hpw (hwb.trans hbv),
    hsmall,hsmallG,htpos] with t hmass hlt hGt ht
  let u := t^2
  let e := c*t^2
  let a := L t
  let m := M t
  have ha : 0 < a := hmass.2
  have hm : 0 < m := hmass.1
  have hu : 0 < u := by dsimp [u]; positivity
  have he : 0 < e := mul_pos hc hu
  let l := (u+m*f)*(v-b)/(a*(b-p))
  have hden : 0 < a*(b-p) := mul_pos ha (sub_pos.mpr hpb)
  have hl : l ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos (mul_pos (add_pos hu (mul_pos hm hf.1)) (sub_pos.mpr hbv)) hden,
      (div_lt_one hden).2 hlt⟩
  have hx : a*l*(b-p) = (u+m*f)*(v-b) := by
    dsimp only [l]
    rw [show a*((u+m*f)*(v-b)/(a*(b-p)))*(b-p) =
      ((u+m*f)*(v-b)/(a*(b-p)))*(a*(b-p)) by ring]
    exact div_mul_cancel₀ _ hden.ne'
  have hJ : j*u*f*(b-p) = e*(v-b) := by
    dsimp [e,u,c]
    field_simp [sub_ne_zero.mpr hbv.ne']
    <;> ring
  have hG : e/j ≤ t := by
    have hh := mul_le_mul_of_nonneg_right hGt.le ht.le
    dsimp [e]
    convert hh using 1 <;> ring
  let g := sevenGame a m u t e j p b v ha.le hm.le hu.le ht.le he.le hj.le
  refine ⟨g,rfl,rfl, twoLaw p b l f,twoAccept p b j,twoBelief a m p b v l f,?_⟩
  exact seven_exact_witness ha hm hu ht he hj hp hpb hbv hl hf hjbig hx hJ hG

open MeasureTheory

/-- Feasible three-message policy on the original probability space,
together with an exact reduced-game PBE at the same parameters. -/
theorem exists_three_message_rule_and_equilibrium {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : Integrable Z μ)
    {p f ε : ℝ} (hp0 : 0 < p) (hp : p < ∫ x, Z x ∂μ)
    (hf : f ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hlpos : 0 < μ.real {x | Z x < p}) (hupos : 0 < μ.real {x | Z x < p}ᶜ) :
    let w := ∫ x, Z x ∂μ
    ∃ b v j c : ℝ, w < b ∧ b < v ∧ v < w + ε ∧
      (b-p)/p < j ∧ c = f*((b-p)/(v-b))*j ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∃ g : Game (Fin 3) (Fin 3),
          g.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
          g.value = cellMean p b v ∧
          (∃ σ d h, g.Exact {p,b} σ d h) ∧
          ∃ rule : (Fin 3 × Fin 3) → Ω → ℝ,
            (∀ i, Measurable (rule i)) ∧
            (∀ i x, 0 ≤ rule i x) ∧
            (∀ x, ∑ i, rule i x = 1) ∧
            ∀ i, (∫ x, rule i x ∂μ) = g.mass i.1 i.2 ∧
              (∫ x, Z x * rule i x ∂μ) = g.mass i.1 i.2 * g.value i.1 i.2 := by
  obtain ⟨b,v,j,c,hb,hv,hεv,hj,hc,hrule⟩ :=
    exists_three_message_rule_at_cut μ Z hZm hZ hp0 hp hf hε hlpos hupos
  refine ⟨b,v,j,c,hb,hv,hεv,hj,hc,?_⟩
  have he := three_message_exact_exists hp0 hp hb hv hj hf
  dsimp only at he
  rw [← hc] at he
  filter_upwards [hrule,he] with t hR hE
  obtain ⟨g,hm,hz,hE⟩ := hE
  refine ⟨g,hm,hz,hE,?_⟩
  rw [hm,hz]
  exact hR

end
end ResearchNotes.DistributivePower
