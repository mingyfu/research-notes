import Mathlib.Tactic
import Mathlib.Analysis.Convex.Basic

/-! Aggregate ex ante revenue-tolerance duality (CP S5.1).
A convex set of attainable shortfall/surplus pairs need not be closed,
and the infimum over approximately optimal menus need not be attained. -/
open Set
namespace ResearchNotes.CountervailingPower
noncomputable section

def toleranceSurpluses (C : Set (ℝ × ℝ)) (η : ℝ) : Set ℝ :=
  {y | ∃ x ≤ η, (x,y) ∈ C}

def dualSurpluses (C : Set (ℝ × ℝ)) (η lam : ℝ) : Set ℝ :=
  (fun p : ℝ × ℝ => p.2 + lam * (p.1 - η)) '' C

theorem tolerance_inf_support (C : Set (ℝ × ℝ)) (η : ℝ)
    (hconv : Convex ℝ C) (hpos : ∀ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hη : 0 < η) (hzero : ∃ y, (0,y) ∈ C) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ p ∈ C,
        sInf (toleranceSurpluses C η) ≤ p.2 + lam * (p.1 - η) := by
  let m := sInf (toleranceSurpluses C η)
  have hb : BddBelow (toleranceSurpluses C η) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x,hx,hxy⟩
    exact (hpos (x,y) hxy).2
  obtain ⟨y₀,hy₀⟩ := hzero
  have hfeas (p : ℝ × ℝ) (hp : p ∈ C) (hx : p.1 ≤ η) : m ≤ p.2 := by
    exact csInf_le hb ⟨p.1,hx,hp⟩
  have hslope (p q : ℝ × ℝ) (hp : p ∈ C) (hq : q ∈ C)
      (hpx : η < p.1) (hqx : q.1 < η) :
      (m - p.2) / (p.1 - η) ≤ (q.2 - m) / (η - q.1) := by
    have hd : 0 < p.1 - q.1 := sub_pos.mpr (hqx.trans hpx)
    let a := (η - q.1)/(p.1 - q.1)
    let b := (p.1 - η)/(p.1 - q.1)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hqx.le) hd.le
    have hb' : 0 ≤ b := div_nonneg (sub_nonneg.mpr hpx.le) hd.le
    have hab : a + b = 1 := by dsimp [a,b]; field_simp; ring
    have hmemb : a • p + b • q ∈ C := hconv hp hq ha hb' hab
    have hcoord : (a • p + b • q).1 = η := by
      change a * p.1 + b * q.1 = η
      dsimp [a,b]; field_simp; ring
    have hh := hfeas _ hmemb hcoord.le
    change m ≤ a * p.2 + b * q.2 at hh
    dsimp [a,b] at hh
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hd] at hh
    apply (div_le_div_iff₀ (sub_pos.mpr hpx) (sub_pos.mpr hqx)).mpr
    nlinarith
  let T : Set ℝ := {0} ∪ {t | ∃ p ∈ C, η < p.1 ∧ t = (m-p.2)/(p.1-η)}
  have hTne : T.Nonempty := ⟨0,Or.inl rfl⟩
  have hTbound (q : ℝ × ℝ) (hq : q ∈ C) (hx : q.1 < η) :
      ∀ t ∈ T, t ≤ (q.2 - m)/(η - q.1) := by
    intro t ht
    rcases ht with ht | ⟨p,hp,hpx,rfl⟩
    · have ht' : t = 0 := ht
      rw [ht']
      exact div_nonneg (sub_nonneg.mpr (hfeas q hq hx.le)) (sub_nonneg.mpr hx.le)
    · exact hslope p q hp hq hpx hx
  have hTb : BddAbove T := ⟨(y₀-m)/η, by
    simpa using hTbound (0,y₀) hy₀ hη⟩
  let lam := sSup T
  have hlam : 0 ≤ lam := le_csSup hTb (Or.inl rfl)
  refine ⟨lam,hlam,?_⟩
  intro p hp
  rcases lt_trichotomy p.1 η with hx | hx | hx
  · have hu : lam ≤ (p.2-m)/(η-p.1) := csSup_le hTne (hTbound p hp hx)
    have hu' := (le_div_iff₀ (sub_pos.mpr hx)).mp hu
    nlinarith
  · have hh := hfeas p hp hx.le
    simpa [hx] using hh
  · have hl : (m-p.2)/(p.1-η) ≤ lam :=
      le_csSup hTb (Or.inr ⟨p,hp,hx,rfl⟩)
    have hl' := (div_le_iff₀ (sub_pos.mpr hx)).mp hl
    linarith

/-- Exact duality for a positive ex ante tolerance. The multiplier may be
zero, but using strictly positive multipliers has the same supremum. -/
theorem tolerance_inf_duality (C : Set (ℝ × ℝ)) (η : ℝ)
    (hconv : Convex ℝ C) (hpos : ∀ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hη : 0 < η) (hzero : ∃ y, (0,y) ∈ C) :
    sInf (toleranceSurpluses C η) =
      sSup {v : ℝ | ∃ lam > 0, v = sInf (dualSurpluses C η lam)} := by
  let m := sInf (toleranceSurpluses C η)
  let D : Set ℝ := {v : ℝ | ∃ lam > 0, v = sInf (dualSurpluses C η lam)}
  obtain ⟨y₀,hy₀⟩ := hzero
  have hc : C.Nonempty := ⟨(0,y₀),hy₀⟩
  have hpr : (toleranceSurpluses C η).Nonempty := ⟨y₀,0,hη.le,hy₀⟩
  have hdu (lam : ℝ) (hlam : 0 ≤ lam) : BddBelow (dualSurpluses C η lam) := by
    refine ⟨-lam*η,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have h1 := (hpos p hp).1
    have h2 := (hpos p hp).2
    nlinarith [mul_nonneg hlam h1]
  have hweak (lam : ℝ) (hlam : 0 ≤ lam) :
      sInf (dualSurpluses C η lam) ≤ m := by
    apply le_csInf hpr
    rintro y ⟨x,hx,hxy⟩
    have hlow := csInf_le (hdu lam hlam) (show y + lam*(x-η) ∈ dualSurpluses C η lam from
      ⟨(x,y),hxy,rfl⟩)
    exact hlow.trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hx)])
  have hDb : BddAbove D := ⟨m,by rintro _ ⟨lam,hlam,rfl⟩; exact hweak lam hlam.le⟩
  have hDn : D.Nonempty := ⟨sInf (dualSurpluses C η 1),1,by norm_num,rfl⟩
  obtain ⟨lam,hlam,hs⟩ := tolerance_inf_support C η hconv hpos hη ⟨y₀,hy₀⟩
  change m = sSup D
  apply le_antisymm _ (csSup_le hDn (by rintro _ ⟨lam',hlam',rfl⟩; exact hweak lam' hlam'.le))
  rcases eq_or_lt_of_le hlam with hzerolam | hpositive
  · have hall (p : ℝ × ℝ) (hp : p ∈ C) : m ≤ p.2 := by
      simpa [← hzerolam] using hs p hp
    by_contra! hbad
    let ε := (m - sSup D)/(2*η)
    have he : 0 < ε := div_pos (sub_pos.mpr hbad) (mul_pos (by norm_num) hη)
    have hl : m - ε*η ≤ sInf (dualSurpluses C η ε) := by
      apply le_csInf (hc.image _)
      rintro _ ⟨p,hp,rfl⟩
      nlinarith [hall p hp,mul_nonneg he.le (hpos p hp).1]
    have hd : sInf (dualSurpluses C η ε) ≤ sSup D := le_csSup hDb ⟨ε,he,rfl⟩
    have heq : ε*η = (m-sSup D)/2 := by dsimp [ε]; field_simp
    linarith
  · have hl : m ≤ sInf (dualSurpluses C η lam) := by
      apply le_csInf (hc.image _)
      rintro _ ⟨p,hp,rfl⟩
      exact hs p hp
    exact hl.trans (le_csSup hDb ⟨lam,hpositive,rfl⟩)

end
end ResearchNotes.CountervailingPower
