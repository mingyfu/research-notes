import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The seven occupied cells in Theorem 1(a)

Formalizes the construction in Appendix A.2, equation (13), of the
Distributive Power manuscript at main revision `0a85b6b`.
It verifies masses and moments and the binary-group conditional message
probabilities. The equilibrium claims are separate.
-/

open scoped BigOperators Topology
open Filter Set
namespace ResearchNotes.DistributivePower

/-- Construct conditional message probabilities for the lower and upper
prior groups. Every joint cell has the requested probability and first
moment. The prior group distributions can themselves be arbitrary; only
their masses and first moments enter the identities. -/
theorem two_group_message_probabilities {ι : Type*} [Fintype ι]
    {m z : ι → ℝ} {l h a : ℝ}
    (hlh : l < h) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, z i ∈ Icc l h)
    (hsum : ∑ i, m i = 1)
    (hmean : ∑ i, m i * z i = (1 - a) * l + a * h) :
    ∃ lower upper : ι → ℝ,
      (∀ i, 0 ≤ lower i ∧ 0 ≤ upper i) ∧
      (∑ i, lower i) = 1 ∧ (∑ i, upper i) = 1 ∧
      ∀ i, (1 - a) * lower i + a * upper i = m i ∧
        (1 - a) * l * lower i + a * h * upper i = m i * z i := by
  let q : ι → ℝ := fun i => (z i - l) / (h - l)
  have hd : 0 < h - l := sub_pos.mpr hlh
  have hb : 0 < 1 - a := sub_pos.mpr ha.2
  have hq (i : ι) : q i ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hz i).1) hd.le,
      (div_le_one hd).2 (by linarith [(hz i).2])⟩
  have hqmul (i : ι) : q i * (h - l) = z i - l :=
    div_mul_cancel₀ _ hd.ne'
  have hqm : (∑ i, m i * q i) = a := by
    have h : (∑ i, m i * q i) * (h - l) = a * (h - l) := by
      calc
        _ = ∑ i, m i * (z i - l) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, hqmul]
        _ = a * (h - l) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hmean]
          ring
    exact mul_right_cancel₀ hd.ne' h
  have hql : (∑ i, m i * (1 - q i)) = 1 - a := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hqm]
  let lower := fun i => m i * (1 - q i) / (1 - a)
  let upper := fun i => m i * q i / a
  refine ⟨lower, upper, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (mul_nonneg (hm i) (sub_nonneg.mpr (hq i).2)) hb.le,
      div_nonneg (mul_nonneg (hm i) (hq i).1) ha.1.le⟩
  · dsimp [lower]
    rw [← Finset.sum_div, hql, div_self hb.ne']
  · dsimp [upper]
    rw [← Finset.sum_div, hqm, div_self ha.1.ne']
  · intro i
    have hl : (1 - a) * lower i = m i * (1 - q i) := by
      dsimp [lower]
      rw [mul_comm, div_mul_cancel₀ _ hb.ne']
    have hu : a * upper i = m i * q i := by
      dsimp [upper]
      rw [mul_comm, div_mul_cancel₀ _ ha.1.ne']
    constructor
    · rw [hl, hu]
      ring
    · calc
        _ = ((1 - a) * lower i) * l + (a * upper i) * h := by ring
        _ = m i * (l + q i * (h - l)) := by rw [hl, hu]; ring
        _ = m i * z i := by rw [hqmul]; ring

noncomputable def mainMass (w p pbar v u τ e : ℝ) : ℝ :=
  (w - p - (u + τ) * (pbar - p)) / (v - p) - u - e

noncomputable def lowMass (w p pbar v u τ e j : ℝ) : ℝ :=
  1 - mainMass w p pbar v u τ e - (2 + j) * u - τ - e

/-- Rows L, M, G and columns X, A, J, in that order. -/
noncomputable def cellMass (w p pbar v u τ e j : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![lowMass w p pbar v u τ e j, 0, 0],
    ![mainMass w p pbar v u τ e, u, j*u], ![u, τ, e]]

/-- Empty cells can be given any mean; use p so all entries are bounded
by the same prior-group means. -/
def cellMean (p pbar v : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![p, p, p], ![v, pbar, p], ![v, pbar, v]]

theorem cellMass_sum (w p pbar v u τ e j : ℝ) :
    (∑ r, ∑ c, cellMass w p pbar v u τ e j r c) = 1 := by
  simp [Fin.sum_univ_three, cellMass, lowMass]
  ring

theorem cellMoment_sum {w p pbar v u τ e j : ℝ} (hpv : p < v) :
    (∑ r, ∑ c, cellMass w p pbar v u τ e j r c * cellMean p pbar v r c) = w := by
  have hn : (mainMass w p pbar v u τ e + u + e) * (v - p) =
      w - p - (u + τ) * (pbar - p) := by
    have he : mainMass w p pbar v u τ e + u + e =
        (w - p - (u + τ) * (pbar - p)) / (v - p) := by
      unfold mainMass
      ring
    rw [he, div_mul_cancel₀ _ (sub_pos.mpr hpv).ne']
  calc
    _ = p + (mainMass w p pbar v u τ e + u + e) * (v - p) +
        (u + τ) * (pbar - p) := by
      simp [Fin.sum_univ_three, cellMass, cellMean, lowMass]
      ring
    _ = w := by rw [hn]; ring

/-- The masses of the two large cells are strictly positive for small
enough positive τ. Here c is the fixed coefficient λj in e = cτ². -/
theorem positive_large_cells {w p pbar v c j : ℝ}
    (hp : p < w) (hw : w < v) :
    ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      0 < mainMass w p pbar v (τ ^ 2) τ (c * τ ^ 2) ∧
      0 < lowMass w p pbar v (τ ^ 2) τ (c * τ ^ 2) j := by
  let M := fun τ : ℝ => mainMass w p pbar v (τ ^ 2) τ (c * τ ^ 2)
  let L := fun τ : ℝ => lowMass w p pbar v (τ ^ 2) τ (c * τ ^ 2) j
  have hM : Continuous M := by dsimp [M, mainMass]; fun_prop
  have hL : Continuous L := by dsimp [L, lowMass, mainMass]; fun_prop
  have hd : 0 < v - p := by linarith
  have hM0 : 0 < M 0 := by
    simpa [M, mainMass] using div_pos (sub_pos.mpr hp) hd
  have hL0 : 0 < L 0 := by
    have hq : (w - p) / (v - p) < 1 := (div_lt_one hd).2 (by linarith)
    simpa [L, lowMass, mainMass] using sub_pos.mpr hq
  have heM : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < M τ :=
    (isOpen_lt continuous_const hM).mem_nhds hM0
  have heL : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < L τ :=
    (isOpen_lt continuous_const hL).mem_nhds hL0
  filter_upwards [heM.filter_mono nhdsWithin_le_nhds, heL.filter_mono nhdsWithin_le_nhds]
    with τ hm hl
  exact ⟨hm, hl⟩

/-- For any sufficiently small positive τ the actual 3-by-3 construction
can be sent with three messages per player. The two output vectors are
the distributions over message pairs conditional on the two prior groups. -/
theorem three_message_kernel {w p pbar v j c l h a : ℝ}
    (hl : l ≤ p) (hp : p < w) (hw : w < pbar) (hv : pbar < v) (hh : v ≤ h)
    (hj : 0 < j) (hc : 0 < c) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hprior : w = (1 - a) * l + a * h) :
    ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      let m := fun i : Fin 3 × Fin 3 => cellMass w p pbar v (τ ^ 2) τ
        (c * τ ^ 2) j i.1 i.2
      let z := fun i : Fin 3 × Fin 3 => cellMean p pbar v i.1 i.2
      ∃ lower upper : Fin 3 × Fin 3 → ℝ,
        (∀ i, 0 ≤ lower i ∧ 0 ≤ upper i) ∧
        (∑ i, lower i) = 1 ∧ (∑ i, upper i) = 1 ∧
        ∀ i, (1 - a) * lower i + a * upper i = m i ∧
          (1 - a) * l * lower i + a * h * upper i = m i * z i := by
  have hvw := hw.trans hv
  have hpv := hp.trans hvw
  have hlh := lt_of_le_of_lt hl (hpv.trans_le hh)
  have hτpos : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < τ :=
    self_mem_nhdsWithin
  filter_upwards [positive_large_cells (pbar := pbar) (c := c) (j := j) hp hvw,
    hτpos] with τ hmass hτ
  dsimp only
  apply two_group_message_probabilities hlh ha
  · rintro ⟨r, s⟩
    fin_cases r <;> fin_cases s
    · exact hmass.2.le
    · exact le_refl (0 : ℝ)
    · exact le_refl (0 : ℝ)
    · exact hmass.1.le
    · exact sq_nonneg τ
    · exact mul_nonneg hj.le (sq_nonneg τ)
    · exact sq_nonneg τ
    · exact hτ.le
    · exact mul_nonneg hc.le (sq_nonneg τ)
  · rintro ⟨r, s⟩
    have hp' : p ∈ Icc l h := ⟨hl, hpv.le.trans hh⟩
    have hpbar' : pbar ∈ Icc l h := ⟨hl.trans (hp.trans hw).le, hv.le.trans hh⟩
    have hv' : v ∈ Icc l h := ⟨hl.trans hpv.le, hh⟩
    fin_cases r <;> fin_cases s <;> first | exact hp' | exact hpbar' | exact hv'
  · rw [Fintype.sum_prod_type]
    exact cellMass_sum _ _ _ _ _ _ _ _
  · rw [Fintype.sum_prod_type, ← hprior]
    exact cellMoment_sum hpv

open MeasureTheory

/-- The threshold split used in Appendix A.2 gives a lower group mean
weakly below the target seller price and an upper group mean strictly
above the prior mean, provided both groups have positive probability. -/
theorem threshold_prior_groups {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : Integrable Z μ) (p : ℝ)
    (hp : p < ∫ x, Z x ∂μ)
    (hlpos : 0 < μ.real {x | Z x < p}) (hupos : 0 < μ.real {x | Z x < p}ᶜ) :
    let A := {x | Z x < p}
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ l h : ℝ,
      μ.real A = 1 - a ∧ μ.real Aᶜ = a ∧
      (∫ x in A, Z x ∂μ) = (1 - a) * l ∧
      (∫ x in Aᶜ, Z x ∂μ) = a * h ∧
      (∫ x, Z x ∂μ) = (1 - a) * l + a * h ∧
      l ≤ p ∧ (∫ x, Z x ∂μ) < h := by
  let A := {x | Z x < p}
  have hA : MeasurableSet A := measurableSet_lt hZm measurable_const
  let a := μ.real Aᶜ
  have ha0 : 0 < a := hupos
  have hμ : μ.real Aᶜ = 1 - μ.real A := by
    rw [measureReal_compl hA]
    simp
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hmass : μ.real A = 1 - a := by dsimp [a]; linarith
  let l := (∫ x in A, Z x ∂μ) / (1 - a)
  let h := (∫ x in Aᶜ, Z x ∂μ) / a
  have hml : (∫ x in A, Z x ∂μ) = (1 - a) * l := by
    dsimp [l]
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr ha1).ne']
  have hmh : (∫ x in Aᶜ, Z x ∂μ) = a * h := by
    dsimp [h]
    rw [mul_comm, div_mul_cancel₀ _ ha0.ne']
  have hw : (∫ x, Z x ∂μ) = (1 - a) * l + a * h := by
    rw [← hml, ← hmh, integral_add_compl hA hZ]
  have hle : l ≤ p := by
    have he : ∀ᵐ x ∂μ.restrict A, Z x ≤ p :=
      (ae_restrict_mem hA).mono (fun _ hx => le_of_lt hx)
    have hb := integral_mono_ae hZ.integrableOn (integrable_const p) he
    rw [setIntegral_const, hmass, smul_eq_mul, hml] at hb
    exact le_of_mul_le_mul_left hb (sub_pos.mpr ha1)
  refine ⟨a, ⟨ha0, ha1⟩, l, h, hmass, rfl, hml, hmh, hw, hle, ?_⟩
  by_contra! hbad
  have hlw : l < ∫ x, Z x ∂μ := hle.trans_lt hp
  have h₁ := mul_lt_mul_of_pos_left hlw (sub_pos.mpr ha1)
  have h₂ := mul_le_mul_of_nonneg_left hbad ha0.le
  linarith

/-- Lift the 3-by-3 cell computation to a measurable finite message rule
on the original probability space. The prior is sampled first and is not
changed by this rule. The posterior mean at any positive-mass message
pair is determined by the verified unnormalized first moment. -/
theorem three_message_rule {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Integrable Z μ)
    (A : Set Ω) (hA : MeasurableSet A)
    {w p pbar v j c l h a : ℝ}
    (hl : l ≤ p) (hp : p < w) (hw : w < pbar) (hv : pbar < v) (hh : v ≤ h)
    (hj : 0 < j) (hc : 0 < c) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hprior : w = (1 - a) * l + a * h)
    (hAl : μ.real A = 1 - a) (hAh : μ.real Aᶜ = a)
    (hlM : ∫ x in A, Z x ∂μ = (1 - a) * l)
    (hhM : ∫ x in Aᶜ, Z x ∂μ = a * h) :
    ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      let m := fun i : Fin 3 × Fin 3 => cellMass w p pbar v (τ ^ 2) τ
        (c * τ ^ 2) j i.1 i.2
      let z := fun i : Fin 3 × Fin 3 => cellMean p pbar v i.1 i.2
      ∃ g : (Fin 3 × Fin 3) → Ω → ℝ,
        (∀ i, Measurable (g i)) ∧
        (∀ i x, 0 ≤ g i x) ∧
        (∀ x, ∑ i, g i x = 1) ∧
        ∀ i, (∫ x, g i x ∂μ) = m i ∧
          (∫ x, Z x * g i x ∂μ) = m i * z i := by
  classical
  filter_upwards [three_message_kernel hl hp hw hv hh hj hc ha hprior]
    with τ hτ
  dsimp only at hτ ⊢
  obtain ⟨lower, upper, hnonneg, hlow, hupp, hcell⟩ := hτ
  let g := fun i => A.piecewise (fun _ : Ω => lower i) (fun _ : Ω => upper i)
  refine ⟨g, fun i => measurable_const.piecewise hA measurable_const, ?_, ?_, ?_⟩
  · intro i x
    by_cases hx : x ∈ A
    · simpa [g, hx] using (hnonneg i).1
    · simpa [g, hx] using (hnonneg i).2
  · intro x
    by_cases hx : x ∈ A
    · simpa [g, hx] using hlow
    · simpa [g, hx] using hupp
  · intro i
    constructor
    · dsimp only [g]
      rw [integral_piecewise hA (integrable_const _).integrableOn
        (integrable_const _).integrableOn, setIntegral_const, setIntegral_const,
        hAl, hAh]
      simpa only [smul_eq_mul] using (hcell i).1
    · have he : (fun x => Z x * g i x) =
          A.piecewise (fun x => Z x * lower i) (fun x => Z x * upper i) := by
        funext x
        by_cases hx : x ∈ A <;> simp [g, hx]
      rw [he, integral_piecewise hA (hZ.mul_const _).integrableOn
        (hZ.mul_const _).integrableOn, integral_mul_const, integral_mul_const, hlM, hhM]
      exact (hcell i).2

/-- Choose the parameters of Appendix A.2 and implement its message
array at any prescribed distance above the prior mean. The high-quote
frequency target f only parameterizes the signal here; no assertion about
the actual frequency of equilibrium quotes is made. -/
theorem exists_three_message_rule_at_cut {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : Integrable Z μ)
    {p f ε : ℝ} (hp0 : 0 < p) (hp : p < ∫ x, Z x ∂μ)
    (hf : f ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hlpos : 0 < μ.real {x | Z x < p}) (hupos : 0 < μ.real {x | Z x < p}ᶜ) :
    let w := ∫ x, Z x ∂μ
    ∃ pbar v j c : ℝ, w < pbar ∧ pbar < v ∧ v < w + ε ∧
      (pbar - p) / p < j ∧ c = f * ((pbar - p) / (v - pbar)) * j ∧
      ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
        let m := fun i : Fin 3 × Fin 3 => cellMass w p pbar v (τ ^ 2) τ
          (c * τ ^ 2) j i.1 i.2
        let z := fun i : Fin 3 × Fin 3 => cellMean p pbar v i.1 i.2
        ∃ g : (Fin 3 × Fin 3) → Ω → ℝ,
          (∀ i, Measurable (g i)) ∧ (∀ i x, 0 ≤ g i x) ∧
          (∀ x, ∑ i, g i x = 1) ∧
          ∀ i, (∫ x, g i x ∂μ) = m i ∧
            (∫ x, Z x * g i x ∂μ) = m i * z i := by
  let w := ∫ x, Z x ∂μ
  let A := {x | Z x < p}
  have hA : MeasurableSet A := measurableSet_lt hZm measurable_const
  obtain ⟨a, ha, l, h, hAl, hAh, hlM, hhM, hprior, hlp, hwh⟩ :=
    threshold_prior_groups μ Z hZm hZ p hp hlpos hupos
  have hwε : w < w + ε := by linarith
  obtain ⟨v, hwv, hvmin⟩ := exists_between (lt_min hwh hwε)
  have hvh : v ≤ h := hvmin.le.trans (min_le_left _ _)
  have hvε : v < w + ε := hvmin.trans_le (min_le_right _ _)
  obtain ⟨pbar, hwpbar, hpbarv⟩ := exists_between hwv
  let j := (pbar - p) / p + 1
  have hj : 0 < j := by
    have hd : 0 < (pbar - p) / p := div_pos (sub_pos.mpr (hp.trans hwpbar)) hp0
    dsimp [j]
    linarith
  let c := f * ((pbar - p) / (v - pbar)) * j
  have hc : 0 < c :=
    mul_pos (mul_pos hf.1 (div_pos (sub_pos.mpr (hp.trans hwpbar))
      (sub_pos.mpr hpbarv))) hj
  refine ⟨pbar, v, j, c, hwpbar, hpbarv, hvε, ?_, rfl, ?_⟩
  · dsimp [j]; linarith
  · exact three_message_rule μ Z hZ A hA hlp hp hwpbar hpbarv hvh hj hc ha
      hprior hAl hAh hlM hhM

end ResearchNotes.DistributivePower
