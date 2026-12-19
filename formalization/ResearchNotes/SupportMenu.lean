import ResearchNotes.MenuPricing

/-!
# Single-service menus defined only on realized types

Extend the utility as the upper envelope of the original affine menu
lines and the outside option. Keep the announced allocation at original
types, even where the envelope has a kink. Elsewhere use the supremum
of left secants. No closedness or measurability of the type set is
needed for the pointwise extension.
-/

open Set MeasureTheory

namespace ResearchNotes.CountervailingPower

def SupportIC (T : Set ℝ) (q u : ℝ → ℝ) : Prop :=
  ∀ v ∈ T, ∀ w ∈ T, u w + (v - w) * q w ≤ u v

private def menuLines (T : Set ℝ) (q u : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  insert 0 ((fun t => u t + (x - t) * q t) '' T)

private theorem menuLines_nonempty (T : Set ℝ) (q u : ℝ → ℝ) (x : ℝ) :
    (menuLines T q u x).Nonempty :=
  ⟨0, mem_insert _ _⟩

/-- A supporting-slope extension that agrees with the original menu at
every specified type, not merely at points of differentiability. -/
theorem exists_support_menu_extension {T : Set ℝ} {q u : ℝ → ℝ}
    (hic : SupportIC T q u) (hq : ∀ x ∈ T, q x ∈ Icc (0 : ℝ) 1)
    (hir : ∀ x ∈ T, 0 ≤ u x) :
    ∃ Q U : ℝ → ℝ,
      (∀ x, Q x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, 0 ≤ U x) ∧
      (∀ x y, U y + (x - y) * Q y ≤ U x) ∧
      Monotone Q ∧ Monotone U ∧
      ∀ x ∈ T, Q x = q x ∧ U x = u x := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hT
    let S := menuLines T q u
    let U := fun x => sSup (S x)
    have hbd (x : ℝ) : BddAbove (S x) := by
      refine ⟨u t₀ + |x - t₀|, ?_⟩
      intro v hv
      rcases hv with rfl | ⟨t, ht, rfl⟩
      · exact add_nonneg (hir t₀ ht₀) (abs_nonneg _)
      · have hs : (x - t₀) * q t ≤ |x - t₀| := by
          calc
            _ ≤ |x - t₀| * q t :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hq t ht).1
            _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (hq t ht).2
        have h := hic t₀ ht₀ t ht
        calc
          _ = u t + (t₀ - t) * q t + (x - t₀) * q t := by ring
          _ ≤ _ := add_le_add h hs
    have hnon (x : ℝ) : 0 ≤ U x := le_csSup (hbd x) (mem_insert _ _)
    have hline (x t : ℝ) (ht : t ∈ T) : u t + (x - t) * q t ≤ U x :=
      le_csSup (hbd x) (mem_insert_of_mem _ ⟨t, ht, rfl⟩)
    have hmono : Monotone U := by
      intro x y hxy
      apply csSup_le (menuLines_nonempty T q u x)
      intro z hz
      rcases hz with rfl | ⟨t, ht, rfl⟩
      · exact hnon y
      · refine le_trans ?_ (hline y t ht)
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (sub_le_sub_right hxy _) (hq t ht).1)
    have hlip {x y : ℝ} (hxy : x ≤ y) : U y ≤ U x + (y - x) := by
      apply csSup_le (menuLines_nonempty T q u y)
      intro z hz
      rcases hz with rfl | ⟨t, ht, rfl⟩
      · exact add_nonneg (hnon x) (sub_nonneg.mpr hxy)
      · calc
          _ = u t + (x - t) * q t + (y - x) * q t := by ring
          _ ≤ _ := add_le_add (hline x t ht)
            (mul_le_of_le_one_right (sub_nonneg.mpr hxy) (hq t ht).2)
    have heq {x : ℝ} (hx : x ∈ T) : U x = u x := by
      apply le_antisymm
      · apply csSup_le (menuLines_nonempty T q u x)
        intro z hz
        rcases hz with rfl | ⟨t, ht, rfl⟩
        · exact hir x hx
        · exact hic x hx t ht
      · simpa using hline x x hx
    have hsec {x z y : ℝ} (hx : x < z) (hy : z < y) :
        (U z - U x) / (z - x) ≤ (U y - U z) / (y - z) := by
      have hd : 0 < y - x := sub_pos.mpr (hx.trans hy)
      have hcomb : U z ≤ ((y - z) * U x + (z - x) * U y) / (y - x) := by
        apply csSup_le (menuLines_nonempty T q u z)
        intro v hv
        apply (le_div_iff₀ hd).2
        rcases hv with rfl | ⟨t, ht, rfl⟩
        · rw [zero_mul]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hy.le) (hnon x))
            (mul_nonneg (sub_nonneg.mpr hx.le) (hnon y))
        · calc
            _ = (y-z)*(u t + (x-t)*q t) + (z-x)*(u t + (y-t)*q t) := by ring
            _ ≤ _ := add_le_add
              (mul_le_mul_of_nonneg_left (hline x t ht) (sub_nonneg.mpr hy.le))
              (mul_le_mul_of_nonneg_left (hline y t ht) (sub_nonneg.mpr hx.le))
      have h' := (le_div_iff₀ hd).1 hcomb
      apply (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)).2
      linarith only [h', show (U z - U x) * (y - z) - (U y - U z) * (z - x) =
        U z * (y - x) - ((y - z) * U x + (z - x) * U y) by ring]
    let A := fun z : ℝ => (fun x => (U z - U x) / (z - x)) '' Iio z
    have hAn (z : ℝ) : (A z).Nonempty :=
      ⟨_, ⟨z - 1, by change z - 1 < z; linarith, rfl⟩⟩
    have hAr (z : ℝ) {a : ℝ} (ha : a ∈ A z) : a ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨x, hx, rfl⟩ := ha
      change x < z at hx
      exact ⟨div_nonneg (sub_nonneg.mpr (hmono hx.le)) (sub_nonneg.mpr hx.le),
        (div_le_one (sub_pos.mpr hx)).2 (by linarith [hlip hx.le])⟩
    have hAb (z : ℝ) : BddAbove (A z) := ⟨1, fun _ hx => (hAr z hx).2⟩
    let Q := fun z => if z ∈ T then q z else sSup (A z)
    have hQ (z : ℝ) : Q z ∈ Icc (0 : ℝ) 1 := by
      by_cases hz : z ∈ T
      · simpa only [Q, if_pos hz] using hq z hz
      · simp only [Q, if_neg hz]
        obtain ⟨a, ha⟩ := hAn z
        exact ⟨(hAr z ha).1.trans (le_csSup (hAb z) ha),
          csSup_le (hAn z) (fun _ h => (hAr z h).2)⟩
    have hs (x z : ℝ) : U z + (x - z) * Q z ≤ U x := by
      by_cases hz : z ∈ T
      · simpa only [Q, if_pos hz, heq hz] using hline x z hz
      · simp only [Q, if_neg hz]
        rcases lt_trichotomy x z with hx | rfl | hx
        · have hm : (U z - U x) / (z - x) ∈ A z := ⟨x, hx, rfl⟩
          have h := (div_le_iff₀ (sub_pos.mpr hx)).1 (le_csSup (hAb z) hm)
          linarith only [h, show (x - z) * sSup (A z) =
            -(sSup (A z) * (z - x)) by ring]
        · simp
        · have h := (le_div_iff₀ (sub_pos.mpr hx)).1
              (csSup_le (hAn z) (by
                rintro _ ⟨y, hy, rfl⟩
                exact hsec hy hx))
          simpa only [mul_comm (sSup (A z)) (x-z)] using
            (show U z + (sSup (A z) * (x-z)) ≤ U x by linarith)
    refine ⟨Q, U, hQ, hnon, hs, ?_, hmono, fun x hx => ⟨if_pos hx, heq hx⟩⟩
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy
    · exact le_rfl
    · by_contra! h
      have hm := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)
      linarith only [hs x y, hs y x, hm, show
        (y-x)*(Q x-Q y) = (y-x)*Q x + (x-y)*Q y by ring]
  · have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [he, Monotone]

/-- Expected revenue remains bounded by posted-price revenue even when
IC and IR are defined only on a full-mass set of realized types. -/
theorem support_menu_revenue_le_posted {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV : Measurable V)
    {M : ℝ} (hM : 0 ≤ M) {T : Set ℝ} (hTM : T ⊆ Icc 0 M)
    (hVT : ∀ᵐ x ∂μ, V x ∈ T)
    {q u : ℝ → ℝ} (hic : SupportIC T q u) (hq : ∀ x ∈ T, q x ∈ Icc (0 : ℝ) 1)
    (hir : ∀ x ∈ T, 0 ≤ u x) :
    (∫ x, V x * q (V x) - u (V x) ∂μ) ≤
      Pricing.revenueValue M (Pricing.weakTail μ V) := by
  obtain ⟨Q, U, hQ, hU, hs, hQM, hUM, he⟩ := exists_support_menu_extension hic hq hir
  have hpay : (fun x => V x * q (V x) - u (V x)) =ᵐ[μ]
      (fun x => V x * Q (V x) - U (V x)) := by
    filter_upwards [hVT] with x hx
    rw [(he _ hx).1, (he _ hx).2]
  have hm : Measurable fun x => V x * Q (V x) - U (V x) :=
    (hV.mul (hQM.measurable.comp hV)).sub (hUM.measurable.comp hV)
  have hi : Integrable (fun x => V x * Q (V x) - U (V x)) μ := by
    apply (integrable_const (M + U M)).mono' hm.aestronglyMeasurable
    filter_upwards [hVT] with x hx
    have hVM := hTM hx
    have hq0 := mul_nonneg hVM.1 (hQ (V x)).1
    have hq1 := (mul_le_of_le_one_right hVM.1 (hQ (V x)).2).trans hVM.2
    have hu1 := hUM hVM.2
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith [hU (V x)]⟩
  rw [integral_congr_ae hpay]
  exact single_menu_revenue_le_posted μ hV hM (hVT.mono fun _ hx => hTM hx)
    (fun x _ y _ => hs x y) (fun x _ => hQ x) (hU 0) hi

/-- The capped equal-revenue floor remains optimal without requiring
the original menu or its incentive constraints below the support. -/
theorem cappedDraw_support_menu_bound {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b)
    {q u : ℝ → ℝ} (hic : SupportIC (Icc r b) q u)
    (hq : ∀ x ∈ Icc r b, q x ∈ Icc (0 : ℝ) 1)
    (hir : ∀ x ∈ Icc r b, 0 ≤ u x) :
    (∫ x, cappedDraw r b x * q (cappedDraw r b x) - u (cappedDraw r b x)
      ∂uniformUnit) ≤ r ∧ Pricing.weakTail uniformUnit (cappedDraw r b) r = 1 := by
  have h := support_menu_revenue_le_posted uniformUnit (measurable_cappedDraw r b)
    (hr.trans hrb) (fun _ hx => ⟨hr.trans hx.1, hx.2⟩)
    (cappedDraw_mem_ae hr hrb) hic hq hir
  rw [cappedDraw_revenueValue hr hrb] at h
  exact ⟨h, by rw [weakTail_cappedDraw hr hrb]; simp [cappedTail]⟩

end ResearchNotes.CountervailingPower
