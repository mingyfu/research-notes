import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic

/-! Supplement S5.2, residual markets. For a density bounded uniformly
above and away from zero, a price can be chosen using only a public
taste label. The same price remains optimal for every density within
the original bounds. The calculations use unnormalized row revenues,
so no restriction on the normalization of the residual is needed. -/

open MeasureTheory Set Classical
open scoped ENNReal Topology
namespace ResearchNotes.DistributivePower.ResidualMarket
noncomputable section

variable {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]

def weightedMass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (r : α → ℝ) (A : Set α) : ℝ := ∫ x in A, r x ∂μ

theorem bounded_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {r : α → ℝ} (hr : Measurable r) {C : ℝ}
    (hb : ∀ x, r x ∈ Icc 0 C) : Integrable r μ :=
  (integrable_const C).mono' hr.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)

theorem mass_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {r : α → ℝ} (hr : Integrable r μ) (A : Set α)
    {d D : ℝ} (hb : ∀ x, r x ∈ Icc d D) :
    d * μ.real A ≤ weightedMass μ r A ∧ weightedMass μ r A ≤ D * μ.real A := by
  have hi : Integrable r (μ.restrict A) := hr.integrableOn
  have hl := integral_mono (integrable_const (μ:=μ.restrict A) d) hi fun x => (hb x).1
  have hu := integral_mono hi (integrable_const (μ:=μ.restrict A) D) fun x => (hb x).2
  simp only [weightedMass,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hl hu ⊢
  exact ⟨by simpa only [mul_comm] using hl,by simpa only [mul_comm] using hu⟩

/-- A buyer's posterior mean given her own taste (the public label is
a deterministic function of taste). -/
def posterior (G : Measure Q) (r Z : Q × V → ℝ) (v : V) : ℝ :=
  (∫ q, r (q,v) * Z (q,v) ∂G) / (∫ q, r (q,v) ∂G)

/-- Exact lower bound used in Lemma S5.2, independent of the residual
density r within [d,D]. -/
theorem posterior_lower (G : Measure Q) [IsProbabilityMeasure G]
    (r Z : Q × V → ℝ) (ℓ : V → ℝ) (v : V) {d D H : ℝ}
    (hd : 0 < d) (hD : d ≤ D)
    (hr : Measurable (fun q => r (q,v)))
    (hZ : Measurable (fun q => Z (q,v)))
    (hrb : ∀ q, r (q,v) ∈ Icc d D)
    (hZb : ∀ q, Z (q,v) ∈ Icc (ℓ v) H) (hl : 0 ≤ ℓ v) :
    ℓ v + d/D * (∫ q, (Z (q,v)-ℓ v) ∂G) ≤ posterior G r Z v ∧
      posterior G r Z v ≤ H := by
  have hDp : 0 < D := hd.trans_le hD
  have hi := bounded_integrable G hr (fun q => ⟨hd.le.trans (hrb q).1,(hrb q).2⟩)
  have hz := bounded_integrable G hZ (fun q => ⟨hl.trans (hZb q).1,(hZb q).2⟩)
  have hdiff := hz.sub (integrable_const (ℓ v))
  have hmul := hdiff.bdd_mul hr.aestronglyMeasurable (c:=D)
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs,abs_of_nonneg (hd.le.trans (hrb q).1)]; exact (hrb q).2)
  have hprod := hz.bdd_mul hr.aestronglyMeasurable (c:=D)
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs,abs_of_nonneg (hd.le.trans (hrb q).1)]; exact (hrb q).2)
  have hm1 : d ≤ ∫ q, r (q,v) ∂G := by
    simpa using integral_mono (integrable_const d) hi (fun q => (hrb q).1)
  have hm2 : (∫ q, r (q,v) ∂G) ≤ D := by
    simpa using integral_mono hi (integrable_const D) (fun q => (hrb q).2)
  have hm0 := hd.trans_le hm1
  have hnon : 0 ≤ ∫ q, Z (q,v)-ℓ v ∂G := integral_nonneg fun q => sub_nonneg.mpr (hZb q).1
  have hweight : d * (∫ q, Z (q,v)-ℓ v ∂G) ≤
      ∫ q, r (q,v)*(Z (q,v)-ℓ v) ∂G := by
    rw [← integral_const_mul]
    exact integral_mono (hdiff.const_mul d) hmul
      (fun q => mul_le_mul_of_nonneg_right (hrb q).1 (sub_nonneg.mpr (hZb q).1))
  have heq : (∫ q, r (q,v)*(Z (q,v)-ℓ v) ∂G) =
      (∫ q, r (q,v)*Z (q,v) ∂G) - ℓ v * (∫ q, r (q,v) ∂G) := by
    simp_rw [mul_sub]
    rw [integral_sub hprod (hi.mul_const _),integral_mul_const,mul_comm (∫ q, r (q,v) ∂G)]
  rw [heq] at hweight
  constructor
  · unfold posterior
    apply (le_div_iff₀ hm0).2
    calc
      _ = ℓ v * (∫ q, r (q,v) ∂G) +
          (d/D * (∫ q, Z (q,v)-ℓ v ∂G)) * (∫ q, r (q,v) ∂G) := by ring
      _ ≤ ℓ v * (∫ q, r (q,v) ∂G) +
            (d/D * (∫ q, Z (q,v)-ℓ v ∂G)) * D :=
        add_le_add_right (mul_le_mul_of_nonneg_left hm2 (mul_nonneg (div_nonneg hd.le hDp.le) hnon)) _
      _ = ℓ v * (∫ q, r (q,v) ∂G) + d*(∫ q, Z (q,v)-ℓ v ∂G) := by field_simp
      _ ≤ _ := by linarith
  · unfold posterior
    apply (div_le_iff₀ hm0).2
    rw [← integral_const_mul]
    exact integral_mono hprod (hi.const_mul H) (fun q => by
      rw [mul_comm H]; exact mul_le_mul_of_nonneg_left (hZb q).2 (hd.le.trans (hrb q).1))

/-- On the pooled quote use Bayes' posterior; at every other quote use
the lowest feasible value for the buyer's taste. Exact best response
includes acceptance at equality. -/
def decision (ℓ m : V → ℝ) (p x : ℝ) (v : V) : ℝ :=
  if x ≤ (if x=p then m v else ℓ v) then 1 else 0

theorem decision_measurable {ℓ m : V → ℝ} (hl : Measurable ℓ) (hm : Measurable m)
    (p x : ℝ) : Measurable (decision ℓ m p x) := by
  unfold decision
  by_cases h : x = p
  · simp only [h,if_true]
    exact Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const
  · simp only [h,if_false]
    exact Measurable.ite (measurableSet_le measurable_const hl) measurable_const measurable_const

theorem decision_range (ℓ m : V → ℝ) (p x : ℝ) (v : V) :
    decision ℓ m p x v ∈ Icc (0:ℝ) 1 := by
  unfold decision; split_ifs <;> simp

theorem decision_obedient (ℓ m : V → ℝ) (p x : ℝ) (v : V) :
    let b := if x=p then m v else ℓ v
    max (b-x) 0 = decision ℓ m p x v * (b-x) := by
  dsimp [decision]
  split_ifs with h₁ h₂ h₃
  all_goals first | rw [max_eq_left (sub_nonneg.mpr (by assumption)),one_mul] | rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge (by assumption))),zero_mul]

def rowRevenue (F : Measure V) (r ℓ m : V → ℝ) (A : Set V) (p x : ℝ) : ℝ :=
  ∫ v in A, x * decision ℓ m p x v * r v ∂F

/-- The unnormalized seller comparison on a single public taste label.
All good tastes buy on path, and cannot buy at a deviation above L.
The exceptional tail may behave arbitrarily at the pooled quote. -/
theorem pooled_row_optimal (F : Measure V) [IsFiniteMeasure F]
    (r ℓ m : V → ℝ) (A B : Set V) {d D H L p : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A)
    (hr : Measurable r) (hl : Measurable ℓ) (hm : Measurable m)
    (hd : 0 < d) (hD : d ≤ D) (hrb : ∀ v, r v ∈ Icc d D)
    (hL : 0 ≤ L) (hp : L < p) (hℓ : ∀ v, ℓ v ≤ H)
    (hgood : ∀ v ∈ A \ B, ℓ v ≤ L ∧ p ≤ m v)
    (hbudget₁ : L*(D*F.real B) ≤ (p-L)*(d*F.real (A \ B)))
    (hbudget₂ : H*(D*F.real B) ≤ p*(d*F.real (A \ B))) :
    ∀ x ≥ 0, rowRevenue F r ℓ m A p x ≤ rowRevenue F r ℓ m A p p := by
  have hD0 : 0 ≤ D := hd.le.trans hD
  have hi := bounded_integrable F hr (fun v => ⟨hd.le.trans (hrb v).1,(hrb v).2⟩)
  have hp0 : 0 ≤ p := hL.trans hp.le
  let C := A \ B
  have hC : MeasurableSet C := hA.diff hB
  have hnon (S : Set V) : 0 ≤ weightedMass F r S := integral_nonneg fun v => hd.le.trans (hrb v).1
  have hGC := (mass_bounds F hi C hrb).1
  have hBB := (mass_bounds F hi B hrb).2
  have hI (x : ℝ) (hx : 0 ≤ x) : Integrable (fun v => x*decision ℓ m p x v*r v) F := by
    apply (integrable_const (x*D)).mono' (((measurable_const.mul (decision_measurable hl hm p x)).mul hr).aestronglyMeasurable)
    filter_upwards [] with v
    have ha := decision_range ℓ m p x v
    have hr0 := hd.le.trans (hrb v).1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hx ha.1) hr0)]
    exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left ha.2 hx) (hrb v).2 hr0 hx
  have hsplit (x : ℝ) (hx : 0 ≤ x) : rowRevenue F r ℓ m A p x =
      rowRevenue F r ℓ m C p x + rowRevenue F r ℓ m B p x := by
    unfold rowRevenue
    rw [← setIntegral_union (disjoint_sdiff_left) hB (hI x hx).integrableOn (hI x hx).integrableOn,
      diff_union_of_subset hBA]
  have hmain : rowRevenue F r ℓ m C p p = p * weightedMass F r C := by
    unfold rowRevenue weightedMass
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hC
    intro v hv
    have h := (hgood v hv).2
    simp [decision,h]
  have hpay : p * weightedMass F r C ≤ rowRevenue F r ℓ m A p p := by
    rw [hsplit p hp0,hmain]
    have hj : 0 ≤ rowRevenue F r ℓ m B p p := integral_nonneg fun v =>
      mul_nonneg (mul_nonneg hp0 (decision_range ℓ m p p v).1) (hd.le.trans (hrb v).1)
    linarith
  have hupper (S : Set V) (x : ℝ) (hx : 0 ≤ x) :
      rowRevenue F r ℓ m S p x ≤ x * weightedMass F r S := by
    unfold rowRevenue weightedMass
    rw [← integral_const_mul]
    exact integral_mono (hI x hx).integrableOn (hi.const_mul x).integrableOn
      (fun v => by
        have ha := (decision_range ℓ m p x v).2
        have hv := hd.le.trans (hrb v).1
        exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left ha hx) hv)
  intro x hx
  by_cases he : x = p
  · subst x; exact le_rfl
  by_cases hlow : x ≤ L
  · rw [hsplit x hx]
    apply le_trans _ hpay
    have hG := (hupper C x hx).trans (mul_le_mul_of_nonneg_right hlow (hnon C))
    have hBad := (hupper B x hx).trans (mul_le_mul_of_nonneg_right hlow (hnon B))
    have hc := mul_le_mul_of_nonneg_left hGC (sub_nonneg.mpr hp.le)
    have hb := mul_le_mul_of_nonneg_left hBB hL
    linarith
  · have hzero : rowRevenue F r ℓ m C p x = 0 := by
      unfold rowRevenue
      rw [← integral_zero (μ := F.restrict C) (G := ℝ)]
      apply setIntegral_congr_fun hC
      intro v hv
      have h := not_le.mpr (lt_of_le_of_lt (hgood v hv).1 (lt_of_not_ge hlow))
      simp [decision,he,h]
    rw [hsplit x hx,hzero,zero_add]
    apply le_trans _ hpay
    by_cases hhigh : x ≤ H
    · have hh := hx.trans hhigh
      have hBB' := mul_le_mul_of_nonneg_left hBB hh
      have hGC' := mul_le_mul_of_nonneg_left hGC hp0
      exact ((hupper B x hx).trans (mul_le_mul_of_nonneg_right hhigh (hnon B))).trans
        ((hBB'.trans hbudget₂).trans hGC')
    · have hz : rowRevenue F r ℓ m B p x = 0 := by
        unfold rowRevenue
        rw [← integral_zero (μ := F.restrict B) (G := ℝ)]
        apply setIntegral_congr_fun hB
        intro v hv
        have h := not_le.mpr (lt_of_le_of_lt (hℓ v) (lt_of_not_ge hhigh))
        simp [decision,he,h]
      rw [hz]
      exact mul_nonneg hp0 (hnon C)

section Labels
variable [TopologicalSpace V] [BorelSpace V]

abbrev Label := ℝ × ℝ

def goodSet (ℓ b : V → ℝ) (a : Label) : Set V :=
  {v | ℓ v < a.1 ∧ a.2 < b v}

theorem goodSet_open {ℓ b : V → ℝ} (hl : Continuous ℓ) (hb : Continuous b) (a : Label) :
    IsOpen (goodSet ℓ b a) :=
  (isOpen_lt hl continuous_const).inter (isOpen_lt continuous_const hb)

def selectLabel (ℓ b : V → ℝ) (a₀ : Label) (ls : List Label) (v : V) : Label :=
  match ls with
  | [] => a₀
  | a :: rest => if v ∈ goodSet ℓ b a then a else selectLabel ℓ b a₀ rest v

theorem selectLabel_measurable {ℓ b : V → ℝ} (hl : Continuous ℓ) (hb : Continuous b)
    (a₀ : Label) (ls : List Label) : Measurable (selectLabel ℓ b a₀ ls) := by
  induction ls with
  | nil => exact measurable_const
  | cons a ls ih =>
    exact Measurable.ite (goodSet_open hl hb a).measurableSet measurable_const ih

theorem selectLabel_mem (ℓ b : V → ℝ) (a₀ : Label) (ls : List Label) (v : V) :
    selectLabel ℓ b a₀ ls v ∈ a₀ :: ls := by
  induction ls with
  | nil => simp [selectLabel]
  | cons a ls ih =>
    by_cases h : v ∈ goodSet ℓ b a
    · simp [selectLabel,h]
    · simp only [selectLabel,if_neg h,List.mem_cons] at *
      tauto

theorem selectLabel_good (ℓ b : V → ℝ) (a₀ : Label) (ls : List Label) (v : V)
    (hcover : ∃ a ∈ ls, v ∈ goodSet ℓ b a) :
    v ∈ goodSet ℓ b (selectLabel ℓ b a₀ ls v) := by
  induction ls with
  | nil => simp at hcover
  | cons a ls ih =>
    by_cases h : v ∈ goodSet ℓ b a
    · simpa [selectLabel,h]
    · rw [selectLabel,if_neg h]
      apply ih
      obtain ⟨c,hc,hv⟩ := hcover
      rcases List.mem_cons.mp hc with rfl | hc
      · contradiction
      · exact ⟨c,hc,hv⟩

def labelRule (ℓ b : V → ℝ) (K : Set V) (a₀ : Label) (ls : List Label) (v : V) : Label :=
  if v ∈ K ∧ v ∉ goodSet ℓ b a₀ then selectLabel ℓ b a₀ ls v else a₀

theorem labelRule_measurable {ℓ b : V → ℝ} (hl : Continuous ℓ) (hb : Continuous b)
    {K : Set V} (hK : MeasurableSet K) (a₀ : Label) (ls : List Label) :
    Measurable (labelRule ℓ b K a₀ ls) :=
  Measurable.ite (hK.inter (goodSet_open hl hb a₀).measurableSet.compl)
    (selectLabel_measurable hl hb a₀ ls) measurable_const

/-- Compactness gives finitely many pairs of price and strict
off-path ceiling, sufficient to label every good taste. -/
theorem finite_good_cover {ℓ b : V → ℝ} (hl : Continuous ℓ) (hb : Continuous b)
    {K : Set V} (hK : IsCompact K) (hgap : ∀ v ∈ K, 0 ≤ ℓ v ∧ ℓ v < b v) :
    ∃ ls : List Label, (∀ a ∈ ls, 0 ≤ a.1 ∧ a.1 < a.2) ∧
      ∀ v ∈ K, ∃ a ∈ ls, v ∈ goodSet ℓ b a := by
  let L := {a : Label // 0 ≤ a.1 ∧ a.1 < a.2}
  have hcover : K ⊆ ⋃ a : L, goodSet ℓ b a.val := by
    intro v hv
    have hg := hgap v hv
    let a : L := ⟨((2*ℓ v+b v)/3,(ℓ v+2*b v)/3),by
      dsimp; constructor <;> linarith [hg.1,hg.2]⟩
    apply mem_iUnion.mpr
    refine ⟨a,?_⟩
    change ℓ v < (2*ℓ v+b v)/3 ∧ (ℓ v+2*b v)/3 < b v
    constructor <;> linarith [hg.2]
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun a : L => goodSet ℓ b a.val)
    (fun a => goodSet_open hl hb a.val) hcover
  refine ⟨s.toList.map Subtype.val,?_,?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact j.property
  · intro v hv
    obtain ⟨j,hj,hv'⟩ := mem_iUnion₂.mp (hs hv)
    exact ⟨j.val,List.mem_map.mpr ⟨j,by simpa using hj,rfl⟩,hv'⟩


/-- Choose finitely many public taste labels once, and the same pooled
price for each label is optimal simultaneously for every residual
density between d and D and all buyers with on-path posterior at least b.
The exceptional set is absorbed by the special core label. -/
theorem uniform_label_pooling (F : Measure V) [IsFiniteMeasure F]
    {ℓ b : V → ℝ} (hl : Continuous ℓ) (hb : Continuous b)
    {K I : Set V} (hKc : IsCompact K) (hKm : MeasurableSet K)
    (hgap : ∀ v ∈ K, 0 ≤ ℓ v ∧ ℓ v < b v)
    (a₀ : Label) (ha₀ : 0 ≤ a₀.1 ∧ a₀.1 < a₀.2)
    (hI : I ⊆ K ∩ goodSet ℓ b a₀)
    {d D H : ℝ} (hd : 0 < d) (hD : d ≤ D) (hH : 0 ≤ H)
    (hℓ : ∀ v, ℓ v ≤ H)
    (hbudget₁ : a₀.1*(D*F.real Kᶜ) ≤ (a₀.2-a₀.1)*(d*F.real I))
    (hbudget₂ : H*(D*F.real Kᶜ) ≤ a₀.2*(d*F.real I)) :
    ∃ (lab : V → Label) (ls : List Label),
      Measurable lab ∧ (∀ v, lab v ∈ ls) ∧
      (∀ a ∈ ls, 0 ≤ a.1 ∧ a.1 < a.2) ∧
      (∀ (r m : V → ℝ), Measurable r → Measurable m →
        (∀ v, r v ∈ Icc d D) → (∀ v, b v ≤ m v) →
        ∀ a ∈ ls, ∀ x ≥ 0,
          rowRevenue F r ℓ m (lab ⁻¹' {a}) a.2 x ≤
          rowRevenue F r ℓ m (lab ⁻¹' {a}) a.2 a.2) := by
  obtain ⟨ls,hls,hcover⟩ := finite_good_cover hl hb hKc hgap
  let lab := labelRule ℓ b K a₀ ls
  have hmeas := labelRule_measurable hl hb hKm a₀ ls
  have hvalid (a : Label) (ha : a ∈ a₀ :: ls) : 0 ≤ a.1 ∧ a.1 < a.2 := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ha₀
    · exact hls a ha
  have hg (v : V) (hv : v ∈ K) : v ∈ goodSet ℓ b (lab v) := by
    by_cases ha : v ∈ goodSet ℓ b a₀
    · simpa [lab,labelRule,ha]
    · simpa [lab,labelRule,hv,ha] using selectLabel_good ℓ b a₀ ls v (hcover v hv)
  refine ⟨lab,a₀::ls,hmeas,?_,hvalid,?_⟩
  · intro v
    by_cases h : v ∈ K ∧ v ∉ goodSet ℓ b a₀
    · simpa [lab,labelRule,h] using selectLabel_mem ℓ b a₀ ls v
    · simp [lab,labelRule,h]
  · intro r m hr hm hrb hmb a ha x hx
    let A := lab ⁻¹' {a}
    let B := A ∩ Kᶜ
    have hA : MeasurableSet A := hmeas (measurableSet_singleton _)
    have hB : MeasurableSet B := hA.inter hKm.compl
    have hBA : B ⊆ A := inter_subset_left
    have ha' := hvalid a ha
    have hgood (v : V) (hv : v ∈ A \ B) : ℓ v ≤ a.1 ∧ a.2 ≤ m v := by
      have hvK : v ∈ K := by
        by_contra h
        exact hv.2 ⟨hv.1,h⟩
      have hh := hg v hvK
      have he : lab v = a := hv.1
      rw [he] at hh
      exact ⟨hh.1.le,hh.2.le.trans (hmb v)⟩
    have hD0 := hd.le.trans hD
    have hbmass : F.real B ≤ F.real Kᶜ := measureReal_mono inter_subset_right
    have hbud : a.1*(D*F.real B) ≤ (a.2-a.1)*(d*F.real (A \ B)) ∧
        H*(D*F.real B) ≤ a.2*(d*F.real (A \ B)) := by
      by_cases he : a = a₀
      · subst a
        have hIC : I ⊆ A \ B := by
          intro v hv
          have hh := hI hv
          have hvA : v ∈ A := by simp [A,lab,labelRule,hh.2]
          exact ⟨hvA,fun hn => hn.2 hh.1⟩
        have hmass : F.real I ≤ F.real (A \ B) := measureReal_mono hIC
        have h1 := mul_le_mul_of_nonneg_left hbmass hD0
        have h2 := mul_le_mul_of_nonneg_left hmass hd.le
        exact ⟨(mul_le_mul_of_nonneg_left h1 ha₀.1).trans
            (hbudget₁.trans (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha₀.2.le))),
          (mul_le_mul_of_nonneg_left h1 hH).trans
            (hbudget₂.trans (mul_le_mul_of_nonneg_left h2 (ha₀.1.trans ha₀.2.le)))⟩
      · have hBe : B = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro v hv
          have h : v ∉ K := hv.2
          have he' : lab v = a := hv.1
          simp [lab,labelRule,h] at he'
          exact he he'.symm
        rw [hBe]
        simp only [measureReal_empty,mul_zero]
        exact ⟨mul_nonneg (sub_nonneg.mpr ha'.2.le) (mul_nonneg hd.le measureReal_nonneg),
          mul_nonneg (ha'.1.trans ha'.2.le) (mul_nonneg hd.le measureReal_nonneg)⟩
    exact pooled_row_optimal F r ℓ m A B hA hB hBA hr hl.measurable hm hd hD hrb
      ha'.1 ha'.2 hℓ hgood hbud.1 hbud.2 x hx

end Labels

/-- The compact-core and small-tail requirements are attainable whenever
the continuous posterior lower bound exceeds the off-path floor a.e.
Only positivity of the reference density is needed for the choice of
one special label; compact inner regularity supplies its good core. -/
theorem residual_labels_exist [MetricSpace V] [BorelSpace V]
    (F : Measure V) [IsProbabilityMeasure F] [Measure.IsOpenPosMeasure F]
    [Measure.InnerRegularCompactLTTop F]
    {ℓ b : V → ℝ} (hl : Continuous ℓ) (hb : Continuous b)
    (hℓ0 : ∀ v, 0 ≤ ℓ v) (hgap : ∀ᵐ v ∂F, ℓ v < b v)
    {d D H : ℝ} (hd : 0 < d) (hD : d ≤ D) (hH : 0 ≤ H) (hℓ : ∀ v, ℓ v ≤ H) :
    ∃ (lab : V → Label) (ls : List Label),
      Measurable lab ∧ (∀ v, lab v ∈ ls) ∧
      (∀ a ∈ ls, 0 ≤ a.1 ∧ a.1 < a.2) ∧
      (∀ (r m : V → ℝ), Measurable r → Measurable m →
        (∀ v, r v ∈ Icc d D) → (∀ v, b v ≤ m v) →
        ∀ a ∈ ls, ∀ x ≥ 0,
          rowRevenue F r ℓ m (lab ⁻¹' {a}) a.2 x ≤
          rowRevenue F r ℓ m (lab ⁻¹' {a}) a.2 a.2) := by
  obtain ⟨v,hv⟩ := hgap.exists
  let a₀ : Label := ((2*ℓ v+b v)/3,(ℓ v+2*b v)/3)
  have ha₀ : 0 ≤ a₀.1 ∧ a₀.1 < a₀.2 := by
    dsimp [a₀]; constructor <;> linarith [hℓ0 v,hv]
  have hvg : v ∈ goodSet ℓ b a₀ := by
    change ℓ v < (2*ℓ v+b v)/3 ∧ (ℓ v+2*b v)/3 < b v
    constructor <;> linarith
  have ho := goodSet_open hl hb a₀
  have hpos : 0 < F (goodSet ℓ b a₀) := ho.measure_pos F ⟨v,hvg⟩
  obtain ⟨I,hIs,hIc,hIp⟩ := ho.measurableSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top F _) hpos
  have hIpos : 0 < F.real I := ENNReal.toReal_pos hIp.ne' (measure_ne_top F _)
  let A := (a₀.2-a₀.1)*(d*F.real I)
  let B := a₀.2*(d*F.real I)
  let C := D*(H+a₀.1+1)+1
  have hA : 0 < A := mul_pos (sub_pos.mpr ha₀.2) (mul_pos hd hIpos)
  have hB : 0 < B := mul_pos (ha₀.1.trans_lt ha₀.2) (mul_pos hd hIpos)
  have hDp := hd.trans_le hD
  have hC : 0 < C := by dsimp [C]; linarith [mul_nonneg hDp.le (show 0 ≤ H+a₀.1+1 by linarith [ha₀.1])]
  let e := min (1/2:ℝ) (min A B / C)
  have he : 0 < e := lt_min (by norm_num) (div_pos (lt_min hA hB) hC)
  have hehalf : e ≤ 1/2 := min_le_left _ _
  have hsmall : e*C ≤ min A B := (le_div_iff₀ hC).mp (min_le_right _ _)
  let U := {x : V | ℓ x < b x}
  have hUo : IsOpen U := isOpen_lt hl hb
  have hU : F U = 1 := by
    have h := (ae_mem_iff_measure_eq hUo.measurableSet.nullMeasurableSet).mp hgap
    simpa using h
  have h1 : ENNReal.ofReal (1-e) < F U := by rw [hU,ENNReal.ofReal_lt_one]; linarith
  obtain ⟨J,hJs,hJc,hJm⟩ := hUo.measurableSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top F _) h1
  let K := I ∪ J
  have hKc : IsCompact K := hIc.union hJc
  have hKm := hKc.isClosed.measurableSet
  have hJreal : 1-e < F.real J := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top F _)).2 hJm
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hKmass : F.real Kᶜ ≤ e := by
    rw [measureReal_compl hKm,probReal_univ]
    have h := measureReal_mono (μ:=F) (show J ⊆ K from subset_union_right)
    linarith
  have hKgap : ∀ x ∈ K, 0 ≤ ℓ x ∧ ℓ x < b x := by
    intro x hx
    refine ⟨hℓ0 x,?_⟩
    rcases hx with hx | hx
    · have hh := hIs hx
      exact hh.1.trans (ha₀.2.trans hh.2)
    · exact hJs hx
  have hI' : I ⊆ K ∩ goodSet ℓ b a₀ :=
    fun x hx => ⟨Or.inl hx,hIs hx⟩
  have hbound (w : ℝ) (hw : 0 ≤ w) (hwC : w*D ≤ C) :
      w*(D*F.real Kᶜ) ≤ min A B := by
    calc
      _ = (w*D)*F.real Kᶜ := by ring
      _ ≤ (w*D)*e := mul_le_mul_of_nonneg_left hKmass (mul_nonneg hw hDp.le)
      _ ≤ C*e := mul_le_mul_of_nonneg_right hwC he.le
      _ ≤ _ := by rw [mul_comm]; exact hsmall
  have hLC : a₀.1*D ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hDp.le hH,mul_nonneg hDp.le ha₀.1]
  have hHC : H*D ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hDp.le ha₀.1]
  exact uniform_label_pooling F hl hb hKc hKm hKgap a₀ ha₀ hI' hd hD hH hℓ
    ((hbound a₀.1 ha₀.1 hLC).trans (min_le_left _ _))
    ((hbound H hH hHC).trans (min_le_right _ _))

/-- Lower bound computed from the reference product law. -/
def lowerMean (G : Measure Q) (Z : Q × V → ℝ) (ℓ : V → ℝ) (d D : ℝ) (v : V) : ℝ :=
  ℓ v + d/D * (∫ q, Z (q,v)-ℓ v ∂G)

theorem posterior_measurable (G : Measure Q) [IsFiniteMeasure G]
    {r Z : Q × V → ℝ} (hr : Measurable r) (hZ : Measurable Z) :
    Measurable (posterior G r Z) := by
  exact ((hr.mul hZ).stronglyMeasurable.integral_prod_left' (μ:=G)).measurable.div
    (hr.stronglyMeasurable.integral_prod_left' (μ:=G)).measurable

/-- In the continuous compact product model, the density-independent
posterior bound is continuous, and strictly above the minimum wherever
some quality improves the value. -/
theorem lowerMean_continuous {Q V : Type*} [MetricSpace Q] [CompactSpace Q]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace Q] [BorelSpace Q]
    (G : Measure Q) [IsFiniteMeasure G] {Z : Q × V → ℝ} {ℓ : V → ℝ}
    (hZ : Continuous Z) (hl : Continuous ℓ) (d D : ℝ) :
    Continuous (lowerMean G Z ℓ d D) := by
  have hc : Continuous (fun x : V × Q => Z (x.2,x.1)-ℓ x.1) :=
    (hZ.comp (continuous_snd.prodMk continuous_fst)).sub (hl.comp continuous_fst)
  have h := continuous_parametric_integral_of_continuous
    (μ:=G) (f:=fun (v : V) (q : Q) => Z (q,v)-ℓ v) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact hl.add (continuous_const.mul h)

theorem lowerMean_strict {Q V : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (G : Measure Q) [IsProbabilityMeasure G] [Measure.IsOpenPosMeasure G]
    {Z : Q × V → ℝ} [TopologicalSpace V] (hZ : Continuous Z) (ℓ : V → ℝ)
    (v : V) {d D H : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (hZb : ∀ q, Z (q,v) ∈ Icc (ℓ v) H) (hl : 0 ≤ ℓ v)
    (hpos : ∃ q, ℓ v < Z (q,v)) : ℓ v < lowerMean G Z ℓ d D v := by
  have hc : Continuous (fun q : Q => Z (q,v)) := hZ.comp (continuous_id.prodMk continuous_const)
  have hi := bounded_integrable G hc.measurable (fun q => ⟨hl.trans (hZb q).1,(hZb q).2⟩)
  have hdiff := hi.sub (integrable_const (ℓ v))
  have hnon (q : Q) : 0 ≤ Z (q,v)-ℓ v := sub_nonneg.mpr (hZb q).1
  let U := {q : Q | ℓ v < Z (q,v)}
  have hU : IsOpen U := isOpen_lt continuous_const hc
  have hUp : 0 < G U := hU.measure_pos G hpos
  have he : Function.support (fun q => Z (q,v)-ℓ v) = U := by
    ext q
    simp only [Function.mem_support, U,mem_setOf_eq,sub_ne_zero]
    exact ⟨fun h => lt_of_le_of_ne (hZb q).1 (Ne.symm h),fun h => h.ne'⟩
  have hI := (integral_pos_iff_support_of_nonneg hnon hdiff).2 (by rwa [he])
  exact lt_add_of_pos_right _ (mul_pos (div_pos hd (hd.trans_le hD)) hI)

/-- Lemma S5.2 in the compact continuous type setting: finite publicly
observed taste labels and the posted price schedule are independent of
the particular residual density. Seller optimality is simultaneous
for all qualities and buyer obedience is pointwise at every price.
The density bounds are pointwise here; changing a density on a null set
does not alter the underlying law. -/
theorem residual_market_uniform {Q V : Type*}
    [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    [BorelSpace (Q × V)]
    (G : Measure Q) [IsProbabilityMeasure G] [Measure.IsOpenPosMeasure G]
    (F : Measure V) [IsProbabilityMeasure F] [Measure.IsOpenPosMeasure F]
    [Measure.InnerRegularCompactLTTop F]
    {Z : Q × V → ℝ} {ℓ : V → ℝ} (hZ : Continuous Z) (hl : Continuous ℓ)
    {d D H : ℝ} (hd : 0 < d) (hD : d ≤ D) (hH : 0 ≤ H)
    (hℓ : ∀ v, ℓ v ∈ Icc 0 H) (hZb : ∀ q v, Z (q,v) ∈ Icc (ℓ v) H)
    (hgap : ∀ᵐ v ∂F, ∃ q, ℓ v < Z (q,v)) :
    ∃ (lab : V → Label) (ls : List Label),
      Measurable lab ∧ (∀ v, lab v ∈ ls) ∧ (∀ a ∈ ls, 0 ≤ a.1 ∧ a.1 < a.2) ∧
      ∀ r : Q × V → ℝ, Measurable r → (∀ x, r x ∈ Icc d D) →
        (∀ v, posterior G r Z v ∈ Icc (ℓ v) H) ∧
        Measurable (posterior G r Z) ∧
        (∀ q a, a ∈ ls → ∀ x ≥ 0,
          rowRevenue F (fun v => r (q,v)) ℓ (posterior G r Z) (lab ⁻¹' {a}) a.2 x ≤
          rowRevenue F (fun v => r (q,v)) ℓ (posterior G r Z) (lab ⁻¹' {a}) a.2 a.2) := by
  let b := lowerMean G Z ℓ d D
  have hb := lowerMean_continuous G hZ hl d D
  have hbg : ∀ᵐ v ∂F, ℓ v < b v := hgap.mono fun v hv =>
    lowerMean_strict G hZ ℓ v hd hD (fun q => hZb q v) (hℓ v).1 hv
  obtain ⟨lab,ls,hm,hrange,hvalid,hopt⟩ :=
    residual_labels_exist F hl hb (fun v => (hℓ v).1) hbg hd hD hH (fun v => (hℓ v).2)
  refine ⟨lab,ls,hm,hrange,hvalid,?_⟩
  intro r hr hrb
  have hpost (v : V) := posterior_lower G r Z ℓ v hd hD
    (hr.comp (measurable_id.prodMk measurable_const))
    (hZ.measurable.comp (measurable_id.prodMk measurable_const))
    (fun q => hrb (q,v)) (fun q => hZb q v) (hℓ v).1
  have hlow (v : V) : ℓ v ≤ b v := by
    unfold b lowerMean
    have h := integral_nonneg (μ:=G) fun q => sub_nonneg.mpr (hZb q v).1
    linarith [mul_nonneg (div_nonneg hd.le (hd.trans_le hD).le) h]
  have hpm := posterior_measurable G hr hZ.measurable
  refine ⟨fun v => ⟨(hlow v).trans (hpost v).1,(hpost v).2⟩,hpm,?_⟩
  intro q a ha x hx
  exact hopt (fun v => r (q,v)) _ (hr.comp (measurable_const.prodMk measurable_id))
    hpm (fun v => hrb (q,v)) (fun v => (hpost v).1) a ha x hx


/-- The unnormalized residual law, prior to public taste labeling. -/
def residualLaw (G : Measure Q) (F : Measure V) (r : Q × V → ℝ) : Measure (Q × V) :=
  (G.prod F).withDensity (fun x => ENNReal.ofReal (r x))

theorem residual_integral (G : Measure Q) (F : Measure V) (r : Q × V → ℝ)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (g : Q × V → ℝ)
    {S : Set (Q × V)} (hS : MeasurableSet S) :
    (∫ x in S, g x ∂residualLaw G F r) = ∫ x in S, r x * g x ∂G.prod F := by
  unfold residualLaw
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hr.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g hS]
  simp only [ENNReal.toReal_ofReal (hr0 _),smul_eq_mul]

/-- Actual conditional Bayes moment under residual density: the
posterior formula integrates exactly against every taste event,
including every public taste label and every on-path pooled quote. -/
theorem posterior_bayes_test (G : Measure Q) (F : Measure V)
    [IsProbabilityMeasure G] [IsFiniteMeasure F]
    (r Z : Q × V → ℝ) (hr : Measurable r) (hZ : Measurable Z)
    {d D H : ℝ} (hd : 0 < d) (hD : d ≤ D) (hrb : ∀ x, r x ∈ Icc d D)
    (hZb : ∀ x, Z x ∈ Icc 0 H) (hH : 0 ≤ H)
    {A : Set V} (hA : MeasurableSet A) :
    (∫ x in (univ : Set Q) ×ˢ A, posterior G r Z x.2 ∂residualLaw G F r) =
      ∫ x in (univ : Set Q) ×ˢ A, Z x ∂residualLaw G F r := by
  have hr0 (x : Q × V) := hd.le.trans (hrb x).1
  rw [residual_integral G F r hr hr0 _ (MeasurableSet.univ.prod hA),
    residual_integral G F r hr hr0 _ (MeasurableSet.univ.prod hA),
    ← Measure.prod_restrict,Measure.restrict_univ]
  have hDb := hd.le.trans hD
  have hr' (v : V) : Integrable (fun q => r (q,v)) G :=
    bounded_integrable G (hr.comp (measurable_id.prodMk measurable_const))
      (fun q => ⟨hr0 _, (hrb (q,v)).2⟩)
  have hm0 (v : V) : 0 < ∫ q, r (q,v) ∂G := hd.trans_le (by
    simpa using integral_mono (integrable_const d) (hr' v) (fun q => (hrb (q,v)).1))
  have hmB (v : V) : posterior G r Z v ∈ Icc 0 H := by
    have hh := posterior_lower G r Z (fun _ => 0) v hd hD
      (hr.comp (measurable_id.prodMk measurable_const))
      (hZ.comp (measurable_id.prodMk measurable_const))
      (fun q => hrb (q,v)) (fun q => hZb (q,v)) le_rfl
    have h : 0 ≤ ∫ q, Z (q,v) ∂G := integral_nonneg (fun q => (hZb (q,v)).1)
    exact ⟨(by
      have hh' := hh.1
      simp only [Pi.zero_apply,sub_zero,zero_add] at hh'
      exact (mul_nonneg (div_nonneg hd.le hDb) h).trans hh'),hh.2⟩
  have h1 : Integrable (fun x : Q × V => r x * posterior G r Z x.2) (G.prod (F.restrict A)) :=
    bounded_integrable _ (hr.mul ((posterior_measurable G hr hZ).comp measurable_snd))
      (fun x => ⟨mul_nonneg (hr0 x) (hmB x.2).1,
        mul_le_mul (hrb x).2 (hmB x.2).2 (hmB x.2).1 hDb⟩)
  have h2 : Integrable (fun x => r x * Z x) (G.prod (F.restrict A)) :=
    bounded_integrable _ (hr.mul hZ)
      (fun x => ⟨mul_nonneg (hr0 x) (hZb x).1,mul_le_mul (hrb x).2 (hZb x).2 (hZb x).1 hDb⟩)
  rw [integral_prod_symm _ h1,integral_prod_symm _ h2]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [integral_mul_const,posterior,mul_comm (∫ q, r (q,v) ∂G),div_mul_cancel₀ _ (hm0 v).ne']

/-- Positive density means all values arbitrarily close to the
continuous minimum remain feasible off path. -/
theorem lower_endpoint_supported {Q V : Type*} [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] [TopologicalSpace V]
    (G : Measure Q) [IsProbabilityMeasure G] [Measure.IsOpenPosMeasure G]
    (r Z : Q × V → ℝ) (v : V) (hr : Measurable (fun q => r (q,v)))
    (hZ : Continuous Z) {d D k x : ℝ} (hd : 0 < d) (hrb : ∀ q, r (q,v) ∈ Icc d D)
    (hmin : ∃ q, Z (q,v) = k) (hx : k < x) :
    0 < weightedMass G (fun q => r (q,v)) {q | Z (q,v) < x} := by
  have hi := bounded_integrable G hr (fun q => ⟨hd.le.trans (hrb q).1,(hrb q).2⟩)
  have hc : Continuous (fun q : Q => Z (q,v)) := hZ.comp (continuous_id.prodMk continuous_const)
  have ho : IsOpen {q | Z (q,v) < x} := isOpen_lt hc continuous_const
  obtain ⟨q,hq⟩ := hmin
  have hp := ho.measure_pos G ⟨q,by simpa [hq] using hx⟩
  have hreal := ENNReal.toReal_pos hp.ne' (measure_ne_top G _)
  exact (mul_pos hd hreal).trans_le (mass_bounds G hi _ hrb).1

/-- Actual seller interim revenue test on an arbitrary quality event
and public taste label. This identifies the unnormalized comparisons
above with the corresponding joint-density revenue comparisons. -/
theorem row_revenue_test (G : Measure Q) (F : Measure V)
    [IsFiniteMeasure G] [IsFiniteMeasure F]
    (r : Q × V → ℝ) (ℓ m : V → ℝ) (hr : Measurable r)
    (hl : Measurable ℓ) (hm : Measurable m)
    {D : ℝ} (hD : 0 ≤ D) (hrb : ∀ x, r x ∈ Icc 0 D)
    {A : Set V} {B : Set Q} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (p x : ℝ) (hx : 0 ≤ x) :
    (∫ y in B ×ˢ A, x*decision ℓ m p x y.2 ∂residualLaw G F r) =
      ∫ q in B, rowRevenue F (fun v => r (q,v)) ℓ m A p x ∂G := by
  rw [residual_integral G F r hr (fun y => (hrb y).1) _ (hB.prod hA),← Measure.prod_restrict]
  have hdec := decision_measurable hl hm p x
  have hi : Integrable (fun y : Q × V => r y*(x*decision ℓ m p x y.2))
      ((G.restrict B).prod (F.restrict A)) :=
    bounded_integrable _ (hr.mul (measurable_const.mul (hdec.comp measurable_snd))) fun y =>
      ⟨mul_nonneg (hrb y).1 (mul_nonneg hx (decision_range ℓ m p x y.2).1),
        mul_le_mul (hrb y).2
          (mul_le_of_le_one_right hx (decision_range ℓ m p x y.2).2)
          (mul_nonneg hx (decision_range ℓ m p x y.2).1) hD⟩
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with q
  unfold rowRevenue
  apply integral_congr_ae
  filter_upwards [] with v
  ring


end
end ResearchNotes.DistributivePower.ResidualMarket
