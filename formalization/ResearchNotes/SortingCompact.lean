import ResearchNotes.FiniteMeasureOrder
import ResearchNotes.FixedSortingEconomics

/-! Weak compactness of the auxiliary finite-measure sorting LP in the
proof of Theorem 1. All category task spaces and the office type space
are compact metric as in Section 2.1. Continuous quote ramps preserve
the strict-tail constraint without assuming atomless values. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W Cat : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [Fintype W] [Fintype Cat]
variable (Θ : Cat → Type*) [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure

abbrev SortingVars :=
  (W → FM Z) × ((∀ i, FM (Θ i × Z)) × ((Cat → FM (I × Z)) × (Cat → FM Z)))

variable {Θ}

def loadMeasure (d : W → Cat → ℕ) (l : W → FM Z) (i : Cat) : FM Z :=
  ∑ w, (d w i : ℝ≥0) • l w

theorem loadMeasure_continuous (d : W → Cat → ℕ) (i : Cat) :
    Continuous (fun l : W → FM Z => loadMeasure d l i) := by
  unfold loadMeasure
  exact continuous_finset_sum _ fun w _ => continuous_const.smul (continuous_apply w)

def quoteRamp (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  q * min 1 ((n : ℝ) * max (x-q) 0)

theorem quoteRamp_continuous (q : ℝ) (n : ℕ) : Continuous (quoteRamp q n) := by
  unfold quoteRamp
  fun_prop

theorem quoteRamp_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (x : ℝ) :
    0 ≤ quoteRamp q n x := mul_nonneg hq (le_min zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))

theorem quoteRamp_le_cap {q : ℝ} (hq : 0 ≤ q) (n : ℕ) {x H : ℝ}
    (hH : 0 ≤ H) (hx : x ≤ H) : quoteRamp q n x ≤ H := by
  by_cases h : q < x
  · exact (mul_le_of_le_one_right hq (min_le_left _ _)).trans (h.le.trans hx)
  · unfold quoteRamp
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simpa using hH

variable (d : W → Cat → ℕ) (G : FM Z) (Gd : W → FM Z)
  (task : ∀ i, FM (Θ i)) (v : ∀ i, C(Θ i × Z, Set.Icc L H)) (cap : ℝ≥0)

/-- Exact linear marginal constraints and continuous-test inequalities.
The price inequalities use all rational nonnegative quotes and all
natural ramp slopes; no finite grid restriction is present. -/
def sortingLPFeasible : Set (SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ) :=
  {a |
    (∑ w, a.1 w) = G ∧
    (∀ w, (a.1 w : Measure Z) ≤ (Gd w : Measure Z)) ∧
    (∀ i, (a.2.1 i).map Prod.fst = task i) ∧
    (∀ i, (a.2.1 i).map Prod.snd = loadMeasure d a.1 i) ∧
    (∀ i, (a.2.2.1 i).map Prod.snd = loadMeasure d a.1 i) ∧
    (∀ i, (a.2.2.2 i : Measure Z) ≤ ((cap • loadMeasure d a.1 i : FM Z) : Measure Z)) ∧
    (∀ i (χ : C(Z,ℝ)) (f : C(ℝ,ℝ)), (∀ z, 0 ≤ χ z) → ConvexOn ℝ univ f →
      (∫ x : I × Z, χ x.2 * f x.1.1 ∂(a.2.2.1 i : Measure (I × Z))) ≤
      ∫ t : Θ i × Z, χ t.2 * f (v i t).1 ∂(a.2.1 i : Measure (Θ i × Z))) ∧
    (∀ i (χ : C(Z,ℝ)) (q : ℚ) (n : ℕ), (∀ z, 0 ≤ χ z) → 0 ≤ q →
      (∫ x : I × Z, χ x.2 * quoteRamp q n x.1.1 ∂(a.2.2.1 i : Measure (I × Z))) ≤
      ∫ z, χ z ∂(a.2.2.2 i : Measure Z))}

theorem sortingLPFeasible_closed :
    IsClosed (sortingLPFeasible d G Gd task v cap) := by
  let A := SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ
  have hl (w : W) : Continuous (fun a : A => a.1 w) :=
    (continuous_apply w).comp continuous_fst
  have hg (i : Cat) : Continuous (fun a : A => a.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hk (i : Cat) : Continuous (fun a : A => a.2.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hr (i : Cat) : Continuous (fun a : A => a.2.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hload (i : Cat) : Continuous (fun a : A => loadMeasure d a.1 i) :=
    (loadMeasure_continuous d i).comp continuous_fst
  unfold sortingLPFeasible
  simp only [setOf_and, setOf_forall]
  refine (isClosed_eq (continuous_finset_sum _ fun w _ => hl w) continuous_const).inter ?_
  refine (isClosed_iInter fun w => finiteMeasure_le_isClosed _ _ (hl w) continuous_const).inter ?_
  refine (isClosed_iInter fun i =>
    isClosed_eq ((FiniteMeasure.continuous_map continuous_fst).comp (hg i)) continuous_const).inter ?_
  refine (isClosed_iInter fun i =>
    isClosed_eq ((FiniteMeasure.continuous_map continuous_snd).comp (hg i)) (hload i)).inter ?_
  refine (isClosed_iInter fun i =>
    isClosed_eq ((FiniteMeasure.continuous_map continuous_snd).comp (hk i)) (hload i)).inter ?_
  refine (isClosed_iInter fun i =>
    finiteMeasure_le_isClosed _ _ (hr i) (continuous_const.smul (hload i))).inter ?_
  apply IsClosed.inter
  · apply isClosed_iInter; intro i
    apply isClosed_iInter; intro χ
    apply isClosed_iInter; intro f
    apply isClosed_iInter; intro hχ
    apply isClosed_iInter; intro hf
    let p : C(I × Z,ℝ) := ⟨fun x => χ x.2 * f x.1.1,
      (χ.continuous.comp continuous_snd).mul (f.continuous.comp
        (continuous_subtype_val.comp continuous_fst))⟩
    let y : C(Θ i × Z,ℝ) := ⟨fun t => χ t.2 * f (v i t).1,
      (χ.continuous.comp continuous_snd).mul
        (f.continuous.comp (continuous_subtype_val.comp (v i).continuous))⟩
    exact isClosed_le ((FiniteMeasure.continuous_integral_continuousMap p).comp (hk i))
      ((FiniteMeasure.continuous_integral_continuousMap y).comp (hg i))
  · apply isClosed_iInter; intro i
    apply isClosed_iInter; intro χ
    apply isClosed_iInter; intro q
    apply isClosed_iInter; intro n
    apply isClosed_iInter; intro hχ
    apply isClosed_iInter; intro hq
    let p : C(I × Z,ℝ) := ⟨fun x => χ x.2 * quoteRamp q n x.1.1,
      (χ.continuous.comp continuous_snd).mul
        ((quoteRamp_continuous q n).comp (continuous_subtype_val.comp continuous_fst))⟩
    exact isClosed_le ((FiniteMeasure.continuous_integral_continuousMap p).comp (hk i))
      ((FiniteMeasure.continuous_integral_continuousMap χ).comp (hr i))

/-- Uniform mass bounds provide a compact ambient set of auxiliary variables. -/
def sortingMassBox (M : ℝ≥0) :
    Set (SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ) :=
  (Set.univ.pi fun _ : W => {μ : FM Z | μ.mass ≤ M}) ×ˢ
    ((Set.univ.pi fun i : Cat => {μ : FM (Θ i × Z) | μ.mass ≤ M}) ×ˢ
      ((Set.univ.pi fun _ : Cat => {μ : FM (I × Z) | μ.mass ≤ M}) ×ˢ
        (Set.univ.pi fun _ : Cat => {μ : FM Z | μ.mass ≤ M})))

theorem sortingMassBox_compact (M : ℝ≥0) :
    IsCompact (sortingMassBox (W := W) (Z := Z) (L := L) (H := H) (Θ := Θ) M) := by
  unfold sortingMassBox
  exact (isCompact_univ_pi fun _ => isCompact_setOf_finiteMeasure_le_of_compactSpace Z M).prod
    ((isCompact_univ_pi fun i => isCompact_setOf_finiteMeasure_le_of_compactSpace (Θ i × Z) M).prod
      ((isCompact_univ_pi fun _ => isCompact_setOf_finiteMeasure_le_of_compactSpace (I × Z) M).prod
        (isCompact_univ_pi fun _ => isCompact_setOf_finiteMeasure_le_of_compactSpace Z M)))

/-- The paper's objective B + positive posterior welfare minus revenue caps. -/
def sortingLPObjective (base : ∀ i, C(Θ i × Z,ℝ))
    (a : SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ) : ℝ :=
  ∑ i, ((∫ t, base i t ∂(a.2.1 i : Measure (Θ i × Z))) +
    (∫ x : I × Z, max x.1.1 0 ∂(a.2.2.1 i : Measure (I × Z))) -
    (a.2.2.2 i).mass)

theorem sortingLPObjective_continuous (base : ∀ i, C(Θ i × Z,ℝ)) :
    Continuous (sortingLPObjective (W := W) (L := L) (H := H) base) := by
  unfold sortingLPObjective
  apply continuous_finset_sum
  intro i _
  let p : C(I × Z,ℝ) := ⟨fun x => max x.1.1 0, by fun_prop⟩
  exact (((FiniteMeasure.continuous_integral_continuousMap (base i)).comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).add
    ((FiniteMeasure.continuous_integral_continuousMap p).comp
      ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).sub
    (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
      ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

/-- The auxiliary LP has an optimizer on its nonempty bounded feasible
set. Compactness and continuity of the constraints are proved, not assumed.
The equivalence between rowwise economics and these test constraints
is treated separately from this topological statement. -/
theorem sortingLP_attained (M : ℝ≥0) (base : ∀ i, C(Θ i × Z,ℝ))
    (hne : (sortingMassBox (W := W) (Z := Z) (L := L) (H := H) (Θ := Θ) M ∩
      sortingLPFeasible d G Gd task v cap).Nonempty) :
    ∃ a ∈ sortingMassBox M ∩ sortingLPFeasible d G Gd task v cap,
      ∀ b ∈ sortingMassBox M ∩ sortingLPFeasible d G Gd task v cap,
        sortingLPObjective base b ≤ sortingLPObjective base a := by
  exact ((sortingMassBox_compact (W := W) (Z := Z) (L := L) (H := H) (Θ := Θ) M).inter_right
    (sortingLPFeasible_closed d G Gd task v cap)).exists_isMaxOn hne
      (sortingLPObjective_continuous base).continuousOn

/-- Full revelation gives a feasible posterior and cap for every feasible
sorting and workload assignment, provided the cap bounds the values. -/
theorem sortingLP_fullInformation (hH : 0 ≤ H) (hcap : H ≤ (cap : ℝ))
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (hl : (∑ w, l w) = G)
    (hm : ∀ w, (l w : Measure Z) ≤ (Gd w : Measure Z))
    (ht : ∀ i, (γ i).map Prod.fst = task i)
    (hz : ∀ i, (γ i).map Prod.snd = loadMeasure d l i) :
    ∃ a ∈ sortingLPFeasible d G Gd task v cap, a.1 = l ∧ a.2.1 = γ := by
  let g (i : Cat) : Θ i × Z → I × Z := fun t => (v i t,t.2)
  have hg (i : Cat) : Measurable (g i) := ((v i).continuous.prodMk continuous_snd).measurable
  let κ (i : Cat) := (γ i).map (g i)
  let ρ (i : Cat) := cap • loadMeasure d l i
  let a : SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ := (l,γ,κ,ρ)
  have hκ (i : Cat) : (κ i).map Prod.snd = loadMeasure d l i := by
    apply FiniteMeasure.toMeasure_injective
    simp only [κ,FiniteMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd (hg i)]
    exact congrArg FiniteMeasure.toMeasure (hz i)
  refine ⟨a,⟨hl,hm,ht,hz,hκ,fun _ => le_rfl,?_,?_⟩,rfl,rfl⟩
  · intro i χ f hχ hf
    change (∫ x : I × Z, χ x.2 * f x.1.1 ∂(κ i : Measure (I × Z))) ≤ _
    change (∫ x : I × Z, χ x.2 * f x.1.1 ∂((γ i : Measure _).map (g i))) ≤
      ∫ t : Θ i × Z, χ t.2 * f (v i t).1 ∂(γ i : Measure _)
    exact le_of_eq (integral_map (hg i).aemeasurable ((χ.continuous.comp continuous_snd).mul
        (f.continuous.comp (continuous_subtype_val.comp continuous_fst))).aestronglyMeasurable)
  · intro i χ q n hχ hq
    have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    change (∫ x : I × Z, χ x.2 * quoteRamp q n x.1.1 ∂(κ i : Measure _)) ≤
      ∫ z, χ z ∂(ρ i : Measure Z)
    have hle : (∫ x : I × Z, χ x.2 * quoteRamp q n x.1.1 ∂(κ i : Measure _)) ≤
        ∫ x : I × Z, χ x.2 * (cap : ℝ) ∂(κ i : Measure _) := by
      apply integral_mono
      · exact ((χ.continuous.comp continuous_snd).mul
          ((quoteRamp_continuous q n).comp (continuous_subtype_val.comp continuous_fst))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      · exact ((χ.continuous.comp continuous_snd).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · intro x
        exact mul_le_mul_of_nonneg_left ((quoteRamp_le_cap hq' n hH x.1.2.2).trans hcap) (hχ x.2)
    apply hle.trans
    have he : (∫ x : I × Z, χ x.2 * (cap : ℝ) ∂(κ i : Measure _)) =
        ∫ z : Z, χ z * (cap : ℝ) ∂(loadMeasure d l i : Measure Z) := by
      rw [← hκ i]
      change _ = ∫ z : Z, χ z * (cap : ℝ) ∂((κ i : Measure (I × Z)).map Prod.snd)
      exact (integral_map measurable_snd.aemeasurable (χ.continuous.mul continuous_const).aestronglyMeasurable).symm
    rw [he]
    unfold ρ
    change (∫ z : Z, χ z * (cap : ℝ) ∂(loadMeasure d l i : Measure Z)) ≤
      ∫ z : Z, χ z ∂((cap : ℝ≥0∞) • (loadMeasure d l i : Measure Z))
    rw [integral_smul_measure,integral_mul_const]
    simp [smul_eq_mul,mul_comm]

theorem finiteMass_map_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : FM A) {f : A → B} (hf : Measurable f) : (μ.map f).mass = μ.mass := by
  unfold FiniteMeasure.mass
  exact FiniteMeasure.map_apply μ hf MeasurableSet.univ

theorem finiteMass_mono {A : Type*} [MeasurableSpace A] {μ ν : FM A}
    (h : (μ : Measure A) ≤ (ν : Measure A)) : μ.mass ≤ ν.mass := by
  have hh := h Set.univ
  unfold FiniteMeasure.mass
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact hh

theorem finiteMass_smul {A : Type*} [MeasurableSpace A] (c : ℝ≥0) (μ : FM A) :
    (c • μ).mass = c * μ.mass := by
  simp [FiniteMeasure.mass]

/-- A single finite mass bound is automatic from the fixed workload
and characteristic marginals: it does not truncate the economic problem. -/
theorem sortingLP_mass_bound (a : SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ)
    (ha : a ∈ sortingLPFeasible d G Gd task v cap) :
    a ∈ sortingMassBox ((∑ w, (Gd w).mass) + (∑ i, (task i).mass) +
      cap*(∑ i, (task i).mass)) := by
  classical
  have hγ (i : Cat) : (a.2.1 i).mass = (task i).mass := by
    rw [← finiteMass_map_eq (a.2.1 i) measurable_fst,ha.2.2.1 i]
  have hC (i : Cat) : (loadMeasure d a.1 i).mass = (task i).mass := by
    rw [← ha.2.2.2.1 i,finiteMass_map_eq _ measurable_snd,hγ]
  have hκ (i : Cat) : (a.2.2.1 i).mass = (task i).mass := by
    rw [← finiteMass_map_eq (a.2.2.1 i) measurable_snd,ha.2.2.2.2.1 i,hC]
  unfold sortingMassBox
  simp only [mem_prod,Set.mem_pi,mem_univ,true_implies,mem_setOf_eq]
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    exact ((finiteMass_mono (ha.2.1 w)).trans
      (Finset.single_le_sum (fun j _ => zero_le ((Gd j).mass)) (Finset.mem_univ w))).trans
      ((le_add_of_nonneg_right (zero_le _)).trans (le_add_of_nonneg_right (zero_le _)))
  · intro i
    rw [hγ]
    exact (Finset.single_le_sum (fun j _ => zero_le ((task j).mass)) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (zero_le _)).trans (le_add_of_nonneg_right (zero_le _)))
  · intro i
    rw [hκ]
    exact (Finset.single_le_sum (fun j _ => zero_le ((task j).mass)) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (zero_le _)).trans (le_add_of_nonneg_right (zero_le _)))
  · intro i
    have hr := finiteMass_mono (ha.2.2.2.2.2.1 i)
    rw [finiteMass_smul,hC] at hr
    exact hr.trans ((mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j _ => zero_le ((task j).mass)) (Finset.mem_univ i)) (zero_le cap)).trans
      (le_add_of_nonneg_left (zero_le _)))

/-- Existence of an optimizer of the exact continuous-test sorting LP,
without an externally imposed mass bound, from feasibility of any sorting. -/
theorem sortingLP_exists_max (hH : 0 ≤ H) (hcap : H ≤ (cap : ℝ))
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (hl : (∑ w, l w) = G) (hm : ∀ w, (l w : Measure Z) ≤ (Gd w : Measure Z))
    (ht : ∀ i, (γ i).map Prod.fst = task i)
    (hz : ∀ i, (γ i).map Prod.snd = loadMeasure d l i)
    (base : ∀ i, C(Θ i × Z,ℝ)) :
    ∃ a ∈ sortingLPFeasible d G Gd task v cap,
      ∀ b ∈ sortingLPFeasible d G Gd task v cap,
        sortingLPObjective base b ≤ sortingLPObjective base a := by
  obtain ⟨b,hb,_,_⟩ := sortingLP_fullInformation d G Gd task v cap hH hcap l γ hl hm ht hz
  let M : ℝ≥0 := (∑ w, (Gd w).mass) + (∑ i, (task i).mass) + cap*(∑ i, (task i).mass)
  obtain ⟨a,ha,hmax⟩ := sortingLP_attained d G Gd task v cap M base
    ⟨b,sortingLP_mass_bound d G Gd task v cap b hb,hb⟩
  exact ⟨a,ha.2,fun c hc => hmax c ⟨sortingLP_mass_bound d G Gd task v cap c hc,hc⟩⟩

end
end ResearchNotes.CountervailingPower
