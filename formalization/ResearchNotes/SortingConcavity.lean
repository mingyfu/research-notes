import ResearchNotes.SortingAttainment

/-! Concavity of the actual sorting objective in Appendix A.
Mix the unnormalized measure variables, not conditional kernels. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W Cat : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [Fintype W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure

def fmMix {A : Type*} [MeasurableSpace A] (s t : ℝ≥0) (μ ν : FM A) : FM A :=
  s • μ + t • ν

theorem fmMix_self {A : Type*} [MeasurableSpace A] {s t : ℝ≥0} (hst : s+t=1) (μ : FM A) :
    fmMix s t μ μ = μ := by rw [fmMix,← add_smul,hst,one_smul]

theorem fmMix_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (s t : ℝ≥0) (μ ν : FM A) {f : A → B} (hf : Measurable f) :
    (fmMix s t μ ν).map f = fmMix s t (μ.map f) (ν.map f) := by
  simp [fmMix,FiniteMeasure.map_add hf]

theorem fmMix_mono {A : Type*} [MeasurableSpace A] (s t : ℝ≥0) {μ ν μ' ν' : FM A}
    (hμ : (μ : Measure A) ≤ μ') (hν : (ν : Measure A) ≤ ν') :
    (fmMix s t μ ν : Measure A) ≤ (fmMix s t μ' ν' : Measure A) := by
  rw [Measure.le_iff]
  intro B hB
  simp only [fmMix,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul,Measure.add_apply,
    Measure.smul_apply,smul_eq_mul]
  exact add_le_add (mul_le_mul_left' (hμ B) _) (mul_le_mul_left' (hν B) _)

theorem fmMix_smul {A : Type*} [MeasurableSpace A] (s t c : ℝ≥0) (μ ν : FM A) :
    c • fmMix s t μ ν = fmMix s t (c • μ) (c • ν) := by
  simp [fmMix,smul_add,smul_smul,mul_comm]

theorem fmMix_integral {A : Type*} [MeasurableSpace A] (s t : ℝ≥0) (μ ν : FM A)
    {f : A → ℝ} (hμ : Integrable f (μ : Measure A)) (hν : Integrable f (ν : Measure A)) :
    (∫ x, f x ∂(fmMix s t μ ν : Measure A)) =
      (s : ℝ)*(∫ x, f x ∂(μ : Measure A)) + (t : ℝ)*(∫ x, f x ∂(ν : Measure A)) := by
  simp only [fmMix,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul]
  rw [integral_add_measure hμ.smul_measure_nnreal hν.smul_measure_nnreal]
  simp [NNReal.smul_def,smul_eq_mul]

theorem fmMix_integral_cont {A : Type*} [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (s t : ℝ≥0) (μ ν : FM A) {f : A → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(fmMix s t μ ν : Measure A)) =
      (s : ℝ)*(∫ x, f x ∂(μ : Measure A)) + (t : ℝ)*(∫ x, f x ∂(ν : Measure A)) :=
  fmMix_integral s t μ ν (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem fmMix_mass {A : Type*} [MeasurableSpace A] (s t : ℝ≥0) (μ ν : FM A) :
    (fmMix s t μ ν).mass = s*μ.mass + t*ν.mass := by
  simp [fmMix,FiniteMeasure.mass,FiniteMeasure.coeFn_add,smul_eq_mul]

theorem loadMeasure_mix (d : W → Cat → ℕ) (s t : ℝ≥0) (l l' : W → FM Z) (i : Cat) :
    loadMeasure d (fun w => fmMix s t (l w) (l' w)) i =
      fmMix s t (loadMeasure d l i) (loadMeasure d l' i) := by
  classical
  simp only [loadMeasure,fmMix,smul_add,smul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro w _ <;> rw [mul_comm]

def sortingMix (s t : ℝ≥0) (a b : SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ) :
    SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ :=
  (fun w => fmMix s t (a.1 w) (b.1 w),
    fun i => fmMix s t (a.2.1 i) (b.2.1 i),
    fun i => fmMix s t (a.2.2.1 i) (b.2.2.1 i),
    fun i => fmMix s t (a.2.2.2 i) (b.2.2.2 i))

variable (d : W → Cat → ℕ) (G : FM Z) (Gd : W → FM Z)
  (task : ∀ i, FM (Θ i)) (v : ∀ i, C(Θ i × Z,Set.Icc L H)) (cap : ℝ≥0)
  (base : ∀ i, C(Θ i × Z,ℝ))

theorem sortingLP_mix_feasible (s t : ℝ≥0) (hst : s+t=1)
    (a b : SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ)
    (ha : a ∈ sortingLPFeasible d G Gd task v cap)
    (hb : b ∈ sortingLPFeasible d G Gd task v cap) :
    sortingMix (L := L) (H := H) s t a b ∈ sortingLPFeasible d G Gd task v cap := by
  classical
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (∑ w, fmMix s t (a.1 w) (b.1 w)) = G
    simp only [fmMix,Finset.sum_add_distrib,← Finset.smul_sum,ha.1,hb.1,← add_smul,hst,one_smul]
  · intro w
    change (fmMix s t (a.1 w) (b.1 w) : Measure Z) ≤ (Gd w : Measure Z)
    simpa only [fmMix_self hst] using fmMix_mono s t (ha.2.1 w) (hb.2.1 w)
  · intro i
    change (fmMix s t (a.2.1 i) (b.2.1 i)).map Prod.fst = task i
    rw [fmMix_map _ _ _ _ measurable_fst,ha.2.2.1 i,hb.2.2.1 i,fmMix_self hst]
  · intro i
    change (fmMix s t (a.2.1 i) (b.2.1 i)).map Prod.snd =
      loadMeasure d (fun w => fmMix s t (a.1 w) (b.1 w)) i
    rw [fmMix_map _ _ _ _ measurable_snd,ha.2.2.2.1 i,hb.2.2.2.1 i,loadMeasure_mix]
  · intro i
    change (fmMix s t (a.2.2.1 i) (b.2.2.1 i)).map Prod.snd =
      loadMeasure d (fun w => fmMix s t (a.1 w) (b.1 w)) i
    rw [fmMix_map _ _ _ _ measurable_snd,ha.2.2.2.2.1 i,hb.2.2.2.2.1 i,loadMeasure_mix]
  · intro i
    change (fmMix s t (a.2.2.2 i) (b.2.2.2 i) : Measure Z) ≤
      ((cap • loadMeasure d (fun w => fmMix s t (a.1 w) (b.1 w)) i : FM Z) : Measure Z)
    rw [loadMeasure_mix,fmMix_smul]
    exact fmMix_mono s t (ha.2.2.2.2.2.1 i) (hb.2.2.2.2.2.1 i)
  · intro i χ f hχ hf
    change (∫ x : I × Z, χ x.2 * f x.1.1 ∂(fmMix s t (a.2.2.1 i) (b.2.2.1 i) : Measure _)) ≤
      ∫ x : Θ i × Z, χ x.2 * f (v i x).1 ∂(fmMix s t (a.2.1 i) (b.2.1 i) : Measure _)
    have hk : Continuous (fun x : I × Z => χ x.2 * f x.1.1) :=
      (χ.continuous.comp continuous_snd).mul (f.continuous.comp (continuous_subtype_val.comp continuous_fst))
    have hg : Continuous (fun x : Θ i × Z => χ x.2 * f (v i x).1) :=
      (χ.continuous.comp continuous_snd).mul (f.continuous.comp (continuous_subtype_val.comp (v i).continuous))
    rw [fmMix_integral_cont s t _ _ hk, fmMix_integral_cont s t _ _ hg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.2.2.2.2.2.2.1 i χ f hχ hf) (NNReal.coe_nonneg s))
      (mul_le_mul_of_nonneg_left (hb.2.2.2.2.2.2.1 i χ f hχ hf) (NNReal.coe_nonneg t))
  · intro i χ q n hχ hq
    change (∫ x : I × Z, χ x.2 * quoteRamp q n x.1.1 ∂(fmMix s t (a.2.2.1 i) (b.2.2.1 i) : Measure _)) ≤
      ∫ z, χ z ∂(fmMix s t (a.2.2.2 i) (b.2.2.2 i) : Measure Z)
    have hk : Continuous (fun x : I × Z => χ x.2 * quoteRamp q n x.1.1) :=
      (χ.continuous.comp continuous_snd).mul ((quoteRamp_continuous q n).comp
        (continuous_subtype_val.comp continuous_fst))
    rw [fmMix_integral_cont s t _ _ hk, fmMix_integral_cont s t _ _ χ.continuous]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.2.2.2.2.2.2.2 i χ q n hχ hq) (NNReal.coe_nonneg s))
      (mul_le_mul_of_nonneg_left (hb.2.2.2.2.2.2.2 i χ q n hχ hq) (NNReal.coe_nonneg t))

theorem sortingLP_mix_objective (s t : ℝ≥0)
    (a b : SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ) :
    sortingLPObjective base (sortingMix (L := L) (H := H) s t a b) =
      (s : ℝ)*sortingLPObjective base a + (t : ℝ)*sortingLPObjective base b := by
  unfold sortingLPObjective
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sortingMix,fmMix_mass,NNReal.coe_add,NNReal.coe_mul]
  rw [fmMix_integral_cont _ _ _ _ (base i).continuous,
    fmMix_integral_cont _ _ _ _ ((continuous_subtype_val.comp continuous_fst).max continuous_const)]
  ring

/-- The value of the mixed measure-valued sorting is at least the
weighted values of the original sortings, with its own actual prior. -/
theorem sorting_value_concave (hLH : L ≤ H) (hcap : max H 0 ≤ (cap : ℝ))
    (s t : ℝ≥0) (hst : s+t=1)
    (l l' : W → FM Z) (γ γ' : ∀ i, FM (Θ i × Z))
    (hs : SortFeasible d G Gd task l γ) (hs' : SortFeasible d G Gd task l' γ')
    (F F' : Cat → Kernel Z (Set.Icc L H))
    [∀ i, IsMarkovKernel (F i)] [∀ i, IsMarkovKernel (F' i)]
    (hp : SortPrior (L := L) (H := H) d v l γ F)
    (hp' : SortPrior (L := L) (H := H) d v l' γ' F') :
    ∃ F'' : Cat → Kernel Z (Set.Icc L H), ∃ hF'' : ∀ i, IsMarkovKernel (F'' i),
      SortFeasible d G Gd task (fun w => fmMix s t (l w) (l' w)) (fun i => fmMix s t (γ i) (γ' i)) ∧
      SortPrior (L := L) (H := H) d v (fun w => fmMix s t (l w) (l' w))
        (fun i => fmMix s t (γ i) (γ' i)) F'' ∧
      (s : ℝ)*SortValue (L := L) (H := H) d base l γ F +
        (t : ℝ)*SortValue (L := L) (H := H) d base l' γ' F' ≤
      (letI := hF''; SortValue (L := L) (H := H) d base (fun w => fmMix s t (l w) (l' w))
        (fun i => fmMix s t (γ i) (γ' i)) F'') := by
  classical
  obtain ⟨a,ha,hal,haγ,haobj⟩ := sort_to_LP d G Gd task v cap base hLH hcap l γ hs F hp
  obtain ⟨b,hb,hbl,hbγ,hbobj⟩ := sort_to_LP d G Gd task v cap base hLH hcap l' γ' hs' F' hp'
  let c := sortingMix (L := L) (H := H) s t a b
  have hc := sortingLP_mix_feasible d G Gd task v cap s t hst a b ha hb
  have hsc : SortFeasible d G Gd task c.1 c.2.1 := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
  obtain ⟨Q,hQ,hpQ⟩ := sortPrior_exists d G Gd task v hLH c.1 c.2.1 hsc
  letI := hQ
  have hbound := LP_to_sort d G Gd task v cap base hLH c hc Q hpQ
  have he := sortingLP_mix_objective (L := L) (H := H) base s t a b
  change sortingLPObjective base c = _ at he
  rw [haobj,hbobj] at he
  rw [he] at hbound
  have hl : c.1 = fun w => fmMix s t (l w) (l' w) := by simp [c,sortingMix,hal,hbl]
  have hg : c.2.1 = fun i => fmMix s t (γ i) (γ' i) := by simp [c,sortingMix,haγ,hbγ]
  rw [hl,hg] at hsc hpQ hbound
  exact ⟨Q,hQ,hsc,hpQ,hbound⟩

end
end ResearchNotes.CountervailingPower
