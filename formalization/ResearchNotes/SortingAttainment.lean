import ResearchNotes.SortingRowAttainment

/-! Exact attainment of the sorting objective, by both directions of the
auxiliary finite-measure LP. The conditional priors are the actual
characteristic/value pushforwards of the sorting. -/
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

def taggedPrior (v : ∀ i, C(Θ i × Z,Set.Icc L H)) (γ : ∀ i, FM (Θ i × Z)) (i : Cat) :
    FM (I × Z) := (γ i).map (fun t => (v i t,t.2))

theorem taggedPrior_snd (v : ∀ i, C(Θ i × Z,Set.Icc L H)) (γ : ∀ i, FM (Θ i × Z)) (i : Cat) :
    (taggedPrior (L := L) (H := H) v γ i).map Prod.snd = (γ i).map Prod.snd := by
  apply FiniteMeasure.toMeasure_injective
  simp only [taggedPrior,FiniteMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd (((v i).continuous.prodMk continuous_snd).measurable)]
  rfl

theorem taggedPrior_test (v : ∀ i, C(Θ i × Z,Set.Icc L H)) (γ : ∀ i, FM (Θ i × Z)) (i : Cat)
    (χ : C(Z,ℝ)) (f : C(ℝ,ℝ)) :
    (∫ x : I × Z, χ x.2 * f x.1.1 ∂(taggedPrior (L := L) (H := H) v γ i : Measure (I × Z))) =
      ∫ t : Θ i × Z, χ t.2 * f (v i t).1 ∂(γ i : Measure (Θ i × Z)) := by
  change (∫ x : I × Z, χ x.2 * f x.1.1 ∂((γ i : Measure _).map (fun t => (v i t,t.2)))) = _
  exact integral_map (((v i).continuous.prodMk continuous_snd).measurable.aemeasurable)
    ((χ.continuous.comp continuous_snd).mul
      (f.continuous.comp (continuous_subtype_val.comp continuous_fst))).aestronglyMeasurable

theorem tagged_row_value_unique (hLH : L ≤ H) (C : FM Z) (F F' : Kernel Z (Set.Icc L H))
    [IsMarkovKernel F] [IsMarkovKernel F']
    (h : (C : Measure Z) ⊗ₘ F = (C : Measure Z) ⊗ₘ F') :
    (∫ z, scalarValue (rowLaw F z) ∂(C : Measure Z)) =
      ∫ z, scalarValue (rowLaw F' z) ∂(C : Measure Z) := by
  letI : Nonempty I := ⟨⟨L,le_rfl,hLH⟩⟩
  have hf : ((C : Measure Z) ⊗ₘ F).fst = (C : Measure Z) := Measure.fst_compProd _ _
  have h1 := eq_condKernel_of_measure_eq_compProd (ρ := (C : Measure Z) ⊗ₘ F) F (by rw [hf])
  have h2 := eq_condKernel_of_measure_eq_compProd (ρ := (C : Measure Z) ⊗ₘ F) F' (by rw [hf]; exact h)
  rw [hf] at h1 h2
  apply integral_congr_ae
  filter_upwards [h1,h2] with z hz hz'
  have he : rowLaw F z = rowLaw F' z := ProbabilityMeasure.toMeasure_injective (hz.trans hz'.symm)
  rw [he]

variable (d : W → Cat → ℕ) (G : FM Z) (Gd : W → FM Z)
  (task : ∀ i, FM (Θ i)) (v : ∀ i, C(Θ i × Z,Set.Icc L H)) (cap : ℝ≥0)
  (base : ∀ i, C(Θ i × Z,ℝ))

def SortFeasible (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) : Prop :=
  (∑ w, l w) = G ∧ (∀ w, (l w : Measure Z) ≤ (Gd w : Measure Z)) ∧
  (∀ i, (γ i).map Prod.fst = task i) ∧
  (∀ i, (γ i).map Prod.snd = loadMeasure d l i)

def SortValue (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (F : Cat → Kernel Z (Set.Icc L H)) [∀ i, IsMarkovKernel (F i)] : ℝ :=
  ∑ i, ((∫ t, base i t ∂(γ i : Measure (Θ i × Z))) +
    ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z))

def SortPrior (v : ∀ i, C(Θ i × Z,Set.Icc L H)) (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) (F : Cat → Kernel Z (Set.Icc L H)) : Prop :=
  ∀ i, ((loadMeasure d l i : FM Z) : Measure Z) ⊗ₘ (F i) =
    (taggedPrior (L := L) (H := H) v γ i : Measure (I × Z)).map Prod.swap

theorem sortPrior_exists (hLH : L ≤ H) (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (hs : SortFeasible d G Gd task l γ) :
    ∃ F : Cat → Kernel Z (Set.Icc L H), (∀ i, IsMarkovKernel (F i)) ∧ SortPrior (L := L) (H := H) d v l γ F := by
  classical
  have h (i : Cat) := finite_tagged_disintegrate hLH (loadMeasure d l i) (taggedPrior (L := L) (H := H) v γ i)
    ((taggedPrior_snd (L := L) (H := H) v γ i).trans (hs.2.2.2 i))
  choose F hF hprior using h
  exact ⟨F,hF,hprior⟩

theorem sort_to_LP (hLH : L ≤ H) (hcap : max H 0 ≤ (cap : ℝ))
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (hs : SortFeasible d G Gd task l γ) (F : Cat → Kernel Z (Set.Icc L H))
    [∀ i, IsMarkovKernel (F i)] (hp : SortPrior (L := L) (H := H) d v l γ F) :
    ∃ a ∈ sortingLPFeasible (L := L) (H := H) d G Gd task v cap,
      a.1 = l ∧ a.2.1 = γ ∧ sortingLPObjective (L := L) (H := H) base a = SortValue (L := L) (H := H) d base l γ F := by
  classical
  have h (i : Cat) := sorting_tagged_row_attainment hLH (loadMeasure d l i)
    (taggedPrior (L := L) (H := H) v γ i) cap hcap (F i) (hp i)
  choose κ ρ hκ hρ hcx hprice he using h
  refine ⟨(l,γ,κ,ρ),⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hκ,hρ,?_,hprice⟩,rfl,rfl,?_⟩
  · intro i χ f hχ hf
    rw [← taggedPrior_test (L := L) (H := H) v γ i χ f]
    exact hcx i χ f hχ hf
  · unfold sortingLPObjective SortValue
    apply Finset.sum_congr rfl
    intro i hi
    linarith [he i]

theorem LP_to_sort (hLH : L ≤ H)
    (a : SortingVars (W := W) (Z := Z) (L := L) (H := H) Θ)
    (ha : a ∈ sortingLPFeasible (L := L) (H := H) d G Gd task v cap)
    (F : Cat → Kernel Z (Set.Icc L H)) [∀ i, IsMarkovKernel (F i)]
    (hp : SortPrior (L := L) (H := H) d v a.1 a.2.1 F) :
    sortingLPObjective (L := L) (H := H) base a ≤ SortValue (L := L) (H := H) d base a.1 a.2.1 F := by
  classical
  unfold sortingLPObjective SortValue
  apply Finset.sum_le_sum
  intro i _
  have hπ := (taggedPrior_snd (L := L) (H := H) v a.2.1 i).trans (ha.2.2.2.1 i)
  obtain ⟨F',Q,hF',hQ,hprior,_,_,hu⟩ := sorting_tagged_row_upper hLH
    (loadMeasure d a.1 i) (taggedPrior (L := L) (H := H) v a.2.1 i) (a.2.2.1 i) (a.2.2.2 i) cap
    hπ (ha.2.2.2.2.1 i) (ha.2.2.2.2.2.1 i)
    (fun χ f hχ hf => by rw [taggedPrior_test (L := L) (H := H) v a.2.1 i χ f]; exact ha.2.2.2.2.2.2.1 i χ f hχ hf)
    (ha.2.2.2.2.2.2.2 i)
  letI := hF'
  have he := tagged_row_value_unique hLH (loadMeasure d a.1 i) F' (F i)
    (hprior.trans (hp i).symm)
  rw [he] at hu
  linarith

/-- Actual feasible sortings attain their economic objective. This is not
merely existence of an auxiliary LP maximizer. The maximizing conditional
prior laws are disintegrations of the chosen sorting's tagged value laws. -/
theorem sorting_exists_max (hLH : L ≤ H) (hH : 0 ≤ H) (hcap : max H 0 ≤ (cap : ℝ))
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) (hs : SortFeasible d G Gd task l γ) :
    ∃ l' : W → FM Z, ∃ γ' : ∀ i, FM (Θ i × Z),
      ∃ F : Cat → Kernel Z (Set.Icc L H), ∃ hF : ∀ i, IsMarkovKernel (F i),
        SortFeasible d G Gd task l' γ' ∧ SortPrior (L := L) (H := H) d v l' γ' F ∧
        ∀ (l'' : W → FM Z) (γ'' : ∀ i, FM (Θ i × Z))
          (F' : Cat → Kernel Z (Set.Icc L H)) (hF' : ∀ i, IsMarkovKernel (F' i)),
          SortFeasible d G Gd task l'' γ'' → SortPrior (L := L) (H := H) d v l'' γ'' F' →
            (letI := hF'; SortValue (L := L) (H := H) d base l'' γ'' F') ≤
            (letI := hF; SortValue (L := L) (H := H) d base l' γ' F) := by
  classical
  obtain ⟨a,ha,hm⟩ := sortingLP_exists_max (L := L) (H := H) d G Gd task v cap hH
    ((le_max_left H 0).trans hcap) l γ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 base
  have hs' : SortFeasible d G Gd task a.1 a.2.1 := ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1⟩
  obtain ⟨F,hF,hp⟩ := sortPrior_exists d G Gd task v hLH a.1 a.2.1 hs'
  letI := hF
  refine ⟨a.1,a.2.1,F,hF,hs',hp,?_⟩
  intro l'' γ'' F' hF' hs'' hp''
  letI := hF'
  obtain ⟨b,hb,_,_,he⟩ := sort_to_LP d G Gd task v cap base hLH hcap l'' γ'' hs'' F' hp''
  rw [← he]
  exact (hm b hb).trans (LP_to_sort d G Gd task v cap base hLH a ha F hp)

end
end ResearchNotes.CountervailingPower
