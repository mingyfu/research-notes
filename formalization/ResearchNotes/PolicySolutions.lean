import ResearchNotes.CentralPurchasing
import ResearchNotes.CellSellerExistence
import ResearchNotes.DependentPopulation
import ResearchNotes.SortingAttainment

/-! Actual policy laws admit measurable exact optimal supplier responses.
The fixed-sorting upper and lower constructions are stated together in
characteristic-population terms. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
set_option maxHeartbeats 1200000
variable {Z W Cat : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
  [Fintype W] [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype Cat]
variable {Θ : Cat → Type*} [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure
variable (d : W → Cat → ℕ)
local notation "T" => SlotCharacteristics Θ d
local notation "E" => Set.Icc (0:ℝ) 1
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)

theorem sortValue_prior_independent (v : ∀ i, C(Θ i × Z,I))
    (base : ∀ i, C(Θ i × Z,ℝ)) (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z))
    (F F' : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)] [∀ i, IsMarkovKernel (F' i)]
    (hF : SortPrior d v l γ F) (hF' : SortPrior d v l γ F') :
    SortValue d base l γ F = SortValue d base l γ F' := by
  unfold SortValue
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have he := Kernel.ae_eq_of_compProd_eq ((hF i).trans (hF' i).symm)
  apply integral_congr_ae
  filter_upwards [he] with z hz
  have hp : rowLaw (F i) z = rowLaw (F' i) z := ProbabilityMeasure.toMeasure_injective hz
  rw [hp]

/-- A policy represented by actual characteristic population laws, together
with their workload and conditional signal/value kernels. The latter are
not arbitrary auxiliary priors: their identities are required. -/
structure CellPolicy (S : Type*) [MeasurableSpace S]
    (G : FM Z) (Gd : W → FM Z) (task : ∀ i, FM (Θ i)) (v : ∀ i, C(Θ i × Z,I)) where
  ν : ∀ w, FM (CharCell Z S Θ d w)
  office : (∑ w, populationWorkload d ν w) = G
  mask : ∀ w, (populationWorkload d ν w : Measure Z) ≤ (Gd w : Measure Z)
  tasks : ∀ i, (populationSorting d ν i).map Prod.fst = task i
  D : Kernel Z W
  markovD : IsMarkovKernel D
  workload : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (populationWorkload d ν w : Measure Z)
  shares : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G (populationWorkload d ν) w z
  M : W → Kernel Z S
  markovM : ∀ w, IsMarkovKernel (M w)
  K : ∀ w, Kernel (Z × S) (ActiveSlots d w → I)
  markovK : ∀ w, IsMarkovKernel (K w)
  values : ∀ w, letI := markovM; letI := markovK;
    ((populationWorkload d ν w : Measure Z) ⊗ₘ M w) ⊗ₘ K w =
      (populationValueLaw d ν (fun i => v i) w : Measure ((Z × S) × (ActiveSlots d w → I)))

variable {S : Type*} [MeasurableSpace S]
variable {G : FM Z} {Gd : W → FM Z} {task : ∀ i, FM (Θ i)} {v : ∀ i, C(Θ i × Z,Set.Icc L H)}
abbrev PolicyMenus (Z : Type*) (L H : ℝ) (d : W → Cat → ℕ) := ∀ w, Z → CellMenu L H (ActiveSlots d w)
local notation "Menus" => PolicyMenus Z L H d

set_option autoImplicit false
def policyPosterior (P : CellPolicy (L:=L) (H:=H) d S G Gd task v) (w : W) : Kernel Z (ActiveSlots d w → I) := by
  letI := P.markovM
  letI := P.markovK
  exact actualCellPosterior d w (P.M w) (P.K w)

instance (P : CellPolicy (L:=L) (H:=H) d S G Gd task v) (w : W) : IsMarkovKernel (policyPosterior d P w) := by
  letI := P.markovM
  letI := P.markovK
  unfold policyPosterior
  infer_instance

def policyPayoff (P : CellPolicy (L:=L) (H:=H) d S G Gd task v) (base : ∀ i, C(Θ i × Z,ℝ)) (m : Menus) : ℝ :=
  (∑ i, ∫ t, base i t ∂(populationSorting d P.ν i : Measure (Θ i × Z))) +
    ∫ z, ∑ w, (P.D z {w}).toReal * ∫ x, (m w z).utility x ∂(policyPosterior d P w z)
      ∂(G : Measure Z)

def policySolution (P : CellPolicy (L:=L) (H:=H) d S G Gd task v) (m : Menus) : Prop :=
  (∀ w, Measurable (fun p : Z × (ActiveSlots d w → I) => (m w p.1).utility p.2)) ∧
    ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (P.D z {w}).toReal →
      (m w z).optimal (cellKernelLaw d w (policyPosterior d P w) z)

theorem policy_solution_exists (hLH : L ≤ H) (P : CellPolicy (L:=L) (H:=H) d S G Gd task v) :
    ∃ m : Menus, policySolution d P m := by
  classical
  have h (w : W) := measurable_cell_seller hLH (policyPosterior d P w)
  choose m hm hq hp hu using h
  exact ⟨m,hu,Eventually.of_forall fun z w _ => hm w z⟩

theorem policy_upper_fixed (hLH : L ≤ H) (P : CellPolicy (L:=L) (H:=H) d S G Gd task v)
    (base : ∀ i, C(Θ i × Z,ℝ)) (m : Menus) (hm : policySolution d P m)
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)]
    (hF : SortPrior d v (populationWorkload d P.ν) (populationSorting d P.ν) F) :
    policyPayoff d P base m ≤ SortValue d base (populationWorkload d P.ν) (populationSorting d P.ν) F := by
  letI := P.markovD
  letI := P.markovM
  letI := P.markovK
  exact population_policy_upper d hLH P.ν G P.office P.D P.workload P.shares v base
    P.M P.K P.values F hF m hm.1 hm.2

/-- Any conserving actual population with standard Borel signal space is
represented by such a policy; the conditioning and lottery are derived. -/
theorem policy_from_population [StandardBorelSpace S] [Nonempty S] (hLH : L ≤ H)
    (ν : ∀ w, FM (CharCell Z S Θ d w))
    (ho : (∑ w, populationWorkload d ν w) = G)
    (hmask : ∀ w, (populationWorkload d ν w : Measure Z) ≤ (Gd w : Measure Z))
    (ht : ∀ i, (populationSorting d ν i).map Prod.fst = task i) :
    ∃ P : CellPolicy (L:=L) (H:=H) d S G Gd task v, P.ν = ν := by
  classical
  obtain ⟨D,hD,hDr,hshares⟩ := workloadLottery_from_measures G (populationWorkload d ν) ho
  have he (w : W) := actual_cell_laws hLH
    (populationValueLaw d ν (fun i => v i) w : Measure ((Z × S) × (ActiveSlots d w → I)))
    (populationWorkload d ν w : Measure Z)
    (populationValueLaw_office d ν (fun i => v i) (fun i => (v i).continuous.measurable) w)
  choose M hM K hK hval using he
  exact ⟨⟨ν,ho,hmask,ht,D,hD,hDr,hshares,M,hM,K,hK,fun w => (hval w).2.1⟩,rfl⟩

local notation "Labels" => (UnitAddCircle × UnitAddCircle)

/-- Per-seed exact characteristic conservation, with the same workload
and portfolio law for each fixed office label. The extra copy label in
the paper is not part of this measure-level representation. -/
def policyExactPopulation (P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v) : Prop :=
  ∃ Q : Kernel Z (RankVectors Θ d), ∃ hQ : IsMarkovKernel Q,
    ∃ a : Z × Labels × Labels → W × RankVectors Θ d, Measurable a ∧
      (∀ z labels seeds, a (z,labels,seeds) =
        a (z,(labels.1+seeds.1,labels.2+seeds.2),(0,0))) ∧
      (∀ z labels, populationLabelLaw.map (fun seeds => a (z,labels,seeds)) =
        (P.D ⊗ₖ Q.comap Prod.fst measurable_fst) z) ∧
      ∀ seeds w, (((G : Measure Z).prod populationLabelLaw).restrict
        {p | (a (p.1,p.2,seeds)).1 = w}).map
          (fun p => ((p.1,((a (p.1,p.2,seeds)).2 w).1),((a (p.1,p.2,seeds)).2 w).2)) =
        (P.ν w : Measure (CharCell Z ℝ Θ d w))

/-- Fixed-sorting lower construction, with an exact optimizing supplier
response for every shift and the identical payoff for all responses at
positive shifts. The policy's actual characteristic population, workload
and posterior kernels are part of the witness. -/
theorem policy_rank_attainment_with_prices [StandardBorelSpace W] (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) (hf : SortFeasible d G Gd task l γ)
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)] (hF : SortPrior d v l γ F)
    (base : ∀ i, C(Θ i × Z,ℝ)) :
    ∃ P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v,
      populationWorkload d P.ν = l ∧ populationSorting d P.ν = γ ∧
      policyExactPopulation d P ∧
      (∃ a : Cat → Z → ℝ, (∀ i, Measurable (a i)) ∧
        ∃ m : Menus, (∀ w z, m w z = cellPostedMenu (fun j : ActiveSlots d w => a j.1 z)) ∧
        policySolution d P m ∧
        policyPayoff d P base m =
          (∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) +
          (1-e.1)*(∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z))) ∧
      (0 < e.1 → ∀ m : Menus, policySolution d P m →
        policyPayoff d P base m =
          (∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) +
          (1-e.1)*(∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z))) := by
  classical
  have hLH := hL.trans hH
  obtain ⟨C,hC,s,hsm,hs,hF',J,hJ,hl,hγ,hmean⟩ := feasible_sort_rank_cells d hL hH e G Gd task l γ v hf
  letI := hC
  letI := hJ
  let F' : Cat → Kernel Z I := fun i => characteristicValueKernel (C i) (v i)
  letI (i : Cat) : IsMarkovKernel (F' i) := by unfold F'; infer_instance
  have hval : (∑ i, ∫ z, scalarValue (rowLaw (F' i) z) ∂(loadMeasure d l i : Measure Z)) =
      ∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z) := by
    apply Finset.sum_congr rfl
    intro i _
    have he := Kernel.ae_eq_of_compProd_eq ((hF' i).trans (hF i).symm)
    apply integral_congr_ae
    filter_upwards [he] with z hz
    have hp : rowLaw (F' i) z = rowLaw (F i) z := ProbabilityMeasure.toMeasure_injective hz
    rw [hp]
  obtain ⟨D,hD,hDr,hshares⟩ := workloadLottery_from_measures G l hf.1
  letI := hD
  let P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v := {
    ν := rankCellPopulation d l J
    office := by rw [hl]; exact hf.1
    mask := by rw [hl]; exact hf.2.1
    tasks := by rw [hγ]; exact hf.2.2.1
    D := D
    markovD := hD
    workload := by rw [hl]; exact hDr
    shares := by rw [hl]; exact hshares
    M := fun _ => Kernel.const Z uniformUnit
    markovM := fun _ => inferInstance
    K := fun w => rankCellValueKernel d w v (J w)
    markovK := fun _ => inferInstance
    values := by
      intro w
      rw [hl,Measure.compProd_const,rankCellValueLaw_of_kernel] }
  refine ⟨P,hl,hγ,?_,?_,?_⟩
  · obtain ⟨Q,hQ,hproj,a,ha,hshift,hlaw,hex⟩ := dependent_exact_population_shift d (G : Measure Z) l D hDr J
    exact ⟨Q,hQ,a,ha,hshift,hlaw,hex⟩
  · let m : Menus := fun w z => sortingFloorMenu hL hH e d (fun i => s i z) w
    have hh := actual_rank_floor d hL hH e G l D hDr v s hsm J hmean F' hs
      (∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z)))
    let a : Cat → Z → ℝ := fun i z => shiftedFloor hL hH e (s i z)
    have ha (i : Cat) : Measurable (a i) := by
      unfold a shiftedFloor
      exact (measurable_const.mul (shapeFloor_continuous.measurable.comp (hsm i))).add
        (measurable_const.mul ((shapeMean_continuous hL hH).measurable.comp (hsm i)))
    refine ⟨a,ha,m,fun w z => rfl,⟨hh.1,hh.2.1⟩,?_⟩
    unfold policyPayoff
    change (∑ i, ∫ t, base i t ∂(populationSorting d (rankCellPopulation d l J) i : Measure (Θ i × Z))) + _ = _
    rw [hγ]
    rw [← hval,← rank_weighted_value d hLH G l hf.1 D hshares F']
    exact hh.2.2
  · intro he m hm
    have hh := actual_rank_guarantee d hL hH e he G l D hDr v s J hmean F' hs m
      (∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) hm.2
    unfold policyPayoff
    change (∑ i, ∫ t, base i t ∂(populationSorting d (rankCellPopulation d l J) i : Measure (Θ i × Z))) + _ = _
    rw [hγ]
    rw [← hval,← rank_weighted_value d hLH G l hf.1 D hshares F']
    exact hh

theorem policy_rank_attainment [StandardBorelSpace W] (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) (hf : SortFeasible d G Gd task l γ)
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)] (hF : SortPrior d v l γ F)
    (base : ∀ i, C(Θ i × Z,ℝ)) :
    ∃ P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v,
      populationWorkload d P.ν = l ∧ populationSorting d P.ν = γ ∧
      policyExactPopulation d P ∧
      (∃ m : Menus, policySolution d P m ∧
        policyPayoff d P base m =
          (∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) +
          (1-e.1)*(∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z))) ∧
      (0 < e.1 → ∀ m : Menus, policySolution d P m →
        policyPayoff d P base m =
          (∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) +
          (1-e.1)*(∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z))) := by
  obtain ⟨P,hl,hγ,hpop,⟨a,ha,m,hm,hs,hpay⟩,hguar⟩ :=
    policy_rank_attainment_with_prices d hL hH e l γ hf F hF base
  exact ⟨P,hl,hγ,hpop,⟨m,hs,hpay⟩,hguar⟩

  /-- Proposition 1 for the same characteristic sorting as the decentralized
policy model. Transfer of a single aggregate supply bundle leaves
headquarters the base payoff for every optimal central contract. -/
theorem proposition1_central_purchasing
    (γ : ∀ i, FM (Θ i × Z)) (v : ∀ i, C(Θ i × Z,I))
    (base : ∀ i, C(Θ i × Z,ℝ)) :
    ∃ c : CentralContract (fun i => (γ i : Measure (Θ i × Z))) (fun i t => (v i t).1),
      c.q = centralEfficient (fun i t => (v i t).1) ∧
      c.payment = (∑ i, ∫ t, max (v i t).1 0 ∂(γ i : Measure (Θ i × Z))) ∧
      (∀ c' : CentralContract (fun i => (γ i : Measure (Θ i × Z))) (fun i t => (v i t).1),
        c'.payment ≤ c.payment) ∧
      ((∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) + c.utility =
        ∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) ∧
      ∀ c' : CentralContract (fun i => (γ i : Measure (Θ i × Z))) (fun i t => (v i t).1),
        (∀ c'' : CentralContract (fun i => (γ i : Measure (Θ i × Z))) (fun i t => (v i t).1),
          c''.payment ≤ c'.payment) →
        (∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z))) + c'.utility =
          ∑ i, ∫ t, base i t ∂(γ i : Measure (Θ i × Z)) := by
  have hcont (i : Cat) : Continuous (fun t => (v i t).1) :=
    continuous_subtype_val.comp (v i).continuous
  obtain ⟨c,hq,hp,hmax,hu,hall⟩ := central_purchasing
    (fun i => (γ i : Measure (Θ i × Z))) (fun i t => (v i t).1)
    (fun i => (hcont i).measurable) (fun i =>
      (hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact ⟨c,hq,hp,hmax,by rw [hu,add_zero],fun c' h => by rw [(hall c' h).2,add_zero]⟩

/-- Revised Proposition 2: for every feasible sorting, one measurable
category-by-public-type price schedule, independent of the workload and
private signal, supports an optimal SP response attaining the sorting value. -/
theorem proposition2_separate_purchasing [StandardBorelSpace W] (hL : L ≤ 0) (hH : 0 ≤ H)
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) (hf : SortFeasible d G Gd task l γ)
    (F : Cat → Kernel Z I) [∀ i, IsMarkovKernel (F i)] (hF : SortPrior d v l γ F)
    (base : ∀ i, C(Θ i × Z,ℝ)) :
    ∃ P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v,
      populationWorkload d P.ν = l ∧ populationSorting d P.ν = γ ∧
      policyExactPopulation d P ∧
      ∃ a : Cat → Z → ℝ, (∀ i, Measurable (a i)) ∧
      ∃ m : Menus, (∀ w z, m w z = cellPostedMenu (fun j : ActiveSlots d w => a j.1 z)) ∧
        policySolution d P m ∧ policyPayoff d P base m = SortValue d base l γ F := by
  obtain ⟨P,hl,hγ,hpop,⟨a,ha,m,hm,hs,hpay⟩,_⟩ :=
    policy_rank_attainment_with_prices d hL hH ⟨0,by simp⟩ l γ hf F hF base
  refine ⟨P,hl,hγ,hpop,a,ha,m,hm,hs,?_⟩
  rw [hpay]
  unfold SortValue
  simp [Finset.sum_add_distrib]

/-- Equation (8) and Theorem 1(i)--(iii) at the level of exact
characteristic-population policies. Every standard-Borel signal space
is covered by the upper bound; a real-rank signal suffices for the
attaining and guaranteed-value constructions. -/
theorem population_firm_optimum [StandardBorelSpace W] (hL : L ≤ 0) (hH : 0 ≤ H)
    (l : W → FM Z) (γ : ∀ i, FM (Θ i × Z)) (hf : SortFeasible d G Gd task l γ)
    (base : ∀ i, C(Θ i × Z,ℝ)) :
    ∃ (l' : W → FM Z) (γ' : ∀ i, FM (Θ i × Z)) (F : Cat → Kernel Z I)
      (hF : ∀ i, IsMarkovKernel (F i)),
      letI := hF
      SortFeasible d G Gd task l' γ' ∧ SortPrior d v l' γ' F ∧
      (∀ (l'' : W → FM Z) (γ'' : ∀ i, FM (Θ i × Z)) (F' : Cat → Kernel Z I)
        (hF' : ∀ i, IsMarkovKernel (F' i)), SortFeasible d G Gd task l'' γ'' →
        SortPrior d v l'' γ'' F' →
        (letI := hF'; SortValue d base l'' γ'' F') ≤ SortValue d base l' γ' F) ∧
      (∀ (P : CellPolicy (L:=L) (H:=H) d S G Gd task v) (m : Menus),
        policySolution d P m → policyPayoff d P base m ≤ SortValue d base l' γ' F) ∧
      (∃ (P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v) (m : Menus),
        policyExactPopulation d P ∧ policySolution d P m ∧ policyPayoff d P base m = SortValue d base l' γ' F) ∧
      (∀ δ : ℝ, 0 < δ → ∃ P : CellPolicy (L:=L) (H:=H) d ℝ G Gd task v,
        policyExactPopulation d P ∧ (∃ m : Menus, policySolution d P m) ∧
        ∀ m : Menus, policySolution d P m →
          SortValue d base l' γ' F - δ < policyPayoff d P base m) := by
  classical
  have hLH := hL.trans hH
  let cap : ℝ≥0 := ⟨max H 0,le_max_right _ _⟩
  obtain ⟨l',γ',F,hF,hfeas,hprior,hmax⟩ :=
    sorting_exists_max d G Gd task v cap base hLH hH (by rfl) l γ hf
  letI := hF
  let B := ∑ i, ∫ t, base i t ∂(γ' i : Measure (Θ i × Z))
  let R := ∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l' i : Measure Z)
  have hval : SortValue d base l' γ' F = B+R := by
    unfold SortValue B R
    exact Finset.sum_add_distrib
  refine ⟨l',γ',F,hF,hfeas,hprior,hmax,?_,?_,?_⟩
  · intro P m hm
    have hpf := population_sort_feasible d P.ν G Gd task P.office P.mask P.tasks
    obtain ⟨F',hF',hp'⟩ := sortPrior_exists d G Gd task v hLH
      (populationWorkload d P.ν) (populationSorting d P.ν) hpf
    letI := hF'
    exact (policy_upper_fixed d hLH P base m hm F' hp').trans
      (hmax _ _ F' hF' hpf hp')
  · obtain ⟨P,_,_,hPop,⟨m,hm,heq⟩,_⟩ :=
      policy_rank_attainment d hL hH ⟨0,by simp⟩ l' γ' hfeas F hprior base
    refine ⟨P,m,hPop,hm,?_⟩
    rw [hval]
    simpa [B,R] using heq
  · intro δ hδ
    obtain ⟨e,he,_,hε⟩ := sorting_perturbation_limit B R δ hδ
    obtain ⟨P,_,_,hPop,⟨m,hm,_⟩,hall⟩ :=
      policy_rank_attainment d hL hH e l' γ' hfeas F hprior base
    refine ⟨P,hPop,⟨m,hm⟩,fun m' hm' => ?_⟩
    rw [hval,hall he m' hm']
    exact hε

end
end ResearchNotes.CountervailingPower
