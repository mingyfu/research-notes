import ResearchNotes.SortingDensity
import Mathlib.Probability.Kernel.CompProdEqIff

/-! From equality of tagged population measures to the conditional prior
mixture in the integrated SP bound. No pointwise prior mixture is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z T J : Type*} [MeasurableSpace Z] [MeasurableSpace T] [Fintype J]

def weightedRows (β : J → Z → ℝ≥0∞) (hβ : ∀ j, Measurable (β j))
    (K : J → Kernel Z T) : Kernel Z T where
  toFun z := ∑ j, β j z • K j z
  measurable' := by
    rw [Measure.measurable_measure]
    intro B hB
    simp_rw [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ fun j _ => (hβ j).mul ((K j).measurable_coe hB)

theorem weightedRows_finite (β : J → Z → ℝ≥0∞) (hβ : ∀ j, Measurable (β j))
    (K : J → Kernel Z T) [∀ j, IsMarkovKernel (K j)]
    (b : ℝ≥0∞) (hb : b < ∞) (hbound : ∀ j z, β j z ≤ b) :
    IsFiniteKernel (weightedRows β hβ K) := by
  refine ⟨⟨(Fintype.card J : ℝ≥0∞)*b, ENNReal.mul_lt_top (by simp) hb, ?_⟩⟩
  intro z
  change (∑ j, β j z • K j z) univ ≤ _
  simp_rw [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  calc
    ∑ j, β j z ≤ ∑ _ : J, b := Finset.sum_le_sum (fun j _ => hbound j z)
    _ = _ := by simp [nsmul_eq_mul]

theorem weightedRows_compProd (μ : Measure Z) [IsFiniteMeasure μ]
    (β : J → Z → ℝ≥0∞) (hβ : ∀ j, Measurable (β j))
    (K : J → Kernel Z T) [∀ j, IsMarkovKernel (K j)]
    (b : ℝ≥0∞) (hb : b < ∞) (hbound : ∀ j z, β j z ≤ b) :
    μ ⊗ₘ weightedRows β hβ K = ∑ j, (μ.withDensity (β j)) ⊗ₘ K j := by
  letI := weightedRows_finite β hβ K b hb hbound
  letI (j : J) : IsFiniteMeasure (μ.withDensity (β j)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lt_of_le_of_lt (lintegral_mono (g := fun _ => b) (hbound j))
    simpa using ENNReal.mul_lt_top hb (measure_lt_top μ univ)
  ext B hB
  rw [Measure.compProd_apply hB,Measure.finset_sum_apply]
  simp_rw [Measure.compProd_apply hB,lintegral_withDensity_eq_lintegral_mul _ (hβ _)
    (Kernel.measurable_kernel_prodMk_left (κ := K _) hB)]
  change (∫⁻ z, (∑ j, β j z • K j z) (Prod.mk z ⁻¹' B) ∂μ) = _
  simp_rw [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  rw [lintegral_finset_sum _ (fun j _ => (hβ j).mul
    (Kernel.measurable_kernel_prodMk_left (κ := K j) hB))]
  rfl

/-- Weighted rows are identified almost everywhere by their tagged
population law, including types with zero total weight. -/
theorem weighted_tagged_rows_ae [MeasurableSpace.CountableOrCountablyGenerated Z T]
    (μ : Measure Z) [IsFiniteMeasure μ]
    (β : J → Z → ℝ≥0∞) (hβ : ∀ j, Measurable (β j))
    (K : J → Kernel Z T) [∀ j, IsMarkovKernel (K j)]
    (F : Kernel Z T) [IsMarkovKernel F]
    (b : ℝ≥0∞) (hb : b < ∞) (hbound : ∀ j z, β j z ≤ b)
    (he : (∑ j, (μ.withDensity (β j)) ⊗ₘ K j) =
      (μ.withDensity (fun z => ∑ j, β j z)) ⊗ₘ F) :
    ∀ᵐ z ∂μ, (∑ j, β j z • K j z) = (∑ j, β j z) • F z := by
  let η : Z → ℝ≥0∞ := fun z => ∑ j, β j z
  have hη : Measurable η := Finset.measurable_sum _ (fun j _ => hβ j)
  have hηb (z : Z) : η z ≤ (Fintype.card J : ℝ≥0∞)*b := by
    unfold η
    calc
      ∑ j, β j z ≤ ∑ _ : J, b := Finset.sum_le_sum (fun j _ => hbound j z)
      _ = _ := by simp [nsmul_eq_mul]
  let K' := weightedRows β hβ K
  let F' := F.withDensity (fun z (_ : T) => η z)
  have hme : Measurable (Function.uncurry (fun z (_ : T) => η z)) := hη.comp measurable_fst
  have hF' (z : Z) : F' z = η z • F z := by
    rw [show F' = F.withDensity (fun z (_ : T) => η z) from rfl,
      Kernel.withDensity_apply _ hme,withDensity_const]
  letI := weightedRows_finite β hβ K b hb hbound
  letI : IsFiniteKernel F' := Kernel.isFiniteKernel_withDensity_of_bounded F
    (ENNReal.mul_ne_top (by simp) hb.ne) (fun z _ => hηb z)
  have hcomp : μ ⊗ₘ K' = μ ⊗ₘ F' := by
    rw [show μ ⊗ₘ K' = ∑ j, (μ.withDensity (β j)) ⊗ₘ K j from
      weightedRows_compProd μ β hβ K b hb hbound,he]
    ext B hB
    rw [Measure.compProd_apply hB,Measure.compProd_apply hB,
      lintegral_withDensity_eq_lintegral_mul _ hη (Kernel.measurable_kernel_prodMk_left (κ := F) hB)]
    apply lintegral_congr
    intro z
    rw [hF',Measure.smul_apply,smul_eq_mul]
    rfl
  filter_upwards [Kernel.ae_eq_of_compProd_eq hcomp] with z hz
  change (∑ j, β j z • K j z) = _
  exact hz.trans (hF' z)

end
end ResearchNotes.CountervailingPower

namespace ResearchNotes.CountervailingPower
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
variable {Z W Cat : Type*} [MeasurableSpace Z] [Fintype W] [Fintype Cat]
  [MeasurableSpace W] [MeasurableSingletonClass W]
variable {L H : ℝ}
local notation "I" => Icc L H
local notation "FM" => FiniteMeasure

def cellKernelLaw (d : W → Cat → ℕ) (w : W)
    (P : Kernel Z (ActiveSlots d w → Set.Icc L H)) [IsMarkovKernel P] (z : Z) :
    ProbabilityMeasure (ActiveSlots d w → Set.Icc L H) :=
  ⟨P z,inferInstance⟩

theorem workloadLottery_category_density (d : W → Cat → ℕ) (G : FM Z)
    (l : W → FM Z) (hl : (∑ w, l w) = G)
    (D : Kernel Z W)
    (hD : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G l w z) (i : Cat) :
    (G : Measure Z).withDensity (fun z => ∑ j : (Σ w : W, Fin (d w i)), D z {j.1}) =
      (loadMeasure d l i : Measure Z) := by
  rw [loadMeasure_density d G l hl i]
  apply withDensity_congr_ae
  filter_upwards [hD] with z hz
  change (∑ j : (Σ w : W, Fin (d w i)), D z {j.1}) = meanLoadDensity d G l i z
  simp only [Fintype.sum_sigma,meanLoadDensity,hz,Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul]

/-- The exact tagged category law of actual cell prior kernels implies the
prior-mixture equality required by integrated_SP_upper. The hypothesis is a
population-measure equality, not a conditional equality chosen at each type. -/
theorem sorting_cell_prior_mixture (d : W → Cat → ℕ) (G : FM Z)
    (l : W → FM Z) (hl : (∑ w, l w) = G)
    (D : Kernel Z W) [IsMarkovKernel D]
    (hDr : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (l w : Measure Z))
    (hD : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G l w z)
    (P : ∀ w, Kernel Z (ActiveSlots d w → Set.Icc L H)) [∀ w, IsMarkovKernel (P w)]
    (F : Cat → Kernel Z (Set.Icc L H)) [∀ i, IsMarkovKernel (F i)]
    (htag : ∀ i, (∑ j : (Σ w : W, Fin (d w i)), (l j.1 : Measure Z) ⊗ₘ
        (P j.1).map (fun x => x ⟨i,j.2⟩)) = (loadMeasure d l i : Measure Z) ⊗ₘ F i) :
    ∀ᵐ z ∂(G : Measure Z), ∀ i,
      (∑ j : (Σ w : W, Fin (d w i)), ENNReal.ofReal ((D z {j.1}).toReal) •
        (cellMarginal (cellKernelLaw (L := L) (H := H) d j.1 (P j.1) z) ⟨i,j.2⟩ : Measure I)) =
      ENNReal.ofReal (meanLoad d (fun w => (D z {w}).toReal) i) • (F i z) := by
  classical
  apply ae_all_iff.mpr
  intro i
  let J := Σ w : W, Fin (d w i)
  let β : J → Z → ℝ≥0∞ := fun j z => D z {j.1}
  have hβ (j : J) : Measurable (β j) := D.measurable_coe (measurableSet_singleton _)
  let K : J → Kernel Z I := fun j => (P j.1).map (fun x => x ⟨i,j.2⟩)
  letI (j : J) : IsMarkovKernel (K j) := Kernel.IsMarkovKernel.map _ (measurable_pi_apply _)
  have hβb (j : J) (z : Z) : β j z ≤ 1 := by
    simpa only [measure_univ] using
      (measure_mono (subset_univ ({j.1} : Set W)) (μ := D z))
  have htag' : (∑ j : J, (G : Measure Z).withDensity (β j) ⊗ₘ K j) =
      ((G : Measure Z).withDensity (fun z => ∑ j : J, β j z)) ⊗ₘ F i := by
    change (∑ j : J, (G : Measure Z).withDensity (fun z => D z {j.1}) ⊗ₘ K j) = _
    simp_rw [hDr]
    rw [show (G : Measure Z).withDensity (fun z => ∑ j : J, β j z) = (loadMeasure d l i : Measure Z) from
      workloadLottery_category_density d G l hl D hD i]
    exact htag i
  filter_upwards [weighted_tagged_rows_ae (G : Measure Z) β hβ K (F i) 1 ENNReal.one_lt_top hβb htag'] with z hz
  have hc (w : W) : ENNReal.ofReal ((D z {w}).toReal) = D z {w} :=
    ENNReal.ofReal_toReal (measure_ne_top (D z) _)
  have hk (j : J) : (cellMarginal (cellKernelLaw (L := L) (H := H) d j.1 (P j.1) z) ⟨i,j.2⟩ : Measure I) = K j z := by
    rw [cellMarginal,ProbabilityMeasure.toMeasure_map]
    exact (Kernel.map_apply _ (measurable_pi_apply _) z).symm
  have hsum : ENNReal.ofReal (meanLoad d (fun w => (D z {w}).toReal) i) = ∑ j : J, β j z := by
    rw [← category_weight_sum d _ i,ENNReal.ofReal_sum_of_nonneg (fun j _ => ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro j _
    exact hc j.1
  simp_rw [hc,hk,hsum]
  exact hz

/-- Upper bound for actual SP menus, now with a tagged population law
instead of rowwise prior-mixture and right-hand integrability assumptions. -/
theorem sorting_integrated_SP_tagged (hLH : L ≤ H) (d : W → Cat → ℕ) (G : FM Z)
    (l : W → FM Z) (hl : (∑ w, l w) = G)
    (D : Kernel Z W) [IsMarkovKernel D]
    (hDr : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (l w : Measure Z))
    (hD : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G l w z)
    (P Q : ∀ w, Kernel Z (ActiveSlots d w → Set.Icc L H))
    [∀ w, IsMarkovKernel (P w)] [∀ w, IsMarkovKernel (Q w)]
    (F : Cat → Kernel Z (Set.Icc L H)) [∀ i, IsMarkovKernel (F i)]
    (m : ∀ w, Z → CellMenu L H (ActiveSlots d w)) (B : ℝ)
    (htag : ∀ i, (∑ j : (Σ w : W, Fin (d w i)), (l j.1 : Measure Z) ⊗ₘ
        (P j.1).map (fun x => x ⟨i,j.2⟩)) = (loadMeasure d l i : Measure Z) ⊗ₘ F i)
    (hMPC : ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      JointConvexOrder (cellKernelLaw (L := L) (H := H) d w (Q w) z)
        (cellKernelLaw (L := L) (H := H) d w (P w) z))
    (hSP : ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      (m w z).optimal (cellKernelLaw (L := L) (H := H) d w (Q w) z))
    (hu : Integrable (fun z => ∑ w, (D z {w}).toReal *
      ∫ x, (m w z).utility x ∂(Q w z)) (G : Measure Z)) :
    B + (∫ z, ∑ w, (D z {w}).toReal * ∫ x, (m w z).utility x ∂(Q w z) ∂(G : Measure Z)) ≤
      B + ∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z) := by
  classical
  let α : Z → W → ℝ := fun z w => (D z {w}).toReal
  have hm (i : Cat) : Measurable (fun z => meanLoad d (α z) i) :=
    Finset.measurable_sum _ fun w _ => ((D.measurable_coe (measurableSet_singleton w)).ennreal_toReal).mul measurable_const
  have ha (z : Z) (w : W) : α z w ≤ 1 := by
    have hh : D z {w} ≤ 1 := by
      simpa only [measure_univ] using (measure_mono (subset_univ ({w} : Set W)) (μ := D z))
    simpa [α] using ENNReal.toReal_mono ENNReal.one_ne_top hh
  have hab (i : Cat) (z : Z) : ‖meanLoad d (α z) i‖ ≤ ∑ w, (d w i : ℝ) := by
    unfold meanLoad
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun w _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)))]
    exact Finset.sum_le_sum (fun w _ => by simpa using mul_le_mul_of_nonneg_right (ha z w) (Nat.cast_nonneg (d w i) : (0 : ℝ) ≤ _))
  have hi (i : Cat) : Integrable (fun z => meanLoad d (α z) i * scalarValue (rowLaw (F i) z)) (G : Measure Z) :=
    (finite_row_value_integrable hLH (G : Measure Z) (F i)).bdd_mul
      (hm i).aestronglyMeasurable (Eventually.of_forall (hab i))
  have hrow := sorting_cell_prior_mixture (L := L) (H := H) d G l hl D hDr hD P F htag
  have hh := integrated_SP_upper hLH (G : Measure Z) d α
    (fun w z => cellKernelLaw (L := L) (H := H) d w (P w) z)
    (fun w z => cellKernelLaw (L := L) (H := H) d w (Q w) z) m
    (fun z i => rowLaw (F i) z) B (by
      filter_upwards [hMPC,hSP,hrow] with z h1 h2 h3
      exact ⟨fun _ => ENNReal.toReal_nonneg,h1,h2,h3⟩) hu
    (integrable_finset_sum _ (fun i _ => hi i))
  rw [integral_finset_sum _ (fun i _ => hi i)] at hh
  have he (i : Cat) : (∫ z, meanLoad d (α z) i * scalarValue (rowLaw (F i) z) ∂(G : Measure Z)) =
      ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z) := by
    rw [loadMeasure_integral_mean d G l hl i]
    apply integral_congr_ae
    filter_upwards [hD] with z hz
    simp only [α,hz]
  simp_rw [he] at hh
  exact hh

end
end ResearchNotes.CountervailingPower
