import ResearchNotes.PopulationSorting
import ResearchNotes.ShiftedShape

/-! Realization of heterogeneous category slots without padding by a
common characteristic space. Sampling with one auxiliary uniform is
sufficient to couple an arbitrary finite family of kernels. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι]
variable {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]

theorem dependent_slot_kernel (K : ∀ i, Kernel Ω (T i)) [∀ i, IsMarkovKernel (K i)] :
    ∃ J : Kernel Ω (∀ i, T i), IsMarkovKernel J ∧
      ∀ i, J.map (fun t => t i) = K i := by
  classical
  have hex (i : ι) := standardBorel_kernel_sampler (K i)
  choose f hf hrow using hex
  let g : Ω × ℝ → (∀ i, T i) := fun p i => f i p
  have hg : Measurable g := measurable_pi_lambda _ hf
  let J := ((Kernel.id : Kernel Ω Ω) ×ₖ Kernel.const Ω uniformUnit).map g
  refine ⟨J,Kernel.IsMarkovKernel.map _ hg,?_⟩
  intro i
  ext a B hB
  have ha : Measurable (Prod.mk a : ℝ → Ω × ℝ) := measurable_const.prodMk measurable_id
  have hj : J a = (uniformUnit.map (fun h => g (a,h))) := by
    unfold J
    rw [Kernel.map_apply _ hg,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
      Measure.dirac_prod,Measure.map_map hg ha]
    rfl
  have hga : Measurable (fun h : ℝ => g (a,h)) := hg.comp ha
  rw [Kernel.map_apply' _ (measurable_pi_apply i) _ hB,hj,
    Measure.map_apply hga ((measurable_pi_apply i) hB)]
  have hm : Measurable (fun h => f i (a,h)) := (hf i).comp ha
  change uniformUnit ((fun h => f i (a,h)) ⁻¹' B) = K i a B
  rw [← Measure.map_apply hm hB,hrow i a]

variable {Z U : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] [Nonempty Z] [MetricSpace U] [CompactSpace U] [MeasurableSpace U]
  [BorelSpace U] [Nonempty U] {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)
local notation "E" => Set.Icc (0 : ℝ) 1

/-- Remove repeated office tags from the conditional task kernel, using the
actual almost-sure tag identity. The joint category/type marginal remains
exact, and the mean evaluates value using the actual office type. -/
theorem untag_task_kernel (l : Measure Z) [IsFiniteMeasure l]
    (C : Kernel Z U) [IsMarkovKernel C] (K : Kernel (Z × ℝ) (Z × U)) [IsMarkovKernel K]
    (hKlaw : K ∘ₘ (l.prod uniformUnit) = l ⊗ₘ C)
    (hKtag : ∀ᵐ u ∂(l.prod uniformUnit), (K u).map Prod.fst = Measure.dirac u.1)
    (v : C(U × Z,I)) (r : Z × ℝ → I)
    (hmean : ∀ᵐ u ∂(l.prod uniformUnit), (∫ t, (v (t.2,t.1)).1 ∂K u) = (r u).1) :
    ∃ J : Kernel (Z × ℝ) U, IsMarkovKernel J ∧
      ((l.prod uniformUnit) ⊗ₘ J).map (fun p => (p.1.1,p.2)) = l ⊗ₘ C ∧
      ∀ᵐ u ∂(l.prod uniformUnit), (∫ t, (v (t,u.1)).1 ∂J u) = (r u).1 := by
  let J := K.map Prod.snd
  have hJ : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ measurable_snd
  have htag : ∀ᵐ u ∂(l.prod uniformUnit), ∀ᵐ t ∂K u, t.1 = u.1 := by
    filter_upwards [hKtag] with u hu
    have h : ∀ᵐ z ∂(Measure.dirac u.1), z = u.1 := by simp
    rw [← hu] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  refine ⟨J,hJ,?_,?_⟩
  · have hAE : (fun p : (Z × ℝ) × (Z × U) => (p.1.1,p.2.2)) =ᵐ[(l.prod uniformUnit) ⊗ₘ K] Prod.snd := by
      apply Measure.ae_compProd_of_ae_ae
      · exact measurableSet_eq_fun (measurable_fst.fst.prodMk measurable_snd.snd) measurable_snd
      · filter_upwards [htag] with u hu
        filter_upwards [hu] with t ht
        exact Prod.ext ht.symm rfl
    rw [show J = K.map Prod.snd from rfl,Measure.compProd_map measurable_snd,
      Measure.map_map (measurable_fst.fst.prodMk measurable_snd)
        (measurable_id.prodMap measurable_snd)]
    change ((l.prod uniformUnit) ⊗ₘ K).map (fun p => (p.1.1,p.2.2)) = _
    rw [Measure.map_congr hAE,← Measure.snd,Measure.snd_compProd,hKlaw]
  · filter_upwards [htag,hmean] with u ht hm
    have hc : Continuous (fun t : U => (v (t,u.1)).1) :=
      continuous_subtype_val.comp ((v.continuous).comp (continuous_id.prodMk continuous_const))
    rw [show J u = (K u).map Prod.snd from Kernel.map_apply _ measurable_snd _,
      integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable,← hm]
    apply integral_congr_ae
    filter_upwards [ht] with t h
    simp [h]

/-- A shifted rank can be implemented in each heterogeneous category
slot, with the exact tagged characteristic marginal prescribed by the
sorting and the posterior computed from the actual conditional law. -/
theorem shifted_characteristic_slot (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (l : Measure Z) [IsFiniteMeasure l] (C : Kernel Z U) [IsMarkovKernel C]
    (v : C(U × Z,I)) (s : Z → Shape) (hs : Measurable s)
    (hcx : ∀ z, ScalarConvexOrder (shiftedLaw hL hH e (s z))
      (rowLaw (characteristicValueKernel C v) z)) :
    ∃ J : Kernel (Z × ℝ) U, IsMarkovKernel J ∧
      ((l.prod uniformUnit) ⊗ₘ J).map (fun p => (p.1.1,p.2)) = l ⊗ₘ C ∧
      ∀ᵐ u ∂(l.prod uniformUnit), (∫ t, (v (t,u.1)).1 ∂J u) =
        (shiftedRank hL hH e (s u.1) u.2).1 := by
  let F := characteristicValueKernel C v
  let Q := shiftedRankKernel hL hH e s
  letI : IsMarkovKernel Q := shiftedRankKernel_markov hL hH e s hs
  let f : Z × U → Z × I := fun p => (p.1,v (p.2,p.1))
  have hf : Measurable f := measurable_fst.prodMk (v.continuous.comp continuous_swap).measurable
  let tau := l ⊗ₘ C
  have hτ : tau.map f = l ⊗ₘ F := by
    ext B hB
    rw [Measure.map_apply hf hB,Measure.compProd_apply (hf hB),Measure.compProd_apply hB]
    apply lintegral_congr
    intro z
    have hm : Measurable (fun t : U => v (t,z)) :=
      (v.continuous.comp (continuous_id.prodMk continuous_const)).measurable
    rw [show F z = (C z).map (fun t => v (t,z)) from characteristicValue_row C v z,
      Measure.map_apply hm (measurable_prodMk_left hB)]
    rfl
  have hQ : ∀ᵐ z ∂l, ScalarConvexOrder (rowLaw Q z) (rowLaw F z) := by
    apply Eventually.of_forall
    intro z
    have heq : rowLaw Q z = shiftedLaw hL hH e (s z) :=
      ProbabilityMeasure.toMeasure_injective (shiftedRankKernel_row hL hH e s hs z)
    rw [heq]
    exact hcx z
  obtain ⟨K,hK,hKlaw,htag,hmean⟩ := finite_conditional_task_slot (hL.trans hH)
    l Q F hQ (l.prod uniformUnit) (taggedShiftedRank hL hH e s)
    (taggedShiftedRank_measurable hL hH e s hs) (finite_taggedShiftedRank_law hL hH e l s hs)
    tau f hf hτ
  letI := hK
  exact untag_task_kernel l C K hKlaw htag v _ hmean

end
end ResearchNotes.CountervailingPower
