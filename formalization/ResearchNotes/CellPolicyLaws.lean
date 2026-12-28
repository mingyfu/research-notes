import ResearchNotes.CellOptimalBounds
import ResearchNotes.JointMPC

/-! A finite public cell's actual joint signal/task distribution induces
both prior and posterior kernels, with joint MPC derived by conditioning. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z S X : Type*} [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace X]

def forgetSignalKernel (M : Kernel Z S) (K : Kernel (Z × S) X) : Kernel Z X :=
  (M ⊗ₖ K).map Prod.snd

instance forgetSignal_markov (M : Kernel Z S) [IsMarkovKernel M]
    (K : Kernel (Z × S) X) [IsMarkovKernel K] : IsMarkovKernel (forgetSignalKernel M K) :=
  Kernel.IsMarkovKernel.map _ measurable_snd

theorem forgetSignal_row (M : Kernel Z S) [IsMarkovKernel M]
    (K : Kernel (Z × S) X) [IsMarkovKernel K] (z : Z) :
    forgetSignalKernel M K z = (K.comap (Prod.mk z) (measurable_const.prodMk measurable_id)) ∘ₘ (M z) := by
  ext B hB
  rw [forgetSignalKernel,Kernel.map_apply' _ measurable_snd _ hB,
    Kernel.compProd_apply (measurable_snd hB),Measure.bind_apply hB (Kernel.aemeasurable _)]
  rfl

theorem forgetSignal_tagged (l : Measure Z) [IsFiniteMeasure l]
    (M : Kernel Z S) [IsMarkovKernel M] (K : Kernel (Z × S) X) [IsMarkovKernel K] :
    l ⊗ₘ forgetSignalKernel M K =
      ((l ⊗ₘ M) ⊗ₘ K).map (fun p => (p.1.1,p.2)) := by
  rw [forgetSignalKernel,Measure.compProd_map measurable_snd,← Measure.compProd_assoc,
    Measure.map_map (measurable_fst.fst.prodMk measurable_snd) (MeasurableEquiv.measurable _)]
  rfl

theorem forgetSignal_deterministic_row {r : Z × S → X} (hr : Measurable r)
    (M : Kernel Z S) [IsMarkovKernel M] (z : Z) :
    forgetSignalKernel M (Kernel.deterministic r hr) z = (M z).map (fun s => r (z,s)) := by
  have hrz : Measurable (fun s : S => r (z,s)) := hr.comp (measurable_const.prodMk measurable_id)
  ext B hB
  rw [forgetSignal_row M _ z, Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.map_apply hrz hB]
  simp only [Kernel.comap_apply,Kernel.deterministic_apply]
  simp_rw [Measure.dirac_apply' _ hB]
  change (∫⁻ s, B.indicator (fun _ => (1:ℝ≥0∞)) (r (z,s)) ∂M z) = _
  rw [show (fun s => B.indicator (fun _ => (1:ℝ≥0∞)) (r (z,s))) =
      ((r ∘ Prod.mk z) ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) from rfl]
  exact (lintegral_indicator_const (μ := M z) (hrz hB) 1).trans (one_mul _)

variable {L H : ℝ} {ι : Type*} [Fintype ι]
local notation "I" => Set.Icc L H
local notation "V" => (ι → I)

theorem cell_conditional_mean_mem (K : Kernel (Z × S) V) [IsMarkovKernel K]
    (y : Z × S) (i : ι) : (∫ x, (x i).1 ∂K y) ∈ I := by
  have hi : Integrable (fun x : V => (x i).1) (K y) :=
    (continuous_subtype_val.comp (continuous_apply i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · calc
      L = ∫ _ : V, L ∂K y := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi (fun x => (x i).2.1)
  · calc
      _ ≤ ∫ _ : V, H ∂K y := integral_mono hi (integrable_const _) (fun x => (x i).2.2)
      _ = H := by simp

def cellConditionalMean (K : Kernel (Z × S) V) [IsMarkovKernel K] (y : Z × S) : V :=
  fun i => ⟨∫ x, (x i).1 ∂K y,cell_conditional_mean_mem K y i⟩

theorem cellConditionalMean_measurable (K : Kernel (Z × S) V) [IsMarkovKernel K] :
    Measurable (cellConditionalMean K) := by
  apply measurable_pi_lambda
  intro i
  exact ((continuous_subtype_val.comp (continuous_apply i)).stronglyMeasurable.integral_kernel
    (κ := K)).measurable.subtype_mk

/-- Conditional mean posterior under an arbitrary full joint signal/portfolio
kernel: the prior and post laws are determined by the same joint distribution. -/
theorem actual_cell_MPC (M : Kernel Z S) [IsMarkovKernel M]
    (K : Kernel (Z × S) V) [IsMarkovKernel K] (z : Z) :
    JointConvexOrder
      (⟨forgetSignalKernel M (Kernel.deterministic (cellConditionalMean K)
        (cellConditionalMean_measurable K)) z,inferInstance⟩ : ProbabilityMeasure V)
      (⟨forgetSignalKernel M K z,inferInstance⟩ : ProbabilityMeasure V) := by
  let Kz := K.comap (Prod.mk z) (measurable_const.prodMk measurable_id)
  letI : IsMarkovKernel Kz := by unfold Kz; infer_instance
  have hr := (cellConditionalMean_measurable K).comp (measurable_const.prodMk measurable_id :
    Measurable (Prod.mk z : S → Z × S))
  have hh := joint_MPC_from_kernel (⟨M z,inferInstance⟩ : ProbabilityMeasure S) Kz
    (fun s => cellConditionalMean K (z,s)) hr (Eventually.of_forall fun _ _ => rfl)
  have hP : (⟨forgetSignalKernel M K z,inferInstance⟩ : ProbabilityMeasure V) =
      (⟨Kz ∘ₘ M z,inferInstance⟩ : ProbabilityMeasure V) :=
    ProbabilityMeasure.toMeasure_injective (forgetSignal_row M K z)
  have hQ : (⟨forgetSignalKernel M (Kernel.deterministic (cellConditionalMean K)
      (cellConditionalMean_measurable K)) z,inferInstance⟩ : ProbabilityMeasure V) =
      ProbabilityMeasure.map (⟨M z,inferInstance⟩ : ProbabilityMeasure S) hr.aemeasurable := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact forgetSignal_deterministic_row (cellConditionalMean_measurable K) M z
  rw [hQ,hP]
  exact hh

/-- Disintegrate the actual finite joint law, retaining both its signal and
portfolio marginals. This is valid also for a zero-mass public cell. -/
theorem actual_cell_laws [StandardBorelSpace S] [Nonempty S]
    (hLH : L ≤ H) (ν : Measure ((Z × S) × V)) [IsFiniteMeasure ν]
    (l : Measure Z) [IsFiniteMeasure l] (hl : ν.fst.fst = l) :
    ∃ M : Kernel Z S, ∃ hM : IsMarkovKernel M,
      ∃ K : Kernel (Z × S) V, ∃ hK : IsMarkovKernel K,
      l ⊗ₘ M = ν.fst ∧ (l ⊗ₘ M) ⊗ₘ K = ν ∧
      l ⊗ₘ forgetSignalKernel M K = ν.map (fun p => (p.1.1,p.2)) ∧
      l ⊗ₘ forgetSignalKernel M (@Kernel.deterministic _ _ _ _ (@cellConditionalMean Z S _ _ L H ι _ K hK)
        (@cellConditionalMean_measurable Z S _ _ L H ι _ K hK)) =
        (ν.fst).map (fun p => (p.1,@cellConditionalMean Z S _ _ L H ι _ K hK p)) := by
  letI : Nonempty V := ⟨fun _ => ⟨L,le_rfl,hLH⟩⟩
  let M := ν.fst.condKernel
  let K := ν.condKernel
  have hM : l ⊗ₘ M = ν.fst := by rw [← hl]; exact ν.fst.disintegrate M
  have hK : (l ⊗ₘ M) ⊗ₘ K = ν := by rw [hM]; exact ν.disintegrate K
  refine ⟨M,inferInstance,K,inferInstance,hM,hK,?_,?_⟩
  · rw [forgetSignal_tagged,hK]
  · have hf : Measurable (fun a : Z × S => (a,cellConditionalMean K a)) :=
      measurable_id.prodMk (cellConditionalMean_measurable K)
    rw [forgetSignal_tagged,hM,Measure.compProd_deterministic,
      Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hf]
    rfl

end
end ResearchNotes.CountervailingPower
