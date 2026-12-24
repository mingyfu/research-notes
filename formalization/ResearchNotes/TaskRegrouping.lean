import ResearchNotes.ScalarMartingale
import Mathlib.Probability.Kernel.Posterior

/-! Fixed-cell regrouping. Each slot's task marginal is preserved, with a
common posterior-mean signal. No fixed joint prior over portfolios is imposed. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace ResearchNotes.CountervailingPower
noncomputable section

variable {L H : ℝ}
local notation "I" => Set.Icc L H

/-- Lift an experiment about values to tasks by conditioning the original
task population on its deterministic value. -/
theorem lift_value_kernel {Ω T Y : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (lam : ProbabilityMeasure Ω) (tau : ProbabilityMeasure T)
    (f : T → Y) (hf : Measurable f)
    (K : Kernel Ω Y) [IsMarkovKernel K]
    (hmap : (tau : Measure T).map f = K ∘ₘ (lam : Measure Ω)) :
    ∃ J : Kernel Ω T, IsMarkovKernel J ∧
      J ∘ₘ (lam : Measure Ω) = (tau : Measure T) ∧
      ∀ᵐ u ∂(lam : Measure Ω), (J u).map f = K u := by
  let d := Kernel.deterministic f hf
  let B := ProbabilityTheory.posterior d (tau : Measure T)
  let J := B ∘ₖ K
  have hd : d ∘ₘ (tau : Measure T) = K ∘ₘ (lam : Measure Ω) := by
    rw [show d = Kernel.deterministic f hf by rfl, Measure.deterministic_comp_eq_map hf, hmap]
  have hid : (d ∘ₖ B) =ᵐ[K ∘ₘ (lam : Measure Ω)] Kernel.id := by
    rw [← hmap]
    exact ProbabilityTheory.deterministic_comp_posterior (μ := (tau : Measure T)) hf
  refine ⟨J, inferInstance, ?_, ?_⟩
  · change (B ∘ₖ K) ∘ₘ (lam : Measure Ω) = (tau : Measure T)
    rw [← Measure.comp_assoc, ← hd]
    exact ProbabilityTheory.posterior_comp_self
  · filter_upwards [Measure.ae_ae_of_ae_comp hid] with u hu
    rw [← Measure.deterministic_comp_eq_map hf]
    change d ∘ₘ (B ∘ₘ K u) = K u
    rw [Measure.comp_assoc, Measure.comp_congr hu, Measure.id_comp]

/-- A finite collection of Markov kernels has a simultaneous conditional
product with the prescribed coordinate kernels. The signal stays common. -/
theorem finite_slot_kernel {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (n : ℕ) (K : Fin n → Kernel Ω T) (hK : ∀ j, IsMarkovKernel (K j)) :
    ∃ J : Kernel Ω (Fin n → T), IsMarkovKernel J ∧
      ∀ j, J.map (fun t => t j) = K j := by
  induction n with
  | zero =>
    exact ⟨Kernel.deterministic (fun _ => Fin.elim0) measurable_const,
      inferInstance, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨R, hR, hproj⟩ := ih (fun j => K j.succ) (fun j => hK j.succ)
    letI := hR
    letI := hK 0
    let P := K 0 ×ₖ R
    let g : T × (Fin n → T) → (Fin (n + 1) → T) := fun p => Fin.cons p.1 p.2
    have hg : Measurable g := by
      apply measurable_pi_lambda
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact measurable_fst
      · exact (measurable_pi_apply i).comp measurable_snd
    let J := P.map g
    refine ⟨J, Kernel.IsMarkovKernel.map P hg, ?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [show J.map (fun t => t 0) = P.map (fun p => g p 0) by
            exact (Kernel.map_comp_right P hg (measurable_pi_apply 0)).symm]
      change P.map Prod.fst = K 0
      rw [← Kernel.fst_eq, Kernel.fst_prod]
    · rw [show J.map (fun t => t i.succ) = P.map (fun p => g p i.succ) by
            exact (Kernel.map_comp_right P hg (measurable_pi_apply i.succ)).symm]
      change P.map ((fun t : Fin n → T => t i) ∘ Prod.snd) = K i.succ
      rw [Kernel.map_comp_right P measurable_snd (measurable_pi_apply i),
        ← Kernel.snd_eq, Kernel.snd_prod, hproj]

/-- Jensen necessity for any common signal, not merely the scalar one. -/
theorem scalar_convex_order_of_rank_kernel {Ω : Type*} [MeasurableSpace Ω]
    (lam : ProbabilityMeasure Ω) (Q : Ω → I) (hQ : Measurable Q)
    (μ ν : ProbabilityMeasure I) (hμ : (lam : Measure Ω).map Q = (μ : Measure I))
    (D : Kernel Ω I) [IsMarkovKernel D] (hν : D ∘ₘ (lam : Measure Ω) = (ν : Measure I))
    (hm : ∀ᵐ u ∂(lam : Measure Ω), (∫ y, y.1 ∂D u) = (Q u).1) :
    ScalarConvexOrder μ ν := by
  intro f hf
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hc : Continuous (fun x : I => f x.1) := hfc.comp continuous_subtype_val
  have hiν : Integrable (fun x : I => f x.1) (ν : Measure I) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiμ : Integrable (fun x : I => f x.1) (μ : Measure I) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmapInt : Integrable (fun u => f (Q u).1) (lam : Measure Ω) := by
    rw [← hμ] at hiμ
    exact (integrable_map_measure hc.aestronglyMeasurable hQ.aemeasurable).mp hiμ
  have hij : Integrable (fun p : Ω × I => f p.2.1) ((lam : Measure Ω) ⊗ₘ D) := by
    rw [← hν] at hiν
    exact (Measure.integrable_compProd_snd_iff hiν.1).mpr hiν
  let w : Ω → ℝ := fun u => ∫ y, f y.1 ∂D u
  have hw : Measurable w := (hc.stronglyMeasurable.integral_kernel (κ := D)).measurable
  have hrow (u : Ω) : Integrable (fun y : I => f y.1) (D u) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨r, hr⟩ := (isCompact_range hc.norm).bddAbove
  have hwi : Integrable w (lam : Measure Ω) := by
    apply Integrable.of_bound hw.aestronglyMeasurable r
    exact Filter.Eventually.of_forall fun u => (norm_integral_le_integral_norm _).trans
      (by
        calc
          (∫ y : I, ‖f y.1‖ ∂D u) ≤ ∫ _ : I, r ∂D u :=
            integral_mono (hrow u).norm (integrable_const _) (fun y => hr (mem_range_self y))
          _ = r := by simp)
  have hle : (fun u => f (Q u).1) ≤ᵐ[(lam : Measure Ω)] w := by
    filter_upwards [hm] with u hu
    have hv : Integrable (fun y : I => y.1) (D u) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← hu]
    exact hf.map_integral_le hfc.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hv (hrow u)
  calc
    (∫ x : I, f x.1 ∂(μ : Measure I)) = ∫ u, f (Q u).1 ∂(lam : Measure Ω) := by
      rw [← hμ, integral_map hQ.aemeasurable hc.aestronglyMeasurable]
    _ ≤ ∫ u, w u ∂(lam : Measure Ω) := integral_mono_ae hmapInt hwi hle
    _ = ∫ p : Ω × I, f p.2.1 ∂((lam : Measure Ω) ⊗ₘ D) :=
      (Measure.integral_compProd hij).symm
    _ = ∫ x : I, f x.1 ∂(ν : Measure I) := by
      rw [← hν, ← Measure.snd_compProd, Measure.snd,
        integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]

/-- Fixed-cell sufficiency of Lemma A.3 with an arbitrary common signal.
Preserves each slot's entire distribution of task characteristics. -/
theorem finite_task_regrouping {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T]
    (hH : L ≤ H) (lam : ProbabilityMeasure Ω) (n : ℕ)
    (Q : Fin n → Ω → I) (hQ : ∀ j, Measurable (Q j))
    (tau : Fin n → ProbabilityMeasure T) (f : Fin n → T → I)
    (hf : ∀ j, Measurable (f j))
    (μ ν : Fin n → ProbabilityMeasure I)
    (hμ : ∀ j, (lam : Measure Ω).map (Q j) = (μ j : Measure I))
    (hν : ∀ j, (tau j : Measure T).map (f j) = (ν j : Measure I))
    (hcx : ∀ j, ScalarConvexOrder (μ j) (ν j)) :
    ∃ J : Kernel Ω (Fin n → T), IsMarkovKernel J ∧
      (∀ j, (J.map (fun t => t j)) ∘ₘ (lam : Measure Ω) = (tau j : Measure T)) ∧
      ∀ᵐ u ∂(lam : Measure Ω), ∀ j,
        (∫ t, (f j (t j)).1 ∂J u) = (Q j u).1 := by
  have hex (j : Fin n) : ∃ K : Kernel Ω T, IsMarkovKernel K ∧
      K ∘ₘ (lam : Measure Ω) = (tau j : Measure T) ∧
      ∀ᵐ u ∂(lam : Measure Ω), (∫ t, (f j t).1 ∂K u) = (Q j u).1 := by
    obtain ⟨D, hD, hDlaw, hDmean⟩ :=
      scalar_rank_kernel hH lam (Q j) (hQ j) (μ j) (ν j) (hμ j) (hcx j)
    letI := hD
    obtain ⟨K, hK, hKlaw, hKrow⟩ :=
      lift_value_kernel lam (tau j) (f j) (hf j) D ((hν j).trans hDlaw.symm)
    refine ⟨K, hK, hKlaw, ?_⟩
    filter_upwards [hKrow, hDmean] with u hu hm
    rw [← hm, ← hu, integral_map (hf j).aemeasurable continuous_subtype_val.aestronglyMeasurable]
  choose K hK hKlaw hKmean using hex
  obtain ⟨J, hJ, hJproj⟩ := finite_slot_kernel n K hK
  refine ⟨J, hJ, fun j => by rw [hJproj, hKlaw], ?_⟩
  have hAll : ∀ᵐ u ∂(lam : Measure Ω), ∀ j,
      (∫ t, (f j t).1 ∂K j u) = (Q j u).1 := by
    rw [ae_all_iff]
    exact hKmean
  filter_upwards [hAll] with u hu j
  have he : (J u).map (fun t => t j) = K j u := by
    rw [← Kernel.map_apply J (measurable_pi_apply j), hJproj]
  rw [← hu j, ← he, integral_map (measurable_pi_apply j).aemeasurable
    (continuous_subtype_val.measurable.comp (hf j)).aestronglyMeasurable]

/-- Fixed-cell form of Lemma A.3, both directions. For a vector of
posterior means, take the signal space to be that vector's support space,
with Q the coordinate projections. -/
theorem finite_task_regrouping_iff {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T]
    (hH : L ≤ H) (lam : ProbabilityMeasure Ω) (n : ℕ)
    (Q : Fin n → Ω → I) (hQ : ∀ j, Measurable (Q j))
    (tau : Fin n → ProbabilityMeasure T) (f : Fin n → T → I)
    (hf : ∀ j, Measurable (f j))
    (μ ν : Fin n → ProbabilityMeasure I)
    (hμ : ∀ j, (lam : Measure Ω).map (Q j) = (μ j : Measure I))
    (hν : ∀ j, (tau j : Measure T).map (f j) = (ν j : Measure I)) :
    (∀ j, ScalarConvexOrder (μ j) (ν j)) ↔
      ∃ J : Kernel Ω (Fin n → T), IsMarkovKernel J ∧
        (∀ j, (J.map (fun t => t j)) ∘ₘ (lam : Measure Ω) = (tau j : Measure T)) ∧
        ∀ᵐ u ∂(lam : Measure Ω), ∀ j,
          (∫ t, (f j (t j)).1 ∂J u) = (Q j u).1 := by
  constructor
  · exact finite_task_regrouping hH lam n Q hQ tau f hf μ ν hμ hν
  · rintro ⟨J, hJ, hJlaw, hJmean⟩ j
    letI := hJ
    let E := J.map (fun t => t j)
    letI : IsMarkovKernel E := Kernel.IsMarkovKernel.map J (measurable_pi_apply j)
    let D := E.map (f j)
    letI : IsMarkovKernel D := Kernel.IsMarkovKernel.map E (hf j)
    have hDlaw : D ∘ₘ (lam : Measure Ω) = (ν j : Measure I) := by
      rw [← hν j, ← hJlaw j, Measure.map_comp _ _ (hf j)]
    apply scalar_convex_order_of_rank_kernel lam (Q j) (hQ j) (μ j) (ν j) (hμ j) D hDlaw
    filter_upwards [hJmean] with u hu
    rw [show D u = (E u).map (f j) by exact Kernel.map_apply E (hf j) u,
      integral_map (hf j).aemeasurable continuous_subtype_val.aestronglyMeasurable,
      show E u = (J u).map (fun t => t j) by exact Kernel.map_apply J (measurable_pi_apply j) u,
      integral_map (measurable_pi_apply j).aemeasurable
        (continuous_subtype_val.measurable.comp (hf j)).aestronglyMeasurable]
    exact hu j

end
end ResearchNotes.CountervailingPower
