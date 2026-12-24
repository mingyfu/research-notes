import ResearchNotes.ConditionalMartingale
import ResearchNotes.TaskRegrouping

/-! Conditional task regrouping with the public tag carried through the
posterior lift. No matching of unconditional marginals in place of the
joint cell/task distribution. -/

open MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => Y × I

/-- Pull the conditional martingale to an arbitrary common signal with
a public label and the desired posterior mean. The output law includes
the public tag, and its first projection is deterministic in the signal. -/
theorem conditional_rank_kernel {Ω : Type*} [MeasurableSpace Ω]
    (hH : L ≤ H) (lam : ProbabilityMeasure Y)
    (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(lam : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y))
    (sig : ProbabilityMeasure Ω) (g : Ω → X) (hg : Measurable g)
    (hmap : (sig : Measure Ω).map g = (cellLaw lam Q : Measure X)) :
    ∃ K : Kernel Ω X, IsMarkovKernel K ∧
      K ∘ₘ (sig : Measure Ω) = (cellLaw lam F : Measure X) ∧
      (∀ u, (K u).map Prod.fst = Measure.dirac (g u).1) ∧
      ∀ᵐ u ∂(sig : Measure Ω), (∫ y, y.2.1 ∂K u) = (g u).2.1 := by
  obtain ⟨D, hD, hDlaw, hm⟩ := conditional_martingale_kernel hH lam Q F hcx
  letI := hD
  let R : Kernel X (X × I) := Kernel.id ×ₖ D
  let J : Kernel X X := R.map rightCell
  letI : IsMarkovKernel J := Kernel.IsMarkovKernel.map R continuous_rightCell.measurable
  let K := J.comap g hg
  have hJlaw : J ∘ₘ (cellLaw lam Q : Measure X) = (cellLaw lam F : Measure X) := by
    rw [Measure.compProd_eq_comp_prod] at hDlaw
    rw [Measure.map_comp _ _ continuous_rightCell.measurable] at hDlaw
    exact hDlaw
  have hKlaw : K ∘ₘ (sig : Measure Ω) = (cellLaw lam F : Measure X) := by
    rw [← hJlaw, ← hmap, ← Measure.deterministic_comp_eq_map hg, Measure.comp_assoc,
      Kernel.comp_deterministic_eq_comap]
  have hJsnd : J.map Prod.snd = D := by
    change (R.map rightCell).map Prod.snd = D
    rw [← Kernel.map_comp_right R continuous_rightCell.measurable measurable_snd]
    change R.map Prod.snd = D
    rw [← Kernel.snd_eq, Kernel.snd_prod]
  have hJfst : J.map Prod.fst = Kernel.deterministic Prod.fst measurable_fst := by
    change (R.map rightCell).map Prod.fst = _
    rw [← Kernel.map_comp_right R continuous_rightCell.measurable measurable_fst]
    change R.map (Prod.fst ∘ Prod.fst) = _
    rw [Kernel.map_comp_right R measurable_fst measurable_fst,
      show R.map Prod.fst = Kernel.id by rw [← Kernel.fst_eq, Kernel.fst_prod]]
    ext a s hs
    rw [Kernel.map_apply' _ measurable_fst _ hs, Kernel.id_apply,
      Kernel.deterministic_apply]
    rw [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
    rfl
  have hrow (x : X) : (J x).map Prod.snd = D x := by
    rw [← Kernel.map_apply _ measurable_snd, hJsnd]
  refine ⟨K, inferInstance, hKlaw, ?_, ?_⟩
  · intro u
    change (J (g u)).map Prod.fst = _
    rw [← Kernel.map_apply _ measurable_fst, hJfst, Kernel.deterministic_apply]
  · rw [← hmap] at hm
    filter_upwards [ae_of_ae_map hg.aemeasurable hm] with u hu
    change (∫ y : X, y.2.1 ∂J (g u)) = _
    rw [← integral_map measurable_snd.aemeasurable continuous_subtype_val.aestronglyMeasurable,
      hrow, hu]

/-- One actual task slot, preserving the joint public-cell/task population.
The value map carries the public tag as its first coordinate. -/
theorem conditional_task_slot {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T]
    (hH : L ≤ H) (lam : ProbabilityMeasure Y)
    (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂(lam : Measure Y), ScalarConvexOrder (rowLaw Q y) (rowLaw F y))
    (sig : ProbabilityMeasure Ω) (g : Ω → X) (hg : Measurable g)
    (hmap : (sig : Measure Ω).map g = (cellLaw lam Q : Measure X))
    (tau : ProbabilityMeasure T) (f : T → X) (hf : Measurable f)
    (htau : (tau : Measure T).map f = (cellLaw lam F : Measure X)) :
    ∃ J : Kernel Ω T, IsMarkovKernel J ∧
      J ∘ₘ (sig : Measure Ω) = (tau : Measure T) ∧
      (∀ᵐ u ∂(sig : Measure Ω), (J u).map (Prod.fst ∘ f) = Measure.dirac (g u).1) ∧
      ∀ᵐ u ∂(sig : Measure Ω), (∫ t, (f t).2.1 ∂J u) = (g u).2.1 := by
  obtain ⟨K, hK, hKlaw, htag, hm⟩ := conditional_rank_kernel hH lam Q F hcx sig g hg hmap
  letI := hK
  obtain ⟨J, hJ, hJlaw, hrow⟩ := lift_value_kernel sig tau f hf K (htau.trans hKlaw.symm)
  refine ⟨J, hJ, hJlaw, ?_, ?_⟩
  · filter_upwards [hrow] with u hu
    rw [← Measure.map_map measurable_fst hf, hu, htag]
  · filter_upwards [hrow, hm] with u hu hv
    have hc : Continuous (fun y : X => y.2.1) := continuous_subtype_val.comp continuous_snd
    rw [← integral_map hf.aemeasurable hc.aestronglyMeasurable, hu, hv]

/-- Simultaneous conditional regrouping of any finite number of slots.
All marginals are full joint tagged-task laws and the same signal is used
for every conditional mean. -/
theorem conditional_finite_task_regrouping {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T]
    (hH : L ≤ H) (lam : ProbabilityMeasure Y) (sig : ProbabilityMeasure Ω) (n : ℕ)
    (Q F : Fin n → Kernel Y I)
    (hQ : ∀ j, IsMarkovKernel (Q j)) (hF : ∀ j, IsMarkovKernel (F j))
    (hcx : ∀ j, ∀ᵐ y ∂(lam : Measure Y),
      ScalarConvexOrder (@rowLaw L H Y _ (Q j) (hQ j) y) (@rowLaw L H Y _ (F j) (hF j) y))
    (g : Fin n → Ω → X) (hg : ∀ j, Measurable (g j))
    (tag : Ω → Y) (htag : ∀ j u, (g j u).1 = tag u)
    (hmap : ∀ j, (sig : Measure Ω).map (g j) = (@cellLaw L H Y _ lam (Q j) (hQ j) : Measure X))
    (tau : Fin n → ProbabilityMeasure T) (f : Fin n → T → X) (hf : ∀ j, Measurable (f j))
    (htau : ∀ j, (tau j : Measure T).map (f j) = (@cellLaw L H Y _ lam (F j) (hF j) : Measure X)) :
    ∃ J : Kernel Ω (Fin n → T), IsMarkovKernel J ∧
      (∀ j, (J.map (fun t => t j)) ∘ₘ (sig : Measure Ω) = (tau j : Measure T)) ∧
      (∀ᵐ u ∂(sig : Measure Ω), ∀ j,
        (J u).map (fun t => (f j (t j)).1) = Measure.dirac (tag u)) ∧
      ∀ᵐ u ∂(sig : Measure Ω), ∀ j,
        (∫ t, (f j (t j)).2.1 ∂J u) = (g j u).2.1 := by
  classical
  have hex (j : Fin n) : ∃ K : Kernel Ω T, IsMarkovKernel K ∧
      K ∘ₘ (sig : Measure Ω) = (tau j : Measure T) ∧
      (∀ᵐ u ∂(sig : Measure Ω), (K u).map (Prod.fst ∘ f j) = Measure.dirac (tag u)) ∧
      ∀ᵐ u ∂(sig : Measure Ω), (∫ t, (f j t).2.1 ∂K u) = (g j u).2.1 := by
    letI := hQ j
    letI := hF j
    obtain ⟨K, hK, hKlaw, hKtag, hKmean⟩ :=
      conditional_task_slot hH lam (Q j) (F j) (hcx j) sig (g j) (hg j) (hmap j)
        (tau j) (f j) (hf j) (htau j)
    refine ⟨K, hK, hKlaw, ?_, hKmean⟩
    simpa only [htag] using hKtag
  choose K hK hKlaw hKtag hKmean using hex
  obtain ⟨J, hJ, hJproj⟩ := finite_slot_kernel n K hK
  have he (u : Ω) (j : Fin n) : (J u).map (fun t => t j) = K j u := by
    rw [← Kernel.map_apply J (measurable_pi_apply j), hJproj]
  refine ⟨J, hJ, fun j => by rw [hJproj, hKlaw], ?_, ?_⟩
  · rw [ae_all_iff]
    intro j
    filter_upwards [hKtag j] with u hu
    change (J u).map ((Prod.fst ∘ f j) ∘ (fun t : Fin n → T => t j)) = _
    rw [← Measure.map_map (measurable_fst.comp (hf j)) (measurable_pi_apply j), he, hu]
  · rw [ae_all_iff]
    intro j
    filter_upwards [hKmean j] with u hu
    rw [← hu, ← he, integral_map (measurable_pi_apply j).aemeasurable
      ((continuous_subtype_val.measurable.comp measurable_snd).comp (hf j)).aestronglyMeasurable]

end
end ResearchNotes.CountervailingPower
