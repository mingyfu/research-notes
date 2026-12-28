import ResearchNotes.CellPolicyLaws

/-! Upper payoff bound for policies represented by their actual finite
cell population laws. The posterior is the conditional mean of the true
portfolio, and the sorting's category prior is obtained by forgetting
the signal and selecting the slot. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z S : Type*} [MeasurableSpace Z] [MeasurableSpace S]
variable {W Cat : Type*} [Fintype W] [Fintype Cat] [MeasurableSpace W] [MeasurableSingletonClass W]
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "FM" => FiniteMeasure

theorem actual_tagged_prior_slot (d : W → Cat → ℕ) (w : W) (j : ActiveSlots d w)
    (l : Measure Z) [IsFiniteMeasure l] (M : Kernel Z S) [IsMarkovKernel M]
    (K : Kernel (Z × S) (ActiveSlots d w → I)) [IsMarkovKernel K] :
    l ⊗ₘ (forgetSignalKernel M K).map (fun x => x j) =
      ((l ⊗ₘ M) ⊗ₘ K).map (fun p => (p.1.1,p.2 j)) := by
  have hf : Measurable (Prod.map id (fun x : ActiveSlots d w → I => x j) : Z × (ActiveSlots d w → I) → Z × I) :=
    measurable_id.prodMap (measurable_pi_apply j)
  rw [Measure.compProd_map (measurable_pi_apply j),forgetSignal_tagged,
    Measure.map_map hf
      (measurable_fst.fst.prodMk measurable_snd)]
  rfl

def actualCellPosterior (d : W → Cat → ℕ) (w : W)
    (M : Kernel Z S) [IsMarkovKernel M]
    (K : Kernel (Z × S) (ActiveSlots d w → I)) [IsMarkovKernel K] :
    Kernel Z (ActiveSlots d w → I) :=
  forgetSignalKernel M (Kernel.deterministic (cellConditionalMean K) (cellConditionalMean_measurable K))

instance actualCellPosterior_markov (d : W → Cat → ℕ) (w : W)
    (M : Kernel Z S) [IsMarkovKernel M]
    (K : Kernel (Z × S) (ActiveSlots d w → I)) [IsMarkovKernel K] :
    IsMarkovKernel (actualCellPosterior d w M K) := by
  unfold actualCellPosterior
  infer_instance

/-- Actual finite cell joint laws, whether obtained from a deterministic or
randomized assignment, satisfy the upper bound. No rowwise mixture, MPC
or integrability of realized utility is imposed separately. The joint
laws must be a disintegration of the same assigned task population. -/
theorem actual_policy_upper (hLH : L ≤ H) (d : W → Cat → ℕ)
    (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G)
    (D : Kernel Z W) [IsMarkovKernel D]
    (hDr : ∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (l w : Measure Z))
    (hD : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G l w z)
    (M : W → Kernel Z S) [∀ w, IsMarkovKernel (M w)]
    (K : ∀ w, Kernel (Z × S) (ActiveSlots d w → Set.Icc L H)) [∀ w, IsMarkovKernel (K w)]
    (F : Cat → Kernel Z (Set.Icc L H)) [∀ i, IsMarkovKernel (F i)]
    (m : ∀ w, Z → CellMenu L H (ActiveSlots d w)) (B : ℝ)
    (htag : ∀ i, (∑ j : (Σ w : W, Fin (d w i)),
      (((l j.1 : Measure Z) ⊗ₘ M j.1) ⊗ₘ K j.1).map (fun p => (p.1.1,p.2 ⟨i,j.2⟩))) =
        (loadMeasure d l i : Measure Z) ⊗ₘ F i)
    (hme : ∀ w, Measurable (fun p : Z × (ActiveSlots d w → I) => (m w p.1).utility p.2))
    (hSP : ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      (m w z).optimal (cellKernelLaw d w (actualCellPosterior d w (M w) (K w)) z)) :
    B + (∫ z, ∑ w, (D z {w}).toReal * ∫ x, (m w z).utility x
      ∂(actualCellPosterior d w (M w) (K w) z) ∂(G : Measure Z)) ≤
      B + ∑ i, ∫ z, scalarValue (rowLaw (F i) z) ∂(loadMeasure d l i : Measure Z) := by
  let P := fun w => forgetSignalKernel (M w) (K w)
  let Q := fun w => actualCellPosterior d w (M w) (K w)
  letI (w : W) : IsMarkovKernel (P w) := forgetSignal_markov _ _
  letI (w : W) : IsMarkovKernel (Q w) := actualCellPosterior_markov _ _ _ _
  have htag' : ∀ i, (∑ j : (Σ w : W, Fin (d w i)), (l j.1 : Measure Z) ⊗ₘ
      (P j.1).map (fun x => x ⟨i,j.2⟩)) = (loadMeasure d l i : Measure Z) ⊗ₘ F i := by
    intro i
    simp_rw [P,actual_tagged_prior_slot]
    exact htag i
  have hMPC : ∀ᵐ z ∂(G : Measure Z), ∀ w, 0 < (D z {w}).toReal →
      JointConvexOrder (cellKernelLaw d w (Q w) z) (cellKernelLaw d w (P w) z) :=
    Eventually.of_forall (fun z w _ => actual_cell_MPC (M w) (K w) z)
  exact sorting_integrated_SP_tagged hLH d G l hl D hDr hD P Q F m B htag' hMPC hSP
    (occupied_SP_aggregate_integrable hLH d (G : Measure Z) D Q m hme hSP)

end
end ResearchNotes.CountervailingPower
