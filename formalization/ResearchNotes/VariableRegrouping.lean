import ResearchNotes.OptimalRegrouping

/-! Variable workload regrouping with exact active-slot submeasures.
All task marginals are taken only over rows where the slot exists. -/

open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology ENNReal BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "S" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)

/-- Lift a finite tagged experiment, with no positive total-mass assumption. -/
theorem finite_lift_value_kernel {Ω T Y : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (lam : Measure Ω) [IsFiniteMeasure lam] (tau : Measure T) [IsFiniteMeasure tau]
    (f : T → Y) (hf : Measurable f)
    (K : Kernel Ω Y) [IsMarkovKernel K]
    (hmap : tau.map f = K ∘ₘ lam) :
    ∃ J : Kernel Ω T, IsMarkovKernel J ∧
      J ∘ₘ lam = tau ∧
      ∀ᵐ u ∂lam, (J u).map f = K u := by
  let d := Kernel.deterministic f hf
  let B := ProbabilityTheory.posterior d tau
  let J := B ∘ₖ K
  have hd : d ∘ₘ tau = K ∘ₘ lam := by
    rw [show d = Kernel.deterministic f hf by rfl, Measure.deterministic_comp_eq_map hf, hmap]
  have hid : (d ∘ₖ B) =ᵐ[K ∘ₘ lam] Kernel.id := by
    rw [← hmap]
    exact ProbabilityTheory.deterministic_comp_posterior (μ := tau) hf
  refine ⟨J, inferInstance, ?_, ?_⟩
  · change (B ∘ₖ K) ∘ₘ lam = tau
    rw [← Measure.comp_assoc, ← hd]
    exact ProbabilityTheory.posterior_comp_self
  · filter_upwards [Measure.ae_ae_of_ae_comp hid] with u hu
    rw [← Measure.deterministic_comp_eq_map hf]
    change d ∘ₘ (B ∘ₘ K u) = K u
    rw [Measure.comp_assoc, Measure.comp_congr hu, Measure.id_comp]


variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => Y × I

/-- The finite version of the joint conditional-rank kernel. -/
theorem finite_conditional_rank_kernel {Ω : Type*} [MeasurableSpace Ω]
    (hH : L ≤ H) (lam : Measure Y) [IsFiniteMeasure lam]
    (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂lam, ScalarConvexOrder (rowLaw Q y) (rowLaw F y))
    (sig : Measure Ω) [IsFiniteMeasure sig] (g : Ω → X) (hg : Measurable g)
    (hmap : sig.map g = (lam ⊗ₘ Q)) :
    ∃ K : Kernel Ω X, IsMarkovKernel K ∧
      K ∘ₘ sig = (lam ⊗ₘ F) ∧
      (∀ u, (K u).map Prod.fst = Measure.dirac (g u).1) ∧
      ∀ᵐ u ∂sig, (∫ y, y.2.1 ∂K u) = (g u).2.1 := by
  obtain ⟨D, hD, hDlaw, hm⟩ := finite_conditional_martingale_kernel hH lam Q F hcx
  letI := hD
  let R : Kernel X (X × I) := Kernel.id ×ₖ D
  let J : Kernel X X := R.map rightCell
  letI : IsMarkovKernel J := Kernel.IsMarkovKernel.map R continuous_rightCell.measurable
  let K := J.comap g hg
  have hJlaw : J ∘ₘ (lam ⊗ₘ Q) = (lam ⊗ₘ F) := by
    rw [Measure.compProd_eq_comp_prod] at hDlaw
    rw [Measure.map_comp _ _ continuous_rightCell.measurable] at hDlaw
    exact hDlaw
  have hKlaw : K ∘ₘ sig = (lam ⊗ₘ F) := by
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


/-- One finite task slot, including an empty subpopulation. -/
theorem finite_conditional_task_slot {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T]
    (hH : L ≤ H) (lam : Measure Y) [IsFiniteMeasure lam]
    (Q F : Kernel Y I) [IsMarkovKernel Q] [IsMarkovKernel F]
    (hcx : ∀ᵐ y ∂lam, ScalarConvexOrder (rowLaw Q y) (rowLaw F y))
    (sig : Measure Ω) [IsFiniteMeasure sig] (g : Ω → X) (hg : Measurable g)
    (hmap : sig.map g = (lam ⊗ₘ Q))
    (tau : Measure T) [IsFiniteMeasure tau] (f : T → X) (hf : Measurable f)
    (htau : tau.map f = (lam ⊗ₘ F)) :
    ∃ J : Kernel Ω T, IsMarkovKernel J ∧
      J ∘ₘ sig = tau ∧
      (∀ᵐ u ∂sig, (J u).map (Prod.fst ∘ f) = Measure.dirac (g u).1) ∧
      ∀ᵐ u ∂sig, (∫ t, (f t).2.1 ∂J u) = (g u).2.1 := by
  obtain ⟨K, hK, hKlaw, htag, hm⟩ := finite_conditional_rank_kernel hH lam Q F hcx sig g hg hmap
  letI := hK
  obtain ⟨J, hJ, hJlaw, hrow⟩ := finite_lift_value_kernel sig tau f hf K (htau.trans hKlaw.symm)
  refine ⟨J, hJ, hJlaw, ?_, ?_⟩
  · filter_upwards [hrow] with u hu
    rw [← Measure.map_map measurable_fst hf, hu, htag]
  · filter_upwards [hrow, hm] with u hu hv
    have hc : Continuous (fun y : X => y.2.1) := continuous_subtype_val.comp continuous_snd
    rw [← integral_map hf.aemeasurable hc.aestronglyMeasurable, hu, hv]


/-- Exact rank law for any finite public-cell submeasure. -/
theorem finite_taggedShapeRank_law (hL : L ≤ 0) (hH : 0 ≤ H) (lam : Measure Y) [IsFiniteMeasure lam]
    (s : Y → S) (hs : Measurable s) (Q : Kernel Y I) [IsMarkovKernel Q]
    (hQ : ∀ y, Q y = (shapeLaw hL hH (s y) : Measure I)) :
    (lam.prod uniformUnit).map (taggedShapeRank hL hH s) =
      (lam ⊗ₘ Q) := by
  have hg := taggedShapeRank_measurable hL hH s hs
  ext A hA
  change (lam.prod uniformUnit).map (taggedShapeRank hL hH s) A =
    (lam ⊗ₘ Q) A
  rw [Measure.map_apply hg hA,Measure.prod_apply (hg hA),Measure.compProd_apply hA]
  apply lintegral_congr
  intro y
  rw [hQ y,← shapeRank_law hL hH (s y)]
  have hmy : Measurable (shapeRank hL hH (s y)) :=
    (shapeRank_measurable hL hH).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hmy (measurable_prodMk_left hA)]
  rfl


variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]

/-- All slots share one rank even if their active row sets differ.
Each slot's conditional tag and mean hold on its own active set, and its
full task-characteristic marginal is the specified finite submeasure.
Outside active rows, the padded coordinate is irrelevant. -/
theorem variable_conditional_task_regrouping (hH : L ≤ H) (lam : Measure Y)
    [IsFiniteMeasure lam] (n : ℕ) (A : Fin n → Set Y)
    (Q F : Fin n → Kernel Y I)
    (hQ : ∀ j, IsMarkovKernel (Q j)) (hF : ∀ j, IsMarkovKernel (F j))
    (hcx : ∀ j, ∀ᵐ y ∂(lam.restrict (A j)),
      ScalarConvexOrder (@rowLaw L H Y _ (Q j) (hQ j) y)
        (@rowLaw L H Y _ (F j) (hF j) y))
    (g : Fin n → Y × ℝ → X) (hg : ∀ j, Measurable (g j))
    (htag : ∀ j u, (g j u).1 = u.1)
    (hmap : ∀ j, ((lam.restrict (A j)).prod uniformUnit).map (g j) =
      (lam.restrict (A j)) ⊗ₘ Q j)
    (tau : Fin n → Measure T) (htfin : ∀ j, IsFiniteMeasure (tau j))
    (f : Fin n → T → X) (hf : ∀ j, Measurable (f j))
    (htau : ∀ j, (tau j).map (f j) = (lam.restrict (A j)) ⊗ₘ F j) :
    ∃ J : Kernel (Y × ℝ) (Fin n → T), IsMarkovKernel J ∧
      (∀ j, (J.map (fun t => t j)) ∘ₘ ((lam.prod uniformUnit).restrict (A j ×ˢ univ)) = tau j) ∧
      (∀ j, ∀ᵐ u ∂((lam.prod uniformUnit).restrict (A j ×ˢ univ)),
        (J u).map (fun t => (f j (t j)).1) = Measure.dirac u.1) ∧
      ∀ j, ∀ᵐ u ∂((lam.prod uniformUnit).restrict (A j ×ˢ univ)),
        (∫ t, (f j (t j)).2.1 ∂J u) = (g j u).2.1 := by
  classical
  have hex (j : Fin n) : ∃ K : Kernel (Y × ℝ) T, IsMarkovKernel K ∧
      K ∘ₘ ((lam.prod uniformUnit).restrict (A j ×ˢ univ)) = tau j ∧
      (∀ᵐ u ∂((lam.prod uniformUnit).restrict (A j ×ˢ univ)),
        (K u).map (Prod.fst ∘ f j) = Measure.dirac u.1) ∧
      ∀ᵐ u ∂((lam.prod uniformUnit).restrict (A j ×ˢ univ)),
        (∫ t, (f j t).2.1 ∂K u) = (g j u).2.1 := by
    letI := hQ j
    letI := hF j
    letI := htfin j
    obtain ⟨K,hK,hKlaw,hKtag,hKmean⟩ :=
      finite_conditional_task_slot hH (lam.restrict (A j)) (Q j) (F j) (hcx j)
        ((lam.restrict (A j)).prod uniformUnit) (g j) (hg j) (hmap j) (tau j) (f j) (hf j) (htau j)
    rw [Measure.restrict_prod_eq_prod_univ] at hKlaw hKtag hKmean
    refine ⟨K,hK,hKlaw,?_,hKmean⟩
    simpa only [htag] using hKtag
  choose K hK hKlaw hKtag hKmean using hex
  obtain ⟨J,hJ,hJproj⟩ := finite_slot_kernel n K hK
  have he (u : Y × ℝ) (j : Fin n) : (J u).map (fun t => t j) = K j u := by
    rw [← Kernel.map_apply J (measurable_pi_apply j), hJproj]
  refine ⟨J,hJ,fun j => by rw [hJproj,hKlaw],?_,?_⟩
  · intro j
    filter_upwards [hKtag j] with u hu
    change (J u).map ((Prod.fst ∘ f j) ∘ (fun t : Fin n → T => t j)) = _
    rw [← Measure.map_map (measurable_fst.comp (hf j)) (measurable_pi_apply j), he, hu]
  · intro j
    filter_upwards [hKmean j] with u hu
    rw [← hu, ← he, integral_map (measurable_pi_apply j).aemeasurable
      ((continuous_subtype_val.measurable.comp measurable_snd).comp (hf j)).aestronglyMeasurable]

/-- Select buyer-optimal capped shapes and actual task portfolios for a
variable workload. The actual task measures may have different masses,
including zero; each mass is determined by the corresponding active cells. -/
theorem optimal_variable_regrouping (hL : L ≤ 0) (hH : 0 ≤ H)
    (lam : Measure Y) [IsFiniteMeasure lam] (n : ℕ) (A : Fin n → Set Y)
    (F : Fin n → Kernel Y I) (hF : ∀ j, IsMarkovKernel (F j))
    (tau : Fin n → Measure T) (htfin : ∀ j, IsFiniteMeasure (tau j))
    (f : Fin n → T → X) (hf : ∀ j, Measurable (f j))
    (htau : ∀ j, (tau j).map (f j) = (lam.restrict (A j)) ⊗ₘ F j) :
    ∃ s : Fin n → Y → S, ∃ Q : Fin n → Kernel Y I,
      ∃ hQ : ∀ j, IsMarkovKernel (Q j), ∃ p : Fin n → Y → ℝ,
      (∀ j, Measurable (s j) ∧ Measurable (p j)) ∧
      (∀ j y, ScalarConvexOrder (@rowLaw _ _ _ _ (Q j) (hQ j) y)
          (@rowLaw _ _ _ _ (F j) (hF j) y) ∧
        scalarSurplus (@rowLaw _ _ _ _ (Q j) (hQ j) y) =
          scalarValue (@rowLaw _ _ _ _ (F j) (hF j) y) ∧
        p j y = shapeFloor (s j y) ∧ 0 ≤ p j y ∧
        Pricing.quoteRevenue (Pricing.weakTail (Q j y) Subtype.val) (p j y) =
          scalarPosted (@rowLaw _ _ _ _ (Q j) (hQ j) y) ∧
        (∫ x : I, max (x.1-p j y) 0 ∂Q j y) =
          scalarValue (@rowLaw _ _ _ _ (F j) (hF j) y)) ∧
      ∃ J : Kernel (Y × ℝ) (Fin n → T), IsMarkovKernel J ∧
        (∀ j, (J.map (fun t => t j)) ∘ₘ ((lam.prod uniformUnit).restrict (A j ×ˢ univ)) = tau j) ∧
        (∀ j, ∀ᵐ u ∂((lam.prod uniformUnit).restrict (A j ×ˢ univ)),
          (J u).map (fun t => (f j (t j)).1) = Measure.dirac u.1) ∧
        ∀ j, ∀ᵐ u ∂((lam.prod uniformUnit).restrict (A j ×ˢ univ)),
          (∫ t, (f j (t j)).2.1 ∂J u) = shapeRankValue (s j u.1) u.2 := by
  classical
  have hex (j : Fin n) := @conditional_optimal_shape L H Y _ hL hH (F j) (hF j)
  choose s hs Q hQ p hp hm using hex
  have hg (j : Fin n) : Measurable (taggedShapeRank hL hH (s j)) :=
    taggedShapeRank_measurable hL hH _ (hs j)
  have hmap (j : Fin n) : ((lam.restrict (A j)).prod uniformUnit).map
      (taggedShapeRank hL hH (s j)) = (lam.restrict (A j)) ⊗ₘ Q j := by
    letI := hQ j
    exact finite_taggedShapeRank_law hL hH _ _ (hs j) (Q j)
      (fun y => congrArg ProbabilityMeasure.toMeasure (hm j y).1)
  obtain ⟨J,hJ,hJlaw,htag,hmean⟩ := variable_conditional_task_regrouping (hL.trans hH)
    lam n A Q F hQ hF (fun j => Eventually.of_forall fun y => (hm j y).2.1)
    (fun j => taggedShapeRank hL hH (s j)) hg (fun _ _ => rfl) hmap tau htfin f hf htau
  refine ⟨s,Q,hQ,p,fun j => ⟨hs j,hp j⟩,fun j y => (hm j y).2,J,hJ,hJlaw,htag,?_⟩
  intro j
  filter_upwards [hmean j] with u hu
  exact hu.trans (shapeRank_eq hL hH (s j u.1) u.2)

end
end ResearchNotes.CountervailingPower
