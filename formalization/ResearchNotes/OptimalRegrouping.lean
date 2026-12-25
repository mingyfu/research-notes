import ResearchNotes.ShapeRank

/-! A fixed finite workload's optimal scalar shapes, common-rank signals,
and the actual jointly tagged task portfolio, assembled without assuming
measurable choice of pointwise solutions. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology ENNReal BigOperators

namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ}
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)

/-- Applying the paper's common-rank menu inequality to actual compact
shape parameters gives the scalar benchmark sum for every rank IC menu. -/
theorem shape_menu_bound {ι : Type*} [Fintype ι] (s : ι → Shape)
    (q : ι → ℝ → ℝ) (u : ℝ → ℝ)
    (hq : ∀ i h, h ∈ Icc 0 1 → q i h ∈ Icc 0 1)
    (hic : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc 0 1,
      u b + ∑ i, q i b * (shapeRankValue (s i) a - shapeRankValue (s i) b) ≤ u a)
    (hint : IntervalIntegrable (fun h => (∑ i, q i h * shapeRankValue (s i) h) - u h +
      ∑ i, blocDeficit (s i).1.1 0 (s i).2.1.1 (q i h) h) volume 0 1) :
    (∫ h in (0 : ℝ)..1, (∑ i, q i h * shapeRankValue (s i) h) - u h +
      ∑ i, blocDeficit (s i).1.1 0 (s i).2.1.1 (q i h) h) ≤
      (∑ i, (s i).1.1 * shapeFloor (s i)) - u 1 := by
  have h := commonRank_bloc_bound (A := fun i => (s i).1.1)
    (cap := fun i => shapeCap (s i)) (T := fun i => (s i).1.1 * shapeFloor (s i))
    (K := fun _ => 1) (S := fun _ => 0) (n := fun i => (s i).2.1.1)
    (fun i => (s i).1.2) (fun i => (s i).2.2.2.2.1)
    (fun i => ⟨mul_nonneg (s i).1.2.1 (shapeFloor_nonneg _),
      by rw [mul_comm (shapeCap (s i))]; exact
        mul_le_mul_of_nonneg_left (shapeFloor_le_cap _) (s i).1.2.1⟩)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun i => (s i).2.1.2.2)
    hq hic hint
  simpa only [shapeRankValue,one_mul,zero_mul,add_zero] using h

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]

/-- Joint optimal scalar experiments and actual common-rank portfolios in a
fixed finite workload: exactly the tagged task marginals are preserved.
The measurable floor quotes are revenue-optimal and attain each scalar
value; their compatibility with the common-rank menu bound is above.
This does not yet construct deterministic population labels or variable
workload shares. -/
theorem optimal_conditional_finite_regrouping (hL : L ≤ 0) (hH : 0 ≤ H)
    (lam : ProbabilityMeasure Y) (n : ℕ)
    (F : Fin n → Kernel Y I) (hF : ∀ j, IsMarkovKernel (F j))
    (tau : Fin n → ProbabilityMeasure T) (f : Fin n → T → Y × I)
    (hf : ∀ j, Measurable (f j))
    (htau : ∀ j, (tau j : Measure T).map (f j) =
      (@cellLaw L H Y _ lam (F j) (hF j) : Measure (Y × I))) :
    ∃ s : Fin n → Y → Shape, ∃ Q : Fin n → Kernel Y I,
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
        (∀ j, (J.map (fun t => t j)) ∘ₘ (publicRank lam : Measure (Y × ℝ)) =
          (tau j : Measure T)) ∧
        (∀ᵐ u ∂(publicRank lam : Measure (Y × ℝ)), ∀ j,
          (J u).map (fun t => (f j (t j)).1) = Measure.dirac u.1) ∧
        ∀ᵐ u ∂(publicRank lam : Measure (Y × ℝ)), ∀ j,
          (∫ t, (f j (t j)).2.1 ∂J u) = shapeRankValue (s j u.1) u.2 := by
  classical
  have hex (j : Fin n) := @conditional_optimal_rank L H Y _ hL hH lam (F j) (hF j)
  choose s hs Q hQ p hp hmap hm using hex
  have hg (j : Fin n) : Measurable (taggedShapeRank hL hH (s j)) :=
    taggedShapeRank_measurable hL hH _ (hs j)
  obtain ⟨J,hJ,hJlaw,htag,hmean⟩ := conditional_finite_task_regrouping (hL.trans hH)
    lam (publicRank lam) n Q F hQ hF
    (fun j => Filter.Eventually.of_forall fun u => (hm j u).1) (fun j => taggedShapeRank hL hH (s j)) hg
    Prod.fst (fun _ _ => rfl) hmap tau f hf htau
  refine ⟨s,Q,hQ,p,fun j => ⟨hs j,hp j⟩,hm,J,hJ,hJlaw,htag,?_⟩
  filter_upwards [hmean] with u hu j
  exact (hu j).trans (shapeRank_eq hL hH (s j u.1) u.2)

end
end ResearchNotes.CountervailingPower
