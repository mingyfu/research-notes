import ResearchNotes.SilentUninformed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Attainment for the silent uninformed matching region

Weak compactness of probability measures on the product, continuity of
marginalization and continuity of integrated values close the welfare range.
-/

open MeasureTheory Set
open scoped Topology
namespace ResearchNotes.DistributivePower.SilentUninformed

noncomputable section

variable {Q V : Type*} [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [MeasurableSpace Q] [MeasurableSpace V] [BorelSpace Q] [BorelSpace V]
  [BorelSpace (Q × V)]

variable (G : ProbabilityMeasure Q) (F : ProbabilityMeasure V)

private def marginalFiber : Set (ProbabilityMeasure (Q × V)) :=
  {π | π.map measurable_fst.aemeasurable = G ∧ π.map measurable_snd.aemeasurable = F}

omit [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [BorelSpace Q] [BorelSpace V] [BorelSpace (Q × V)] in
private theorem fiber_mem_iff (π : ProbabilityMeasure (Q × V)) :
    π ∈ marginalFiber G F ↔
      (π : Measure (Q × V)).map Prod.fst = (G : Measure Q) ∧
      (π : Measure (Q × V)).map Prod.snd = (F : Measure V) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨congrArg (fun x : ProbabilityMeasure Q => (x : Measure Q)) h₁,
      congrArg (fun x : ProbabilityMeasure V => (x : Measure V)) h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨ProbabilityMeasure.toMeasure_injective h₁, ProbabilityMeasure.toMeasure_injective h₂⟩

private theorem fiber_isCompact : IsCompact (marginalFiber G F) := by
  apply IsClosed.isCompact
  apply IsClosed.inter
  · exact isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  · exact isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const

omit [MetricSpace Q] [CompactSpace Q] [BorelSpace Q] [BorelSpace (Q × V)] in
private theorem fiber_nonempty : (marginalFiber G F).Nonempty := by
  let π : ProbabilityMeasure (Q × V) :=
    ⟨(G : Measure Q).prod (F : Measure V), inferInstance⟩
  refine ⟨π, (fiber_mem_iff G F π).2 ?_⟩
  exact ⟨Measure.fst_prod, Measure.snd_prod⟩

/-- Both welfare endpoints are attained in the compact fixed-marginal
matching model. Atomlessness and strict monotonicity are not needed here. -/
theorem welfare_extrema (Z : C(Q × V, ℝ)) :
    ∃ πlo πhi : Matching (G : Measure Q) (F : Measure V),
      ∀ π : Matching (G : Measure Q) (F : Measure V),
        welfare Z π ∈ Icc (welfare Z πlo) (welfare Z πhi) := by
  have hc := fiber_isCompact G F
  have hn := fiber_nonempty G F
  have hf : Continuous (fun π : ProbabilityMeasure (Q × V) => ∫ x, Z x ∂π.val) :=
    ProbabilityMeasure.continuous_integral_continuousMap Z
  obtain ⟨p, hp, hlo⟩ := hc.exists_isMinOn hn hf.continuousOn
  obtain ⟨q, hq, hhi⟩ := hc.exists_isMaxOn hn hf.continuousOn
  refine ⟨⟨p.val, (fiber_mem_iff G F p).1 hp⟩,
    ⟨q.val, (fiber_mem_iff G F q).1 hq⟩, ?_⟩
  intro π
  let r : ProbabilityMeasure (Q × V) := ⟨π.val, inferInstance⟩
  have hr : r ∈ marginalFiber G F := (fiber_mem_iff G F r).2 π.property
  exact ⟨hlo hr, hhi hr⟩

/-- Theorem 3(a) with unrestricted nonnegative quote distributions:
under silent matching with no initially informed trader, the robust
implementation region is exactly zero buyer surplus times the welfare
interval. The two endpoints in the conclusion are the attained minimum
and maximum matching welfares, respectively. -/
theorem theorem3a_silent_matching (Z : C(Q × V, ℝ)) {H : ℝ}
    (hb : ∀ x, Z x ∈ Icc (0 : ℝ) H) :
    ∃ πlo πhi : Matching (G : Measure Q) (F : Measure V),
      (∀ π : Matching (G : Measure Q) (F : Measure V),
        welfare Z π ∈ Icc (welfare Z πlo) (welfare Z πhi)) ∧
      {z | robustlyImplements (fun π : Matching (G : Measure Q) (F : Measure V) =>
             payoffs (welfare Z π)) z} =
        ({0} : Set ℝ) ×ˢ Icc (welfare Z πlo) (welfare Z πhi) := by
  obtain ⟨πlo, πhi, he⟩ := welfare_extrema G F Z
  exact ⟨πlo, πhi, he, theorem3a_of_welfare_extrema Z.continuous.measurable hb πlo πhi he⟩

end
end ResearchNotes.DistributivePower.SilentUninformed
