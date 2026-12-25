import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-! A measurable selector for nonempty compact-valued families with measurable
closed-set hit tests. Explicit nested refinement avoids invoking an unproved
selection axiom. -/
open Set MeasureTheory Filter
open scoped Topology

namespace ResearchNotes
noncomputable section

variable {Z Y : Type*} [MeasurableSpace Z] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

structure ClosedFamily where
  cells : Z → Set Y
  closed : ∀ z, IsClosed (cells z)
  inhabited : ∀ z, (cells z).Nonempty
  hits : ∀ C : Set Y, IsClosed C →
    MeasurableSet {z | (cells z ∩ C).Nonempty}

namespace ClosedFamily
variable (F : ClosedFamily (Z := Z) (Y := Y)) (u : ℕ → Y)
  (hu : DenseRange u) (e : ℝ) (he : 0 < e)
include hu he

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem exists_hit (z : Z) : ∃ n, (F.cells z ∩ Metric.closedBall (u n) e).Nonempty := by
  obtain ⟨y, hy⟩ := F.inhabited z
  obtain ⟨n, hn⟩ := hu.exists_dist_lt y he
  exact ⟨n, y, hy, le_of_lt hn⟩

def index (z : Z) : ℕ := by
  classical
  exact Nat.find (F.exists_hit u hu e he z)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem index_hit (z : Z) :
    (F.cells z ∩ Metric.closedBall (u (F.index u hu e he z)) e).Nonempty := by
  classical
  exact Nat.find_spec (F.exists_hit u hu e he z)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem index_measurable : Measurable (F.index u hu e he) := by
  classical
  exact measurable_find (F.exists_hit u hu e he) (fun k =>
    F.hits _ Metric.isClosed_closedBall)

def refine : ClosedFamily (Z := Z) (Y := Y) where
  cells z := F.cells z ∩ Metric.closedBall (u (F.index u hu e he z)) e
  closed z := (F.closed z).inter Metric.isClosed_closedBall
  inhabited z := F.index_hit u hu e he z
  hits C hC := by
    have hEq : {z | ((F.cells z ∩ Metric.closedBall (u (F.index u hu e he z)) e) ∩ C).Nonempty} =
        ⋃ n : ℕ, {z | F.index u hu e he z = n} ∩
          {z | (F.cells z ∩ (Metric.closedBall (u n) e ∩ C)).Nonempty} := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨y, ⟨hy, hb⟩, hc⟩
        exact ⟨F.index u hu e he z, rfl, y, hy, hb, hc⟩
      · rintro ⟨n, hn, y, hy, hb, hc⟩
        exact ⟨y, ⟨hy, hn.symm ▸ hb⟩, hc⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun n =>
      ((F.index_measurable u hu e he) (measurableSet_singleton n)).inter
        (F.hits _ (Metric.isClosed_closedBall.inter hC))

end ClosedFamily

/-- The closed-set hit condition suffices on a compact metric range.
The proof chooses measurable ball centers and takes their pointwise limit. -/
theorem compact_measurable_selection [CompactSpace Y] [Nonempty Y]
    (F : ClosedFamily (Z := Z) (Y := Y)) :
    ∃ f : Z → Y, Measurable f ∧ ∀ z, f z ∈ F.cells z := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Y
  let e : ℕ → ℝ := fun n => (1 / 2 : ℝ)^n
  have he : ∀ n, 0 < e n := by intro n; exact pow_pos (by norm_num) _
  let G : ℕ → ClosedFamily (Z := Z) (Y := Y) :=
    Nat.rec F (fun n G => G.refine u hu (e n) (he n))
  have hsub (n : ℕ) (z : Z) : (G (n+1)).cells z ⊆ (G n).cells z :=
    inter_subset_left
  have hball (n : ℕ) (z : Z) :
      (G (n+1)).cells z ⊆ Metric.closedBall (u ((G n).index u hu (e n) (he n) z)) (e n) :=
    inter_subset_right
  have hn (z : Z) : (⋂ n : ℕ, (G n).cells z).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n => hsub n z) (fun n => (G n).inhabited z)
      ((G 0).closed z).isCompact (fun n => (G n).closed z)
  choose f hf using hn
  refine ⟨f, ?_, fun z => mem_iInter.mp (hf z) 0⟩
  let c : ℕ → Z → Y := fun n z => u ((G n).index u hu (e n) (he n) z)
  have hc : ∀ n, Measurable (c n) := fun n =>
    (measurable_of_countable u).comp ((G n).index_measurable u hu (e n) (he n))
  apply measurable_of_tendsto_metrizable hc
  apply tendsto_pi_nhds.mpr
  intro z
  have hd (n : ℕ) : dist (c n z) (f z) ≤ e n := by
    rw [dist_comm]
    exact hball n z (mem_iInter.mp (hf z) (n+1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε))
  exact ⟨N, fun n hn => lt_of_le_of_lt (hd n) (hN n hn)⟩

end
end ResearchNotes
