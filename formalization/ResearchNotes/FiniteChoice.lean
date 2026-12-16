import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-!
# Measurable choice among finitely many scores

The comparison and measurability arguments do not depend on pricing or a
particular information structure. Ties are resolved by a fixed ordering
implicit in the finite-set induction, not by additional information.
-/

open MeasureTheory
namespace ResearchNotes

theorem exists_measurable_finite_maximizer {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] (s : Finset ι) (hs : s.Nonempty)
    (score : ι → Ω → ℝ) (hm : ∀ i ∈ s, Measurable (score i)) :
    ∃ pick : Ω → ι, Measurable pick ∧
      Measurable (fun ω => score (pick ω) ω) ∧
      (∀ ω, pick ω ∈ s) ∧ (∀ i ∈ s, ∀ ω, score i ω ≤ score (pick ω) ω) := by
  classical
  obtain ⟨j, hj⟩ := hs
  have aux (t : Finset ι) (ht : t ⊆ s) :
      ∃ pick : Ω → ι, Measurable pick ∧
        Measurable (fun ω => score (pick ω) ω) ∧
        (∀ ω, pick ω ∈ s) ∧ (∀ i ∈ t, ∀ ω, score i ω ≤ score (pick ω) ω) := by
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨fun _ => j, measurable_const, hm j hj, fun _ => hj, by simp⟩
    | @insert i t hi ih =>
        have his : i ∈ s := ht (Finset.mem_insert_self _ _)
        obtain ⟨pick, hp, hpm, hps, hmax⟩ := ih (fun _ h => ht (Finset.mem_insert_of_mem h))
        let A : Set Ω := {ω | score (pick ω) ω ≤ score i ω}
        have hA : MeasurableSet A := measurableSet_le hpm (hm i his)
        let out := A.piecewise (fun _ => i) pick
        have hscore : (fun ω => score (out ω) ω) =
            A.piecewise (score i) (fun ω => score (pick ω) ω) := by
          funext ω
          by_cases h : ω ∈ A <;> simp [out, Set.piecewise, h]
        refine ⟨out, Measurable.piecewise hA measurable_const hp, ?_, ?_, ?_⟩
        · rw [hscore]
          exact Measurable.piecewise hA (hm i his) hpm
        · intro ω
          by_cases h : ω ∈ A <;> simp [out, h, his, hps]
        · intro k hk ω
          rw [show score (out ω) ω = (fun x => score (out x) x) ω from rfl, hscore]
          rcases Finset.mem_insert.mp hk with rfl | hkt
          · by_cases h : ω ∈ A
            · simp [Set.piecewise, h]
            · rw [Set.piecewise_eq_of_notMem A _ _ h]
              exact (lt_of_not_ge h).le
          · by_cases h : ω ∈ A
            · rw [Set.piecewise_eq_of_mem A _ _ h]
              exact (hmax k hkt ω).trans h
            · rw [Set.piecewise_eq_of_notMem A _ _ h]
              exact hmax k hkt ω
  exact aux s (fun _ h => h)

end ResearchNotes
