import ResearchNotes.CellAssembly
import ResearchNotes.JointMPC

/-! Economic aggregation for a fixed sorting: explicit optimal direct
menus and the all-optimal-response positive-perturbation guarantee. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {L H : ℝ} {W Cat : Type*} [Fintype W] [Fintype Cat]
local notation "I" => Set.Icc L H
local notation "P" => ProbabilityMeasure I
local notation "Shape" => (Set.Icc (0 : ℝ) 1 × Set.Icc L 0 × Set.Icc (0 : ℝ) H × Set.Icc (0 : ℝ) H)
local notation "E" => Set.Icc (0 : ℝ) 1

def categoryShape (d : W → Cat → ℕ) (s : Cat → Shape) (w : W) :
    ActiveSlots d w → Shape := fun j => s j.1

def sortingRankLaw (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (d : W → Cat → ℕ) (s : Cat → Shape) (w : W) :
    ProbabilityMeasure (ActiveSlots d w → I) :=
  rankVectorLaw hL hH e (categoryShape d s w)

def sortingFloorMenu (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (d : W → Cat → ℕ) (s : Cat → Shape) (w : W) :
    CellMenu L H (ActiveSlots d w) :=
  cellPostedMenu (fun j => shiftedFloor hL hH e (categoryShape d s w j))

theorem sorting_floor_optimal (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (d : W → Cat → ℕ) (s : Cat → Shape) (w : W) :
    (sortingFloorMenu hL hH e d s w).optimal (sortingRankLaw hL hH e d s w) :=
  rank_direct_floor_optimal hL hH e (categoryShape d s w)

/-- In every type, the posted floors earn the category-specific optimal
procurement surplus averaged over its workload shares. This includes the
unshifted policy in Theorem 1(ii). -/
theorem sorting_type_floor_surplus (hL : L ≤ 0) (hH : 0 ≤ H) (e : E)
    (d : W → Cat → ℕ) (α : W → ℝ) (s : Cat → Shape) (F : Cat → P)
    (hs : ∀ i, scalarSurplus (shapeLaw hL hH (s i)) = scalarValue (F i)) :
    (∑ w, α w * ∫ x, (sortingFloorMenu hL hH e d s w).utility x
      ∂(sortingRankLaw hL hH e d s w : Measure (ActiveSlots d w → I))) =
      (1-e.1)*∑ i, meanLoad d α i * scalarValue (F i) := by
  have he (w : W) : (∫ x, (sortingFloorMenu hL hH e d s w).utility x
      ∂(sortingRankLaw hL hH e d s w : Measure (ActiveSlots d w → I))) =
      (1-e.1)*∑ j : ActiveSlots d w, scalarValue (F j.1) := by
    have h := (rank_direct_floor_payoffs hL hH e (categoryShape d s w)).2
    simpa only [sortingFloorMenu,sortingRankLaw,categoryShape,hs] using h
  simp_rw [he]
  exact public_type_exact_surplus d α (fun i => scalarValue (F i)) e.1

/-- Every direct SP maximizer in the occupied cells gives the same exact
surplus at any strictly positive perturbation. No assumption on how the
supplier resolves payoff-equivalent menu choices. -/
theorem sorting_type_guaranteed_surplus (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (he : 0 < e.1)
    (d : W → Cat → ℕ) (α : W → ℝ) (ha : ∀ w, 0 ≤ α w)
    (s : Cat → Shape) (F : Cat → P)
    (hs : ∀ i, scalarSurplus (shapeLaw hL hH (s i)) = scalarValue (F i))
    (m : ∀ w, CellMenu L H (ActiveSlots d w))
    (hm : ∀ w, 0 < α w → (m w).optimal (sortingRankLaw hL hH e d s w)) :
    (∑ w, α w * ∫ x, (m w).utility x
      ∂(sortingRankLaw hL hH e d s w : Measure (ActiveSlots d w → I))) =
      (1-e.1)*∑ i, meanLoad d α i * scalarValue (F i) := by
  rw [← public_type_exact_surplus d α (fun i => scalarValue (F i)) e.1]
  apply Finset.sum_congr rfl
  intro w _
  rcases (ha w).eq_or_lt with hz | hp
  · simp [← hz]
  · congr 1
    have h := (rank_direct_cell hL hH e (categoryShape d s w) (m w)).2 he (hm w hp)
    simpa only [sortingRankLaw,categoryShape,hs] using h

/-- Integration over an arbitrary office-type space, of the exact response
to the chosen floor menus. B is the sorting's base return. -/
theorem sorting_floor_integrated {Z : Type*} [MeasurableSpace Z]
    (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (G : Measure Z)
    (d : W → Cat → ℕ) (α : Z → W → ℝ)
    (s : Z → Cat → Shape) (F : Z → Cat → P) (B : ℝ)
    (hs : ∀ᵐ z ∂G, ∀ i, scalarSurplus (shapeLaw hL hH (s z i)) = scalarValue (F z i)) :
    B + (∫ z, ∑ w, α z w * ∫ x, (sortingFloorMenu hL hH e d (s z) w).utility x
      ∂(sortingRankLaw hL hH e d (s z) w : Measure (ActiveSlots d w → I)) ∂G) =
      B + (1-e.1)*(∫ z, ∑ i, meanLoad d (α z) i * scalarValue (F z i) ∂G) := by
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs] with z hz
  exact sorting_type_floor_surplus hL hH e d (α z) (s z) (F z) hz

/-- Integration of the all-optimal-response guarantee at positive shift. -/
theorem sorting_guaranteed_integrated {Z : Type*} [MeasurableSpace Z]
    (hL : L ≤ 0) (hH : 0 ≤ H) (e : E) (he : 0 < e.1)
    (G : Measure Z) (d : W → Cat → ℕ) (α : Z → W → ℝ)
    (s : Z → Cat → Shape) (F : Z → Cat → P) (B : ℝ)
    (m : ∀ w, Z → CellMenu L H (ActiveSlots d w))
    (hrow : ∀ᵐ z ∂G, (∀ w, 0 ≤ α z w) ∧
      (∀ i, scalarSurplus (shapeLaw hL hH (s z i)) = scalarValue (F z i)) ∧
      ∀ w, 0 < α z w → (m w z).optimal (sortingRankLaw hL hH e d (s z) w)) :
    B + (∫ z, ∑ w, α z w * ∫ x, (m w z).utility x
      ∂(sortingRankLaw hL hH e d (s z) w : Measure (ActiveSlots d w → I)) ∂G) =
      B + (1-e.1)*(∫ z, ∑ i, meanLoad d (α z) i * scalarValue (F z i) ∂G) := by
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hrow] with z hz
  exact sorting_type_guaranteed_surplus hL hH e he d (α z) hz.1 (s z) (F z)
    hz.2.1 (fun w => m w z) hz.2.2

/-- The perturbation loss can be made strictly less than any positive
target. No sign restriction on the base payoff is needed. -/
theorem sorting_perturbation_limit (B S δ : ℝ) (hδ : 0 < δ) :
    ∃ e : E, 0 < e.1 ∧ e.1 < 1 ∧ B+S-δ < B+(1-e.1)*S := by
  let t := min (1/2 : ℝ) (δ/(2*(1+|S|)))
  have hD : 0 < 2*(1+|S|) := by linarith [abs_nonneg S]
  have ht : 0 < t := lt_min (by norm_num) (div_pos hδ hD)
  have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨⟨t,ht.le,ht'.le⟩,ht,ht',?_⟩
  change B+S-δ < B+(1-t)*S
  have hle := (le_div_iff₀ hD).mp (min_le_right (1/2 : ℝ) (δ/(2*(1+|S|))))
  have hmul := mul_le_mul_of_nonneg_left (le_abs_self S) ht.le
  nlinarith only [hle,hmul,ht,hδ]

end
end ResearchNotes.CountervailingPower
