import ResearchNotes.CellMechanism
import ResearchNotes.LawMeasurability
import ResearchNotes.CompactMenus
import ResearchNotes.USCIntegral

/-! A compact-state maximization representation of the actual finite-portfolio
supplier problem. Negative payments may be dropped, and closing the menu
does not lower seller profit at a utility-maximizing choice. -/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BigOperators ENNReal
namespace ResearchNotes.CountervailingPower
noncomputable section
set_option maxHeartbeats 2000000
variable {L H : ℝ} {ι : Type*} [Fintype ι]
local notation "X" => (ι → Icc L H)

def contractCap (L H : ℝ) (ι : Type*) [Fintype ι] : ℝ :=
  (Fintype.card ι : ℝ)*max |L| |H|

theorem contractCap_nonneg : 0 ≤ contractCap L H ι :=
  mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))

abbrev Contract (L H : ℝ) (ι : Type*) [Fintype ι] :=
  (ι → Icc (0:ℝ) 1) × Icc (0:ℝ) (contractCap L H ι)

local notation "A" => Contract L H ι

def outsideContract : A := (fun _ => ⟨0,by simp⟩,⟨0,le_rfl,contractCap_nonneg⟩)

instance : Nonempty A := ⟨outsideContract⟩

def contractUtility (p : X × A) : ℝ :=
  (∑ i, (p.1 i).1 * (p.2.1 i).1) - p.2.2.1

theorem contractUtility_continuous : Continuous (contractUtility (L:=L) (H:=H) (ι:=ι)) :=
  (continuous_finset_sum _ fun i _ =>
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).sub
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

theorem outsideContract_utility (x : X) : contractUtility (x,outsideContract) = 0 := by
  simp [contractUtility,outsideContract]

abbrev OutsideMenu (L H : ℝ) (ι : Type*) [Fintype ι] :=
  {M : NonemptyCompacts (Contract L H ι) // outsideContract ∈ M}

local notation "M" => OutsideMenu L H ι

theorem outsideMenu_closed : IsClosed {m : NonemptyCompacts A | outsideContract ∈ m} :=
  compact_menu_graph_closed.preimage (continuous_id.prodMk continuous_const)

instance : CompactSpace M :=
  isCompact_iff_compactSpace.mp outsideMenu_closed.isCompact

instance : Nonempty M := ⟨⟨{outsideContract},by simp⟩⟩

local notation "uC" => (contractUtility (L:=L) (H:=H) (ι:=ι))
local notation "uCont" => (contractUtility_continuous (L:=L) (H:=H) (ι:=ι))

/-- Bundle together the contracts chosen by a jointly measurable
utility-maximizing selection from a menu containing the outside option. -/
def selectedCellMenu (a : X × NonemptyCompacts A → A) (ha : Measurable a)
    (hvalid : ∀ p : X × NonemptyCompacts A, a p ∈ p.2 ∧ uC (p.1,a p) =
      menuUtility uC uCont p)
    (m : M) : CellMenu L H ι where
  q := fun i x => ((a (x,m.1)).1 i).1
  p := fun x => (a (x,m.1)).2.1
  mq := fun i => measurable_subtype_coe.comp ((measurable_pi_apply i).comp
    (measurable_fst.comp (ha.comp (measurable_id.prodMk measurable_const))))
  mp := measurable_subtype_coe.comp (measurable_snd.comp
    (ha.comp (measurable_id.prodMk measurable_const)))
  feasible := fun i x => ((a (x,m.1)).1 i).2
  ir := by
    intro x
    change 0 ≤ uC (x,a (x,m.1))
    rw [(hvalid (x,m.1)).2]
    obtain ⟨_,_,_,hm⟩ := menuUtility_max uC uCont (x,m.1)
    simpa [outsideContract_utility] using hm outsideContract m.2
  ic := by
    intro x y
    change uC (x,a (y,m.1)) ≤ uC (x,a (x,m.1))
    rw [(hvalid (x,m.1)).2]
    obtain ⟨_,_,_,hm⟩ := menuUtility_max uC uCont (x,m.1)
    exact hm _ (hvalid (y,m.1)).1

/-- Every arbitrary signed-payment direct menu is weakly dominated in
revenue by a closed nonnegative-payment contract menu. -/
theorem signed_menu_dominated (m : CellMenu L H ι)
    (a : X × NonemptyCompacts A → A)
    (hvalid : ∀ p : X × NonemptyCompacts A, a p ∈ p.2 ∧ uC (p.1,a p) =
      menuUtility uC uCont p)
    (hpay : ∀ (p : X × NonemptyCompacts A) (b : A), b ∈ p.2 → uC (p.1,b) =
      menuUtility uC uCont p → b.2.1 ≤ (a p).2.1) :
    ∃ C : M, ∀ x, m.p x ≤ (a (x,C.1)).2.1 := by
  classical
  have hcap (x : X) : m.p x ≤ contractCap L H ι := by
    have h := (abs_le.mp (cell_alloc_value_bound m x x)).2
    have hi := m.ir x
    unfold contractCap
    linarith
  let chosen : {x : X // 0 ≤ m.p x} → A := fun x =>
    (fun i => ⟨m.q i x.1,m.feasible i x.1⟩,⟨m.p x.1,x.2,hcap x.1⟩)
  let S : Set A := insert outsideContract (range chosen)
  let C : M := ⟨⟨⟨closure S,isClosed_closure.isCompact⟩,
    ⟨outsideContract,subset_closure (mem_insert _ _)⟩⟩,subset_closure (mem_insert _ _)⟩
  refine ⟨C,?_⟩
  intro x
  by_cases hx : 0 ≤ m.p x
  · let b := chosen ⟨x,hx⟩
    have hb : b ∈ C.1 := subset_closure (mem_insert_of_mem _ (mem_range_self _))
    have hbound : ∀ y ∈ S, uC (x,y) ≤ m.utility x := by
      intro y hy
      rcases mem_insert_iff.mp hy with h | ⟨t,rfl⟩
      · rw [h,outsideContract_utility]
        exact m.ir x
      · exact m.ic x t.1
    have hcl : closure S ⊆ {y | uC (x,y) ≤ m.utility x} :=
      closure_minimal hbound (isClosed_le
        ((uCont).comp (continuous_const.prodMk continuous_id)) continuous_const)
    have hab := (hvalid (x,C.1)).1
    have hle := hcl hab
    have he : uC (x,b) = menuUtility uC uCont (x,C.1) := by
      obtain ⟨_,_,_,hm⟩ := menuUtility_max uC uCont (x,C.1)
      apply le_antisymm (hm _ hb)
      rw [← (hvalid (x,C.1)).2]
      exact hle
    exact hpay (x,C.1) b hb he
  · exact (le_of_not_ge hx).trans (a (x,C.1)).2.2.1

/-- Measurable exact supplier maximizers for every law of the portfolio,
including all atoms and general correlated features. All signed IC/IR menus
are admissible competitors. -/
theorem measurable_cell_seller (hLH : L ≤ H) {Z : Type*} [MeasurableSpace Z]
    (K : ProbabilityTheory.Kernel Z X) [ProbabilityTheory.IsMarkovKernel K] :
    ∃ m : Z → CellMenu L H ι,
      (∀ z, (m z).optimal ⟨K z,inferInstance⟩) ∧
      (∀ i, Measurable fun p : Z × X => (m p.1).q i p.2) ∧
      Measurable (fun p : Z × X => (m p.1).p p.2) ∧
      Measurable (fun p : Z × X => (m p.1).utility p.2) := by
  letI : Nonempty X := ⟨fun _ => ⟨L,le_rfl,hLH⟩⟩
  let pay : A → ℝ := fun a => a.2.1
  obtain ⟨a,ha,hus,hvalid,hpay⟩ := measurable_menu_outcome uC
    uCont pay (continuous_subtype_val.comp continuous_snd) (fun a => a.2.2.1)
  let f : X × M → ℝ := fun p => pay (a (p.1,p.2.1))
  have hf : UpperSemicontinuous f := hus.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))
  have hrev := usc_probability_integral f hf (contractCap L H ι)
    (fun _ => (a _).2.2.1) (fun _ => (a _).2.2.2)
  letI : MeasurableSpace (ProbabilityMeasure X) := borel _
  letI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  obtain ⟨s,hsm,hs⟩ := compact_USC_argmax _ hrev
  let P : Z → ProbabilityMeasure X := fun z => ⟨K z,inferInstance⟩
  have hmP : Measurable P := kernel_weak_law_measurable K
  let m : Z → CellMenu L H ι := fun z => selectedCellMenu a ha hvalid (s (P z))
  let b : Z × X → A := fun p => a (p.2,(s (P p.1)).1)
  have hmb : Measurable b := ha.comp (measurable_snd.prodMk
    (measurable_subtype_coe.comp (hsm.comp (hmP.comp measurable_fst))))
  have hq (i : ι) : Measurable (fun p : Z × X => (m p.1).q i p.2) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_fst.comp hmb))
  have hmp : Measurable (fun p : Z × X => (m p.1).p p.2) :=
    measurable_subtype_coe.comp (measurable_snd.comp hmb)
  refine ⟨m,?_,hq,hmp,?_⟩
  · intro z other
    obtain ⟨C,hC⟩ := signed_menu_dominated other a hvalid hpay
    have hi := cell_payment_integrable hLH other (P z)
    have hi' := cell_payment_integrable hLH (selectedCellMenu a ha hvalid C) (P z)
    have hh : other.profit (P z) ≤ (selectedCellMenu a ha hvalid C).profit (P z) :=
      integral_mono hi hi' hC
    exact hh.trans (hs (P z) C)
  · unfold CellMenu.utility
    exact (Finset.measurable_sum _ fun i _ =>
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)).mul (hq i)).sub hmp

end
end ResearchNotes.CountervailingPower
