import ResearchNotes.CompactArgmax
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology

/-! Compact menus, continuous indirect utility, and upper-semicontinuous
maximum payments among utility-maximizing contracts. -/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace ResearchNotes
noncomputable section
set_option maxHeartbeats 1500000

instance compactMenuMeasurableSpace {A : Type*} [MetricSpace A] : MeasurableSpace (NonemptyCompacts A) := borel _
instance compactMenuBorelSpace {A : Type*} [MetricSpace A] : BorelSpace (NonemptyCompacts A) := ⟨rfl⟩
variable {A X : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
  [MeasurableSpace A] [BorelSpace A] [MetricSpace X]

theorem compact_menu_graph_closed :
    IsClosed {p : NonemptyCompacts A × A | p.2 ∈ p.1} := by
  have hc : Continuous (fun p : NonemptyCompacts A × A => Metric.infDist p.2 (p.1 : Set A)) :=
    Metric.lipschitz_infDist.continuous.comp continuous_swap
  have he : {p : NonemptyCompacts A × A | p.2 ∈ p.1} =
      (fun p : NonemptyCompacts A × A => Metric.infDist p.2 (p.1 : Set A)) ⁻¹' {0} := by
    ext p
    exact p.1.isCompact.isClosed.mem_iff_infDist_zero p.1.nonempty
  rw [he]
  exact isClosed_singleton.preimage hc

theorem compact_menu_max_exists (u : X × A → ℝ) (hu : Continuous u)
    (x : X) (M : NonemptyCompacts A) :
    ∃ a ∈ M, ∀ b ∈ M, u (x,b) ≤ u (x,a) := by
  obtain ⟨a,ha,hm⟩ := M.isCompact.exists_isMaxOn M.nonempty
    (hu.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact ⟨a,ha,fun b hb => hm hb⟩

def menuUtility (u : X × A → ℝ) (hu : Continuous u) (p : X × NonemptyCompacts A) : ℝ :=
  u (p.1, Classical.choose (compact_menu_max_exists u hu p.1 p.2))

theorem menuUtility_max (u : X × A → ℝ) (hu : Continuous u) (p : X × NonemptyCompacts A) :
    ∃ a ∈ p.2, u (p.1,a) = menuUtility u hu p ∧ ∀ b ∈ p.2, u (p.1,b) ≤ menuUtility u hu p := by
  exact ⟨Classical.choose (compact_menu_max_exists u hu p.1 p.2),
    (Classical.choose_spec (compact_menu_max_exists u hu p.1 p.2)).1,rfl,
    (Classical.choose_spec (compact_menu_max_exists u hu p.1 p.2)).2⟩

theorem menuUtility_continuous (u : X × A → ℝ) (hu : Continuous u) :
    Continuous (menuUtility u hu) := by
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro v
    rw [isOpen_prod_iff]
    intro x M hv
    obtain ⟨a,ha,he,_⟩ := menuUtility_max u hu (x,M)
    have hpos : (x,a) ∈ u ⁻¹' Ioi v := by change v < u (x,a); rwa [he]
    obtain ⟨U,V,hU,hV,hx,hav,hsub⟩ := isOpen_prod_iff.mp (isOpen_Ioi.preimage hu) x a hpos
    refine ⟨U,{K : NonemptyCompacts A | ((K : Set A) ∩ V).Nonempty},
      hU,NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV,hx,⟨a,ha,hav⟩,?_⟩
    rintro ⟨z,K⟩ ⟨hz,hK⟩
    obtain ⟨b,hb,hbv⟩ := hK
    obtain ⟨_,_,_,hmax⟩ := menuUtility_max u hu (z,K)
    exact lt_of_lt_of_le (hsub (show (z,b) ∈ U ×ˢ V from ⟨hz,hbv⟩)) (hmax b hb)
  · rw [upperSemicontinuous_iff_isClosed_preimage]
    intro v
    have he : menuUtility u hu ⁻¹' Ici v = Prod.fst ''
        ({p : (X × NonemptyCompacts A) × A | p.2 ∈ p.1.2} ∩
          {p : (X × NonemptyCompacts A) × A | v ≤ u (p.1.1,p.2)}) := by
      ext p
      constructor
      · intro hp
        obtain ⟨a,ha,he,_⟩ := menuUtility_max u hu p
        exact ⟨(p,a),⟨ha,hp.trans he.symm.le⟩,rfl⟩
      · rintro ⟨⟨q,a⟩,⟨ha,hv⟩,rfl⟩
        obtain ⟨_,_,_,hmax⟩ := menuUtility_max u hu q
        exact hv.trans (hmax a ha)
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ ((compact_menu_graph_closed.preimage
      (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).inter
        (isClosed_le continuous_const (hu.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))

variable [MeasurableSpace X] [BorelSpace X]

/-- Select a utility-maximizing contract that pays the largest amount
among utility maximizers; its payment is jointly USC. -/
theorem measurable_menu_outcome (u : X × A → ℝ) (hu : Continuous u)
    (pay : A → ℝ) (hp : Continuous pay) (h0 : ∀ a, 0 ≤ pay a) :
    ∃ a : X × NonemptyCompacts A → A, Measurable a ∧
      UpperSemicontinuous (fun p => pay (a p)) ∧
      (∀ p, a p ∈ p.2 ∧ u (p.1,a p) = menuUtility u hu p) ∧
      ∀ p b, b ∈ p.2 → u (p.1,b) = menuUtility u hu p → pay b ≤ pay (a p) := by
  classical
  let G : Set ((X × NonemptyCompacts A) × A) :=
    {p | p.2 ∈ p.1.2 ∧ u (p.1.1,p.2) = menuUtility u hu p.1}
  have hG : IsClosed G := (compact_menu_graph_closed.preimage
    (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).inter
      (isClosed_eq (hu.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        ((menuUtility_continuous u hu).comp continuous_fst))
  let f : (X × NonemptyCompacts A) × A → ℝ := fun p => if p ∈ G then pay p.2 else -1
  have hf : UpperSemicontinuous f := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro v
    by_cases hv : v ≤ -1
    · have he : f ⁻¹' Ici v = univ := by
        ext p
        simp only [mem_preimage,mem_Ici,mem_univ,iff_true]
        unfold f
        split <;> linarith [h0 p.2]
      rw [he]
      exact isClosed_univ
    · have he : f ⁻¹' Ici v = G ∩ {p | v ≤ pay p.2} := by
        ext p
        simp only [mem_preimage,mem_Ici,mem_inter_iff,mem_setOf_eq]
        unfold f
        by_cases h : p ∈ G <;> simp [h,hv]
      rw [he]
      exact hG.inter (isClosed_le continuous_const (hp.comp continuous_snd))
  obtain ⟨a,ha,ham⟩ := compact_USC_argmax f hf
  have hvalid (p : X × NonemptyCompacts A) : (p,a p) ∈ G := by
    obtain ⟨b,hb,he,_⟩ := menuUtility_max u hu p
    have hbG : (p,b) ∈ G := ⟨hb,he⟩
    by_contra h
    have hh := ham p b
    simp only [f,if_pos hbG,if_neg h] at hh
    linarith [h0 b]
  obtain ⟨v,hv,hm⟩ := compact_restricted_maximum f hf univ isClosed_univ univ_nonempty
  have he : (fun p => pay (a p)) = v := by
    funext p
    obtain ⟨b,_,hb,hmax⟩ := hm p
    have h1 := ham p b
    have h2 := hmax (a p) (mem_univ _)
    simp only [f,if_pos (hvalid p)] at h1 h2
    linarith
  refine ⟨a,ha,he.symm ▸ hv,fun p => hvalid p,?_⟩
  intro p b hb heq
  have hg : (p,b) ∈ G := ⟨hb,heq⟩
  simpa only [f,if_pos hg,if_pos (hvalid p)] using ham p b

end
end ResearchNotes
