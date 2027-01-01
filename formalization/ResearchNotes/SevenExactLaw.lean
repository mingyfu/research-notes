import ResearchNotes.SevenUnboundedPrices

/-! Exact finite-support witnesses embedded in the actual measurable quote
domain, preserving Bayesian consistency and every nonnegative deviation. -/

open MeasureTheory Set
open scoped BigOperators ENNReal
open ResearchNotes.FiniteEquilibrium
namespace ResearchNotes.DistributivePower.SevenParameters
noncomputable section
set_option maxHeartbeats 1000000

namespace RawPriceProfile
variable {K : SevenParameters} {P : Type*} [MeasurableSpace P] [Nonempty P]
variable {δ δ' : ℝ}

/-- Enlarging the error does not change any strategy, law or payoff. -/
def weaken (A : RawPriceProfile K δ (P:=P)) (h : δ ≤ δ') :
    RawPriceProfile K δ' (P:=P) where
  x := A.x
  d := A.d
  h := A.h
  σ := A.σ
  x_meas := A.x_meas
  d_meas := A.d_meas
  h_meas := A.h_meas
  x_nonneg := A.x_nonneg
  full := A.full
  d_range := A.d_range
  bounds := A.bounds
  buyer := fun k p => (A.buyer k p).trans h
  seller := fun i p => (A.seller i p).trans h
  bayes := A.bayes

@[simp] theorem weaken_buyerPayoff (A : RawPriceProfile K δ (P:=P)) (h : δ ≤ δ') :
    (A.weaken h).buyerPayoff = A.buyerPayoff := rfl
@[simp] theorem weaken_sellerPayoff (A : RawPriceProfile K δ (P:=P)) (h : δ ≤ δ') :
    (A.weaken h).sellerPayoff = A.sellerPayoff := rfl
end RawPriceProfile

variable (K : SevenParameters)
private theorem pos_column (k : Fin 3) : 0 < K.game.columnMass k := by
  fin_cases k <;> simp [game,Game.columnMass,sevenGame,sevenMass,Fin.sum_univ_three]
  · exact add_pos (add_pos K.ha K.hm) K.hu
  · exact add_pos K.hu K.ht
  · exact add_pos (mul_pos K.hj K.hu) K.he

private theorem pos_row (i : Fin 3) : 0 < K.game.rowMass i := by
  fin_cases i <;> simp [game,Game.rowMass,sevenGame,sevenMass,Fin.sum_univ_three]
  · exact K.ha
  · exact add_pos (add_pos K.hm K.hu) (mul_pos K.hj K.hu)
  · exact add_pos (add_pos K.hu K.ht) K.he

private theorem occupied_bounds (i k : Fin 3) (h : 0 < K.game.mass i k) :
    K.game.value i k ∈ Icc (K.lowMean k) (K.highMean k) := by
  have hpv : K.p ≤ K.v := K.hpT.le.trans (K.hTb.trans K.hbv.le)
  have hpb : K.p ≤ K.b := K.hpT.le.trans K.hTb
  fin_cases i <;> fin_cases k <;>
    simp_all [game,sevenGame,sevenMass,cellMean,lowMean,highMean,hpv,hpb,K.hbv.le]

private abbrev Quote := Ici (0:ℝ)

private def lowQuote : Quote := ⟨K.p,K.hp.le⟩
private def highQuote : Quote := ⟨K.b,K.hp.le.trans (K.hpT.le.trans K.hTb)⟩
private theorem low_ne_high : K.lowQuote ≠ K.highQuote := by
  intro h
  exact (K.hpT.trans_le K.hTb).ne (congrArg Subtype.val h)

/-- The two atoms explicitly carry the original row masses. -/
private def atomicLaw (σ : Fin 3 → ℝ → ℝ) (i : Fin 3) : Measure Quote :=
  ENNReal.ofReal (σ i K.p) • Measure.dirac K.lowQuote +
  ENNReal.ofReal (σ i K.b) • Measure.dirac K.highQuote

variable {K}
variable {σ d h : Fin 3 → ℝ → ℝ}
variable (E : K.game.Exact {K.p,K.b} σ d h)
include E

private theorem two_sum (i : Fin 3) : σ i K.p + σ i K.b = 1 := by
  simpa [Finset.sum_pair (K.hpT.trans_le K.hTb).ne] using E.law_sum i

private theorem atomic_prob (i : Fin 3) : IsProbabilityMeasure (K.atomicLaw σ i) := by
  constructor
  change (ENNReal.ofReal (σ i K.p) • Measure.dirac K.lowQuote +
    ENNReal.ofReal (σ i K.b) • Measure.dirac K.highQuote) univ = 1
  simp only [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (E.law_nonneg i _) (E.law_nonneg i _),two_sum E,ENNReal.ofReal_one]

private theorem atomic_ae (i : Fin 3) :
    ∀ᵐ q ∂(K.atomicLaw σ i), q = K.lowQuote ∨ q = K.highQuote := by
  rw [atomicLaw,ae_add_measure_iff]
  constructor <;> exact Measure.ae_smul_measure (by simp) _

private theorem atomic_singleton (i : Fin 3) (q : Quote)
    (hq : q = K.lowQuote ∨ q = K.highQuote) :
    (K.atomicLaw σ i).real {q} = σ i q := by
  rcases hq with rfl | rfl
  · have hz : K.highQuote ∉ ({K.lowQuote} : Set Quote) := by simpa using K.low_ne_high.symm
    simp only [Measure.real,atomicLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    rw [Measure.dirac_apply_of_mem (mem_singleton _),Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem hz,mul_zero,add_zero,mul_one,ENNReal.toReal_ofReal (E.law_nonneg i _)]
    rfl
  · have hz : K.lowQuote ∉ ({K.highQuote} : Set Quote) := by simpa using K.low_ne_high
    simp only [Measure.real,atomicLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    rw [Measure.dirac_apply_of_mem (mem_singleton _),Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem hz,mul_zero,zero_add,mul_one,ENNReal.toReal_ofReal (E.law_nonneg i _)]
    rfl

/-- The identity is stated without dividing by the common atomic mass. -/
private theorem atomic_density (i : Fin 3) (q : Quote)
    (hq : q = K.lowQuote ∨ q = K.highQuote) :
    σ i q = rowDensity (K.atomicLaw σ) i q * (commonLaw (K.atomicLaw σ)).real {q} := by
  have H := (rowDensity_laws (K.atomicLaw σ) (atomic_prob E) i).2.2.2.2
    (({q} : Set Quote).indicator (fun _ => (1:ℝ)))
  rw [integral_indicator (measurableSet_singleton q)] at H
  have he : (fun s => ({q} : Set Quote).indicator (fun _ => (1:ℝ)) s *
      rowDensity (K.atomicLaw σ) i s) =
      ({q} : Set Quote).indicator (rowDensity (K.atomicLaw σ) i) := by
    funext s; by_cases hs : s ∈ ({q} : Set Quote) <;> simp [hs]
  rw [he,integral_indicator (measurableSet_singleton q)] at H
  simp only [integral_const,smul_eq_mul,mul_one] at H
  rw [integral_singleton] at H
  rw [← atomic_singleton E i q hq]
  simpa [mul_comm] using H

private def isAtom (K : SevenParameters) (q : Quote) : Prop := q = K.lowQuote ∨ q = K.highQuote
private instance (q : Quote) : Decidable (K.isAtom q) := Classical.propDecidable _
omit E in
private theorem atom_measurable : MeasurableSet {q : Quote | K.isAtom q} := by
  change MeasurableSet ({K.lowQuote} ∪ {K.highQuote})
  exact (measurableSet_singleton _).union (measurableSet_singleton _)

/-- On unused prices pessimistic, compatible beliefs implement the smallest
exactly obedient acceptance. At the two quoted prices retain the original
witness's response. -/
private def exactD (K : SevenParameters) (d : Fin 3 → ℝ → ℝ) (k : Fin 3) (q : Quote) : ℝ :=
  if K.isAtom q then d k q else if (q:ℝ) < K.lowMean k then 1 else 0
private def exactH (K : SevenParameters) (h : Fin 3 → ℝ → ℝ) (k : Fin 3) (q : Quote) : ℝ :=
  if K.isAtom q then h k q else K.lowMean k

omit E in
private theorem piecewise_atoms_measurable (K : SevenParameters) (f : Quote → ℝ) (g : Quote → ℝ)
    (hg : Measurable g) :
    Measurable (fun q => if K.isAtom q then f q else g q) := by
  have hfun : (fun q => if K.isAtom q then f q else g q) =
      ({K.lowQuote} : Set Quote).piecewise (fun _ => f K.lowQuote)
        (({K.highQuote} : Set Quote).piecewise (fun _ => f K.highQuote) g) := by
    funext q
    by_cases hl : q = K.lowQuote
    · subst q; simp [isAtom]
    · by_cases hh : q = K.highQuote
      · subst q; simp [isAtom,hl]
      · simp [isAtom,hl,hh]
  rw [hfun]
  exact measurable_const.piecewise (measurableSet_singleton _)
    (measurable_const.piecewise (measurableSet_singleton _) hg)

private theorem d_le (k : Fin 3) (q : Quote) : K.exactD d k q ≤ d k q := by
  unfold exactD
  split
  · exact le_rfl
  · split
    · rename_i hlt
      have hb := E.no_signaling k q (K.lowMean k) (K.highMean k)
        (K.pos_column k) q.property (fun i => K.occupied_bounds i k)
      rw [E.accept_of_lt (K.pos_column k) q.property (hlt.trans_le hb.1)]
    · exact (E.accept_range k q).1

private theorem atomic_integral (i : Fin 3) (f : Quote → ℝ) :
    (∫ q, f q ∂(K.atomicLaw σ i)) =
      σ i K.p * f K.lowQuote + σ i K.b * f K.highQuote := by
  rw [atomicLaw,integral_add_measure]
  · simp [integral_smul_measure,ENNReal.toReal_ofReal (E.law_nonneg i _),smul_eq_mul]
  · exact (integrable_dirac (by simp : ‖f K.lowQuote‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp : ‖f K.highQuote‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top

/-- Actual exact equilibrium on the nonnegative real price domain,
not just a finite support notation. -/
theorem exact_raw_witness :
    Nonempty (RawPriceProfile K 0 (P:=Quote)) := by
  classical
  let μ := K.atomicLaw σ
  let D := K.exactD d
  let H := K.exactH h
  letI : ∀ i, IsProbabilityMeasure (μ i) := atomic_prob E
  letI : IsFiniteMeasure (commonLaw μ) := by unfold commonLaw; infer_instance
  refine ⟨{
    x := Subtype.val
    d := D
    h := H
    σ := fun i => ⟨μ i,inferInstance⟩
    x_meas := measurable_subtype_coe
    d_meas := fun k => K.piecewise_atoms_measurable _ _
      (measurable_const.piecewise (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const)
    h_meas := fun k => K.piecewise_atoms_measurable _ _ measurable_const
    x_nonneg := fun q => q.property
    full := fun r hr => ⟨⟨r,hr⟩,rfl⟩
    d_range := ?_
    bounds := ?_
    buyer := ?_
    seller := ?_
    bayes := ?_ }⟩
  · intro k q
    change K.exactD d k q ∈ Icc (0:ℝ) 1
    unfold exactD; split <;> first | exact E.accept_range _ _ | split <;> norm_num
  · intro k q
    change K.exactH h k q ∈ Icc (K.lowMean k) (K.highMean k)
    unfold exactH; split
    · exact E.no_signaling k q _ _ (K.pos_column k) q.property (fun i => K.occupied_bounds i k)
    · exact ⟨le_rfl,K.low_le_high k⟩
  · intro k q
    change max (K.exactH h k q-q) 0 - K.exactD d k q*(K.exactH h k q-q) ≤ 0
    unfold exactD exactH
    by_cases hq : K.isAtom q
    · rw [if_pos hq,if_pos hq]; linarith [E.buyer k q (K.pos_column k) q.property]
    · rw [if_neg hq,if_neg hq]; split
      · rename_i ht
        rw [max_eq_left (sub_nonneg.mpr ht.le)]; ring_nf; norm_num
      · rename_i ht
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))]; simp
  · intro i q
    change (q:ℝ)*(∑ k, K.game.mass i k*D k q) -
       (∫ r, (r:ℝ)*(∑ k, K.game.mass i k*D k r) ∂(μ i)) ≤ 0
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (d_le E k q) (K.game.mass_nonneg i k))
    have hd := mul_le_mul_of_nonneg_left hsum q.property
    have hbest := E.seller i q (K.pos_row i) q.property
    rw [atomic_integral E]
    have hDlo (k : Fin 3) : D k K.lowQuote = d k K.p := by simp [D,exactD,isAtom,lowQuote]
    have hDhi (k : Fin 3) : D k K.highQuote = d k K.b := by simp [D,exactD,isAtom,highQuote]
    change (q:ℝ)*(∑ k, K.game.mass i k*D k q) -
      (σ i K.p*(K.p*∑ k, K.game.mass i k*D k K.lowQuote) +
       σ i K.b*(K.b*∑ k, K.game.mass i k*D k K.highQuote)) ≤ 0
    simp only [hDlo,hDhi]
    simp only [Game.realized,Finset.sum_pair (K.hpT.trans_le K.hTb).ne,Game.revenue] at hbest
    exact sub_nonpos.mpr (hd.trans hbest)
  · intro k
    change ∀ᵐ q ∂(commonLaw μ),
      H k q*(∑ i, K.game.mass i k*rowDensity μ i q) =
      ∑ i, K.game.mass i k*rowDensity μ i q*K.game.value i k
    have hae : ∀ᵐ q ∂(commonLaw μ), K.isAtom q := by
      simp only [commonLaw,ae_add_measure_iff]
      exact ⟨⟨atomic_ae E 0,atomic_ae E 1⟩,atomic_ae E 2⟩
    have havoid (r : Quote) : ∀ᵐ q ∂(commonLaw μ),
        q = r → 0 < (commonLaw μ).real {q} := by
      by_cases hr : 0 < (commonLaw μ).real {r}
      · exact ae_of_all _ (fun q hq => hq ▸ hr)
      · have hz : (commonLaw μ) {r} = 0 :=
          (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
            (le_antisymm (le_of_not_gt hr) ENNReal.toReal_nonneg)
        have hn : ∀ᵐ q ∂(commonLaw μ), q ∉ ({r} : Set Quote) := by
          rw [ae_iff]; simpa using hz
        exact hn.mono fun q hq he => False.elim (hq (by simpa [he]))
    filter_upwards [hae,havoid K.lowQuote,havoid K.highQuote] with q hq hl hh
    have hH : H k q = h k q := by simp [H,exactH,hq]
    rw [hH]
    have hpos : 0 < (commonLaw μ).real {q} := hq.elim hl hh
    have hρ (i : Fin 3) := atomic_density E i q hq
    have hJ : 0 ≤ K.game.joint σ k q := Finset.sum_nonneg fun i _ =>
      mul_nonneg (K.game.mass_nonneg i k) (E.law_nonneg i q)
    have hbayes : K.game.joint σ k q * h k q = K.game.moment σ k q := by
      rcases eq_or_lt_of_le hJ with hz | hp
      · have hzero (i : Fin 3) : K.game.mass i k*σ i q = 0 := by
          apply le_antisymm _ (mul_nonneg (K.game.mass_nonneg i k) (E.law_nonneg i q))
          have hh := Finset.single_le_sum (fun j _ => mul_nonneg (K.game.mass_nonneg j k) (E.law_nonneg j q)) (Finset.mem_univ i)
          exact hh.trans_eq hz.symm
        rw [← hz,zero_mul,Game.moment]
        simp only [hzero,zero_mul,Finset.sum_const_zero]
      · exact E.bayes k q hp
    apply (mul_right_cancel₀ hpos.ne')
    simp only [Game.joint,Game.moment,Fin.sum_univ_three] at hbayes
    simp only [Fin.sum_univ_three]
    simp_rw [hρ] at hbayes
    linear_combination hbayes

end
end ResearchNotes.DistributivePower.SevenParameters
