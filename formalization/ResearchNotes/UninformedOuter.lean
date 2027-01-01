import ResearchNotes.PayoffOuter
import ResearchNotes.SevenFreeMatching
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The outer triangle with neither trader initially informed. The abstract
probability space carries the actual value, quote and both observations.
At exact equilibrium, conditional deviation optimality is sufficient;
only exact equilibria are needed for the outer bound of robust
implementation, since existence at zero tolerance is part of Definition 2.
-/

open MeasureTheory Set
namespace ResearchNotes.DistributivePower
noncomputable section

/-- E1--E4 in conditional-expectation form on the actual joint law. The
buyer posterior is the conditional mean of actual value: in the model,
conditional independence of the seller's quote given his observation
identifies this with the iterated cell-mean posterior. -/
theorem uninformed_exact_outer {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z p : Ω → ℝ) (d h : ℝ → Ω → ℝ)
    (sObs bPriceObs : MeasurableSpace Ω)
    (hsObs : sObs ≤ mΩ) (hbObs : bPriceObs ≤ mΩ)
    {k H : ℝ} (hk : 0 ≤ k) (hZ : Measurable[mΩ] Z) (hp : Measurable[mΩ] p)
    (hval : ∀ᵐ ω ∂μ, Z ω ∈ Icc k H)
    (hp0 : ∀ᵐ ω ∂μ, 0 ≤ p ω)
    (hdP : Measurable[bPriceObs] (fun ω => d (p ω) ω))
    (hhP : Measurable[mΩ] (fun ω => h (p ω) ω))
    (hd : ∀ x, Measurable[mΩ] (d x))
    (hbuy : ∀ᵐ ω ∂μ, ∀ x ≥ 0, d x ω ∈ Icc (0:ℝ) 1 ∧
      h x ω ∈ Icc k H ∧ max (h x ω-x) 0 ≤ d x ω*(h x ω-x))
    (hBayes : μ[Z | bPriceObs] =ᵐ[μ] fun ω => h (p ω) ω)
    (hseller : ∀ x ≥ 0,
      μ[(fun ω => x*d x ω) | sObs] ≤ᵐ[μ]
        μ[(fun ω => p ω*d (p ω) ω) | sObs]) :
    (∫ ω, d (p ω) ω*(Z ω-p ω) ∂μ, ∫ ω, p ω*d (p ω) ω ∂μ) ∈
      surplusTriangle (∫ ω, Z ω ∂μ) k := by
  let A := fun ω => d (p ω) ω
  let M := fun ω => h (p ω) ω
  have hA : Measurable[mΩ] A := hdP.mono hbObs le_rfl
  have hH : 0 ≤ H := by
    obtain ⟨x,hx⟩ := hval.exists
    exact hk.trans (hx.1.trans hx.2)
  have hb : ∀ᵐ ω ∂μ, Z ω ∈ Icc (0:ℝ) H ∧ M ω ∈ Icc (0:ℝ) H ∧
      0 ≤ p ω ∧ A ω ∈ Icc (0:ℝ) 1 ∧ A ω*(p ω-M ω) ≤ 0 := by
    filter_upwards [hval,hp0,hbuy] with ω hV hpω hB
    obtain ⟨ha,hm,ho⟩ := hB (p ω) hpω
    exact ⟨⟨hk.trans hV.1,hV.2⟩,⟨hk.trans hm.1,hm.2⟩,hpω,ha,
      by dsimp [A,M]; linarith [ho,le_max_right (h (p ω) ω-p ω) 0]⟩
  have hiZ : Integrable Z μ :=
    (integrable_const H).mono' hZ.aestronglyMeasurable
      (hval.mono fun ω hw => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hk.trans hw.1)]; exact hw.2)
  have hiAZ : Integrable (fun ω => A ω*Z ω) μ := by
    apply (integrable_const H).mono' (hA.mul hZ).aestronglyMeasurable
    filter_upwards [hb] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.2.2.2.1.1 hw.1.1),mul_comm]
    exact (mul_le_of_le_one_right hw.1.1 hw.2.2.2.1.2).trans hw.1.2
  letI : IsFiniteMeasure (μ.trim hbObs) := isFiniteMeasure_trim (μ:=μ) hbObs
  have hBayesTest : (∫ ω, A ω*Z ω ∂μ) = ∫ ω, A ω*M ω ∂μ := by
    have hpull := condExp_mul_of_aestronglyMeasurable_left
      hdP.aestronglyMeasurable hiAZ hiZ
    calc
      _ = ∫ ω, μ[(fun ω => A ω*Z ω) | bPriceObs] ω ∂μ :=
        (integral_condExp hbObs).symm
      _ = ∫ ω, A ω*M ω ∂μ := integral_congr_ae (hpull.trans
        (hBayes.mono fun ω he => by simp [Pi.mul_apply,A,M,he]))
  obtain ⟨hpay,hnet,hB,hW⟩ :=
    @payoff_outer_bounds Ω mΩ μ _ Z M p A H 0 hH le_rfl hZ hhP hp hA hb hBayesTest
  let S := ∫ ω, p ω*A ω ∂μ
  have hS0 : 0 ≤ S := integral_nonneg_of_ae
    (hb.mono fun ω hw => mul_nonneg hw.2.2.1 hw.2.2.2.1.1)
  have hsafe (x : ℝ) (hx : 0 ≤ x) (hxk : x < k) : x ≤ S := by
    have haccept : ∀ᵐ ω ∂μ, d x ω = 1 := by
      filter_upwards [hbuy] with ω hB
      obtain ⟨ha,hm,ho⟩ := hB x hx
      have hlt : x < h x ω := hxk.trans_le hm.1
      rw [max_eq_left (sub_nonneg.mpr hlt.le)] at ho
      have hh : 1*(h x ω-x) ≤ d x ω*(h x ω-x) := by simpa using ho
      exact le_antisymm ha.2 ((le_of_mul_le_mul_right hh (sub_pos.mpr hlt)))
    have he : (fun ω => x*d x ω) =ᵐ[μ] fun _ => x := by
      filter_upwards [haccept] with ω h; simp [h]
    have hi : Integrable (fun ω => x*d x ω) μ :=
      (integrable_const x).congr he.symm
    letI : IsFiniteMeasure (μ.trim hsObs) := isFiniteMeasure_trim (μ:=μ) hsObs
    have hr := integral_mono_ae (integrable_condExp (m:=sObs) (f:=fun ω => x*d x ω))
      (integrable_condExp (m:=sObs) (f:=fun ω => p ω*A ω)) (hseller x hx)
    rw [integral_condExp hsObs,integral_condExp hsObs,integral_congr_ae he] at hr
    simpa [S] using hr
  have hSk : k ≤ S := by
    by_contra! hn
    exact (not_le_of_gt (show S < (S+k)/2 by linarith))
      (hsafe ((S+k)/2) (by linarith) (by linarith))
  exact ⟨by simpa [A] using hB,hSk,hW⟩

/-- E3's cell-mean form implies the actual-state posterior by the tower
property whenever the quote adds no value information conditional on the
two observations (the seller's independent randomization property). -/
theorem bayes_from_cell_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z z h : Ω → ℝ)
    (allObs buyerPrice : MeasurableSpace Ω)
    (hall : allObs ≤ mΩ) (hsub : buyerPrice ≤ allObs)
    (hquote : μ[Z | allObs] =ᵐ[μ] z)
    (hBayes : μ[z | buyerPrice] =ᵐ[μ] h) :
    μ[Z | buyerPrice] =ᵐ[μ] h := by
  letI : IsFiniteMeasure (μ.trim hall) := isFiniteMeasure_trim (μ:=μ) hall
  exact (condExp_condExp_of_le (μ:=μ) hsub hall).symm.trans
    ((condExp_congr_ae hquote).trans hBayes)

/-- A robust implementation needs an exact witness for every accuracy.
Thus the general outer bound uses no approximate-equilibrium existence
or compactness claim. -/
theorem robust_outer_of_exact {P : Type*} {E : P → ℝ → Set Payoff} {W k : ℝ}
    (hexact : ∀ p z, z ∈ E p 0 → z ∈ surplusTriangle W k) :
    {z | robustlyImplements E z} ⊆ surplusTriangle W k := by
  intro z hz
  have h (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ surplusTriangle W k, payoffClose ε v z := by
    obtain ⟨p,η,hη,⟨v,hv⟩,hclose⟩ := hz ε hε
    exact ⟨v,hexact p v hv,hclose 0 ⟨le_rfl,hη.le⟩ v hv⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! hn
    obtain ⟨v,hv,hc⟩ := h (-z.1/2) (by linarith)
    linarith [hv.1,(abs_le.mp hc.1).2]
  · by_contra! hn
    obtain ⟨v,hv,hc⟩ := h ((k-z.2)/2) (by linarith)
    linarith [hv.2.1,(abs_le.mp hc.2).2]
  · by_contra! hn
    obtain ⟨v,hv,hc⟩ := h ((z.1+z.2-W)/4) (by linarith)
    linarith [hv.2.2,(abs_le.mp hc.1).1,(abs_le.mp hc.2).1]

end
end ResearchNotes.DistributivePower
