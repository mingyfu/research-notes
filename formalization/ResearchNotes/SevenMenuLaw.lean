import ResearchNotes.SevenMenuBounds
import ResearchNotes.SilentSellerIdentification

/-! Conversion of an almost-sure limiting menu into the pointwise density
representation. Null offers are retained in the deviation menu, while all
row densities can be replaced by zero on one common null set. -/

open MeasureTheory Set Filter
open scoped BigOperators
namespace ResearchNotes.DistributivePower
namespace SevenParameters
noncomputable section
set_option maxHeartbeats 1500000

variable {O : Type*} [MeasurableSpace O] {K : SevenParameters} {ν : Measure O}

/-- The almost-sure conditions of S1.2. The inequalities are unnormalized
Bayes obedience against the two possible buyer actions. -/
structure MenuAE (K : SevenParameters) (ν : Measure O) where
  x : O → ℝ
  d : Fin 3 → O → ℝ
  g : Fin 3 → O → ℝ
  R : Fin 3 → ℝ
  H : ℝ
  x_meas : Measurable x
  d_meas : ∀ k, Measurable (d k)
  x_range : ∀ s, x s ∈ Icc 0 H
  d_range : ∀ k s, d k s ∈ Icc 0 1
  H_v : K.v ≤ H
  full : ∀ r ∈ Icc (0:ℝ) H, ∃ s, x s = r
  g_nonneg : ∀ i s, 0 ≤ g i s
  g_int : ∀ i, Integrable (g i) ν
  g_one : ∀ i, (∫ s, g i s ∂ν) = 1
  min_accept : ∀ k s, x s < (if k = 1 then K.b else K.p) → d k s = 1
  max_reject : ∀ k s, (if k = 1 then K.b else K.v) < x s → d k s = 0
  L_max : ∀ s, K.a*(x s*d 0 s) ≤ R 0
  M_max : ∀ s, K.m*(x s*d 0 s)+K.u*(x s*d 1 s)+K.j*K.u*(x s*d 2 s) ≤ R 1
  G_max : ∀ s, K.u*(x s*d 0 s)+K.t*(x s*d 1 s)+K.e*(x s*d 2 s) ≤ R 2
  L_opt : ∀ᵐ s ∂ν, 0 < g 0 s → K.a*(x s*d 0 s) = R 0
  M_opt : ∀ᵐ s ∂ν, 0 < g 1 s → K.m*(x s*d 0 s)+K.u*(x s*d 1 s)+K.j*K.u*(x s*d 2 s) = R 1
  G_opt : ∀ᵐ s ∂ν, 0 < g 2 s → K.u*(x s*d 0 s)+K.t*(x s*d 1 s)+K.e*(x s*d 2 s) = R 2
  X_buy : ∀ᵐ s ∂ν, 0 < d 0 s →
    K.a*g 0 s*(x s-K.p) ≤ (K.m*g 1 s+K.u*g 2 s)*(K.v-x s)
  X_reject : ∀ᵐ s ∂ν, d 0 s < 1 →
    (K.m*g 1 s+K.u*g 2 s)*(K.v-x s) ≤ K.a*g 0 s*(x s-K.p)
  J_buy : ∀ᵐ s ∂ν, 0 < d 2 s →
    K.j*K.u*g 1 s*(x s-K.p) ≤ K.e*g 2 s*(K.v-x s)
  J_reject : ∀ᵐ s ∂ν, d 2 s < 1 →
    K.e*g 2 s*(K.v-x s) ≤ K.j*K.u*g 1 s*(x s-K.p)

namespace MenuAE
variable (M : MenuAE K ν)

def good (s : O) : Prop :=
  (0 < M.g 0 s → K.a*(M.x s*M.d 0 s) = M.R 0) ∧
  (0 < M.g 1 s → K.m*(M.x s*M.d 0 s)+K.u*(M.x s*M.d 1 s)+K.j*K.u*(M.x s*M.d 2 s) = M.R 1) ∧
  (0 < M.g 2 s → K.u*(M.x s*M.d 0 s)+K.t*(M.x s*M.d 1 s)+K.e*(M.x s*M.d 2 s) = M.R 2) ∧
  (0 < M.d 0 s → K.a*M.g 0 s*(M.x s-K.p) ≤ (K.m*M.g 1 s+K.u*M.g 2 s)*(K.v-M.x s)) ∧
  (M.d 0 s < 1 → (K.m*M.g 1 s+K.u*M.g 2 s)*(K.v-M.x s) ≤ K.a*M.g 0 s*(M.x s-K.p)) ∧
  (0 < M.d 2 s → K.j*K.u*M.g 1 s*(M.x s-K.p) ≤ K.e*M.g 2 s*(K.v-M.x s)) ∧
  (M.d 2 s < 1 → K.e*M.g 2 s*(K.v-M.x s) ≤ K.j*K.u*M.g 1 s*(M.x s-K.p))

theorem ae_good : ∀ᵐ s ∂ν, M.good s := by
  filter_upwards [M.L_opt,M.M_opt,M.G_opt,M.X_buy,M.X_reject,M.J_buy,M.J_reject]
    with s hL hM hG hX hXr hJ hJr
  exact ⟨hL,hM,hG,hX,hXr,hJ,hJr⟩

/-- Changing densities simultaneously on a null set preserves payoffs and
does not delete unused offers or eliminate any deviations. -/
theorem exists_pointwise : ∃ E : OfferEquilibrium K ν,
    E.x = M.x ∧ E.d = M.d ∧ E.R = M.R ∧
      ∀ i, E.g i =ᵐ[ν] M.g i := by
  classical
  let g' (i : Fin 3) (s : O) := if M.good s then M.g i s else 0
  have he (i : Fin 3) : g' i =ᵐ[ν] M.g i := by
    filter_upwards [M.ae_good] with s hs
    simp [g',hs]
  let E : OfferEquilibrium K ν := {
    x := M.x
    d := M.d
    g := g'
    R := M.R
    H := M.H
    x_meas := M.x_meas
    d_meas := M.d_meas
    x_range := M.x_range
    d_range := M.d_range
    H_v := M.H_v
    full := M.full
    g_nonneg := by intro i s; simp only [g']; split <;> simp [M.g_nonneg]
    g_int := fun i => (M.g_int i).congr (he i).symm
    g_one := by intro i; rw [integral_congr_ae (he i),M.g_one]
    min_accept := M.min_accept
    max_reject := M.max_reject
    L_max := M.L_max
    M_max := M.M_max
    G_max := M.G_max
    L_opt := by
      intro s; by_cases h : M.good s
      · simpa [g',h] using h.1
      · simp [g',h]
    M_opt := by
      intro s; by_cases h : M.good s
      · simpa [g',h] using h.2.1
      · simp [g',h]
    G_opt := by
      intro s; by_cases h : M.good s
      · simpa [g',h] using h.2.2.1
      · simp [g',h]
    X_buy := by
      intro s; by_cases h : M.good s
      · simpa [g',h] using h.2.2.2.1
      · simp [g',h]
    X_reject := by
      intro s; by_cases h : M.good s
      · simpa [g',h] using h.2.2.2.2.1
      · simp [g',h]
    J_buy := by
      intro s; by_cases h : M.good s
      · simpa [g',h] using h.2.2.2.2.2.1
      · simp [g',h]
    J_reject := by
      intro s; by_cases h : M.good s
      · simpa [g',h] using h.2.2.2.2.2.2
      · simp [g',h] }
  exact ⟨E,rfl,rfl,rfl,he⟩

def buyerPayoff : ℝ := ∑ k, ∫ s, M.d k s*
  (∑ i, (K.game.mass i k*M.g i s)*K.game.value i k -
    M.x s*(∑ i, K.game.mass i k*M.g i s)) ∂ν

theorem buyerPayoff_congr (E : OfferEquilibrium K ν)
    (hx : E.x = M.x) (hd : E.d = M.d) (hg : ∀ i, E.g i =ᵐ[ν] M.g i) :
    E.buyerPayoff = M.buyerPayoff := by
  rw [E.buyerPayoff_eq_joint,buyerPayoff]
  apply Finset.sum_congr rfl
  intro k _
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr hg] with s hs
  simp only [hx,hd,hs]

/-- The payoff target applies to original a.e. densities, with no condition
on their values on a null set. -/
theorem payoff_bounds (ε p B : ℝ)
    (h : ∀ E : OfferEquilibrium K ν,
      |(∑ i, E.R i)-p| < ε ∧ |E.buyerPayoff-B| < ε) :
    |(∑ i, M.R i)-p| < ε ∧ |M.buyerPayoff-B| < ε := by
  obtain ⟨E,hx,hd,hR,hg⟩ := M.exists_pointwise
  have hh := h E
  rwa [hR,M.buyerPayoff_congr E hx hd hg] at hh

end MenuAE

/-- Radon–Nikodym row densities relative to the sum of all three laws. -/
def commonLaw (σ : Fin 3 → Measure O) : Measure O := σ 0 + σ 1 + σ 2

def rowDensity (σ : Fin 3 → Measure O) (i : Fin 3) (s : O) : ℝ :=
  ((σ i).rnDeriv (commonLaw σ) s).toReal

theorem row_le_common (σ : Fin 3 → Measure O) (i : Fin 3) : σ i ≤ commonLaw σ := by
  fin_cases i
  · change σ 0 ≤ σ 0 + σ 1 + σ 2
    exact (Measure.le_add_right (le_rfl : σ 0 ≤ σ 0)).trans (Measure.le_add_right le_rfl)
  · change σ 1 ≤ σ 0 + σ 1 + σ 2
    exact (Measure.le_add_left (le_rfl : σ 1 ≤ σ 1)).trans (Measure.le_add_right le_rfl)
  · change σ 2 ≤ σ 0 + σ 1 + σ 2
    exact Measure.le_add_left le_rfl

/-- Densities integrate to one and represent actual row laws. This lemma does
not require atomlessness or that the laws have finite support. -/
theorem rowDensity_laws (σ : Fin 3 → Measure O) (hp : ∀ i, IsProbabilityMeasure (σ i)) :
    ∀ i, Measurable (rowDensity σ i) ∧ (∀ s, 0 ≤ rowDensity σ i s) ∧
      Integrable (rowDensity σ i) (commonLaw σ) ∧
      (∫ s, rowDensity σ i s ∂(commonLaw σ)) = 1 ∧
      ∀ f : O → ℝ, (∫ s, f s ∂(σ i)) =
        ∫ s, f s*rowDensity σ i s ∂(commonLaw σ) := by
  intro i
  letI : ∀ i, IsProbabilityMeasure (σ i) := hp
  letI : IsFiniteMeasure (commonLaw σ) := by
    unfold commonLaw
    infer_instance
  have hac := Measure.absolutelyContinuous_of_le (row_le_common σ i)
  have hme := (Measure.measurable_rnDeriv (σ i) (commonLaw σ))
  have hi : Integrable (rowDensity σ i) (commonLaw σ) :=
    integrable_toReal_of_lintegral_ne_top hme.aemeasurable
      ((Measure.lintegral_rnDeriv_le (μ := σ i) (ν := commonLaw σ)).trans_lt (measure_lt_top _ _)).ne
  have hrepr (f : O → ℝ) : (∫ s, f s ∂(σ i)) =
        ∫ s, f s*rowDensity σ i s ∂(commonLaw σ) := by
    simpa [rowDensity,smul_eq_mul,mul_comm] using
      (integral_rnDeriv_smul (f := f) hac).symm
  refine ⟨hme.ennreal_toReal,fun _ => ENNReal.toReal_nonneg,hi,?_,hrepr⟩
  simpa using (hrepr (fun _ => 1)).symm

/-- A condition which holds a.e. under the actual row law holds wherever
that row has positive density, a.e. under the common reference law. -/
theorem row_ae_of_density (σ : Fin 3 → Measure O) (hp : ∀ i, IsProbabilityMeasure (σ i))
    (i : Fin 3) {P : O → Prop} (h : ∀ᵐ s ∂(σ i), P s) :
    ∀ᵐ s ∂(commonLaw σ), 0 < rowDensity σ i s → P s := by
  letI : ∀ i, IsProbabilityMeasure (σ i) := hp
  letI : IsFiniteMeasure (commonLaw σ) := by
    unfold commonLaw
    infer_instance
  have hac := Measure.absolutelyContinuous_of_le (row_le_common σ i)
  rw [← Measure.withDensity_rnDeriv_eq _ _ hac] at h
  have he := (ae_withDensity_iff (Measure.measurable_rnDeriv (σ i) (commonLaw σ))).mp h
  filter_upwards [he] with s hs hpos
  apply hs
  by_contra! hh
  simp [rowDensity,hh] at hpos



/-- The limiting menu of S1.2 for the actual seven-cell game. The seller
conditions are expressed under the original row laws, and buyer
obedience uses the Radon–Nikodym posterior weights. -/
structure RowLawMenu (K : SevenParameters) (O : Type*) [MeasurableSpace O] where
  x : O → ℝ
  d : Fin 3 → O → ℝ
  σ : Fin 3 → Measure O
  R : Fin 3 → ℝ
  H : ℝ
  x_meas : Measurable x
  d_meas : ∀ k, Measurable (d k)
  x_range : ∀ s, x s ∈ Icc 0 H
  d_range : ∀ k s, d k s ∈ Icc 0 1
  H_v : K.v ≤ H
  full : ∀ r ∈ Icc (0:ℝ) H, ∃ s, x s = r
  prob : ∀ i, IsProbabilityMeasure (σ i)
  min_accept : ∀ k s, x s < (if k = 1 then K.b else K.p) → d k s = 1
  max_reject : ∀ k s, (if k = 1 then K.b else K.v) < x s → d k s = 0
  max_rev : ∀ i s, x s*(∑ k, K.game.mass i k*d k s) ≤ R i
  opt_rev : ∀ i, ∀ᵐ s ∂(σ i), x s*(∑ k, K.game.mass i k*d k s) = R i
  buyer_buy : ∀ k, ∀ᵐ s ∂(commonLaw σ), 0 < d k s →
    0 ≤ ∑ i, K.game.mass i k*rowDensity σ i s*(K.game.value i k-x s)
  buyer_reject : ∀ k, ∀ᵐ s ∂(commonLaw σ), d k s < 1 →
    (∑ i, K.game.mass i k*rowDensity σ i s*(K.game.value i k-x s)) ≤ 0

namespace RowLawMenu
variable (M : RowLawMenu K O)

theorem toAE : ∃ E : MenuAE K (commonLaw M.σ),
    E.x = M.x ∧ E.d = M.d ∧ E.R = M.R ∧ E.g = rowDensity M.σ := by
  let E : MenuAE K (commonLaw M.σ) := {
    x := M.x
    d := M.d
    g := rowDensity M.σ
    R := M.R
    H := M.H
    x_meas := M.x_meas
    d_meas := M.d_meas
    x_range := M.x_range
    d_range := M.d_range
    H_v := M.H_v
    full := M.full
    g_nonneg := fun i => (rowDensity_laws M.σ M.prob i).2.1
    g_int := fun i => (rowDensity_laws M.σ M.prob i).2.2.1
    g_one := fun i => (rowDensity_laws M.σ M.prob i).2.2.2.1
    min_accept := M.min_accept
    max_reject := M.max_reject
    L_max := by
      intro s
      have hh := M.max_rev 0 s
      simp [game,sevenGame,sevenMass,Fin.sum_univ_three] at hh
      nlinarith only [hh]
    M_max := by
      intro s
      have hh := M.max_rev 1 s
      simp [game,sevenGame,sevenMass,Fin.sum_univ_three] at hh
      nlinarith only [hh]
    G_max := by
      intro s
      have hh := M.max_rev 2 s
      simp [game,sevenGame,sevenMass,Fin.sum_univ_three] at hh
      nlinarith only [hh]
    L_opt := by
      filter_upwards [row_ae_of_density M.σ M.prob 0 (M.opt_rev 0)] with s hs hp
      have hh := hs hp
      simp [game,sevenGame,sevenMass,Fin.sum_univ_three] at hh
      linear_combination hh
    M_opt := by
      filter_upwards [row_ae_of_density M.σ M.prob 1 (M.opt_rev 1)] with s hs hp
      have hh := hs hp
      simp [game,sevenGame,sevenMass,Fin.sum_univ_three] at hh
      linear_combination hh
    G_opt := by
      filter_upwards [row_ae_of_density M.σ M.prob 2 (M.opt_rev 2)] with s hs hp
      have hh := hs hp
      simp [game,sevenGame,sevenMass,Fin.sum_univ_three] at hh
      linear_combination hh
    X_buy := by
      filter_upwards [M.buyer_buy 0] with s hs hd
      have hh := hs hd
      simp [game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hh
      nlinarith only [hh]
    X_reject := by
      filter_upwards [M.buyer_reject 0] with s hs hd
      have hh := hs hd
      simp [game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hh
      nlinarith only [hh]
    J_buy := by
      filter_upwards [M.buyer_buy 2] with s hs hd
      have hh := hs hd
      simp [game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hh
      nlinarith only [hh]
    J_reject := by
      filter_upwards [M.buyer_reject 2] with s hs hd
      have hh := hs hd
      simp [game,sevenGame,sevenMass,cellMean,Fin.sum_univ_three] at hh
      nlinarith only [hh] }
  exact ⟨E,rfl,rfl,rfl,rfl⟩

def sellerPayoff : ℝ := ∑ i, ∫ s, M.x s*(∑ k, K.game.mass i k*M.d k s) ∂(M.σ i)

def buyerPayoff : ℝ := ∑ k, ∫ s, M.d k s*
    (∑ i, (K.game.mass i k*rowDensity M.σ i s)*K.game.value i k -
      M.x s*(∑ i, K.game.mass i k*rowDensity M.σ i s)) ∂(commonLaw M.σ)

theorem sellerPayoff_eq : M.sellerPayoff = ∑ i, M.R i := by
  unfold sellerPayoff
  apply Finset.sum_congr rfl
  intro i _
  letI := M.prob i
  rw [integral_congr_ae (M.opt_rev i)]
  simp

/-- Every summand of Bayesian buyer surplus can be integrated against its
actual conditional seller-row law. -/
theorem buyerPayoff_eq_rows :
    M.buyerPayoff = ∑ k, ∑ i, ∫ s,
      K.game.mass i k*M.d k s*(K.game.value i k-M.x s) ∂(M.σ i) := by
  unfold buyerPayoff
  apply Finset.sum_congr rfl
  intro k _
  let F (i : Fin 3) (s : O) :=
    K.game.mass i k*M.d k s*(K.game.value i k-M.x s)
  have he (s : O) : M.d k s*
      (∑ i, (K.game.mass i k*rowDensity M.σ i s)*K.game.value i k -
        M.x s*(∑ i, K.game.mass i k*rowDensity M.σ i s)) =
      ∑ i, F i s*rowDensity M.σ i s := by
    simp [F,Fin.sum_univ_three]
    ring
  simp_rw [he]
  have hi (i : Fin 3) : Integrable (fun s => F i s*rowDensity M.σ i s) (commonLaw M.σ) := by
    have hm : Measurable (F i) := (measurable_const.mul (M.d_meas k)).mul
      (measurable_const.sub M.x_meas)
    apply ((rowDensity_laws M.σ M.prob i).2.2.1).bdd_mul hm.aestronglyMeasurable
      (c := |K.game.mass i k| * (|K.game.value i k|+M.H))
    filter_upwards [] with s
    rw [Real.norm_eq_abs,show F i s = K.game.mass i k*M.d k s*(K.game.value i k-M.x s) from rfl,
      abs_mul,abs_mul,abs_of_nonneg (M.d_range k s).1]
    have h1 := abs_sub (K.game.value i k) (M.x s)
    rw [abs_of_nonneg (M.x_range s).1] at h1
    have h2 : |K.game.value i k-M.x s| ≤ |K.game.value i k|+M.H := by
      linarith [h1,(M.x_range s).2]
    have h3 := mul_le_mul_of_nonneg_right (M.d_range k s).2
      (abs_nonneg (K.game.value i k-M.x s))
    rw [one_mul] at h3
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans h2) (abs_nonneg _)
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  exact ((rowDensity_laws M.σ M.prob i).2.2.2.2 (F i)).symm

theorem payoff_bounds (ε p B : ℝ)
    (h : ∀ E : OfferEquilibrium K (commonLaw M.σ),
      |(∑ i, E.R i)-p| < ε ∧ |E.buyerPayoff-B| < ε) :
    |M.sellerPayoff-p| < ε ∧ |M.buyerPayoff-B| < ε := by
  obtain ⟨E,hx,hd,hr,hg⟩ := M.toAE
  have hh := E.payoff_bounds ε p B h
  rw [M.sellerPayoff_eq,← hr]
  change _ ∧ |M.buyerPayoff-B| < ε
  have he : E.buyerPayoff = M.buyerPayoff := by
    simp [MenuAE.buyerPayoff,buyerPayoff,hx,hd,hg]
  rw [← he]
  exact hh

end RowLawMenu

universe u
open ResearchNotes.FiniteEquilibrium
open scoped Topology

/-- Appendix A.3 for every limiting menu of arbitrary row probability laws.
The same parameter τ works for all offer spaces and all such menus. -/
theorem paper_rowlaw_uniform_payoffs {w p b v j f ε : ℝ}
    (hp : 0 < p) (hpw : p < w) (hwb : w < b) (hbv : b < v)
    (hjbig : (b-p)/p < j) (hf : f ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    let c := f*((b-p)/(v-b))*j
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∃ K : SevenParameters,
        K.game.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
        K.game.value = cellMean p b v ∧
        (∃ σ d h, K.game.Exact {p,b} σ d h) ∧
        ∀ (O : Type u) [MeasurableSpace O] (M : K.RowLawMenu O),
          |M.sellerPayoff-p| < ε ∧ |M.buyerPayoff-(w-p)*(1-f)| < ε := by
  filter_upwards [paper_menu_uniform_payoffs hp hpw hwb hbv hjbig hf hε] with t hK
  obtain ⟨K,hm,hv,hex,hU⟩ := hK
  refine ⟨K,hm,hv,hex,?_⟩
  intro O _ M
  exact M.payoff_bounds ε p ((w-p)*(1-f)) (fun E => hU O (commonLaw M.σ) E)



/-- Prior-preserving implementation and uniform robustness over all limiting
row-law menus for the actual interior seven-cell construction. Supplement
S1.2 still has to connect vanishing-error equilibria to such menus. -/
theorem fixed_prior_rowlaw_implementation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (hZm : Measurable Z) (hZ : Integrable Z μ)
    {p f ε η : ℝ} (hp0 : 0 < p) (hp : p < ∫ x, Z x ∂μ)
    (hf : f ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hlpos : 0 < μ.real {x | Z x < p}) (hupos : 0 < μ.real {x | Z x < p}ᶜ) :
    let w := ∫ x, Z x ∂μ
    ∃ b v j c : ℝ, w < b ∧ b < v ∧ v < w+η ∧
      (b-p)/p < j ∧ c = f*((b-p)/(v-b))*j ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ∃ K : SevenParameters,
          K.game.mass = cellMass w p b v (t^2) t (c*t^2) j ∧
          K.game.value = cellMean p b v ∧
          (∃ σ d h, K.game.Exact {p,b} σ d h) ∧
          (∃ rule : (Fin 3 × Fin 3) → Ω → ℝ,
            (∀ i, Measurable (rule i)) ∧ (∀ i x, 0 ≤ rule i x) ∧
            (∀ x, ∑ i, rule i x = 1) ∧
            ∀ i, (∫ x, rule i x ∂μ) = K.game.mass i.1 i.2 ∧
              (∫ x, Z x * rule i x ∂μ) = K.game.mass i.1 i.2*K.game.value i.1 i.2) ∧
          ∀ (O : Type u) [MeasurableSpace O] (M : K.RowLawMenu O),
            |M.sellerPayoff-p| < ε ∧
            |M.buyerPayoff-(w-p)*(1-f)| < ε := by
  obtain ⟨b,v,j,c,hb,hv,hvη,hj,hc,hrule⟩ :=
    exists_three_message_rule_at_cut μ Z hZm hZ hp0 hp hf hη hlpos hupos
  refine ⟨b,v,j,c,hb,hv,hvη,hj,hc,?_⟩
  have hU := paper_rowlaw_uniform_payoffs hp0 hp hb hv hj hf hε
  dsimp only at hU
  rw [← hc] at hU
  filter_upwards [hrule,hU] with t hR hU
  obtain ⟨K,hm,hv,hex,hU⟩ := hU
  refine ⟨K,hm,hv,hex,?_,hU⟩
  rw [hm,hv]
  exact hR

end
end SevenParameters
end ResearchNotes.DistributivePower
