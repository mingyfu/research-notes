import ResearchNotes.SevenFreeMatching
import ResearchNotes.UninformedOuter

/-! Exact triangle outer inequalities of the implemented signal game,
with arbitrary quote laws. This complements the general conditional-
expectation outer bound for arbitrary observations. -/
open MeasureTheory Set
open scoped BigOperators
namespace ResearchNotes.DistributivePower
noncomputable section
namespace SevenParameters.RawPriceProfile
variable {K : SevenParameters} {P : Type*} [MeasurableSpace P] [Nonempty P]
variable (A : RawPriceProfile K 0 (P:=P))

theorem exact_buyer_nonneg : 0 ≤ A.buyerPayoff := by
  have hclip (k : Fin 3) := A.clipped_buyer_tests (by norm_num)
    k (⟨fun _ => 1,continuous_const⟩) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hnon (k : Fin 3) : 0 ≤ ∑ i, ∫ p, A.clippedSurplus i k p ∂(A.σ i : Measure P) := by
    have he (i : Fin 3) (p : P) :
        1*(A.clipD k p*K.game.mass i k*(K.game.value i k-A.clipX p)) =
          A.clippedSurplus i k p := by
      change _ = K.game.mass i k*A.clipD k p*(K.game.value i k-A.clipX p); ring
    simpa [he, ContinuousMap.coe_mk,zero_mul,neg_zero] using hclip k
  unfold buyerPayoff
  apply Finset.sum_nonneg
  intro k _
  have he (i : Fin 3) :
      (∫ p, A.rawSurplus i k p ∂(A.σ i : Measure P)) =
        ∫ p, A.clippedSurplus i k p ∂(A.σ i : Measure P) := by
    have hh := A.expected_surplus_error (by norm_num) i k
    simpa [mul_zero,abs_nonpos_iff,sub_eq_zero] using hh
  simp_rw [he]
  exact hnon k

theorem exact_total_welfare :
    A.buyerPayoff + A.sellerPayoff ≤ ∑ i, ∑ k, K.game.mass i k*K.game.value i k := by
  unfold buyerPayoff sellerPayoff
  rw [Finset.sum_comm (f:=fun k i => ∫ p, A.rawSurplus i k p ∂(A.σ i : Measure P)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← integral_finset_sum _ (fun k _ => A.rawSurplus_integrable le_rfl i k),
    ← integral_add (integrable_finset_sum _ (fun k _ => A.rawSurplus_integrable le_rfl i k))
      (A.rawRevenue_integrable le_rfl i)]
  have hpoint (p : P) : (∑ k, A.rawSurplus i k p)+A.rawRevenue i p =
      ∑ k, K.game.mass i k*(A.d k p*K.game.value i k) := by
    simp [rawSurplus,rawRevenue,Fin.sum_univ_three]; ring
  simp_rw [hpoint]
  let T := ∑ k, K.game.mass i k*K.game.value i k
  have hi : Integrable (fun p => ∑ k, K.game.mass i k*(A.d k p*K.game.value i k))
      (A.σ i : Measure P) := by
    apply (integrable_const T).mono'
      (Finset.measurable_sum _ fun k _ => measurable_const.mul ((A.d_meas k).mul measurable_const)).aestronglyMeasurable
    apply ae_of_all
    intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun k _ =>
      mul_nonneg (K.game.mass_nonneg i k) (mul_nonneg (A.d_range k p).1 (K.value_bound i k).1))]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (K.value_bound i k).1 (A.d_range k p).2) (K.game.mass_nonneg i k)
  have hu := integral_mono hi (integrable_const T) (fun p =>
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (K.value_bound i k).1 (A.d_range k p).2) (K.game.mass_nonneg i k))
  simpa [T] using hu

theorem exact_seller_floor (hmass : (∑ i, ∑ k, K.game.mass i k) = 1) :
    K.p ≤ A.sellerPayoff := by
  have hnon : 0 ≤ A.sellerPayoff := Finset.sum_nonneg fun i _ =>
    integral_nonneg (fun p => mul_nonneg (A.x_nonneg p) (Finset.sum_nonneg
      fun k _ => mul_nonneg (K.game.mass_nonneg i k) (A.d_range k p).1))
  by_contra! hn
  let r := (A.sellerPayoff+K.p)/2
  have hr : 0 ≤ r := by dsimp [r]; linarith [K.hp]
  have hrp : r < K.p := by dsimp [r]; linarith
  obtain ⟨q,hq⟩ := A.full r hr
  have hd (k : Fin 3) : A.d k q = 1 := by
    have hlow : K.p ≤ K.lowMean k := by
      unfold lowMean; split <;> linarith [K.hpT,K.hTb]
    have hv : A.x q < A.h k q := by rw [hq]; exact hrp.trans_le (hlow.trans (A.bounds k q).1)
    have hb := A.buyer k q
    rw [max_eq_left (sub_nonneg.mpr hv.le)] at hb
    have hh : 1*(A.h k q-A.x q) ≤ A.d k q*(A.h k q-A.x q) := by linarith
    exact le_antisymm (A.d_range k q).2 ((le_of_mul_le_mul_right hh (sub_pos.mpr hv)))
  have hi (i : Fin 3) : r*(∑ k,K.game.mass i k) ≤ ∫ p, A.rawRevenue i p ∂(A.σ i : Measure P) := by
    have hh := A.seller i q
    simp [hq,hd,rawRevenue] at hh ⊢
    linarith
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [← Finset.mul_sum,hmass,mul_one] at hh
  change r ≤ A.sellerPayoff at hh
  dsimp [r] at hh
  linarith

end SevenParameters.RawPriceProfile

namespace SilentUninformed
variable {Q V : Type*} [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [MeasurableSpace Q] [MeasurableSpace V] [BorelSpace Q] [BorelSpace V]
  [BorelSpace (Q × V)]
variable (G : ProbabilityMeasure Q) (F : ProbabilityMeasure V)
variable [Measure.IsOpenPosMeasure (G : Measure Q)] [Measure.IsOpenPosMeasure (F : Measure V)]

/-- The matching selected by the policy, regardless of its messages. -/
def ConstructedPolicy.matching {Z : C(Q × V,ℝ)} (I : ConstructedPolicy G F Z) :
    Matching (G : Measure Q) (F : Measure V) :=
  match I with
  | .silent π => π
  | .seven π _ _ _ _ _ _ => π

/-- Exact payoff bounds at the actual matching of both policy classes,
using the signal rule's actual prior-preserving moments. -/
theorem constructed_exact_outer_at_matching (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H)
    (I : ConstructedPolicy G F Z) {v : Payoff}
    (hv : v ∈ ConstructedPolicy.payoffSet G F I 0) :
    v ∈ surplusTriangle (welfare Z (ConstructedPolicy.matching G F I)) k := by
  have hZ' (x : Q × V) : Z x ∈ Icc (0:ℝ) H := ⟨hk.trans (hZ x).1,(hZ x).2⟩
  cases I with
  | silent π =>
    change v ∈ payoffs (welfare Z π) 0 at hv
    rw [payoffs_zero _ (welfare_mem_Icc Z.continuous.measurable hZ' π).1] at hv
    obtain rfl := mem_singleton_iff.mp hv
    refine ⟨le_rfl,?_,by simp [ConstructedPolicy.matching]⟩
    simpa [welfare,ConstructedPolicy.matching] using integral_mono (integrable_const (μ:=π.val) k)
      ((integrable_const (μ:=π.val) H).mono' Z.continuous.measurable.aestronglyMeasurable
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hZ' x).1] using (hZ' x).2))
      (fun x => (hZ x).1)
  | seven π K rule hm hn hs hmom =>
    change ∃ A : SevenParameters.RawPriceProfile K 0 (P:=Ici (0:ℝ)),
      v = (A.buyerPayoff,A.sellerPayoff) at hv
    obtain ⟨A,rfl⟩ := hv
    have hbound (ij : Fin 3 × Fin 3) (x : Q × V) : rule ij x ≤ 1 := by
      rw [← hs x]
      exact Finset.single_le_sum (fun j _ => hn j x) (Finset.mem_univ ij)
    have hri (ij : Fin 3 × Fin 3) : Integrable (rule ij) π.val :=
      (integrable_const (1:ℝ)).mono' (hm ij).aestronglyMeasurable
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hn ij x)] using hbound ij x)
    have hmi (ij : Fin 3 × Fin 3) : Integrable (fun x => Z x*rule ij x) π.val :=
      (integrable_const H).mono' (Z.continuous.measurable.mul (hm ij)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hZ' x).1 (hn ij x))]
          exact (mul_le_of_le_one_right (hZ' x).1 (hbound ij x)).trans (hZ x).2)
    have hmass : (∑ i, ∑ j, K.game.mass i j) = 1 := by
      rw [← Fintype.sum_prod_type (f:=fun ij : Fin 3 × Fin 3 => K.game.mass ij.1 ij.2)]
      simp_rw [← (hmom _).1]
      rw [← integral_finset_sum _ (fun ij _ => hri ij)]
      simp [hs]
    have hmean : (∑ i, ∑ j,K.game.mass i j*K.game.value i j) = welfare Z π := by
      rw [← Fintype.sum_prod_type (f:=fun ij : Fin 3 × Fin 3 => K.game.mass ij.1 ij.2*K.game.value ij.1 ij.2)]
      simp_rw [← (hmom _).2]
      rw [← integral_finset_sum _ (fun ij _ => hmi ij)]
      simp [← Finset.mul_sum,hs,welfare]
    have hkp : k ≤ K.p := by
      have hh := integral_mono ((hri (0,0)).const_mul k) (hmi (0,0))
        (fun x => mul_le_mul_of_nonneg_right (hZ x).1 (hn (0,0) x))
      rw [integral_const_mul,(hmom (0,0)).1,(hmom (0,0)).2] at hh
      simp [SevenParameters.game,sevenGame,sevenMass,cellMean] at hh
      exact (le_of_mul_le_mul_right (by simpa [mul_comm] using hh) K.ha)
    refine ⟨A.exact_buyer_nonneg,hkp.trans (A.exact_seller_floor hmass),?_⟩
    exact A.exact_total_welfare.trans_eq hmean

theorem constructed_exact_outer (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H)
    (I : ConstructedPolicy G F Z) {v : Payoff}
    (hv : v ∈ ConstructedPolicy.payoffSet G F I 0) :
    ∃ π : Matching (G : Measure Q) (F : Measure V), v ∈ surplusTriangle (welfare Z π) k :=
  ⟨_,constructed_exact_outer_at_matching G F Z hk hZ I hv⟩

/-- Theorem 1(a): the complete efficient triangle is already obtained by
the explicit silent and seven-cell policies. Every equilibrium within
these policy classes is tested on the entire real nonnegative price domain.
The broader arbitrary-message outer inequality is uninformed_exact_outer. -/
theorem theorem1a_constructed_region (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H) (hmin : ∃ x, Z x = k) :
    ∃ π : Matching (G : Measure Q) (F : Measure V),
      (∀ π' : Matching (G : Measure Q) (F : Measure V), welfare Z π' ≤ welfare Z π) ∧
      {z | robustlyImplements (ConstructedPolicy.payoffSet G F (Z:=Z)) z} =
        surplusTriangle (welfare Z π) k := by
  obtain ⟨π,hπ,hinner⟩ := theorem1a_inner G F Z hk hZ hmin
  refine ⟨π,hπ,Set.Subset.antisymm ?_ hinner⟩
  apply robust_outer_of_exact
  intro I v hv
  obtain ⟨π',h⟩ := constructed_exact_outer G F Z hk hZ I hv
  exact ⟨h.1,h.2.1,h.2.2.trans (hπ π')⟩

end SilentUninformed
end
end ResearchNotes.DistributivePower
