import ResearchNotes.SevenExactLaw
import ResearchNotes.SilentMatchingCompact

/-! Hidden independent mixing completes the inner triangle at the
efficient matching. The independent component is not announced. -/

open MeasureTheory Set
open scoped BigOperators Topology
namespace ResearchNotes.DistributivePower
noncomputable section

/-- Shrinking the welfare ceiling costs at most the difference of ceilings,
even when the smaller triangle degenerates. -/
theorem shrink_triangle {w w' k : ℝ} {z : Payoff}
    (hz : z ∈ surplusTriangle w k) (hkw : k ≤ w') (hww : w' ≤ w) :
    ∃ z' ∈ surplusTriangle w' k,
      |z'.1-z.1|+|z'.2-z.2| = max 0 (z.1+z.2-w') ∧
      |z'.1-z.1|+|z'.2-z.2| ≤ w-w' := by
  obtain ⟨hb,hs,hw⟩ := hz
  let s := min z.2 w'
  let b := min z.1 (w'-s)
  have hs' : k ≤ s := le_min hs hkw
  have hsw : s ≤ w' := min_le_right _ _
  have hbs : b ≤ w'-s := min_le_right _ _
  have hbn : 0 ≤ b := le_min hb (sub_nonneg.mpr hsw)
  refine ⟨(b,s),⟨hbn,hs',by linarith⟩,?_⟩
  have hbz : b ≤ z.1 := min_le_left _ _
  have hsz : s ≤ z.2 := min_le_left _ _
  change |b-z.1|+|s-z.2| = _ ∧ |b-z.1|+|s-z.2| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hbz),abs_of_nonpos (sub_nonpos.mpr hsz)]
  have hEq : -(b-z.1)+(-(s-z.2)) = max 0 (z.1+z.2-w') := by
    dsimp [b,s]
    by_cases h : z.2 ≤ w'
    · rw [min_eq_left h]
      by_cases h' : z.1 ≤ w'-z.2
      · rw [min_eq_left h',max_eq_left (by linarith)]
        ring
      · rw [min_eq_right (le_of_not_ge h'),max_eq_right (by linarith)]
        ring
    · rw [min_eq_right (le_of_not_ge h),sub_self,min_eq_right hb,
        max_eq_right (by linarith)]
      ring
  refine ⟨hEq,?_⟩
  rw [hEq]
  exact max_le (sub_nonneg.mpr hww) (by linarith)

namespace SilentUninformed
variable {Q V : Type*} [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [MeasurableSpace Q] [MeasurableSpace V] [BorelSpace Q] [BorelSpace V]
  [BorelSpace (Q × V)]
variable (G : ProbabilityMeasure Q) (F : ProbabilityMeasure V)
variable [Measure.IsOpenPosMeasure (G : Measure Q)] [Measure.IsOpenPosMeasure (F : Measure V)]

def independentMatching : Matching (G : Measure Q) (F : Measure V) :=
  ⟨(G : Measure Q).prod (F : Measure V),Measure.fst_prod,Measure.snd_prod⟩

private theorem value_integrable (Z : C(Q × V,ℝ)) {H : ℝ}
    (hZ : ∀ x, Z x ∈ Icc (0:ℝ) H)
    (π : Matching (G : Measure Q) (F : Measure V)) : Integrable Z π.val :=
  (integrable_const H).mono' Z.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hZ x).1] using (hZ x).2)

private theorem floor_mean (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hZ : ∀ x, Z x ∈ Icc (0:ℝ) H) (hkZ : ∀ x, k ≤ Z x)
    (π : Matching (G : Measure Q) (F : Measure V)) : k ≤ welfare Z π := by
  simpa [welfare] using integral_mono (integrable_const k) (value_integrable G F Z hZ π) hkZ

/-- Every strictly positive weight of an independent coupling supplies the
missing lower tail, without disclosing the component to either trader. -/
theorem mixed_lower_tail (Z : C(Q × V,ℝ)) {k : ℝ}
    (hmin : ∃ x, Z x = k) (π : Matching (G : Measure Q) (F : Measure V))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b=1) {r : ℝ} (hr : k < r) :
    0 < (mix π (independentMatching G F) ha hb.le hab).val.real {x | Z x < r} := by
  let U := {x | Z x < r}
  have ho : IsOpen U := isOpen_lt Z.continuous continuous_const
  obtain ⟨x,hx⟩ := hmin
  have hn : U.Nonempty := ⟨x,by simp [U,hx,hr]⟩
  have hp : 0 < ((G : Measure Q).prod (F : Measure V)) U := ho.measure_pos _ hn
  have hmix : 0 < (mix π (independentMatching G F) ha hb.le hab).val U := by
    change 0 < (ENNReal.ofReal a • π.val + ENNReal.ofReal b •
      (G : Measure Q).prod (F : Measure V)) U
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hb).ne' hp.ne').trans_le (le_add_left le_rfl)
  exact ENNReal.toReal_pos hmix.ne' (measure_ne_top _ _)

/-- Fixed efficient matching need not itself have the global lower tail.
Choose the hidden weight first, retain the marginals and approximate the
desired surplus pair, then choose the information rule and tolerance. -/
theorem nondegenerate_free_matching (Z : C(Q × V,ℝ)) {k H B P ε : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H) (hmin : ∃ x, Z x = k)
    (π : Matching (G : Measure Q) (F : Measure V))
    (hkw : k < welfare Z π) (hP : k ≤ P) (hB : 0 ≤ B)
    (htriangle : B+P ≤ welfare Z π) (hε : 0 < ε) :
    ∃ π' : Matching (G : Measure Q) (F : Measure V),
    ∃ K : SevenParameters, (∑ i, ∑ j, K.game.mass i j) = 1 ∧
      Nonempty (SevenParameters.RawPriceProfile K 0 (P:=Ici (0:ℝ))) ∧
      (∃ rule : (Fin 3 × Fin 3) → Q × V → ℝ,
        (∀ i, Measurable (rule i)) ∧ (∀ i s, 0 ≤ rule i s) ∧
        (∀ s, ∑ i, rule i s = 1) ∧
        ∀ i, (∫ s, rule i s ∂π'.val) = K.game.mass i.1 i.2 ∧
          (∫ s, Z s*rule i s ∂π'.val) = K.game.mass i.1 i.2*K.game.value i.1 i.2) ∧
      ∃ η > 0, ∀ δ ∈ Icc (0:ℝ) η, ∀ A : SevenParameters.RawPriceProfile K δ (P:=Ici (0:ℝ)),
        payoffClose ε (A.buyerPayoff,A.sellerPayoff) (B,P) := by
  let w := welfare Z π
  obtain ⟨p,b,hkp,hpw,hb,hpb,hP',hB'⟩ :=
    SevenParameters.interior_triangle_approx hk hkw hP hB (by linarith : P+B ≤ w)
      (show 0 < ε/2 by positivity)
  let ρ := independentMatching G F
  let L := 1+|welfare Z ρ-w|
  let t := min (1/2:ℝ) ((w-p-b)/(2*L))
  have hL : 0 < L := by dsimp [L]; positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have htL : t*L ≤ (w-p-b)/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*L by positivity)).mp (min_le_right (1/2:ℝ) ((w-p-b)/(2*L)))
    linarith
  have ha : 0 ≤ 1-t := by linarith
  let π' := mix π ρ ha ht.le (by ring)
  have hZ' (x : Q × V) : Z x ∈ Icc (0:ℝ) H := ⟨hk.trans (hZ x).1,(hZ x).2⟩
  have hW : welfare Z π' = (1-t)*w+t*welfare Z ρ :=
    welfare_mix Z.continuous.measurable hZ' π ρ ha ht.le _
  have hdiff : |welfare Z π'-w| ≤ (w-p-b)/2 := by
    rw [hW,show (1-t)*w+t*welfare Z ρ-w = t*(welfare Z ρ-w) by ring,
      abs_mul,abs_of_nonneg ht.le]
    have hd : |welfare Z ρ-w| ≤ L := by dsimp [L]; linarith
    exact (mul_le_mul_of_nonneg_left hd ht.le).trans htL
  have hnew : p+b < welfare Z π' := by linarith [(abs_le.mp hdiff).1]
  have hnewk : k < welfare Z π' := by linarith
  obtain ⟨K,hm,hex,hrule,η,hη,hbound⟩ :=
    SevenParameters.fixed_prior_triangle_approx π'.val Z Z.continuous.measurable
      (value_integrable G F Z hZ' π') hk hnewk hkp.le hb.le hnew.le
      (show 0 < ε/2 by positivity)
      (fun r hr _ => mixed_lower_tail G F Z hmin π ha ht (by ring) hr)
  obtain ⟨σ,d,m,E⟩ := hex
  refine ⟨π',K,hm,SevenParameters.exact_raw_witness E,hrule,η,hη,?_⟩
  intro δ hδ A
  obtain ⟨hS,hB⟩ := hbound (A.weaken hδ.2)
  simp only [SevenParameters.RawPriceProfile.weaken_sellerPayoff,
    SevenParameters.RawPriceProfile.weaken_buyerPayoff] at hS hB
  constructor
  · linarith [abs_sub_le A.buyerPayoff b B]
  · linarith [abs_sub_le A.sellerPayoff p P]

/-- Actual implementable policies in the construction: either no message
or a seven-cell joint signal rule on the selected matching. -/
inductive ConstructedPolicy (Z : C(Q × V,ℝ)) where
  | silent (π : Matching (G : Measure Q) (F : Measure V))
  | seven (π : Matching (G : Measure Q) (F : Measure V))
      (K : SevenParameters)
      (rule : (Fin 3 × Fin 3) → Q × V → ℝ)
      (hmeas : ∀ i, Measurable (rule i))
      (hnonneg : ∀ i s, 0 ≤ rule i s)
      (hsum : ∀ s, ∑ i, rule i s = 1)
      (hmom : ∀ i, (∫ s, rule i s ∂π.val) = K.game.mass i.1 i.2 ∧
          (∫ s, Z s*rule i s ∂π.val) = K.game.mass i.1 i.2*K.game.value i.1 i.2)

def ConstructedPolicy.payoffSet {Z : C(Q × V,ℝ)}
    (I : ConstructedPolicy G F Z) (δ : ℝ) : Set Payoff :=
  match I with
  | .silent π => payoffs (welfare Z π) δ
  | .seven _ K _ _ _ _ _ =>
    {z | ∃ A : SevenParameters.RawPriceProfile K δ (P:=Ici (0:ℝ)),
      z = (A.buyerPayoff,A.sellerPayoff)}

/-- Every target in the efficient triangle has an actual policy, exact
equilibrium existence and a positive tolerance for all approximate profiles.
The zero-area case uses the genuine one-message silent game. -/
theorem efficient_triangle_inner (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H) (hmin : ∃ x, Z x = k)
    (π : Matching (G : Measure Q) (F : Measure V)) {z : Payoff}
    (hz : z ∈ surplusTriangle (welfare Z π) k) :
    robustlyImplements (ConstructedPolicy.payoffSet (G:=G) (F:=F) (Z:=Z)) z := by
  obtain ⟨hB,hP,htriangle⟩ := hz
  have hZ' (x : Q × V) : Z x ∈ Icc (0:ℝ) H := ⟨hk.trans (hZ x).1,(hZ x).2⟩
  have hw := floor_mean G F Z hZ' (fun x => (hZ x).1) π
  rcases eq_or_lt_of_le hw with hw | hw
  · have hb : z.1 = 0 := by linarith
    have hs : z.2 = welfare Z π := by linarith
    have hz' : z = (0,welfare Z π) := Prod.ext hb hs
    subst z
    intro ε hε
    have hwB := welfare_mem_Icc Z.continuous.measurable hZ' π
    have hH : 0 < H+2 := by linarith [hwB.1,hwB.2]
    let θ := ε/(H+2)
    have hθ : 0 < θ := div_pos hε hH
    refine ⟨.silent π,min 1 (θ^2),lt_min zero_lt_one (sq_pos_of_pos hθ),?_,?_⟩
    · change (payoffs (welfare Z π) 0).Nonempty
      rw [payoffs_zero _ hwB.1]
      exact ⟨_,mem_singleton _⟩
    · intro δ hδ v hv
      change v ∈ payoffs (welfare Z π) δ at hv
      obtain ⟨μ,a,m,hμ,e,rfl⟩ := hv
      have he := e.close_payoffs hwB.1 hwB.2 ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
      have hle := (Real.sqrt_le_iff).2 ⟨hθ.le,hδ.2.trans (min_le_right _ _)⟩
      have hm := mul_le_mul_of_nonneg_left hle hH.le
      have hθeq : (H+2)*θ = ε := by dsimp [θ]; field_simp
      rw [hθeq] at hm
      exact ⟨he.1.trans hm,he.2.trans hm⟩
  · intro ε hε
    obtain ⟨π',K,hm,⟨exactA⟩,⟨rule,hrm,hrn,hrs,hrmom⟩,η,hη,hall⟩ :=
      nondegenerate_free_matching G F Z hk hZ hmin π hw hP hB htriangle hε
    refine ⟨.seven π' K rule hrm hrn hrs hrmom,η,hη,?_,?_⟩
    · exact ⟨_,exactA,rfl⟩
    · intro δ hδ v hv
      obtain ⟨A,rfl⟩ := hv
      exact hall δ hδ A

/-- An efficient matching is attained on the compact fixed-marginal space.
The whole efficient triangle is covered by the actual two constructions. -/
theorem theorem1a_inner (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H) (hmin : ∃ x, Z x = k) :
    ∃ π : Matching (G : Measure Q) (F : Measure V),
      (∀ π' : Matching (G : Measure Q) (F : Measure V), welfare Z π' ≤ welfare Z π) ∧
      surplusTriangle (welfare Z π) k ⊆
        {z | robustlyImplements (ConstructedPolicy.payoffSet (G:=G) (F:=F) (Z:=Z)) z} := by
  obtain ⟨πlo,πhi,h⟩ := welfare_extrema G F Z
  exact ⟨πhi,fun π => (h π).2,fun _ hz => efficient_triangle_inner G F Z hk hZ hmin πhi hz⟩

end SilentUninformed
end
end ResearchNotes.DistributivePower
