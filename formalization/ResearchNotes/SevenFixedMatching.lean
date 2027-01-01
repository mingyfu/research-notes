import ResearchNotes.SevenOuter
import ResearchNotes.QuoteKernelBridge

/-! DP Theorem 2(a), fixed matching and messages alone. A matching
with an essential lower endpoint needs no hidden independent mixture.
The result includes boundary targets and exact existence with positive
tolerance for arbitrary distributions of posted prices. -/
open MeasureTheory Set
open scoped ENNReal
namespace ResearchNotes.DistributivePower
noncomputable section
namespace SilentUninformed

variable {Q V : Type*} [MetricSpace Q] [MetricSpace V] [CompactSpace Q] [CompactSpace V]
  [MeasurableSpace Q] [MeasurableSpace V] [BorelSpace Q] [BorelSpace V]
  [BorelSpace (Q × V)]
variable (G : ProbabilityMeasure Q) (F : ProbabilityMeasure V)
variable [Measure.IsOpenPosMeasure (G : Measure Q)] [Measure.IsOpenPosMeasure (F : Measure V)]

def FixedConstructedPolicy (Z : C(Q × V,ℝ))
    (π : Matching (G : Measure Q) (F : Measure V)) :=
  {I : ConstructedPolicy G F Z // ConstructedPolicy.matching G F I = π}

def fixedConstructedPayoffSet {Z : C(Q × V,ℝ)}
    {π : Matching (G : Measure Q) (F : Measure V)}
    (I : FixedConstructedPolicy G F Z π) (δ : ℝ) : Set Payoff :=
  ConstructedPolicy.payoffSet G F I.val δ

/-- At a fixed matching with the required lower tail, there is no
need to perturb the type coupling. -/
theorem fixed_matching_triangle_inner (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H)
    (π : Matching (G : Measure Q) (F : Measure V))
    (hlow : ∀ p, k < p → p < welfare Z π → 0 < π.val.real {x | Z x < p})
    {z : Payoff} (hz : z ∈ surplusTriangle (welfare Z π) k) :
    robustlyImplements (fixedConstructedPayoffSet G F (Z:=Z) (π:=π)) z := by
  obtain ⟨hB,hP,htriangle⟩ := hz
  have hZ' (x : Q × V) : Z x ∈ Icc (0:ℝ) H :=
    ⟨hk.trans (hZ x).1,(hZ x).2⟩
  have hi : Integrable Z π.val :=
    (integrable_const H).mono' Z.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hZ' x).1] using (hZ' x).2)
  have hw : k ≤ welfare Z π := by
    simpa [welfare] using integral_mono (integrable_const (μ:=π.val) k) hi (fun x => (hZ x).1)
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
    refine ⟨⟨.silent π,rfl⟩,min 1 (θ^2),lt_min zero_lt_one (sq_pos_of_pos hθ),?_,?_⟩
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
    obtain ⟨K,hm,⟨σ,d,m,E⟩,⟨rule,hrm,hrn,hrs,hrmom⟩,η,hη,hbound⟩ :=
      SevenParameters.fixed_prior_triangle_approx π.val Z Z.continuous.measurable
        hi hk hw hP hB (by linarith : z.2+z.1 ≤ welfare Z π) hε hlow
    refine ⟨⟨.seven π K rule hrm hrn hrs hrmom,rfl⟩,η,hη,?_,?_⟩
    · obtain ⟨A⟩ := SevenParameters.exact_raw_witness E
      exact ⟨_,A,rfl⟩
    · intro δ hδ v hv
      obtain ⟨A,rfl⟩ := hv
      obtain ⟨hS,hB'⟩ := hbound (A.weaken hδ.2)
      simp only [SevenParameters.RawPriceProfile.weaken_sellerPayoff,
        SevenParameters.RawPriceProfile.weaken_buyerPayoff] at hS hB'
      exact ⟨hB'.le,hS.le⟩

/-- At fixed matching the entire triangle, and nothing outside it,
is robustly implementable within the explicit actual policy classes. -/
theorem theorem2a_constructed_region (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H)
    (π : Matching (G : Measure Q) (F : Measure V))
    (hlow : ∀ p, k < p → p < welfare Z π → 0 < π.val.real {x | Z x < p}) :
    {z | robustlyImplements (fixedConstructedPayoffSet G F (Z:=Z) (π:=π)) z} =
      surplusTriangle (welfare Z π) k := by
  apply Set.Subset.antisymm
  · apply robust_outer_of_exact
    intro I v hv
    have he := constructed_exact_outer_at_matching G F Z hk hZ I.val hv
    rwa [I.property] at he
  · intro z hz
    exact fixed_matching_triangle_inner G F Z hk hZ π hlow hz

/-- Full support supplies the lower-tail condition used by the fixed
matching theorem. In particular any strictly positive density relative
to a full-support product law has this property. -/
theorem fixed_matching_lower_tail (Z : C(Q × V,ℝ)) {k : ℝ}
    (π : Matching (G : Measure Q) (F : Measure V)) (hmin : ∃ x, Z x = k)
    (hfull : ∀ U : Set (Q × V), IsOpen U → U.Nonempty → 0 < π.val U) :
    ∀ p, k < p → 0 < π.val.real {x | Z x < p} := by
  intro p hp
  have ho : IsOpen {x | Z x < p} := isOpen_lt Z.continuous continuous_const
  obtain ⟨x,hx⟩ := hmin
  have hn : {x | Z x < p}.Nonempty := ⟨x,by simpa [hx] using hp⟩
  exact ENNReal.toReal_pos (hfull _ ho hn).ne' (measure_ne_top _ _)

theorem theorem2a_full_support (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H) (hmin : ∃ x, Z x = k)
    (π : Matching (G : Measure Q) (F : Measure V))
    (hfull : ∀ U : Set (Q × V), IsOpen U → U.Nonempty → 0 < π.val U) :
    {z | robustlyImplements (fixedConstructedPayoffSet G F (Z:=Z) (π:=π)) z} =
      surplusTriangle (welfare Z π) k :=
  theorem2a_constructed_region G F Z hk hZ π
    (fun p hp _ => fixed_matching_lower_tail G F Z π hmin hfull p hp)

/-- A positive lower density relative to the product measure is enough
for the full-support formulation. The continuous positive density in
the paper on a compact type rectangle satisfies this lower bound. -/
theorem theorem2a_positive_density (Z : C(Q × V,ℝ)) {k H : ℝ}
    (hk : 0 ≤ k) (hZ : ∀ x, Z x ∈ Icc k H) (hmin : ∃ x, Z x = k)
    (π : Matching (G : Measure Q) (F : Measure V))
    (f : Q × V → ℝ≥0∞) (c : ℝ≥0∞) (hc : 0 < c)
    (hπ : π.val = ((G : Measure Q).prod (F : Measure V)).withDensity f)
    (hf : ∀ᵐ x ∂((G : Measure Q).prod (F : Measure V)), c ≤ f x) :
    {z | robustlyImplements (fixedConstructedPayoffSet G F (Z:=Z) (π:=π)) z} =
      surplusTriangle (welfare Z π) k := by
  apply theorem2a_full_support G F Z hk hZ hmin π
  intro U ho hn
  have hp : 0 < ((G : Measure Q).prod (F : Measure V)) U := ho.measure_pos _ hn
  have hd : c • ((G : Measure Q).prod (F : Measure V)) ≤ π.val := by
    rw [hπ,← withDensity_const]
    exact withDensity_mono hf
  have h := hd U
  rw [Measure.smul_apply,smul_eq_mul] at h
  exact (ENNReal.mul_pos hc.ne' hp.ne').trans_le h

end SilentUninformed
end
end ResearchNotes.DistributivePower
