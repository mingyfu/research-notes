import ResearchNotes.CappedLaw
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! A jointly measurable sampler of every Markov kernel on a nonempty
standard Borel space, using one independent uniform real rank.
The scalar quantile proof does not need bounded support. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ResearchNotes.CountervailingPower
noncomputable section

def cdfCut (μ : Measure ℝ) (u : ℝ) : Set ℝ := {x | u ≤ cdf μ x}

theorem cdfCut_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u < 1) :
    (cdfCut μ u).Nonempty := by
  have he : ∀ᶠ x in atTop, u < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu)
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  exact ⟨a,(ha a le_rfl).le⟩

theorem cdfCut_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : 0 < u) :
    BddBelow (cdfCut μ u) := by
  have he : ∀ᶠ x in atBot, cdf μ x < u :=
    (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu)
  obtain ⟨a,ha⟩ := eventually_atBot.1 he
  refine ⟨a,?_⟩
  intro b hb
  by_contra! h
  exact not_lt_of_ge (show u ≤ cdf μ b from hb) (ha b h.le)

/-- Endpoints have arbitrary values; they are null under uniformUnit. -/
def realQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf (cdfCut μ u) else 0

theorem realQuantile_le_iff (μ : Measure ℝ) (u x : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) 1) : realQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [realQuantile,if_pos hu]
  have hb := cdfCut_bddBelow μ hu.1
  have hn := cdfCut_nonempty μ hu.2
  constructor
  · intro hx
    have hlim : Tendsto (fun y : ℝ => cdf μ y) (𝓝[>] x) (𝓝 (cdf μ x)) :=
      ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with y hy
    obtain ⟨z,hz,hzy⟩ := (csInf_lt_iff hb hn).mp (lt_of_le_of_lt hx hy)
    exact (show u ≤ cdf μ z from hz).trans (monotone_cdf μ hzy.le)
  · intro h
    exact csInf_le hb h

variable {Ω : Type*} [MeasurableSpace Ω]

theorem kernel_cdf_measurable (K : Kernel Ω ℝ) [IsMarkovKernel K] (x : ℝ) :
    Measurable (fun z => cdf (K z) x) := by
  simp_rw [cdf_eq_real, Measure.real]
  exact (K.measurable_coe measurableSet_Iic).ennreal_toReal

/-- The usual quantile is jointly measurable in the public state and rank. -/
theorem realQuantile_measurable (K : Kernel Ω ℝ) [IsMarkovKernel K] :
    Measurable (fun p : Ω × ℝ => realQuantile (K p.1) p.2) := by
  apply measurable_of_Iio
  intro x
  let V : Set (Ω × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) 1
  have hV : MeasurableSet V := measurable_snd measurableSet_Ioo
  let B : ℚ → Set (Ω × ℝ) := fun q =>
    {p | p.2 ≤ cdf (K p.1) (q : ℝ) ∧ (q : ℝ) < x}
  have hB (q : ℚ) : MeasurableSet (B q) := by
    change MeasurableSet ({p : Ω × ℝ | p.2 ≤ cdf (K p.1) (q : ℝ)} ∩ {p | (q : ℝ) < x})
    exact (measurableSet_le measurable_snd ((kernel_cdf_measurable K _).comp measurable_fst)).inter
      (measurableSet_lt measurable_const measurable_const)
  have he : (fun p : Ω × ℝ => realQuantile (K p.1) p.2) ⁻¹' Iio x =
      (V ∩ ⋃ q : ℚ, B q) ∪ (Vᶜ ∩ {p | (0 : ℝ) < x}) := by
    ext p
    by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
    · have hVmem : p ∈ V := hp
      simp only [mem_preimage,mem_Iio,mem_union,mem_inter_iff,mem_iUnion,mem_compl_iff,
        hVmem,true_and,not_true_eq_false,false_and,or_false]
      constructor
      · intro h
        obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h
        exact ⟨q,(realQuantile_le_iff (K p.1) p.2 (q : ℝ) hp).mp hq1.le,hq2⟩
      · rintro ⟨q,hq1,hq2⟩
        exact ((realQuantile_le_iff (K p.1) p.2 (q : ℝ) hp).mpr hq1).trans_lt hq2
    · have hVmem : p ∉ V := hp
      have hh : realQuantile (K p.1) p.2 = 0 := if_neg hp
      simp [hh,hVmem]
  rw [he]
  exact (hV.inter (MeasurableSet.iUnion hB)).union (hV.compl.inter (measurableSet_lt measurable_const measurable_const))

/-- Exact quantile pushforward of the uniform rank, including atomic laws. -/
theorem realQuantile_law (K : Kernel Ω ℝ) [IsMarkovKernel K] (z : Ω) :
    uniformUnit.map (realQuantile (K z)) = K z := by
  have hme : Measurable (realQuantile (K z)) :=
    (realQuantile_measurable K).comp (measurable_const.prodMk measurable_id)
  letI : IsProbabilityMeasure (uniformUnit.map (realQuantile (K z))) :=
    Measure.isProbabilityMeasure_map hme.aemeasurable
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hme measurableSet_Iic]
  have huv : ∀ᵐ u ∂uniformUnit, u ∈ Ioo (0 : ℝ) 1 := by
    rw [uniformUnit, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have he : (realQuantile (K z) ⁻¹' Iic x) =ᵐ[uniformUnit] Iic (cdf (K z) x) := by
    filter_upwards [huv] with u hu
    exact propext (realQuantile_le_iff (K z) u x hu)
  rw [measure_congr he,uniformUnit,Measure.restrict_apply measurableSet_Iic]
  have hset : Iic (cdf (K z) x) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (cdf (K z) x) := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    constructor
    · rintro ⟨h1,h2,_⟩
      exact ⟨h2,h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h2,h1,h2.trans (cdf_le_one _ _)⟩
  rw [hset,Real.volume_Ioc,sub_zero,ofReal_cdf]

/-- Standard Borel kernels admit a jointly measurable realization by
a single uniform real random variable. The total measurable decoder is
arbitrary off the embedding image; the map identity handles those null sets. -/
theorem standardBorel_kernel_sampler {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] (K : Kernel Ω T) [IsMarkovKernel K] :
    ∃ f : Ω × ℝ → T, Measurable f ∧ ∀ z, uniformUnit.map (fun u => f (z,u)) = K z := by
  let e := embeddingReal T
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal T
  let d := he.invFun
  let R := K.map e
  letI : IsMarkovKernel R := Kernel.IsMarkovKernel.map K he.measurable
  let f : Ω × ℝ → T := fun p => d (realQuantile (R p.1) p.2)
  refine ⟨f,he.measurable_invFun.comp (realQuantile_measurable R),?_⟩
  intro z
  change uniformUnit.map (d ∘ realQuantile (R z)) = _
  have hq : Measurable (realQuantile (R z)) :=
    (realQuantile_measurable R).comp (measurable_const.prodMk measurable_id)
  rw [← Measure.map_map he.measurable_invFun hq,realQuantile_law,
    show R z = (K z).map e from Kernel.map_apply K he.measurable z,
    Measure.map_map he.measurable_invFun he.measurable]
  rw [show d ∘ e = id from funext he.leftInverse_invFun,Measure.map_id]

end
end ResearchNotes.CountervailingPower
