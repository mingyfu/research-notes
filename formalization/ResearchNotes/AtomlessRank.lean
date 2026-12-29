import ResearchNotes.KernelSampler

/-! Inverting the common uniform rank in an atomless conditional law.
The result is almost-everywhere lossless, not a pointwise isomorphism at
null ranks. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem kernel_cdf_joint_measurable (K : Kernel Ω ℝ) [IsMarkovKernel K] :
    Measurable (fun p : Ω × ℝ => cdf (K p.1) p.2) := by
  apply measurable_of_Iio
  intro a
  have he : (fun p : Ω × ℝ => cdf (K p.1) p.2) ⁻¹' Iio a =
      ⋃ q : ℚ, {p : Ω × ℝ | p.2 < (q : ℝ) ∧ cdf (K p.1) (q : ℝ) < a} := by
    ext p
    simp only [mem_preimage,mem_Iio,mem_iUnion,mem_setOf_eq]
    constructor
    · intro hp
      have hl : Tendsto (fun y : ℝ => cdf (K p.1) y) (𝓝[>] p.2)
          (𝓝 (cdf (K p.1) p.2)) :=
        ((cdf (K p.1)).right_continuous p.2).mono Ioi_subset_Ici_self
      have hnear := hl.eventually (Iio_mem_nhds hp)
      obtain ⟨b,hb,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hnear
      obtain ⟨q,hq,hqb⟩ := exists_rat_btwn (show p.2 < b from hb)
      exact ⟨q,hq,hsub ⟨hq,hqb⟩⟩
    · rintro ⟨q,hq,hqa⟩
      exact (monotone_cdf (K p.1) hq.le).trans_lt hqa
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt ((kernel_cdf_measurable K _).comp measurable_fst) measurable_const)

/-- Quantiles of an atomless law have no flat interval of positive length. -/
theorem atomless_cdf_quantile (K : Kernel Ω ℝ) [IsMarkovKernel K]
    (z : Ω) (ha : ∀ x : ℝ, K z {x} = 0) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf (K z) (realQuantile (K z) u) = u := by
  have hle := (realQuantile_le_iff (K z) u (realQuantile (K z) u) hu).mp le_rfl
  apply le_antisymm _ hle
  by_contra! hlt
  let v := (u + cdf (K z) (realQuantile (K z) u)) / 2
  have huv : u < v := by dsimp [v]; linarith
  have hv1 : v < 1 := by
    dsimp [v]
    have hh := cdf_le_one (K z) (realQuantile (K z) u)
    linarith [hu.2]
  have hvF : v ≤ cdf (K z) (realQuantile (K z) u) := by dsimp [v]; linarith
  have hsub : Ioo u v ⊆ realQuantile (K z) ⁻¹' {realQuantile (K z) u} := by
    intro w hw
    have hw' : w ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hw.1,hw.2.trans hv1⟩
    have hwle := (realQuantile_le_iff (K z) w (realQuantile (K z) u) hw').mpr
      (hw.2.le.trans hvF)
    have hu_le := (realQuantile_le_iff (K z) u (realQuantile (K z) w) hu).mpr
      (hw.1.le.trans ((realQuantile_le_iff (K z) w (realQuantile (K z) w) hw').mp le_rfl))
    exact le_antisymm hwle hu_le
  have hq : Measurable (realQuantile (K z)) :=
    (realQuantile_measurable K).comp (measurable_const.prodMk measurable_id)
  have hm := measure_mono (μ := uniformUnit) hsub
  rw [← Measure.map_apply hq (measurableSet_singleton _),realQuantile_law,ha] at hm
  have hset : Ioo u v ∩ Ioc (0 : ℝ) 1 = Ioo u v := by
    apply inter_eq_left.mpr
    intro w hw
    exact ⟨hu.1.trans hw.1,(hw.2.trans hv1).le⟩
  rw [uniformUnit,Measure.restrict_apply measurableSet_Ioo,hset,Real.volume_Ioo] at hm
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv))) hm

/-- Both directions of the scalar probability-integral transform. -/
theorem atomless_rank_inverse (K : Kernel Ω ℝ) [IsMarkovKernel K]
    (z : Ω) (ha : ∀ x : ℝ, K z {x} = 0) :
    (K z).map (cdf (K z)) = uniformUnit ∧
      ∀ᵐ x ∂K z, realQuantile (K z) (cdf (K z) x) = x := by
  have hq : Measurable (realQuantile (K z)) :=
    (realQuantile_measurable K).comp (measurable_const.prodMk measurable_id)
  have hF : Measurable (cdf (K z)) := (monotone_cdf (K z)).measurable
  have huv : ∀ᵐ u ∂uniformUnit, u ∈ Ioo (0 : ℝ) 1 := by
    rw [uniformUnit, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have h : (cdf (K z) ∘ realQuantile (K z)) =ᵐ[uniformUnit] id := by
    filter_upwards [huv] with u hu
    exact atomless_cdf_quantile K z ha hu
  constructor
  · calc
      _ = (uniformUnit.map (realQuantile (K z))).map (cdf (K z)) :=
        congrArg (fun mu : Measure ℝ => mu.map (cdf (K z))) (realQuantile_law K z).symm
      _ = uniformUnit := by rw [Measure.map_map hF hq,Measure.map_congr h,Measure.map_id]
  · have hi : ∀ᵐ x ∂uniformUnit.map (realQuantile (K z)),
        realQuantile (K z) (cdf (K z) x) = x := by
      apply (ae_map_iff hq.aemeasurable (measurableSet_eq_fun (hq.comp hF) measurable_id)).mpr
      filter_upwards [h] with u hu
      change realQuantile (K z) (cdf (K z) (realQuantile (K z) u)) = realQuantile (K z) u
      exact congrArg (realQuantile (K z)) hu
    rw [realQuantile_law] at hi
    exact hi

/-- A jointly measurable uniform coding and decoder for an atomless
standard Borel kernel. The exact law and recovery are conditional,
for each state whose conditional kernel is atomless. -/
theorem standardBorel_atomless_rank {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] (K : Kernel Ω T) [IsMarkovKernel K] :
    ∃ f : Ω × T → ℝ, ∃ g : Ω × ℝ → T, Measurable f ∧ Measurable g ∧
      ∀ z, (∀ x : T, K z {x} = 0) →
        (K z).map (fun x => f (z,x)) = uniformUnit ∧
        (∀ᵐ x ∂K z, g (z,f (z,x)) = x) := by
  let e := embeddingReal T
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal T
  let d := he.invFun
  let R := K.map e
  letI : IsMarkovKernel R := Kernel.IsMarkovKernel.map K he.measurable
  let f : Ω × T → ℝ := fun p => cdf (R p.1) (e p.2)
  let g : Ω × ℝ → T := fun p => d (realQuantile (R p.1) p.2)
  refine ⟨f,g,(kernel_cdf_joint_measurable R).comp
    (measurable_fst.prodMk (he.measurable.comp measurable_snd)),
    he.measurable_invFun.comp (realQuantile_measurable R),?_⟩
  intro z ha
  have hR : R z = (K z).map e := Kernel.map_apply K he.measurable z
  have hRa (x : ℝ) : R z {x} = 0 := by
    rw [hR,Measure.map_apply he.measurable (measurableSet_singleton _)]
    by_cases hx : x ∈ range e
    · obtain ⟨t,rfl⟩ := hx
      rw [show e ⁻¹' {e t} = {t} by
        ext b; simp only [mem_preimage,mem_singleton_iff,he.injective.eq_iff],ha]
    · rw [show e ⁻¹' {x} = ∅ by
        ext b; simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
        exact fun h => hx ⟨b,h⟩,measure_empty]
  obtain ⟨hl,hinv⟩ := atomless_rank_inverse R z hRa
  constructor
  · change (K z).map (cdf (R z) ∘ e) = uniformUnit
    rw [← Measure.map_map (monotone_cdf (R z)).measurable he.measurable,← hR,hl]
  · have hq : Measurable (realQuantile (R z)) :=
      (realQuantile_measurable R).comp (measurable_const.prodMk measurable_id)
    have hinv' : ∀ᵐ x ∂(K z).map e, realQuantile (R z) (cdf (R z) x) = x :=
      Eq.mp (congrArg (fun mu : Measure ℝ => ∀ᵐ x ∂mu, realQuantile (R z) (cdf (R z) x) = x) hR) hinv
    have hrec := (ae_map_iff he.measurable.aemeasurable
      (measurableSet_eq_fun (hq.comp (monotone_cdf (R z)).measurable) measurable_id)).mp hinv'
    filter_upwards [hrec] with x hx
    change d (realQuantile (R z) (cdf (R z) (e x))) = x
    change realQuantile (R z) (cdf (R z) (e x)) = e x at hx
    rw [hx]
    exact he.leftInverse_invFun x


end
end ResearchNotes.CountervailingPower
