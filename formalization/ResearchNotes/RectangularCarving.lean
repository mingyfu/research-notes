import ResearchNotes.ResidualMarket
import ResearchNotes.PayoffOuter
import ResearchNotes.SilentBuyerPricing

/-! The retained product cells in Appendix D.1. For the high-extraction
vertex no auxiliary draws are needed, so a full rectangular partition
can be used instead of trimming endpoints. We approximate both density
and value uniformly, retain a constant subdensity on each rectangle,
and preserve the original matching exactly by a public randomized split. -/

open MeasureTheory Set Classical
open scoped ENNReal Topology
namespace ResearchNotes.DistributivePower.RectangularCarving
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def densityLaw (μ : Measure Ω) (f : Ω → ℝ) := μ.withDensity (fun x => ENNReal.ofReal (f x))

/-- Public coin carving for a subdensity. The original law is recovered
exactly, and the label probabilities implement the two submeasures
by conditioning on the original realized pair. -/
theorem density_carve (μ : Measure Ω) {f h : Ω → ℝ}
    (hf : Measurable f) (hh : Measurable h)
    (hf0 : ∀ x, 0 < f x) (hh0 : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ f x) :
    densityLaw μ f = densityLaw μ h + densityLaw μ (fun x => f x-h x) ∧
    (∀ x, h x/f x ∈ Icc 0 1 ∧ 1-h x/f x = (f x-h x)/f x) ∧
    (densityLaw μ f).withDensity (fun x => ENNReal.ofReal (h x/f x)) = densityLaw μ h ∧
    (densityLaw μ f).withDensity (fun x => ENNReal.ofReal (1-h x/f x)) =
      densityLaw μ (fun x => f x-h x) := by
  have hr0 (x : Ω) : 0 ≤ f x-h x := sub_nonneg.mpr (hle x)
  have happly (x : Ω) : ENNReal.ofReal (h x) + ENNReal.ofReal (f x-h x) = ENNReal.ofReal (f x) := by
    rw [← ENNReal.ofReal_add (hh0 x) (hr0 x)]
    congr 1; ring
  have hcoin (x : Ω) : h x/f x ∈ Icc 0 1 ∧ 1-h x/f x = (f x-h x)/f x := by
    refine ⟨⟨div_nonneg (hh0 x) (hf0 x).le,(div_le_one (hf0 x)).mpr (hle x)⟩,?_⟩
    field_simp [(hf0 x).ne']
  refine ⟨?_,hcoin,?_,?_⟩
  · unfold densityLaw
    rw [← withDensity_add_left hh.ennreal_ofReal]
    congr 1; funext x; exact (happly x).symm
  · unfold densityLaw
    rw [← withDensity_mul μ hf.ennreal_ofReal (hh.div hf).ennreal_ofReal]
    congr 1; funext x
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (hf0 x).le]
    congr 1; field_simp [(hf0 x).ne']
  · unfold densityLaw
    rw [← withDensity_mul μ hf.ennreal_ofReal (measurable_const.sub (hh.div hf)).ennreal_ofReal]
    congr 1; funext x
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (hf0 x).le]
    congr 1; field_simp [(hf0 x).ne']

theorem integral_density (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (g : Ω → ℝ) :
    (∫ x, g x ∂densityLaw μ f) = ∫ x, f x*g x ∂μ := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (hf0 _),smul_eq_mul]

/-- Exact lost density mass; this also controls every bounded welfare
contribution from the residual. -/
theorem residual_mass_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {c E H : ℝ} (hc : 0 ≤ c)
    (hr : ∀ x, f x-h x ∈ Icc c E) (hH : 0 ≤ H)
    {Z : Ω → ℝ} (hZ : Measurable Z) (hZb : ∀ x, Z x ∈ Icc 0 H) :
    (densityLaw μ (fun x => f x-h x)).real univ ≤ E ∧
      (∫ x, Z x ∂densityLaw μ (fun x => f x-h x)) ≤ E*H := by
  have hmeas := hf.sub hh
  have hnon (x : Ω) := hc.trans (hr x).1
  have hi := ResidualMarket.bounded_integrable μ hmeas (fun x => ⟨hnon x,(hr x).2⟩)
  have heq := integral_density μ hmeas hnon (fun _ => (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one] at heq
  refine ⟨heq.trans_le (by simpa using integral_mono hi (integrable_const E) (fun x => (hr x).2)),?_⟩
  rw [integral_density μ hmeas hnon Z]
  have hprod := ResidualMarket.bounded_integrable μ (hmeas.mul hZ)
    (fun x => ⟨mul_nonneg (hnon x) (hZb x).1,mul_le_mul (hr x).2 (hZb x).2 (hZb x).1 (by linarith [hnon x,(hr x).2])⟩)
  simpa using integral_mono hprod (integrable_const (E*H)) (fun x =>
    mul_le_mul (hr x).2 (hZb x).2 (hZb x).1 (by linarith [hnon x,(hr x).2]))


/-- The actual public-coin joint law: true denotes the retained
population, false the residual. Its marginal on the original pair is
exactly the original matching, not merely close in weak topology. -/
def carvedLaw (μ : Measure Ω) (f h : Ω → ℝ) : Measure (Bool × Ω) :=
  (densityLaw μ h).map (fun x => (true,x)) +
    (densityLaw μ (fun x => f x-h x)).map (fun x => (false,x))

theorem carved_matching (μ : Measure Ω) {f h : Ω → ℝ}
    (hf : Measurable f) (hh : Measurable h)
    (hf0 : ∀ x, 0 < f x) (hh0 : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ f x) :
    (carvedLaw μ f h).map Prod.snd = densityLaw μ f := by
  unfold carvedLaw
  have ht : Measurable (fun x : Ω => (true,x)) := measurable_const.prodMk measurable_id
  have hf' : Measurable (fun x : Ω => (false,x)) := measurable_const.prodMk measurable_id
  rw [Measure.map_add _ _ measurable_snd,
    Measure.map_map measurable_snd ht, Measure.map_map measurable_snd hf']
  change (densityLaw μ h).map id + (densityLaw μ (fun x => f x-h x)).map id = _
  rw [Measure.map_id,Measure.map_id]
  exact (density_carve μ hf hh hf0 hh0 hle).1.symm

theorem carved_probability (μ : Measure Ω) {f h : Ω → ℝ}
    [IsProbabilityMeasure (densityLaw μ f)]
    (hf : Measurable f) (hh : Measurable h)
    (hf0 : ∀ x, 0 < f x) (hh0 : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ f x) :
    IsProbabilityMeasure (carvedLaw μ f h) := by
  constructor
  have he := carved_matching μ hf hh hf0 hh0 hle
  have h : (Measure.map Prod.snd (carvedLaw μ f h)) univ = 1 := by rw [he,measure_univ]
  rwa [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at h

/-- The upper bound for expected lost value of a retained-cell floor
plus the zero floor in the residual population. No conditional
distribution or equilibrium approximation has entered this estimate. -/
theorem carved_floor_gap (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f h Z L : Ω → ℝ} [IsProbabilityMeasure (densityLaw μ f)]
    (hf : Measurable f) (hh : Measurable h) (hZ : Measurable Z) (hL : Measurable L)
    (hf0 : ∀ x, 0 < f x) (hh0 : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ f x)
    {E H e : ℝ} (hE : ∀ x, f x-h x ≤ E)
    (hH : 0 ≤ H) (he : 0 ≤ e) (hZb : ∀ x, Z x ∈ Icc 0 H)
    (hLb : ∀ x, L x ∈ Icc 0 (Z x)) (hgap : ∀ x, Z x-L x ≤ e) :
    (∫ x : Bool × Ω, Z x.2-(if x.1 then L x.2 else 0) ∂carvedLaw μ f h) ≤ e+E*H := by
  let ν := densityLaw μ f
  let ν₁ := densityLaw μ h
  let ν₂ := densityLaw μ (fun x => f x-h x)
  have hν : ν = ν₁+ν₂ := (density_carve μ hf hh hf0 hh0 hle).1
  have h1 : ν₁ ≤ ν := by rw [hν]; exact Measure.le_add_right le_rfl
  have h2 : ν₂ ≤ ν := by rw [hν]; exact Measure.le_add_left le_rfl
  letI : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le ν h1
  letI : IsFiniteMeasure ν₂ := isFiniteMeasure_of_le ν h2
  have hmass : ν₁.real univ ≤ 1 := by
    change (ν₁ univ).toReal ≤ 1
    have h := ENNReal.toReal_mono (measure_ne_top ν _) (h1 univ)
    simpa [ν] using h
  let g : Bool × Ω → ℝ := fun x => Z x.2-(if x.1 then L x.2 else 0)
  have hg : Measurable g := (hZ.comp measurable_snd).sub
    (Measurable.ite (measurable_fst (measurableSet_singleton true))
      (hL.comp measurable_snd) measurable_const)
  have hgb (x : Bool × Ω) : g x ∈ Icc 0 H := by
    cases x with
    | mk j x =>
      cases j <;> dsimp [g]
      · simpa using hZb x
      · exact ⟨sub_nonneg.mpr (hLb x).2,by linarith [(hLb x).1,(hZb x).2]⟩
  have hi1 := ResidualMarket.bounded_integrable (ν₁.map (fun x => (true,x))) hg hgb
  have hi2 := ResidualMarket.bounded_integrable (ν₂.map (fun x => (false,x))) hg hgb
  change (∫ x, g x ∂(ν₁.map (fun x => (true,x))+ν₂.map (fun x => (false,x)))) ≤ e+E*H
  have ht : Measurable (fun x : Ω => (true,x)) := measurable_const.prodMk measurable_id
  have hf' : Measurable (fun x : Ω => (false,x)) := measurable_const.prodMk measurable_id
  rw [integral_add_measure hi1 hi2,integral_map ht.aemeasurable hg.aestronglyMeasurable,
    integral_map hf'.aemeasurable hg.aestronglyMeasurable]
  simp only [g,if_true,Bool.false_eq_true,if_false,sub_zero]
  have hi : Integrable (fun x => Z x-L x) ν₁ := ResidualMarket.bounded_integrable ν₁ (hZ.sub hL)
    (fun x => ⟨sub_nonneg.mpr (hLb x).2,hgap x⟩)
  have hh' := integral_mono hi (integrable_const e) hgap
  rw [integral_const,smul_eq_mul] at hh'
  have hret : (∫ x, Z x-L x ∂ν₁) ≤ e :=
    hh'.trans (by simpa using mul_le_mul_of_nonneg_right hmass he)
  have hres := (residual_mass_bound μ hf hh le_rfl
    (fun x => ⟨sub_nonneg.mpr (hle x),hE x⟩) hH hZ hZb).2
  exact add_le_add hret hres


section Net
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def center (e : ℝ) (a : X) (ls : List X) (x : X) : X :=
  match ls with
  | [] => a
  | b::bs => if x ∈ Metric.ball b e then b else center e a bs x

theorem center_measurable (e : ℝ) (a : X) (ls : List X) : Measurable (center e a ls) := by
  induction ls with
  | nil => exact measurable_const
  | cons b bs ih => exact Measurable.ite Metric.isOpen_ball.measurableSet measurable_const ih

theorem center_mem (e : ℝ) (a : X) (ls : List X) (x : X) : center e a ls x ∈ a::ls := by
  induction ls with
  | nil => simp [center]
  | cons b bs ih =>
    by_cases h : x ∈ Metric.ball b e
    · simp [center,h]
    · simp only [center,if_neg h,List.mem_cons] at *; tauto

theorem center_close (e : ℝ) (a : X) (ls : List X) (x : X)
    (h : ∃ b ∈ ls, x ∈ Metric.ball b e) : dist x (center e a ls x) < e := by
  induction ls with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hb : x ∈ Metric.ball b e
    · rw [center,if_pos hb]; exact hb
    · rw [center,if_neg hb]
      apply ih
      obtain ⟨c,hc,hx⟩ := h
      rcases List.mem_cons.mp hc with rfl | hc
      · contradiction
      · exact ⟨c,hc,hx⟩

theorem finite_center [CompactSpace X] [Nonempty X] {e : ℝ} (he : 0 < e) :
    ∃ (s : X → X) (ls : List X), Measurable s ∧
      (∀ x, s x ∈ ls) ∧ (∀ x, dist x (s x) < e) := by
  obtain ⟨t,_,ht,hcover⟩ := finite_cover_balls_of_compact (isCompact_univ (X:=X)) he
  let ls := ht.toFinset.toList
  let a : X := Classical.choice inferInstance
  refine ⟨center e a ls,a::ls,center_measurable e a ls,center_mem e a ls,?_⟩
  intro x
  apply center_close
  obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  exact ⟨b,by simpa [ls] using hb,hx⟩

end Net

section Grid
variable {Q V : Type*} [MetricSpace Q] [CompactSpace Q] [Nonempty Q]
    [MetricSpace V] [CompactSpace V] [Nonempty V]
    [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace V] [BorelSpace V]

def retained (f : Q × V → ℝ) (s : Q → Q) (t : V → V) (c σ e : ℝ)
    (x : Q × V) : ℝ := (1-σ)*max c (f (s x.1,t x.2)-e)

def cellFloor (Z : Q × V → ℝ) (s : Q → Q) (t : V → V) (e : ℝ) (x : Q × V) : ℝ :=
  max 0 (Z (s x.1,t x.2)-e)

/-- Uniformly approximate density and valuation by a finite grid of
actual product cells, with positive leftover density everywhere. -/
theorem retained_grid (f Z : Q × V → ℝ) (hf : Continuous f) (hZ : Continuous Z)
    {c C H σ e : ℝ} (hc : 0 < c) (hσ : σ ∈ Ioo 0 1) (he : 0 < e)
    (hfb : ∀ x, f x ∈ Icc c C) (hZb : ∀ x, Z x ∈ Icc 0 H) :
    ∃ (s : Q → Q) (t : V → V) (qs : List Q) (vs : List V),
      Measurable s ∧ Measurable t ∧ (∀ q, s q ∈ qs) ∧ (∀ v, t v ∈ vs) ∧
      (∀ x, retained f s t c σ e x ≥ 0 ∧
        σ*c ≤ f x-retained f s t c σ e x ∧
        f x-retained f s t c σ e x ≤ σ*C+2*e) ∧
      (∀ x, 0 ≤ cellFloor Z s t e x ∧ cellFloor Z s t e x ≤ Z x ∧
        Z x ≤ cellFloor Z s t e x+2*e) := by
  obtain ⟨δf,hδf,hf'⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) e he
  obtain ⟨δz,hδz,hz'⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hZ) e he
  let δ := min δf δz
  have hδ : 0 < δ := lt_min hδf hδz
  obtain ⟨s,qs,hs,hsrange,hsclose⟩ := finite_center (X:=Q) hδ
  obtain ⟨t,vs,ht,htrange,htclose⟩ := finite_center (X:=V) hδ
  have hclose (x : Q × V) : dist x (s x.1,t x.2) < δ := by
    rw [Prod.dist_eq]; exact max_lt (hsclose x.1) (htclose x.2)
  refine ⟨s,t,qs,vs,hs,ht,hsrange,htrange,?_,?_⟩
  · intro x
    have hh := hf' ((hclose x).trans_le (min_le_left _ _))
    rw [Real.dist_eq,abs_lt] at hh
    let g := max c (f (s x.1,t x.2)-e)
    have hgf : g ≤ f x := max_le (hfb x).1 (by linarith [hh.1])
    have hgc : c ≤ g := le_max_left _ _
    have hg0 := hc.le.trans hgc
    have hgf' : f x-g ≤ 2*e := by
      have hu := le_max_right c (f (s x.1,t x.2)-e)
      linarith [hh.2]
    have hgC := hgf.trans (hfb x).2
    have hlo := mul_le_mul_of_nonneg_left hgc hσ.1.le
    have hhi := mul_le_mul_of_nonneg_left hgC hσ.1.le
    have hdiff := sub_nonneg.mpr hgf
    change 0 ≤ (1-σ)*g ∧ σ*c ≤ f x-(1-σ)*g ∧ f x-(1-σ)*g ≤ σ*C+2*e
    exact ⟨mul_nonneg (sub_nonneg.mpr hσ.2.le) hg0,by linarith,by linarith⟩
  · intro x
    have hh := hz' ((hclose x).trans_le (min_le_right _ _))
    rw [Real.dist_eq,abs_lt] at hh
    have hl : cellFloor Z s t e x ≤ Z x := max_le (hZb x).1 (by linarith [hh.1])
    have hh' := le_max_right (0:ℝ) (Z (s x.1,t x.2)-e)
    exact ⟨le_max_left _ _,hl,by unfold cellFloor; linarith [hh.2]⟩

/-- On each announced retained rectangle, the joint submeasure is
exactly a constant multiple of the product of its restricted marginals. -/
theorem retained_rectangle_product (G : Measure Q) (F : Measure V)
    [IsFiniteMeasure G] [IsFiniteMeasure F]
    (f : Q × V → ℝ) (s : Q → Q) (t : V → V)
    (hs : Measurable s) (ht : Measurable t) (c σ e : ℝ) (q : Q) (v : V) :
    let A := s ⁻¹' {q}
    let B := t ⁻¹' {v}
    (densityLaw (G.prod F) (retained f s t c σ e)).restrict (A ×ˢ B) =
      ENNReal.ofReal ((1-σ)*max c (f (q,v)-e)) • ((G.restrict A).prod (F.restrict B)) := by
  dsimp
  have hA : MeasurableSet (s ⁻¹' {q}) := hs (measurableSet_singleton _)
  have hB : MeasurableSet (t ⁻¹' {v}) := ht (measurableSet_singleton _)
  rw [densityLaw,restrict_withDensity (hA.prod hB),← Measure.prod_restrict,← withDensity_const]
  apply withDensity_congr_ae
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hA.prod hB)] with x hx
  have hq : s x.1 = q := hx.1
  have hv : t x.2 = v := hx.2
  simp [retained,hq,hv]

/-- Quantitative D.1 high-extraction policy design. The retained
density and floor are constant on each announced rectangle, the
residual stays uniformly positive, and the full public-coin law
preserves the matching exactly. -/
theorem high_vertex_design (G : Measure Q) (F : Measure V)
    [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    (f Z : Q × V → ℝ) (hf : Continuous f) (hZ : Continuous Z)
    [IsProbabilityMeasure (densityLaw (G.prod F) f)]
    {c C H σ e : ℝ} (hc : 0 < c) (hσ : σ ∈ Ioo 0 1) (he : 0 < e) (hH : 0 ≤ H)
    (hfb : ∀ x, f x ∈ Icc c C) (hZb : ∀ x, Z x ∈ Icc 0 H) :
    ∃ (s : Q → Q) (t : V → V) (qs : List Q) (vs : List V),
      Measurable s ∧ Measurable t ∧ (∀ q, s q ∈ qs) ∧ (∀ v, t v ∈ vs) ∧
      let h := retained f s t c σ e
      let L := cellFloor Z s t e
      Measurable h ∧ Measurable L ∧
      (∀ x, 0 ≤ h x ∧ σ*c ≤ f x-h x ∧ f x-h x ≤ σ*C+2*e) ∧
      (∀ x, 0 ≤ L x ∧ L x ≤ Z x ∧ Z x ≤ L x+2*e) ∧
      IsProbabilityMeasure (carvedLaw (G.prod F) f h) ∧
      (carvedLaw (G.prod F) f h).map Prod.snd = densityLaw (G.prod F) f ∧
      (densityLaw (G.prod F) (fun x => f x-h x)).real univ ≤ σ*C+2*e ∧
      (∫ x : Bool × (Q × V), Z x.2-(if x.1 then L x.2 else 0) ∂carvedLaw (G.prod F) f h) ≤
        2*e+(σ*C+2*e)*H := by
  obtain ⟨s,t,qs,vs,hs,ht,hs',ht',hret,hfloor⟩ := retained_grid f Z hf hZ hc hσ he hfb hZb
  let h := retained f s t c σ e
  let L := cellFloor Z s t e
  have hm : Measurable (fun x : Q × V => (s x.1,t x.2)) :=
    (hs.comp measurable_fst).prodMk (ht.comp measurable_snd)
  have hh : Measurable h := measurable_const.mul (measurable_const.max ((hf.measurable.comp hm).sub measurable_const))
  have hl : Measurable L := measurable_const.max ((hZ.measurable.comp hm).sub measurable_const)
  have hhp (x : Q × V) := (hret x).1
  have hle (x : Q × V) : h x ≤ f x := by
    have h := (hret x).2.1
    exact sub_nonneg.mp ((mul_nonneg hσ.1.le hc.le).trans h)
  have hf0 (x : Q × V) := hc.trans_le (hfb x).1
  have hmass := residual_mass_bound (G.prod F) hf.measurable hh (mul_nonneg hσ.1.le hc.le)
    (fun x => ⟨(hret x).2.1,(hret x).2.2⟩) hH hZ.measurable hZb
  refine ⟨s,t,qs,vs,hs,ht,hs',ht',hh,hl,hret,hfloor,carved_probability _ hf.measurable hh hf0 hhp hle,
    carved_matching _ hf.measurable hh hf0 hhp hle,hmass.1,?_⟩
  exact carved_floor_gap (G.prod F) hf.measurable hh hZ.measurable hl hf0 hhp hle
    (fun x => (hret x).2.2) hH (by positivity) hZb
    (fun x => ⟨(hfloor x).1,(hfloor x).2.1⟩) (fun x => by linarith [(hfloor x).2.2])


/-- The floor approximation error tends to zero at the original
matching, with finitely many public labels at every fixed accuracy. -/
theorem high_vertex_design_arbitrary_accuracy (G : Measure Q) (F : Measure V)
    [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    (f Z : Q × V → ℝ) (hf : Continuous f) (hZ : Continuous Z)
    [IsProbabilityMeasure (densityLaw (G.prod F) f)]
    {c C H ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hε : 0 < ε)
    (hfb : ∀ x, f x ∈ Icc c C) (hZb : ∀ x, Z x ∈ Icc 0 H) :
    ∃ (s : Q → Q) (t : V → V) (qs : List Q) (vs : List V) (σ e : ℝ),
      σ ∈ Ioo 0 1 ∧ 0 < e ∧
      Measurable s ∧ Measurable t ∧ (∀ q, s q ∈ qs) ∧ (∀ v, t v ∈ vs) ∧
      let h := retained f s t c σ e
      let L := cellFloor Z s t e
      Measurable h ∧ Measurable L ∧
      (∀ x, 0 ≤ h x ∧ σ*c ≤ f x-h x ∧ f x-h x ≤ σ*C+2*e) ∧
      (∀ x, 0 ≤ L x ∧ L x ≤ Z x ∧ Z x ≤ L x+2*e) ∧
      IsProbabilityMeasure (carvedLaw (G.prod F) f h) ∧
      (carvedLaw (G.prod F) f h).map Prod.snd = densityLaw (G.prod F) f ∧
      (∫ x : Bool × (Q × V), Z x.2-(if x.1 then L x.2 else 0) ∂carvedLaw (G.prod F) f h) ≤ ε := by
  let σ := min (1/2:ℝ) (ε/(4*(C*H+1)))
  let e := ε/(8*(H+1))
  have hden : 0 < 4*(C*H+1) := by positivity
  have hden' : 0 < 8*(H+1) := by positivity
  have hσ : σ ∈ Ioo 0 1 :=
    ⟨lt_min (by norm_num) (div_pos hε hden),(min_le_left _ _).trans_lt (by norm_num)⟩
  have he : 0 < e := div_pos hε hden'
  obtain ⟨s,t,qs,vs,hs,ht,hr,hr',hh,hl,hret,hfloor,hprob,hmatch,_,hgap⟩ :=
    high_vertex_design G F f Z hf hZ hc hσ he hH hfb hZb
  have hsig : σ*(C*H+1) ≤ ε/4 := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1/2:ℝ) (ε/(4*(C*H+1))))
    change σ*(4*(C*H+1)) ≤ ε at h
    linarith
  have heq : e*(8*(H+1)) = ε := by dsimp [e]; field_simp
  have hB : 2*e+(σ*C+2*e)*H ≤ ε := by
    have hsig' : σ*C*H ≤ ε/4 := by linarith [hσ.1]
    linarith
  exact ⟨s,t,qs,vs,σ,e,hσ,he,hs,ht,hr,hr',hh,hl,hret,hfloor,hprob,hmatch,hgap.trans hB⟩


end Grid

/-- With a product law in a retained cell, observing the seller's
quality does not change his taste distribution. The buyer may use
the same prior mean at every quote. Every bounded posterior valuation
then admits an exact pooled monopoly quote, even with taste atoms. -/
theorem independent_cell_pool {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]
    (G : Measure Q) (F : Measure V) [IsProbabilityMeasure G] [IsProbabilityMeasure F]
    (Z : Q × V → ℝ) (hZ : Measurable Z) {H : ℝ} (hH : 0 ≤ H)
    (hZb : ∀ x, Z x ∈ Icc 0 H) :
    let m := fun v => ∫ q, Z (q,v) ∂G
    ∃ p ∈ Icc 0 H, SilentBuyerPricing.Equilibrium F m (SilentBuyerPricing.tieAccept m)
      (Measure.dirac p) 0 := by
  dsimp
  have hm : Measurable (fun v => ∫ q, Z (q,v) ∂G) :=
    hZ.stronglyMeasurable.integral_prod_left'.measurable
  have hb (v : V) : (∫ q, Z (q,v) ∂G) ≤ H := by
    have hi := ResidualMarket.bounded_integrable G (hZ.comp (measurable_id.prodMk measurable_const))
      (fun q => hZb (q,v))
    simpa using integral_mono hi (integrable_const H) (fun q => (hZb (q,v)).2)
  exact SilentBuyerPricing.exact_exists F hm hH hb


/-- Robust full extraction on any public cell with all possible values
in a short interval [k,H]. The seller need not be uninformed:
the integrated deviation condition is implied by E2 observation by
observation. The common floor applies to off-path as well as on-path
buyer beliefs. This bound allows arbitrary distributions of quotes. -/
theorem near_extraction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z m p a : Ω → ℝ) {k H δ η : ℝ}
    (hk : 0 ≤ k) (hkH : k ≤ H) (hδ : 0 ≤ δ) (hη : 0 < η) (hδη : δ ≤ η^2)
    (hZ : Measurable Z) (hm : Measurable m) (hp : Measurable p) (ha : Measurable a)
    (hb : ∀ᵐ x ∂μ, Z x ∈ Icc k H ∧ m x ∈ Icc k H ∧
      0 ≤ p x ∧ a x ∈ Icc (0:ℝ) 1 ∧ a x*(p x-m x) ≤ δ)
    (hBayes : (∫ x, a x*Z x ∂μ) = ∫ x, a x*m x ∂μ)
    (d h : ℝ → Ω → ℝ) (hd : ∀ q, Measurable (d q))
    (hbuy : ∀ᵐ x ∂μ, ∀ q ≥ 0, d q x ∈ Icc (0:ℝ) 1 ∧ k ≤ h q x ∧
      max (h q x-q) 0 ≤ d q x*(h q x-q)+δ)
    (hsell : ∀ q ≥ 0, (∫ x, q*d q x ∂μ) ≤ (∫ x, p x*a x ∂μ)+δ) :
    let W := ∫ x, Z x ∂μ
    let S := ∫ x, p x*a x ∂μ
    let B := ∫ x, a x*(Z x-p x) ∂μ
    let loss := H-k+(H+1)*η+δ
    |B| ≤ loss ∧ |S-W| ≤ loss+δ := by
  dsimp
  let S := ∫ x, p x*a x ∂μ
  let B := ∫ x, a x*(Z x-p x) ∂μ
  let W := ∫ x, Z x ∂μ
  have hH := hk.trans hkH
  have ho := payoff_outer_bounds μ Z m p a H δ hH hδ hZ hm hp ha
    (hb.mono fun x hx => ⟨⟨hk.trans hx.1.1,hx.1.2⟩,⟨hk.trans hx.2.1.1,hx.2.1.2⟩,hx.2.2⟩) hBayes
  have hS0 : 0 ≤ S := integral_nonneg_of_ae (hb.mono fun x hx => mul_nonneg hx.2.2.1 hx.2.2.2.1.1)
  have hW : W ≤ H := by
    have hi := (integrable_const H).mono' hZ.aestronglyMeasurable
      (hb.mono fun x hx => by rw [Real.norm_eq_abs,abs_of_nonneg (hk.trans hx.1.1)]; exact hx.1.2)
    simpa [W] using integral_mono_ae hi (integrable_const H) (hb.mono fun x hx => hx.1.2)
  have hS : k-(H+1)*η-δ ≤ S := by
    by_cases hh : k ≤ η
    · nlinarith [mul_nonneg hH hη.le]
    · let q := k-η
      have hq : 0 ≤ q := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hh))
      have hqi : Integrable (fun x => q*d q x) μ :=
        (integrable_const q).mono' (measurable_const.mul (hd q)).aestronglyMeasurable
          (hbuy.mono fun x hx => by
            have ha' := (hx q hq).1
            rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hq ha'.1)]
            exact mul_le_of_le_one_right hq ha'.2)
      have hl : ∀ᵐ x ∂μ, k-(H+1)*η ≤ q*d q x := hbuy.mono fun x hx => by
        obtain ⟨ha',hm',hob⟩ := hx q hq
        have hqH : q ≤ H := by dsimp [q]; linarith
        have hgap : η ≤ h q x-q := by dsimp [q]; linarith
        have hprod := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr ha'.2)
        have hloss : (1-d q x)*η ≤ δ := by
          linarith [le_max_left (h q x-q) 0,hob,hprod]
        have hle : 1-d q x ≤ η := by
          by_contra! hn
          have ht := mul_lt_mul_of_pos_right hn hη
          nlinarith [hloss,hδη]
        have hmul := mul_le_mul_of_nonneg_left hle hq
        have hmul' := mul_le_mul_of_nonneg_right hqH hη.le
        dsimp [q] at *
        nlinarith
      have hI := integral_mono_ae (integrable_const (k-(H+1)*η)) hqi hl
      have hs := hsell q hq
      simp only [integral_const,probReal_univ,one_smul] at hI
      linarith
  have hBl : -δ ≤ B := ho.2.2.1
  have htot : B+S ≤ W := ho.2.2.2
  have hL0 : 0 ≤ H-k+(H+1)*η := add_nonneg (sub_nonneg.mpr hkH) (mul_nonneg (by linarith) hη.le)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- The same full-extraction argument when each public label has its
own lower endpoint. The deviation price is a measurable function
of that label, so a single test of E2 suffices. The integral of the
gap from true value to the label floor is the only approximation
loss; in particular the residual label can use floor zero. -/
theorem labelled_high_extraction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z m p a lo : Ω → ℝ) {H δ η e : ℝ}
    (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hη : 0 < η) (hδη : δ ≤ η^2)
    (he : 0 ≤ e) (hZ : Measurable Z) (hm : Measurable m)
    (hp : Measurable p) (ha : Measurable a) (hl : Measurable lo)
    (hb : ∀ᵐ x ∂μ, lo x ∈ Icc 0 H ∧ Z x ∈ Icc (lo x) H ∧ m x ∈ Icc (lo x) H ∧
      0 ≤ p x ∧ a x ∈ Icc (0:ℝ) 1 ∧ a x*(p x-m x) ≤ δ)
    (hgap : (∫ x, Z x-lo x ∂μ) ≤ e)
    (hBayes : (∫ x, a x*Z x ∂μ) = ∫ x, a x*m x ∂μ)
    (d h : ℝ → Ω → ℝ) (hd : Measurable (fun x => d (max 0 (lo x-η)) x))
    (hbuy : ∀ᵐ x ∂μ, ∀ q ≥ 0, d q x ∈ Icc (0:ℝ) 1 ∧ lo x ≤ h q x ∧
      max (h q x-q) 0 ≤ d q x*(h q x-q)+δ)
    (hsell : (∫ x, max 0 (lo x-η)*d (max 0 (lo x-η)) x ∂μ) ≤
       (∫ x, p x*a x ∂μ)+δ) :
    let W := ∫ x, Z x ∂μ
    let S := ∫ x, p x*a x ∂μ
    let B := ∫ x, a x*(Z x-p x) ∂μ
    let loss := e+(H+1)*η+δ
    |B| ≤ loss ∧ |S-W| ≤ loss+δ := by
  dsimp
  let S := ∫ x, p x*a x ∂μ
  let B := ∫ x, a x*(Z x-p x) ∂μ
  let W := ∫ x, Z x ∂μ
  let q := fun x => max 0 (lo x-η)
  have hO := payoff_outer_bounds μ Z m p a H δ hH hδ hZ hm hp ha
    (hb.mono fun x hx => ⟨⟨hx.1.1.trans hx.2.1.1,hx.2.1.2⟩,
      ⟨hx.1.1.trans hx.2.2.1.1,hx.2.2.1.2⟩,hx.2.2.2⟩) hBayes
  have hli : Integrable lo μ := (integrable_const H).mono' hl.aestronglyMeasurable
    (hb.mono fun x hx => by rw [Real.norm_eq_abs,abs_of_nonneg hx.1.1]; exact hx.1.2)
  have hzi : Integrable Z μ := (integrable_const H).mono' hZ.aestronglyMeasurable
    (hb.mono fun x hx => by rw [Real.norm_eq_abs,abs_of_nonneg (hx.1.1.trans hx.2.1.1)]; exact hx.2.1.2)
  have hqi : Integrable (fun x => q x * d (q x) x) μ := by
    apply (integrable_const H).mono' (((measurable_const.max (hl.sub measurable_const)).mul hd).aestronglyMeasurable)
    filter_upwards [hb,hbuy] with x hx hbuy'
    have hq0 : 0 ≤ q x := le_max_left _ _
    have hqH : q x ≤ H := max_le hH (by linarith [hx.1.2])
    have ha' := (hbuy' _ hq0).1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hq0 ha'.1)]
    exact (mul_le_of_le_one_right hq0 ha'.2).trans hqH
  have hpt : ∀ᵐ x ∂μ, lo x-(H+1)*η ≤ q x * d (q x) x := by
    filter_upwards [hb,hbuy] with x hx hbuy'
    have hq0 : 0 ≤ q x := le_max_left _ _
    obtain ⟨ha',hm',hob⟩ := hbuy' (q x) hq0
    by_cases hlow : lo x ≤ η
    · have h0 := mul_nonneg hq0 ha'.1
      nlinarith [mul_nonneg hH hη.le]
    · have hqeq : q x = lo x-η := max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hlow)))
      have hqH : q x ≤ H := by rw [hqeq]; linarith [hx.1.2]
      have hgap' : η ≤ h (q x) x-q x := by linarith [hqeq,hm']
      have hprod := mul_le_mul_of_nonneg_left hgap' (sub_nonneg.mpr ha'.2)
      have hloss : (1-d (q x) x)*η ≤ δ := by linarith [le_max_left (h (q x) x-q x) 0,hob,hprod]
      have hle : 1-d (q x) x ≤ η := by
        by_contra! hn
        have ht := mul_lt_mul_of_pos_right hn hη
        nlinarith [hloss,hδη]
      have hp := mul_le_mul_of_nonneg_left hle hq0
      have hh := mul_le_mul_of_nonneg_right hqH hη.le
      linarith
  have hI := integral_mono_ae (hli.sub (integrable_const ((H+1)*η))) hqi hpt
  change (∫ x, lo x-(H+1)*η ∂μ) ≤ ∫ x, q x*d (q x) x ∂μ at hI
  rw [integral_sub hli (integrable_const ((H+1)*η)),integral_const,probReal_univ,one_smul] at hI
  rw [integral_sub hzi hli] at hgap
  have hS : W-e-(H+1)*η-δ ≤ S := by
    change (∫ x, Z x ∂μ)-e-(H+1)*η-δ ≤ ∫ x, p x*a x ∂μ
    exact by linarith only [hI,hgap,hsell]
  have hBl : -δ ≤ B := hO.2.2.1
  have htotal : B+S ≤ W := hO.2.2.2
  have hpos := mul_nonneg (show 0 ≤ H+1 by linarith) hη.le
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩


end
end ResearchNotes.DistributivePower.RectangularCarving
