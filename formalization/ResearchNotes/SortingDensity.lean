import ResearchNotes.SortingAttainment

/-! The category type marginal of the paper is the office type law
weighted by its mean workload. Recover workload shares and conditional
task priors from the measure-valued sorting itself. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z W Cat : Type*} [MeasurableSpace Z] [Fintype W] [Fintype Cat]
local notation "FM" => FiniteMeasure

def workloadDensity (G : FM Z) (l : W → FM Z) (w : W) (z : Z) : ℝ≥0∞ :=
  (l w : Measure Z).rnDeriv (G : Measure Z) z

theorem workloadDensity_measurable (G : FM Z) (l : W → FM Z) (w : W) :
    Measurable (workloadDensity G l w) := Measure.measurable_rnDeriv _ _

theorem workloadDensity_le (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G) (w : W) :
    (l w : Measure Z) ≤ (G : Measure Z) := by
  classical
  rw [← hl,FiniteMeasure.toMeasure_sum]
  rw [Measure.le_iff]
  intro B _
  rw [Measure.finset_sum_apply]
  exact Finset.single_le_sum (fun j _ => zero_le ((l j : Measure Z) B)) (Finset.mem_univ w)

theorem workloadDensity_repr (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G) (w : W) :
    (G : Measure Z).withDensity (workloadDensity G l w) = (l w : Measure Z) :=
  Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (workloadDensity_le G l hl w))

theorem withDensity_finset {A : Type*} [MeasurableSpace A] {J : Type*}
    (μ : Measure A) (s : Finset J) (f : J → A → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) :
    μ.withDensity (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, μ.withDensity (f j) := by
  ext B hB
  rw [withDensity_apply _ hB,Measure.finset_sum_apply]
  simp_rw [withDensity_apply _ hB]
  exact lintegral_finset_sum _ (fun j _ => hf j)

theorem workloadDensity_sum (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G) :
    ∀ᵐ z ∂(G : Measure Z), ∑ w, workloadDensity G l w z = 1 := by
  classical
  have hm := Finset.measurable_sum Finset.univ (fun w _ => workloadDensity_measurable G l w)
  have he : (G : Measure Z).withDensity (fun z => ∑ w, workloadDensity G l w z) = (G : Measure Z) := by
    rw [withDensity_finset _ _ _ (workloadDensity_measurable G l)]
    simp_rw [workloadDensity_repr G l hl]
    rw [← FiniteMeasure.toMeasure_sum,hl]
  have h := Measure.rnDeriv_withDensity (G : Measure Z) hm
  rw [he] at h
  exact h.symm.trans (Measure.rnDeriv_self _)

theorem workloadDensity_bounded (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G) :
    ∀ᵐ z ∂(G : Measure Z), ∀ w, workloadDensity G l w z ≤ 1 := by
  classical
  filter_upwards [workloadDensity_sum G l hl] with z hz w
  rw [← hz]
  exact Finset.single_le_sum (fun j _ => zero_le (workloadDensity G l j z)) (Finset.mem_univ w)

theorem workloadDensity_admissible (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G)
    (A : W → Set Z) (hA : ∀ w, MeasurableSet (A w))
    (ha : ∀ w, (l w : Measure Z) ≤ (G : Measure Z).restrict (A w)) :
    ∀ᵐ z ∂(G : Measure Z), ∀ w, z ∉ A w → workloadDensity G l w z = 0 := by
  have h (w : W) : ∀ᵐ z ∂(G : Measure Z), z ∉ A w → workloadDensity G l w z = 0 := by
    have hzero : (l w : Measure Z) (A w)ᶜ = 0 := by
      apply le_antisymm _ (zero_le _)
      calc
        (l w : Measure Z) (A w)ᶜ ≤ ((G : Measure Z).restrict (A w)) (A w)ᶜ := ha w _
        _ = 0 := by rw [Measure.restrict_apply (hA w).compl]; simp
    rw [← workloadDensity_repr G l hl w,withDensity_apply _ (hA w).compl] at hzero
    have h' := (lintegral_eq_zero_iff (workloadDensity_measurable G l w)).mp hzero
    change ∀ᵐ z ∂((G : Measure Z).restrict (A w)ᶜ), workloadDensity G l w z = 0 at h'
    rw [ae_restrict_iff' (hA w).compl] at h'
    filter_upwards [h'] with z hz hza
    exact hz hza
  exact (ae_all_iff.mpr h)

def meanLoadDensity (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z) (i : Cat) (z : Z) : ℝ≥0∞ :=
  ∑ w, (d w i : ℝ≥0∞) * workloadDensity G l w z

theorem meanLoadDensity_measurable (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z) (i : Cat) :
    Measurable (meanLoadDensity d G l i) :=
  Finset.measurable_sum _ fun w _ => measurable_const.mul (workloadDensity_measurable G l w)

theorem loadMeasure_density (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z)
    (hl : (∑ w, l w) = G) (i : Cat) :
    (loadMeasure d l i : Measure Z) = (G : Measure Z).withDensity (meanLoadDensity d G l i) := by
  classical
  unfold meanLoadDensity loadMeasure
  rw [FiniteMeasure.toMeasure_sum,withDensity_finset _ _ _ (fun w => measurable_const.mul
    (workloadDensity_measurable G l w))]
  apply Finset.sum_congr rfl
  intro w _
  change (d w i : ℝ≥0∞) • (l w : Measure Z) =
    (G : Measure Z).withDensity ((d w i : ℝ≥0∞) • workloadDensity G l w)
  rw [withDensity_smul _ (workloadDensity_measurable G l w),workloadDensity_repr G l hl w]

/-- Every bounded (including signed) integrable category payoff is integrated
against the actual expected workload times the office type distribution. -/
theorem loadMeasure_integral (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z)
    (hl : (∑ w, l w) = G) (i : Cat) (f : Z → ℝ) :
    (∫ z, f z ∂(loadMeasure d l i : Measure Z)) =
      ∫ z, (meanLoadDensity d G l i z).toReal * f z ∂(G : Measure Z) := by
  have hfinite : ∀ᵐ z ∂(G : Measure Z), meanLoadDensity d G l i z < ∞ := by
    filter_upwards [workloadDensity_bounded G l hl] with z hz
    unfold meanLoadDensity
    exact (ENNReal.sum_ne_top.mpr (fun w _ => ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hz w)))).lt_top
  rw [loadMeasure_density d G l hl i]
  simpa [smul_eq_mul] using integral_withDensity_eq_integral_toReal_smul
    (meanLoadDensity_measurable d G l i) hfinite f

/-- Null sets for a conditional category prior can be transferred to the
office population exactly on positive-load rows. -/
theorem loadMeasure_ae_iff (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z)
    (hl : (∑ w, l w) = G) (i : Cat) (p : Z → Prop) :
    (∀ᵐ z ∂(loadMeasure d l i : Measure Z), p z) ↔
      ∀ᵐ z ∂(G : Measure Z), meanLoadDensity d G l i z ≠ 0 → p z := by
  rw [loadMeasure_density d G l hl i,ae_withDensity_iff (meanLoadDensity_measurable d G l i)]

theorem workloadShares_sum (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G) :
    ∀ᵐ z ∂(G : Measure Z), ∑ w, (workloadDensity G l w z).toReal = 1 := by
  filter_upwards [workloadDensity_sum G l hl, workloadDensity_bounded G l hl] with z hs hb
  rw [← ENNReal.toReal_sum (fun w _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hb w)), hs]
  simp

theorem meanLoadDensity_real (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z)
    (hl : (∑ w, l w) = G) (i : Cat) :
    ∀ᵐ z ∂(G : Measure Z), (meanLoadDensity d G l i z).toReal =
      meanLoad d (fun w => (workloadDensity G l w z).toReal) i := by
  filter_upwards [workloadDensity_bounded G l hl] with z hb
  unfold meanLoadDensity meanLoad
  rw [ENNReal.toReal_sum (fun w _ => ENNReal.mul_ne_top (by simp)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hb w)))]
  apply Finset.sum_congr rfl
  intro w _
  simp [ENNReal.toReal_mul,mul_comm]

theorem loadMeasure_integral_mean (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z)
    (hl : (∑ w, l w) = G) (i : Cat) (f : Z → ℝ) :
    (∫ z, f z ∂(loadMeasure d l i : Measure Z)) =
      ∫ z, meanLoad d (fun w => (workloadDensity G l w z).toReal) i * f z ∂(G : Measure Z) := by
  rw [loadMeasure_integral d G l hl i]
  apply integral_congr_ae
  filter_upwards [meanLoadDensity_real d G l hl i] with z hz
  rw [hz]


/-- A genuine finite workload lottery, agreeing almost everywhere with the
Radon--Nikodym shares. On a population-null exceptional set, use a fixed
fallback label; admissibility is asserted on the population law. -/
theorem workloadLottery_from_measures [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (G : FM Z) (l : W → FM Z) (hl : (∑ w, l w) = G) :
    ∃ D : Kernel Z W, IsMarkovKernel D ∧
      (∀ w, (G : Measure Z).withDensity (fun z => D z {w}) = (l w : Measure Z)) ∧
      (∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G l w z) := by
  classical
  let w₀ : W := Classical.choice ‹Nonempty W›
  let E : Set Z := {z | (∑ w, workloadDensity G l w z) = 1}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (Finset.measurable_sum _ (fun w _ => workloadDensity_measurable G l w)) measurable_const
  have hb (z : Z) (hz : z ∈ E) (w : W) : workloadDensity G l w z ≤ 1 := by
    change (∑ w, workloadDensity G l w z) = 1 at hz
    rw [← hz]
    exact Finset.single_le_sum (fun j _ => zero_le (workloadDensity G l j z)) (Finset.mem_univ w)
  let r : Z → W → ℝ := fun z w => if z ∈ E then (workloadDensity G l w z).toReal
    else if w = w₀ then 1 else 0
  have hr (z : Z) (w : W) : r z w ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hz : z ∈ E
    · simp only [r,hz,if_pos,mem_Icc]
      exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb z hz w)⟩
    · by_cases hw : w = w₀ <;> simp [r,hz,hw]
  let a : Z → W → Set.Icc (0 : ℝ) 1 := fun z w => ⟨r z w,hr z w⟩
  have ha : Measurable a := by
    apply measurable_pi_lambda
    intro w
    exact ((workloadDensity_measurable G l w).ennreal_toReal.piecewise hE measurable_const).subtype_mk
  have has (z : Z) : ∑ w, (a z w).1 = 1 := by
    by_cases hz : z ∈ E
    · simp only [a,r,hz,if_pos]
      rw [← ENNReal.toReal_sum (fun w _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hb z hz w))]
      change (∑ w, workloadDensity G l w z) = 1 at hz
      rw [hz]
      simp
    · simp [a,r,hz]
  let D := workloadKernel a ha
  have hD : IsMarkovKernel D := workloadKernel_markov a ha has
  have hh : ∀ᵐ z ∂(G : Measure Z), ∀ w, D z {w} = workloadDensity G l w z := by
    filter_upwards [workloadDensity_sum G l hl] with z hz w
    have hz' : z ∈ E := hz
    rw [show D z {w} = ENNReal.ofReal (a z w).1 from workloadKernel_singleton a ha z w]
    simp only [a,r,hz',if_pos]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hb z hz' w))
  refine ⟨D,hD,?_,hh⟩
  intro w
  rw [← workloadDensity_repr G l hl w]
  apply withDensity_congr_ae
  filter_upwards [hh] with z hz
  exact hz w


/-- The measure-valued sorting objective equals the original B + S integral
with expected workload n_i(z) and the actual conditional prior. -/
theorem sortValue_meanLoad [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
    {Θ : Cat → Type*} [∀ i, MetricSpace (Θ i)] [∀ i, CompactSpace (Θ i)]
    [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)]
    {L H : ℝ} (d : W → Cat → ℕ) (G : FM Z) (l : W → FM Z)
    (hl : (∑ w, l w) = G) (γ : ∀ i, FM (Θ i × Z))
    (base : ∀ i, C(Θ i × Z,ℝ)) (F : Cat → Kernel Z (Set.Icc L H))
    [∀ i, IsMarkovKernel (F i)] :
    SortValue (L := L) (H := H) d base l γ F =
      ∑ i, ((∫ t, base i t ∂(γ i : Measure (Θ i × Z))) +
         ∫ z, meanLoad d (fun w => (workloadDensity G l w z).toReal) i *
           scalarValue (rowLaw (F i) z) ∂(G : Measure Z)) := by
  unfold SortValue
  apply Finset.sum_congr rfl
  intro i _
  rw [loadMeasure_integral_mean d G l hl i]


end
end ResearchNotes.CountervailingPower
