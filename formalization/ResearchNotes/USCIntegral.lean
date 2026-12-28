import ResearchNotes.CompactArgmax
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded nonnegative USC functions on compact metric products have
jointly USC expected value as both the probability law and decision vary.
The proof uses continuous distance-penalized majorants, avoiding a finite
action or discrete probability assumption. -/
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace ResearchNotes
noncomputable section
variable {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
  [MeasurableSpace A] [BorelSpace A]

theorem usc_lipschitz_majorants (f : A → ℝ) (hf : UpperSemicontinuous f)
    (B : ℝ) (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    ∃ g : ℕ → A → ℝ, (∀ n x y, |g n x - g n y| ≤ (n:ℝ)*dist x y) ∧
      (∀ n x, f x ≤ g n x) ∧ (∀ n x, g n x ≤ B) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  classical
  have hm (n : ℕ) : ∃ g : A → ℝ, ∀ x, ∃ y, f y-(n:ℝ)*dist x y = g x ∧
      ∀ z, f z-(n:ℝ)*dist x z ≤ g x := by
    have hc : UpperSemicontinuous (fun p : A × A => f p.2 - (n:ℝ)*dist p.1 p.2) :=
      by
        simpa only [sub_eq_add_neg] using (hf.comp continuous_snd).add
          (continuous_const.mul (continuous_fst.dist continuous_snd)).neg.upperSemicontinuous
    obtain ⟨v,_,hv⟩ := compact_restricted_maximum _ hc univ isClosed_univ univ_nonempty
    exact ⟨v,fun x => by
      obtain ⟨y,_,hy,hy'⟩ := hv x
      exact ⟨y,hy,fun z => hy' z (mem_univ _)⟩⟩
  choose g hg using hm
  have hl (n : ℕ) (x : A) : f x ≤ g n x := by
    obtain ⟨_,_,h⟩ := hg n x
    simpa using h x
  have hu (n : ℕ) (x : A) : g n x ≤ B := by
    obtain ⟨y,hy,_⟩ := hg n x
    rw [← hy]
    linarith [hB y,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) ((dist_nonneg : 0 ≤ dist x y))]
  have hdiff (n : ℕ) (x y : A) : g n x - g n y ≤ (n:ℝ)*dist x y := by
    obtain ⟨z,hz,_⟩ := hg n x
    obtain ⟨_,_,hh⟩ := hg n y
    have htri : dist y z ≤ dist x y + dist x z := by simpa [dist_comm y x] using dist_triangle y x z
    have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith [hh z]
  refine ⟨g,fun n x y => abs_le.mpr ⟨?_,hdiff n x y⟩,hl,hu,?_⟩
  · have hh := hdiff n y x
    rw [dist_comm y x] at hh
    linarith
  · intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have he : {y | f y < f x + ε} ∈ 𝓝 x := hf x _ (by linarith)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
    obtain ⟨N,hN⟩ := exists_nat_gt ((B-f x)/δ)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨y,hy,_⟩ := hg n x
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hl n x))]
    by_cases hd : dist x y < δ
    · have hfy := hball (show y ∈ Metric.ball x δ from by simpa [Metric.mem_ball,dist_comm] using hd)
      change f y < f x + ε at hfy
      have hn0 : 0 ≤ (n:ℝ)*dist x y := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
      linarith
    · have hN' : B-f x < (N:ℝ)*δ := (div_lt_iff₀ hδ).mp hN
      have hnn : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
      have hnd := mul_le_mul hnn (le_of_not_gt hd) hδ.le (Nat.cast_nonneg n)
      linarith [hB y]

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem continuous_lipschitz_integral (g : X × Y → ℝ) (K B : ℝ) (hK : 0 ≤ K)
    (hl : ∀ a b, |g a - g b| ≤ K*dist a b) (hb : ∀ a, |g a| ≤ B) :
    Continuous (fun p : ProbabilityMeasure X × Y => ∫ x, g (x,p.2) ∂(p.1 : Measure X)) := by
  have hc : Continuous g := (LipschitzWith.of_dist_le_mul (K := ⟨K,hK⟩)
    fun a b => by simpa [Real.dist_eq] using hl a b).continuous
  have hi (P : ProbabilityMeasure X) (y : Y) : Integrable (fun x => g (x,y)) (P : Measure X) :=
    Integrable.of_bound (hc.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
      B (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb (x,y))
  have hvar (P : ProbabilityMeasure X) (y z : Y) :
      |(∫ x, g (x,y) ∂(P : Measure X)) - ∫ x, g (x,z) ∂(P : Measure X)| ≤ K*dist y z := by
    rw [← integral_sub (hi P y) (hi P z)]
    calc
      _ = ‖∫ x, g (x,y)-g (x,z) ∂(P : Measure X)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖g (x,y)-g (x,z)‖ ∂(P : Measure X) := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, K*dist y z ∂(P : Measure X) := integral_mono_of_nonneg
        (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs,Prod.dist_eq] using hl (x,y) (x,z))
      _ = _ := by simp
  rw [continuous_iff_continuousAt]
  intro p
  let F : C(X,ℝ) := ⟨fun x => g (x,p.2),hc.comp (continuous_id.prodMk continuous_const)⟩
  have hfix : Continuous (fun Q : ProbabilityMeasure X => ∫ x, g (x,p.2) ∂(Q : Measure X)) :=
    ProbabilityMeasure.continuous_integral_continuousMap F
  have ht := (hfix.comp continuous_fst).continuousAt (x:=p)
  have hdist : Continuous (fun q : ProbabilityMeasure X × Y => K*dist q.2 p.2) :=
    continuous_const.mul (continuous_snd.dist continuous_const)
  rw [ContinuousAt,Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  have he := ht (ε/2) (by positivity)
  have he' : ∀ᶠ q : ProbabilityMeasure X × Y in 𝓝 p, K*dist q.2 p.2 < ε/2 := by
    have h := (hdist.continuousAt (x:=p)).tendsto
    have h0 : (fun q : ProbabilityMeasure X × Y => K*dist q.2 p.2) p = 0 := by simp
    simp only [dist_self,mul_zero] at h
    exact h.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [he,he'] with q hq hq'
  rw [Real.dist_eq] at hq ⊢
  change |(∫ x, g (x,p.2) ∂(q.1 : Measure X)) - ∫ x, g (x,p.2) ∂(p.1 : Measure X)| < ε/2 at hq
  have ha := hvar q.1 q.2 p.2
  calc
    _ ≤ |(∫ x, g (x,q.2) ∂(q.1 : Measure X)) - ∫ x, g (x,p.2) ∂(q.1 : Measure X)| +
      |(∫ x, g (x,p.2) ∂(q.1 : Measure X)) - ∫ x, g (x,p.2) ∂(p.1 : Measure X)| := abs_sub_le _ _ _
    _ < ε := by linarith

theorem usc_probability_integral (f : X × Y → ℝ) (hf : UpperSemicontinuous f)
    (B : ℝ) (h0 : ∀ a, 0 ≤ f a) (hB : ∀ a, f a ≤ B) :
    UpperSemicontinuous (fun p : ProbabilityMeasure X × Y => ∫ x, f (x,p.2) ∂(p.1 : Measure X)) := by
  obtain ⟨g,hl,hlo,hhi,ht⟩ := usc_lipschitz_majorants f hf B h0 hB
  let F := fun p : ProbabilityMeasure X × Y => ∫ x, f (x,p.2) ∂(p.1 : Measure X)
  let G := fun n (p : ProbabilityMeasure X × Y) => ∫ x, g n (x,p.2) ∂(p.1 : Measure X)
  have hg (n : ℕ) : Continuous (G n) :=
    continuous_lipschitz_integral _ n B (Nat.cast_nonneg _) (hl n)
      (fun a => by rw [abs_of_nonneg ((h0 a).trans (hlo n a))]; exact hhi n a)
  have hGF (n : ℕ) (p : ProbabilityMeasure X × Y) : F p ≤ G n p := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => h0 (x,p.2))
    · apply Integrable.of_bound
        ((LipschitzWith.of_dist_le_mul (K := (n:ℝ≥0)) fun a b => by simpa [Real.dist_eq] using hl n a b).continuous.comp
          (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable B
      exact Eventually.of_forall (fun x => by change |g n (x,p.2)| ≤ B; rw [abs_of_nonneg ((h0 _).trans (hlo n _))]; exact hhi n _)
    · exact Eventually.of_forall (fun x => hlo n (x,p.2))
  have hlim (p : ProbabilityMeasure X × Y) : Tendsto (fun n => G n p) atTop (𝓝 (F p)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · intro n
      exact ((LipschitzWith.of_dist_le_mul (K := (n:ℝ≥0)) fun a b => by simpa [Real.dist_eq] using hl n a b).continuous.comp
          (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall (fun x => by change |g n (x,p.2)| ≤ B; rw [abs_of_nonneg ((h0 _).trans (hlo n _))]; exact hhi n _)
    · exact Eventually.of_forall (fun x => ht (x,p.2))
  change UpperSemicontinuous F
  intro p a hp
  have he : ∀ᶠ n : ℕ in atTop, G n p < a := (hlim p).eventually (Iio_mem_nhds hp)
  obtain ⟨n,hn⟩ := he.exists
  filter_upwards [(hg n).continuousAt.upperSemicontinuousAt a hn] with q hq
  exact (hGF n q).trans_lt hq

end
end ResearchNotes
