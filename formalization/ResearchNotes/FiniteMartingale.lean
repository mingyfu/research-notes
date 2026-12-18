import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite martingale coupling via geometric separation of a simplex image. -/
open Set Finset
open scoped BigOperators

namespace ResearchNotes.CountervailingPower

noncomputable section

private theorem fst_sum' {α β γ : Type*} [AddCommMonoid β] [AddCommMonoid γ]
    (s : Finset α) (f : α → β × γ) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (AddMonoidHom.fst β γ) f s

private theorem snd_sum' {α β γ : Type*} [AddCommMonoid β] [AddCommMonoid γ]
    (s : Finset α) (f : α → β × γ) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  map_sum (AddMonoidHom.snd β γ) f s

/-- Feasibility of a finite joint law from comparison of finite maxima of
affine tests. The first row coordinate is the candidate posterior mean. -/
theorem finite_martingale_of_max_affine {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι]
    (x μ : ι → ℝ) (y ν : κ → ℝ)
    (hm : ∑ i, μ i = 1)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hcx : ∀ a c : ι → ℝ,
      (∑ i, μ i * univ.sup' univ_nonempty (fun l => a l + c l * x i)) ≤
        ∑ j, ν j * univ.sup' univ_nonempty (fun l => a l + c l * y j)) :
    ∃ π : ι × κ → ℝ, (∀ t, 0 ≤ π t) ∧
      (∀ i, ∑ j, π (i,j) = μ i) ∧
      (∀ j, ∑ i, π (i,j) = ν j) ∧
      (∀ i, ∑ j, π (i,j) * (y j - x i) = 0) := by
  classical
  let E := (ι → ℝ) × (κ → ℝ) × (ι → ℝ)
  let A : ι → E := fun i => (Pi.single i 1, 0, 0)
  let B : κ → E := fun j => (0, Pi.single j 1, 0)
  let C : ι → E := fun i => (0, 0, Pi.single i 1)
  let V : ι × κ → E := fun t => A t.1 + B t.2 + (y t.2 - x t.1) • C t.1
  let L : (ι × κ → ℝ) →ₗ[ℝ] E :=
    ∑ t, (LinearMap.proj t).smulRight (V t)
  have hL : ∀ π, L π = ∑ t, π t • V t := by
    intro π
    simp [L, LinearMap.sum_apply]
  let target : E := (μ, ν, 0)
  let S := L '' stdSimplex ℝ (ι × κ)
  have hS : IsCompact S := (isCompact_stdSimplex _).image
    L.toContinuousLinearMap.continuous
  have cv : Convex ℝ S := (convex_stdSimplex ℝ _).linear_image L
  have ht : target ∈ S := by
    by_contra ht
    obtain ⟨f, z, h0, h1⟩ := geometric_hahn_banach_point_closed cv hS.isClosed ht
    let a := fun i => f (A i) - z
    let b := fun j => f (B j)
    let c := fun i => f (C i)
    have hV : ∀ i j, 0 ≤ a i + b j + c i * (y j - x i) := by
      intro i j
      have hmem : V (i,j) ∈ S := by
        refine ⟨Pi.single (i,j) 1, single_mem_stdSimplex _ _, ?_⟩
        rw [hL, Finset.sum_eq_single (i,j)]
        · simp
        · intro t ht hne
          simp [Pi.single_eq_of_ne hne]
        · simp
      have hh := h1 _ hmem
      simp only [V, map_add, map_smul, smul_eq_mul] at hh
      dsimp [a, b, c]
      linarith
    have hsum : (∑ i, a i * μ i) + (∑ j, b j * ν j) < 0 := by
      have heq : target = (∑ i, μ i • A i) + ∑ j, ν j • B j := by
        apply Prod.ext
        · simp [target, A, B, E, Prod.smul_def, fst_sum', ← Pi.single_smul, Finset.univ_sum_single]
        · apply Prod.ext
          · simp [target, A, B, E, Prod.smul_def, snd_sum', fst_sum', ← Pi.single_smul, Finset.univ_sum_single]
          · simp [target, A, B, E, Prod.smul_def, snd_sum']
      rw [heq, map_add, map_sum, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simp only [a, b, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, mul_one]
      simp_rw [mul_comm (f (A _)), mul_comm (f (B _))]
      linarith
    let F := fun t : ℝ => univ.sup' (f := fun l => (-a l + c l * x l) + (-c l) * t)
      (univ_nonempty : (univ : Finset ι).Nonempty)
    have hx : ∀ i, -a i ≤ F (x i) := by
      intro i
      have h := le_sup' (s := (univ : Finset ι))
        (f := fun l => (-a l + c l * x l) + (-c l) * x i) (mem_univ i)
      dsimp [F]
      linarith
    have hy : ∀ j, F (y j) ≤ b j := by
      intro j
      apply sup'_le
      intro i _
      linarith [hV i j]
    have hcx' : (∑ i, μ i * F (x i)) ≤ ∑ j, ν j * F (y j) :=
      hcx (fun l => -a l + c l * x l) (fun l => -c l)
    have ha' : (∑ i, μ i * (-a i)) ≤ ∑ i, μ i * F (x i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hμ i)
    have hb' : (∑ j, ν j * F (y j)) ≤ ∑ j, ν j * b j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (hν j)
    simp only [mul_neg, Finset.sum_neg_distrib] at ha'
    rw [show (∑ i, μ i * a i) = ∑ i, a i * μ i by simp_rw [mul_comm]] at ha'
    rw [show (∑ j, ν j * b j) = ∑ j, b j * ν j by simp_rw [mul_comm]] at hb'
    linarith
  obtain ⟨π, hπ, he⟩ := ht
  have hr := congrArg (fun e : E => e.1) he
  have hc := congrArg (fun e : E => e.2.1) he
  have hmc := congrArg (fun e : E => e.2.2) he
  rw [hL] at hr hc hmc
  refine ⟨π, hπ.1, ?_, ?_, ?_⟩
  · intro i
    have hi := congrFun hr i
    simpa [target, V, A, B, C, E, Prod.smul_def, fst_sum', Finset.sum_apply,
      Pi.single_apply, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel] using hi
  · intro j
    have hj := congrFun hc j
    simpa [target, V, A, B, C, E, Prod.smul_def, fst_sum', snd_sum', Finset.sum_apply,
      Pi.single_apply, Fintype.sum_prod_type, mul_ite] using hj
  · intro i
    have hi := congrFun hmc i
    simpa [target, V, A, B, C, E, Prod.smul_def, snd_sum', Finset.sum_apply,
      Pi.single_apply, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel] using hi

/-- Finite convex order implies a joint law having the requested conditional means. -/
theorem finite_martingale_of_convex_order {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι]
    (x μ : ι → ℝ) (y ν : κ → ℝ)
    (hm : ∑ i, μ i = 1)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hcx : ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
      (∑ i, μ i * f (x i)) ≤ ∑ j, ν j * f (y j)) :
    ∃ π : ι × κ → ℝ, (∀ t, 0 ≤ π t) ∧
      (∀ i, ∑ j, π (i,j) = μ i) ∧
      (∀ j, ∑ i, π (i,j) = ν j) ∧
      (∀ i, ∑ j, π (i,j) * (y j - x i) = 0) := by
  classical
  apply finite_martingale_of_max_affine x μ y ν hm hμ hν
  intro a c
  apply hcx (fun t => Finset.univ.sup' univ_nonempty (fun l => a l + c l*t))
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ m n hm' hn' hmn
  simp only [smul_eq_mul]
  apply sup'_le
  intro i _
  have hs := le_sup' (s := (Finset.univ : Finset ι))
    (f := fun l => a l + c l * s) (mem_univ i)
  have ht := le_sup' (s := (Finset.univ : Finset ι))
    (f := fun l => a l + c l * t) (mem_univ i)
  have he : a i + c i * (m*s+n*t) =
      m * (a i + c i*s) + n * (a i + c i*t) := by
    linear_combination -a i * hmn
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left hs hm') (mul_le_mul_of_nonneg_left ht hn')

/-- Signal probabilities conditional on each prior state. Zero-probability
states can use the unconditional target distribution as their unused kernel. -/
theorem finite_signal_of_convex_order {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι]
    (x μ : ι → ℝ) (y ν : κ → ℝ)
    (hm : ∑ i, μ i = 1)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hcx : ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
      (∑ i, μ i * f (x i)) ≤ ∑ j, ν j * f (y j)) :
    ∃ K : κ → ι → ℝ, (∀ j i, 0 ≤ K j i) ∧ (∀ j, ∑ i, K j i = 1) ∧
      (∀ i, ∑ j, ν j * K j i = μ i) ∧
      (∀ i, ∑ j, (ν j * K j i) * y j = μ i * x i) := by
  classical
  obtain ⟨π, hp, hr, hc, hmc⟩ :=
    finite_martingale_of_convex_order x μ y ν hm hμ hν hcx
  let K := fun j i => if ν j = 0 then μ i else π (i,j) / ν j
  have hK : ∀ j i, ν j * K j i = π (i,j) := by
    intro j i
    by_cases h0 : ν j = 0
    · have hle : π (i,j) ≤ ∑ l, π (l,j) :=
        Finset.single_le_sum (fun l _ => hp (l,j)) (mem_univ i)
      rw [hc j, h0] at hle
      simp [K, h0, le_antisymm hle (hp (i,j))]
    · simp [K, h0, mul_comm (ν j)]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro j i
    unfold K
    split
    · exact hμ i
    · exact div_nonneg (hp (i,j)) (hν j)
  · intro j
    by_cases h0 : ν j = 0
    · simpa [K, h0] using hm
    · simp only [K, if_neg h0, div_eq_mul_inv, ← Finset.sum_mul, hc j, mul_inv_cancel₀ h0]
  · intro i
    simpa only [hK] using hr i
  · intro i
    have h := hmc i
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr i] at h
    simpa only [hK] using sub_eq_zero.mp h

end

end ResearchNotes.CountervailingPower
