import ResearchNotes.AtomlessRank
import ResearchNotes.ExactPopulation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Converting the independent spare office label into a copy label.
No conditional atomlessness of the original characteristic/slot distribution
is assumed. -/
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory
namespace ResearchNotes.CountervailingPower
noncomputable section
variable {Z T : Type*} [MeasurableSpace Z] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T]

theorem uniformUnit_singleton (u : ℝ) : uniformUnit {u} = 0 := by
  rw [uniformUnit,Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null (inter_subset_left) (by simp)

theorem sparedKernel_atomless (K : Kernel Z T) [IsMarkovKernel K] (z : Z) (p : T × ℝ) :
    (K ×ₖ Kernel.const Z uniformUnit) z {p} = 0 := by
  rw [Kernel.prod_apply,Kernel.const_apply,
    show ({p} : Set (T × ℝ)) = {p.1} ×ˢ {p.2} by ext x; simp [Prod.ext_iff]]
  rw [Measure.prod_prod,uniformUnit_singleton,mul_zero]

/-- Even a purely atomic base slot kernel becomes losslessly rankable
after appending an independent spare uniform label. -/
theorem conditional_copy_labels (K : Kernel Z T) [IsMarkovKernel K] :
    ∃ encode : Z × (T × ℝ) → ℝ, ∃ decode : Z × ℝ → T × ℝ,
      Measurable encode ∧ Measurable decode ∧
      ∀ z, ((K z).prod uniformUnit).map (fun x => encode (z,x)) = uniformUnit ∧
        (∀ᵐ x ∂(K z).prod uniformUnit, decode (z,encode (z,x)) = x) := by
  let J := K ×ₖ Kernel.const Z uniformUnit
  letI : IsMarkovKernel J := inferInstance
  obtain ⟨f,g,hf,hg,h⟩ := standardBorel_atomless_rank J
  refine ⟨f,g,hf,hg,?_⟩
  intro z
  have hh := h z (sparedKernel_atomless K z)
  rwa [show J z = (K z).prod uniformUnit by
    dsimp [J]; rw [Kernel.prod_apply,Kernel.const_apply]] at hh

/-- The diagonal is measurable in every standard Borel space, by its
measurable embedding into the real line. -/
theorem standardBorel_measurableEq (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    MeasurableEq A := by
  let e := embeddingReal A
  have he := measurableEmbedding_embeddingReal A
  refine ⟨?_⟩
  change MeasurableSet {p : A × A | p.1 = p.2}
  have h := measurableSet_eq_fun (he.measurable.comp measurable_fst)
    (he.measurable.comp measurable_snd)
  convert h using 1
  ext p
  exact he.injective.eq_iff.symm

/-- Conditional copy codes can be applied to any finite slot population
tagged by its actual characteristic. Appending the unused independent
label gives exactly the specified characteristic × uniform-copy law.
The decoding property proves injection on a full-measure subset. -/
theorem physical_copy_map (mu : Measure T) [IsFiniteMeasure mu]
    (h : T → Z) (hh : Measurable h) :
    ∃ f : T × ℝ → Z × ℝ, ∃ g : Z × ℝ → T × ℝ,
      Measurable f ∧ Measurable g ∧
      (∀ p, (f p).1 = h p.1) ∧
      (mu.prod uniformUnit).map f = (mu.map h).prod uniformUnit ∧
      (∀ᵐ p ∂mu.prod uniformUnit, g (f p) = p) := by
  letI : MeasurableEq (T × ℝ) := standardBorel_measurableEq _
  let nu := mu.map (fun t => (h t,t))
  have htag : Measurable (fun t => (h t,t)) := hh.prodMk measurable_id
  letI : IsFiniteMeasure nu := Measure.isFiniteMeasure_map _ _
  let K := nu.condKernel
  letI : IsMarkovKernel K := inferInstance
  have hfst : nu.fst = mu.map h := by
    unfold nu Measure.fst
    rw [Measure.map_map measurable_fst htag]
    rfl
  have hnu : (mu.map h) ⊗ₘ K = nu := by
    rw [← hfst]
    exact nu.disintegrate K
  let J := K ×ₖ Kernel.const Z uniformUnit
  letI : IsMarkovKernel J := inferInstance
  have hJ (z : Z) : J z = (K z).prod uniformUnit := by
    dsimp [J]; rw [Kernel.prod_apply,Kernel.const_apply]
  obtain ⟨e,g,he,hg,hcodes⟩ := conditional_copy_labels K
  let A : T × ℝ → Z × T × ℝ := fun p => (h p.1,p)
  have hA : Measurable A := (hh.comp measurable_fst).prodMk measurable_id
  have hpop : (mu.prod uniformUnit).map A = (mu.map h) ⊗ₘ J := by
    have h1 : nu.prod uniformUnit = (mu.prod uniformUnit).map
        (Prod.map (fun t => (h t,t)) id) := by
      unfold nu
      simpa only [Measure.map_id] using Measure.map_prod_map mu uniformUnit htag measurable_id
    have h2 : ((mu.map h) ⊗ₘ J).map MeasurableEquiv.prodAssoc.symm =
        nu.prod uniformUnit := by
      have hJ' : J = K ⊗ₖ Kernel.const (Z × T) uniformUnit := by
        ext z B hB
        dsimp [J]
        rw [Kernel.prod_apply' _ _ _ hB,Kernel.compProd_apply hB]
        simp only [Kernel.const_apply]
      rw [hJ',Measure.compProd_assoc,hnu,Measure.compProd_const]
    have h3 := congrArg (fun m : Measure ((Z × T) × ℝ) =>
      m.map MeasurableEquiv.prodAssoc) h2
    change (((mu.map h) ⊗ₘ J).map MeasurableEquiv.prodAssoc.symm).map
      MeasurableEquiv.prodAssoc = (nu.prod uniformUnit).map MeasurableEquiv.prodAssoc at h3
    rw [Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
      show (MeasurableEquiv.prodAssoc : (Z × T) × ℝ ≃ᵐ Z × T × ℝ) ∘
       MeasurableEquiv.prodAssoc.symm = id from funext (fun p => MeasurableEquiv.apply_symm_apply _ p),
      Measure.map_id,h1,Measure.map_map (MeasurableEquiv.measurable _) (htag.prodMap measurable_id)] at h3
    exact h3.symm
  let F : Z × T × ℝ → Z × ℝ := fun p => (p.1,e p)
  have hF : Measurable F := measurable_fst.prodMk he
  refine ⟨F ∘ A,g,hF.comp hA,hg,fun _ => rfl,?_,?_⟩
  · rw [← Measure.map_map hF hA,hpop]
    ext B hB
    rw [Measure.map_apply hF hB,Measure.compProd_apply (hF hB),Measure.prod_apply hB]
    apply lintegral_congr
    intro z
    have he' : Measurable (fun p : T × ℝ => e (z,p)) :=
      he.comp (measurable_const.prodMk measurable_id)
    rw [hJ]
    conv_rhs => rw [← (hcodes z).1,Measure.map_apply he' (measurable_prodMk_left hB)]
    rfl
  · have hn : ∀ᵐ p ∂(mu.map h) ⊗ₘ J, g (F p) = p.2 := by
      apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hg.comp hF) measurable_snd)
      filter_upwards [] with z
      rw [hJ]
      exact (hcodes z).2
    rw [← hpop] at hn
    have hn' := (ae_map_iff hA.aemeasurable (measurableSet_eq_fun (hg.comp hF)
      measurable_snd)).mp hn
    exact hn'


/-- The disintegration/copy allocation can be made once at seed zero.
Any measurable measure-preserving relabeling with measurable inverse
transports the code to its seed-specific slot measure. -/
theorem transported_copy_map
    {S : Type*} [MeasurableSpace S]
    (mu : Measure T) [IsFiniteMeasure mu]
    (nu : S → Measure T) [∀ s, IsFiniteMeasure (nu s)]
    (shift inv : S × T → T) (hs : Measurable shift) (hi : Measurable inv)
    (hmap : ∀ s, (nu s).map (fun t => shift (s,t)) = mu)
    (hinv : ∀ s t, inv (s,shift (s,t)) = t)
    (h : T → Z) (hh : Measurable h) :
    ∃ f : S × (T × ℝ) → Z × ℝ, ∃ g : S × (Z × ℝ) → T × ℝ,
      Measurable f ∧ Measurable g ∧
      (∀ s p, (f (s,p)).1 = h (shift (s,p.1))) ∧
      ∀ s, ((nu s).prod uniformUnit).map (fun p => f (s,p)) =
        (mu.map h).prod uniformUnit ∧
        (∀ᵐ p ∂(nu s).prod uniformUnit, g (s,f (s,p)) = p) := by
  letI : MeasurableEq (T × ℝ) := standardBorel_measurableEq _
  obtain ⟨f,g,hf,hg,htag,hlaw,hrec⟩ := physical_copy_map mu h hh
  let F : S × (T × ℝ) → Z × ℝ := fun p => f (shift (p.1,p.2.1),p.2.2)
  let D : S × (Z × ℝ) → T × ℝ := fun p => (inv (p.1,(g p.2).1),(g p.2).2)
  have hF : Measurable F := hf.comp
    ((hs.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have hD : Measurable D := (hi.comp (measurable_fst.prodMk (hg.comp measurable_snd).fst)).prodMk
    (hg.comp measurable_snd).snd
  refine ⟨F,D,hF,hD,fun s p => htag _,?_⟩
  intro s
  let shift' : T × ℝ → T × ℝ := Prod.map (fun t => shift (s,t)) id
  have hs' : Measurable (fun t => shift (s,t)) := hs.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable shift' := hs'.prodMap measurable_id
  have hmu : ((nu s).prod uniformUnit).map shift' = mu.prod uniformUnit := by
    rw [← Measure.map_prod_map _ _ hs' measurable_id,hmap,Measure.map_id]
  constructor
  · change ((nu s).prod uniformUnit).map (f ∘ shift') = _
    rwa [← Measure.map_map hf hm,hmu]
  · have he : ∀ᵐ p ∂(nu s).prod uniformUnit, g (f (shift' p)) = shift' p := by
      rw [← hmu] at hrec
      exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (hg.comp hf) measurable_id)).mp hrec
    filter_upwards [he] with p hp
    change (inv (s,(g (f (shift' p))).1),(g (f (shift' p))).2) = p
    rw [hp]
    exact Prod.ext (hinv s p.1) rfl


end
end ResearchNotes.CountervailingPower
