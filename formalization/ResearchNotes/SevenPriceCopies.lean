import ResearchNotes.SevenCompactLimit

/-! Construction of the compact offer menu from a measurable price-response
map. The graph is closed only after retaining the entire response vector. -/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BigOperators
namespace ResearchNotes.DistributivePower.SevenParameters
noncomputable section
set_option maxHeartbeats 1500000

variable {O P : Type*} [MetricSpace O] [CompactSpace O] [Nonempty O]
  [MeasurableSpace O] [BorelSpace O] [MeasurableSpace P] [Nonempty P]

/-- Close the image of a price-response map, without merging copies that
share the same price coordinate. -/
def responseGraph (w : P → O) : NonemptyCompacts O :=
  ⟨⟨closure (range w), isClosed_closure.isCompact⟩, (range_nonempty w).mono subset_closure⟩

theorem mem_responseGraph (w : P → O) (p : P) : w p ∈ responseGraph w :=
  show w p ∈ closure (range w) from subset_closure (mem_range_self p)

theorem responseGraph_bound (w : P → O) (f : C(O,ℝ)) (b : ℝ)
    (h : ∀ p, f (w p) ≤ b) : ∀ s ∈ responseGraph w, f s ≤ b := by
  intro s hs
  change s ∈ closure (range w) at hs
  have hsub : range w ⊆ {s | f s ≤ b} := by
    rintro _ ⟨p,rfl⟩
    exact h p
  exact closure_minimal hsub (isClosed_le f.continuous continuous_const) hs

/-- Pushforward of any row price law is supported on the closed
price-response graph. -/
theorem responseGraph_support (w : P → O) (hw : Measurable w)
    (μ : ProbabilityMeasure P) :
    ∀ᵐ s ∂(μ.map hw.aemeasurable : Measure O), s ∈ responseGraph w := by
  change ∀ᵐ s ∂Measure.map w (μ : Measure P), s ∈ responseGraph w
  exact (ae_map_iff hw.aemeasurable (responseGraph w).isCompact.isClosed.measurableSet).mpr
    (Eventually.of_forall (mem_responseGraph w))

/-- The clipped approximate-equilibrium conditions on original prices
imply the conditions on the closed copy menu. -/
def copyApproxOfResponse (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (H δ : ℝ) (w : P → O) (hw : Measurable w)
    (σ : Fin 3 → ProbabilityMeasure P)
    (hfull : ∀ r ∈ Icc (0:ℝ) H, ∃ p, x (w p) = r)
    (hmin : ∀ k p, copyBuyError K x d k (w p) ≤ δ)
    (hmax : ∀ k p, copyRejectError K x d k (w p) ≤ δ)
    (hregret : ∀ i p, copyRevenue K x d i (w p) -
      (∫ q, copyRevenue K x d i (w q) ∂(σ i : Measure P)) ≤ δ)
    (hbuy : ∀ k (a : C(O,ℝ)), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      -δ ≤ ∑ i, ∫ p, a (w p)*(d k (w p)*K.game.mass i k*(K.game.value i k-x (w p))) ∂(σ i : Measure P))
    (hreject : ∀ k (a : C(O,ℝ)), (∀ s, a s ∈ Icc (0:ℝ) 1) →
      -δ ≤ ∑ i, ∫ p, a (w p)*((1-d k (w p))*K.game.mass i k*(x (w p)-K.game.value i k)) ∂(σ i : Measure P)) :
    CopyApprox K x d H δ where
  G := responseGraph w
  σ := fun i => (σ i).map hw.aemeasurable
  full := by
    intro r hr
    obtain ⟨p,hp⟩ := hfull r hr
    exact ⟨w p,mem_responseGraph w p,hp⟩
  support := fun i => responseGraph_support w hw (σ i)
  min_err := fun k => responseGraph_bound w (copyBuyError K x d k) δ (hmin k)
  max_err := fun k => responseGraph_bound w (copyRejectError K x d k) δ (hmax k)
  regret := by
    intro i
    have hi : (∫ s, copyRevenue K x d i s ∂((σ i).map hw.aemeasurable : Measure O)) =
        ∫ p, copyRevenue K x d i (w p) ∂(σ i : Measure P) := by
      exact integral_map hw.aemeasurable (copyRevenue K x d i).continuous.aestronglyMeasurable
    rw [hi]
    obtain ⟨s,hs,he⟩ := (offerMax_spec (copyRevenue K x d i) (responseGraph w)).1
    rw [← he]
    have hb := responseGraph_bound w (copyRevenue K x d i)
      (δ + (∫ q, copyRevenue K x d i (w q) ∂(σ i : Measure P)))
      (fun p => by linarith [hregret i p]) s hs
    linarith
  buy := by
    intro k a ha
    have hm (i : Fin 3) : (∫ s, a s*(d k s*K.game.mass i k*(K.game.value i k-x s))
        ∂((σ i).map hw.aemeasurable : Measure O)) =
        ∫ p, a (w p)*(d k (w p)*K.game.mass i k*(K.game.value i k-x (w p))) ∂(σ i : Measure P) :=
      integral_map hw.aemeasurable
        (a.continuous.mul (((d k).continuous.mul continuous_const).mul
          (continuous_const.sub x.continuous))).aestronglyMeasurable
    simp_rw [hm]
    exact hbuy k a ha
  reject := by
    intro k a ha
    have hm (i : Fin 3) : (∫ s, a s*((1-d k s)*K.game.mass i k*(x s-K.game.value i k))
        ∂((σ i).map hw.aemeasurable : Measure O)) =
        ∫ p, a (w p)*((1-d k (w p))*K.game.mass i k*(x (w p)-K.game.value i k)) ∂(σ i : Measure P) :=
      integral_map hw.aemeasurable
        (a.continuous.mul (((continuous_const.sub (d k).continuous).mul continuous_const).mul
          (x.continuous.sub continuous_const))).aestronglyMeasurable
    simp_rw [hm]
    exact hreject k a ha

/-- The copy-law payoffs agree with the original clipped payoffs, exactly. -/
theorem response_seller_payoff (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (w : P → O) (hw : Measurable w) (σ : Fin 3 → ProbabilityMeasure P) :
    copySellerPayoff K x d (fun i => (σ i).map hw.aemeasurable) =
      ∑ i, ∫ p, copyRevenue K x d i (w p) ∂(σ i : Measure P) := by
  unfold copySellerPayoff
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map hw.aemeasurable (copyRevenue K x d i).continuous.aestronglyMeasurable

theorem response_buyer_payoff (K : SevenParameters) (x : C(O,ℝ)) (d : Fin 3 → C(O,ℝ))
    (w : P → O) (hw : Measurable w) (σ : Fin 3 → ProbabilityMeasure P) :
    copyBuyerPayoff K x d (fun i => (σ i).map hw.aemeasurable) =
      ∑ k, ∑ i, ∫ p, copySurplus K x d i k (w p) ∂(σ i : Measure P) := by
  unfold copyBuyerPayoff
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map hw.aemeasurable (copySurplus K x d i k).continuous.aestronglyMeasurable

end
end ResearchNotes.DistributivePower.SevenParameters
