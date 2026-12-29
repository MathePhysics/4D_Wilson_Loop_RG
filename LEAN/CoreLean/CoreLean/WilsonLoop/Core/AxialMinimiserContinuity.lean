module

public import CoreLean.WilsonLoop.Core.BackgroundFieldContinuity
public import CoreLean.WilsonLoop.Core.AxialGaugeClosed
public import CoreLean.WilsonLoop.Core.CriticalFieldsClosed
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.ForMathlib.Topology.ClosedGraph

/-!
# The minimiser in the axial gauge is continuous on the range of `thm:minimiser` (Core, `thm:background-field`(iii))
-/


@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}


namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimiser in the axial gauge is continuous in the data on the whole range of
`thm:minimiser`** (Core, `thm:background-field`(iii), carried to supports by `thm:support` and
`lem:support-moved-minimiser`, with the uniqueness of `thm:minimiser`(ii) and of the axial
representative, `lem:axial-representative`, `lem:admissible-explicit`(iii)): for a connected `G`,
at numbers `K` at which `thm:minimiser` holds, on a support of a sequence of domains which fits `K`,
let the data `d x` depend continuously on a parameter `x` at the orders `i ≤ j`, `Ω_{j+1} = ∅`.
Then the minimiser of the data `d x` in the axial gauge of the mean transports is continuous on the
set of the `x` at which these data are regular with the constant `a^v_1`.

The Core derives it from (iii), which also gives the formula
`U(B) = (e^{i a₀ 𝓗(𝔟_B)} U₀)^{w_B}` for the minimiser of the moved data and its holomorphy in `B`;
these are not stated here, and the proof uses the uniqueness only.  For data regular with `a^v_1`,
the minimiser lies in `𝔘_W(B₃ a^v_1)` (`axialMinimiser_mem_regularFields`), is critical in
`𝔘_W(a^v_0)` (`MinimalOrbit.isCritical_of_isMinimal`) and in the axial gauge; these conditions form
a closed set of pairs (`isClosed_setOf_isCritical_and_mem_regularFields` with
`isClosed_regularCriticalFields`, `B₃ a^v_1 ≤ criticalMarginConst G L`;
`DomainSeq.isClosed_setOf_isAxialGaugeOn`, `B₃ a^v_1 < a^v_0 ≤ c₂`), and a field which satisfies
them for regular data is the minimiser (`eq_axialMinimiser_of_isCritical`).  The field space is
compact, so the minimiser is continuous (`continuousOn_of_unique_mem_isClosed`).

For the functions of the minimiser invariant under `𝒢_𝐁`,
`continuousOn_comp_axialMinimiser` (`Core/FreeMinimiserContinuity.lean`) gives the continuity for
every rule of transports.  It does not need the axial gauge to be a closed condition, which is known
here for the mean transports. -/
theorem IsMinimalOrbit.continuousOn_axialMinimiser (h : K.IsMinimalOrbit hr hG)
    [ConnectedSpace G.carrier] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} (hK : K.Fits D) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) {X : Type*} [TopologicalSpace X] {d : X → Data G S} {j : ℕ}
    (hΩ : D.Ω (j + 1) = ∅) (hd : ∀ i ≤ j, Continuous fun x ↦ d x i) :
    ContinuousOn (fun x ↦ axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
      (d x)) {x | IsRegularData hr D W.sites (d x) K.a₁v} := by
  have hRM := hK.two_mul_L_le
  have hWL := W.containsLayerBlocks hRM hK.two_le_R₂_mul
  have hW := W.containsΩOneBonds K.R₂_pos
  have H := h.minimalOrbit hK W
  have ha₁ := K.a₁v_pos.le
  have hO := constraintSet_subset_avgDomainOn (hr := hr) (hG := hG) hRM hWL K.a₀v_pos.le
    hK.a₀v_le_regAvgSmallConst
  have hC : IsClosed (regularCriticalFields D W.sites hG (K.B₃ * K.a₁v)) :=
    isClosed_regularCriticalFields hK.four_mul_L_le (W.supportCollar hK.two_le_R₂_mul)
      (hK.L_eq ▸ K.B₃_mul_a₁v_le_criticalMarginConst)
  -- the axial gauge does not depend on the data off `W`
  have hax := fun V ↦ DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset
    (𝔱 := TransportRule.mean S hr hG) (hr := hr) W.Ω_one_subset V 1
  refine continuousOn_of_unique_mem_isClosed
    ((isClosed_setOf_isCritical_and_mem_regularFields hO hC hΩ hd).inter
      ((D.isClosed_setOf_isAxialGaugeOn hr hG W.Ω_one_subset (mul_nonneg K.B₃_pos.le ha₁)
        ((K.B₃_mul_lt_a₀v le_rfl).le.trans hK.a₀v_le_regAvgSmallConst)).preimage
          (Continuous.prodMk (continuous_const (y := (1 : Data G S))) continuous_snd)))
    (fun x hx ↦ ?_) fun x hx U ⟨⟨hUc, _⟩, _, hUax⟩ ↦ ?_
  · -- the minimiser is critical, in `𝔘_W(B₃ a^v_1)`, and in the axial gauge
    have hUr := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr hG) hRM hWL hW H
      ha₁ le_rfl hx
    exact ⟨⟨H.isCritical_of_isMinimal ha₁ le_rfl hx
      (isMinimal_axialMinimiser hRM hWL hW H ha₁ hx), hUr⟩,
      hUr, (hax _ _).1 (isAxialGaugeOn_axialMinimiser hRM hWL hW H ha₁ hx)⟩
  · -- a critical field in the axial gauge is the minimiser
    exact eq_axialMinimiser_of_isCritical hRM hWL hW H ha₁ hx hUc ((hax _ _).2 hUax)

/-- **The minimiser in the axial gauge is continuous in the data** (Core,
`thm:background-field`(iii)): there is a number `c > 0` such that on every support of every sequence
of domains which fits `K`, the minimiser in the axial gauge of the mean transports is continuous on
the data which are regular with the constant `c`.  The Core has `c = a^v_1 / C'_d`, with `C'_d`
depending on `L` and `G` only; here `c = a^v_1` (`IsMinimalOrbit.continuousOn_axialMinimiser`). -/
theorem IsMinimalOrbit.exists_continuousOn_axialMinimiser (h : K.IsMinimalOrbit hr hG)
    [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (W : D.Support K.eM₁ heM₁ K.R₂),
      ContinuousOn (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v)
        {V | IsRegularData hr D W.sites V c} :=
  ⟨K.a₁v, K.a₁v_pos, fun S _ _ _ _ D hK _ W ↦ h.continuousOn_axialMinimiser hK W (d := id)
    (D.Ω_eq_empty _ S.k.lt_succ_self) fun i _ ↦ continuous_apply i⟩

end MinimiserConstants

end WilsonLoop

end CoreLean
