module

public import CoreLean.WilsonLoop.Core.AxialGaugeClosed
public import CoreLean.WilsonLoop.Core.CriticalFieldsClosed
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.ForMathlib.Topology.ClosedGraph

/-!
# The minimiser is continuous in the data — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii)) parametrises
the minimiser near regular data: for data `V₀` regular with `ε₁`, `C'_d ε₁ ≤ a^v_1`, with minimiser
`U₀`, the minimiser for the moved data `e^{iB} V₀` is `(e^{i a₀ 𝓗(𝔟_B)} U₀)^{w_B}`, holomorphic in
`B` for `‖B‖_∞ ≤ C_d ε₁`, and in the axial gauge for the mean transports.  The case of a step of
`thm:fluctuation-coordinates` reads a consequence of it: the minimiser in the axial gauge of the
mean transports is a continuous function of the data regular with a small constant, on every
support of every sequence which fits the numbers of `thm:minimiser`.  This file proves that
consequence from the uniqueness of `thm:minimiser`(ii), by the closed-graph argument.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`: the continuity of the
  minimiser in the axial gauge.

## Implementation notes

* **The route.**  The Core obtains the continuity, and more, from the holomorphic parametrisation
  of `thm:background-field`(iii) (on a support by `thm:support` and
  `lem:support-moved-minimiser`).  Continuity alone follows from the uniqueness of the critical
  field in the axial gauge (`thm:minimiser`(ii), `lem:axial-representative`;
  `eq_axialMinimiser_of_isCritical`) and the compactness of `G`: the minimiser of data regular
  with a constant `c` lies in `𝔘_W(B₃ c)`, is critical and in the axial gauge, and these three
  conditions form a closed set of pairs (data, field) whose fibres over the regular data are the
  minimiser; a function into a compact space with such a graph is continuous
  (`continuousOn_of_unique_mem_isClosed`).  The Core's statement is not weakened: the theorem
  states continuity, as before; the holomorphy is a further statement of (iii).
* **The closedness.**  The pairs of data and a field of `𝔘_W(B₃ c)` critical for them in
  `𝔘_W(a^v_0)` form a closed set (`isClosed_setOf_isCritical_and_mem_regularFields`, with
  `isClosed_regularCriticalFields`, `Core/CriticalFieldsClosed.lean`).  The axial
  gauge of the mean transports is a condition on the transports of the averages, which are
  continuous on the domain of the mean (`Scales.continuousOn_meanTrans`), where the averages of
  small fields lie (`Scales.meanDomain_fieldAverage_of_plaqDev_le`), for `ε ≤ c₂`:
  `DomainSeq.isClosed_setOf_isAxialGaugeOn` (`Core/AxialGaugeClosed.lean`).
* **The constant.**  The Core has `c = a^v_1 / C'_d`; here `c = a^v_1`, the whole range of
  `thm:minimiser`: `B₃ a^v_1 ≤ criticalMarginConst G L`, in the role of the Core's
  `B₃ a^v_1 ≤ c_b`, is the threshold of the closedness of the critical fields, and
  `B₃ a^v_1 < a^v_0 ≤ c₂` that of the axial gauge.

## References

* Core, `thm:background-field`(iii), `thm:support`, `lem:support-moved-minimiser`,
  `thm:minimiser`(ii), `lem:axial-representative`, `lem:admissible-explicit`(iii),
  `def:minimal`(i), `def:axial-gauge`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The continuity of the minimiser -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimiser in the axial gauge is continuous in the data** (Core,
`thm:background-field`(iii), carried to supports by `thm:support` and
`lem:support-moved-minimiser`, with the uniqueness of `thm:minimiser`(ii) and of the axial
representative, `lem:axial-representative`, `lem:admissible-explicit`(iii)): for a connected `G`,
at numbers `K` at which `thm:minimiser` holds, there is a number `c > 0` such that on every
support of every sequence of domains which fits `K`, the minimiser in the axial gauge of the mean
transports is continuous on the data which are regular with the constant `c`.  The Core has
`c = a^v_1 / C'_d`, with `C'_d` depending on `L` and `G` only; here `c = a^v_1`.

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
theorem IsMinimalOrbit.exists_continuousOn_axialMinimiser (h : K.IsMinimalOrbit hr hG)
    [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (W : D.Support K.eM₁ heM₁ K.R₂),
      ContinuousOn (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v)
        {V | IsRegularData hr D W.sites V c} := by
  refine ⟨K.a₁v, K.a₁v_pos, fun S e he R _ D hK heM₁ W ↦ ?_⟩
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
  refine continuousOn_of_unique_mem_isClosed
    ((isClosed_setOf_isCritical_and_mem_regularFields hO hC (d := id)
      (D.Ω_eq_empty _ S.k.lt_succ_self) fun i _ ↦ continuous_apply i).inter
      (D.isClosed_setOf_isAxialGaugeOn hr hG W.Ω_one_subset (mul_nonneg K.B₃_pos.le ha₁)
        ((K.B₃_mul_lt_a₀v le_rfl).le.trans hK.a₀v_le_regAvgSmallConst))) (fun V hV ↦ ?_)
    fun V hV U ⟨⟨hUc, _⟩, _, hUax⟩ ↦ ?_
  · -- the minimiser is critical, in `𝔘_W(B₃ a^v_1)`, and in the axial gauge
    have hUr := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr hG) hRM hWL hW H
      ha₁ le_rfl hV
    exact ⟨⟨H.isCritical_of_isMinimal ha₁ le_rfl hV
      (isMinimal_axialMinimiser hRM hWL hW H ha₁ hV), hUr⟩,
      hUr, isAxialGaugeOn_axialMinimiser hRM hWL hW H ha₁ hV⟩
  · -- a critical field in the axial gauge is the minimiser
    exact eq_axialMinimiser_of_isCritical hRM hWL hW H ha₁ hV hUc hUax

end MinimiserConstants

end WilsonLoop

end CoreLean
