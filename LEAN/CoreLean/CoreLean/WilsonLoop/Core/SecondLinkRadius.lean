module

public import CoreLean.WilsonLoop.Core.ChainRowsReal
public import CoreLean.WilsonLoop.Core.ChainSecondBoundary
public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.FirstConfigFamily
public import CoreLean.WilsonLoop.Core.FlowBaseExtend
public import CoreLean.WilsonLoop.Core.FlowBaseSegment
public import CoreLean.WilsonLoop.Core.MinimiserComplexValues

/-!
# The number of the first two links against which the constant of the base is small

Core, `sec:constants`, the proofs of `prop:first-configuration` and `prop:second-configuration`.

* `secondLinkRadius`: the number, depending on `G`, `r` and `L` only, below which `a^v_0` and the polydiscs of the centres are, so that the bases of the links and the configurations of the first two links are defined and the second boundary field is small.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The number below which `a^v_0` is** in the first two links of a chain (Core, `sec:constants`): the smallest one of the numbers of `prop:second-configuration`, of the boundary field of the second link, of the bases of the links, of the values of the minimisers in `G^c`, of the holomorphy and the real values of the constraint field of the second link, and of the centre of the second link. -/
def secondLinkRadius (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : ℝ :=
  min (min (MinimiserConstants.exists_isSecondConfig_isFirstOutput (G := G) hr hG L).choose (Label.AreSmallOld.exists_secondField_boundary_frame (G := G) hr hG L).choose)
    (min (baseRadius hr hG L) (min (LocalisedSetting.exists_family_isFlowBase (N := N) hr hG L).choose (min (DomainSeq.exists_minimiserAt_mem_complexified (G := G) hr hG L).choose (min (Label.AreSmallOld.exists_analyticAt_secondFieldRows_of_isFirstOutput (G := G) hr hG L).choose (min (Label.AreSmallOld.exists_secondFieldRows_mem_lie_of_isFirstOutput (G := G) hr hG L).choose (Label.AreSmallOld.exists_isLinkCentre_of_isFirstOutput (G := G) hr hG L).choose)))))

theorem secondLinkRadius_pos (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : 0 < secondLinkRadius hr hG L :=
  lt_min (lt_min (MinimiserConstants.exists_isSecondConfig_isFirstOutput (G := G) hr hG L).choose_spec.1 (Label.AreSmallOld.exists_secondField_boundary_frame (G := G) hr hG L).choose_spec.1)
    (lt_min (baseRadius_pos hr hG L) (lt_min (LocalisedSetting.exists_family_isFlowBase (N := N) hr hG L).choose_spec.choose_spec.1 (lt_min (DomainSeq.exists_minimiserAt_mem_complexified (G := G) hr hG L).choose_spec.1 (lt_min (Label.AreSmallOld.exists_analyticAt_secondFieldRows_of_isFirstOutput (G := G) hr hG L).choose_spec.1 (lt_min (Label.AreSmallOld.exists_secondFieldRows_mem_lie_of_isFirstOutput (G := G) hr hG L).choose_spec.1 (Label.AreSmallOld.exists_isLinkCentre_of_isFirstOutput (G := G) hr hG L).choose_spec.1)))))

end CoreLean.WilsonLoop

end
