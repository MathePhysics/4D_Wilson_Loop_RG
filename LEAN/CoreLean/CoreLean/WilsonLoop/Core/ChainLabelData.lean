module

public import CoreLean.WilsonLoop.Core.ChainAtPair

/-!
# The data of the label of the chain are those of the components

The chain at a pair (`Core/ChainAtPair.lean`) takes the data `𝖵^{(0)}_X[𝐔]` of the label in the
components `X` of `𝒳` as arguments (`Label.ChainArguments.labelData`), and those at the centre
likewise (`Label.ChainCentre.labelData`).  In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:chain-pair`(i)) they are the data of `def:label-data`, which a recursion over the stages of the
component gives.  This file states this as a predicate on the arguments and on the centre, and shows
that the two are compatible: the arguments of a centre with the data of the recursion have the data
of the recursion.

## Main definitions

* `CoreLean.WilsonLoop.Label.ChainArguments.HasLabelData`: the data in the components are
  `𝖵^{(0)}_X[𝐔]` (`Label.IsSmallOld.pairLabelData`).
* `CoreLean.WilsonLoop.Label.ChainCentre.HasLabelData`: those at the centre are `𝖵^{(0)}_X[U]`
  (`Label.IsSmallOld.realLabelData`).

## Main statements

* `CoreLean.WilsonLoop.Label.ChainCentre.HasLabelData.exists_arguments`: the compatibility.

## References

* Core `def:chain-pair`(i), `def:label-data`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The data of the arguments in the components are the data of the label at the pair** (Core,
`def:chain-pair`(i), `def:label-data`): for every `X ∈ 𝒳` they are `𝖵^{(0)}_X[𝐔]`, the last stage of
the recursion about the centre `ZX X` from the data `W X = 𝖵^{(N)}_X[𝐔]` and the coordinates
`B X = (g_jB_j)_j`. -/
def ChainArguments.HasLabelData (A : ℓ.ChainArguments N) (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (ZX : ∀ X, ℓ.RealCentre P X 𝔫.cubeTest.hG)
    (W : Finset (C.pi n ℓ.ord_le).Idx → ComplexData N C.toScales)
    (B : Finset (C.pi n ℓ.ord_le).Idx → StageForms N C n P) : Prop :=
  ∀ X (hX : X ∈ 𝒳), A.labelData X = (h𝒳 X hX).pairLabelData hL 𝔫 (ZX X) (W X) (B X) 0

omit [NeZero N] in
/-- **The data of the centre in the components are the data of the label at the real part of the
pair** (Core, `def:chain-pair`(i), `def:label-data`): for every `X ∈ 𝒳` they are `𝖵^{(0)}_X[U]`, the
last stage of the recursion with values in `G` from the data and the coordinates of `ZX X`. -/
def ChainCentre.HasLabelData (Z : ℓ.ChainCentre G) (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (ZX : ∀ X, ℓ.RealCentre P X 𝔫.cubeTest.hG) : Prop :=
  ∀ X (hX : X ∈ 𝒳), Z.labelData X = (h𝒳 X hX).realLabelData hL 𝔫 (ZX X).data (ZX X).coord 0

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The two predicates are compatible** (Core, the last sentence of `def:chain-pair`,
`IsSmallOld.exists_pairLabelData_eq`): at numbers `K` of `thm:minimiser` there is `c > 0`, depending
on `K` only, such that the following holds.  If the data of the centre `Z` in the components are the
data of the label at centres `ZX X` of bases of the background field, whose data are regular with
the constant `c` at the stages and whose coordinates are at most `c`, then the arguments of `Z` have
the data of the label at the pair, from the data and the coordinates of the `ZX X`. -/
theorem ChainCentre.HasLabelData.exists_arguments :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
      {ZX : ∀ X, ℓ.RealCentre P X 𝔫.cubeTest.hG},
      (∀ X (hX : X ∈ 𝒳), (h𝒳 X hX).IsBackgroundCentre hL 𝔫 (ZX X)) →
      (∀ X (hX : X ∈ 𝒳), ∀ m, P.oldOrder n + m < n →
        IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 (m + 1))
          ((C.pi n ℓ.ord_le).unionSites X)
          ((h𝒳 X hX).realLabelData hL 𝔫 (ZX X).data (ZX X).coord (m + 1)) c) →
      (∀ X ∈ 𝒳, ∀ m hm, ‖(ZX X).coord.toForms m hm‖ ≤ c) →
      ∀ {Z : ℓ.ChainCentre G}, Z.HasLabelData h𝒳 hL 𝔫 ZX →
        Z.arguments.HasLabelData h𝒳 hL 𝔫 ZX (fun X ↦ (ZX X).data.toComplex)
          fun X ↦ (ZX X).coord.toForms := by
  obtain ⟨c, hc, H⟩ := IsSmallOld.exists_pairLabelData_eq K hr hG
  exact ⟨c, hc, fun 𝔫 hS _ _ _ _ h𝒳 hL _ hZX hreg hB _ hZ X hX ↦
    (congrArg Data.toComplex (hZ X hX)).trans
      (H 𝔫 hS (h𝒳 X hX) hL (hZX X hX) (hreg X hX) (hB X hX) 0).1.symm⟩

end CoreLean.WilsonLoop.Label
