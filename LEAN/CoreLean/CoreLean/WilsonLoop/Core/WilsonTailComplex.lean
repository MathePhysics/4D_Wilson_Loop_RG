module

public import CoreLean.WilsonLoop.Core.WilsonTailComplexBound
public import CoreLean.WilsonLoop.Core.WilsonTailComplexLayers
public import CoreLean.WilsonLoop.Core.WilsonTailComplexTop
public import CoreLean.WilsonLoop.Core.WilsonTailCoupling
public import CoreLean.WilsonLoop.Core.WilsonTailPairData

/-!
# The tail of the Wilson part at a complex pair — `lem:wilson-tail-complex`

The tail `T(P) = 𝖶_X(P; f; 1) - W^loc_X(P; f)` is the difference of the Wilson part of a component
and of its local part.  By the proof of `lem:wilson-tail` it consists of five brackets, each the
difference of the actions of two minimisers far from the places where their data differ, and of the
change of the coupling on the outer plaquettes.  At a complex pair the brackets are still
exponentially small, and the last term changes by at most a power of the coupling.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.wilsonTail`: the tail `T(P)`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonTail_sub_le`: the lemma, with the
  right side `wilsonTailComplexBound`, which tends to zero with `γ`
  (`AdmissibleConstants.exists_wilsonTailComplexBound_le`).

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`, `lem:wilson-configurations`,
  `prop:wilson-local-complex`, `lem:label-data-complex`, `def:admissible`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The tail of the Wilson part of a component** (Core, `lem:wilson-tail-complex`):
`T(P) = 𝖶_X(P; f; 1) - W^loc_X(P; f)`, at a configuration `𝐔`, the fields `f` of the term and three
forms, for the cutoffs `φ` of the coupling function.  The local part is formed at the configurations
`c^{(0)}_X[𝐔]` and `U^r_0[𝐔]`, which read only the averages `M^n(𝐔)` in `X`, `e^{i𝔠}V` in the Core.
It has the change of the coupling on the inner plaquettes only
(`Label.localWilsonPartInner`), as in `prop:wilson-local-complex`. -/
def Label.AreSmallOld.wilsonTail {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (φ : ℕ → Site C.size → ℝ)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) : ℂ :=
  h𝒳.wilsonPart hL 𝔫 R s X φ 𝒵 U f H₁ H₂ H₃ -
    ℓ.localWilsonPartInner X 𝔫.g φ (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f) (𝒵.boxConfig 𝔫 R s X U)

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **The tail of the Wilson part at a complex pair** (Core, `lem:wilson-tail-complex`):
`|T(P) - T(P₀)|` is at most `wilsonTailComplexBound`, for two pairs `P₀` and `P` as in
`lem:wilson-configurations`.

The order of the constants: the numbers `K`, `Kd` of `thm:minimiser` and
`lem:support-moved-minimiser`; a bound `ϱ` of the block size `M_c`; the numbers of `prop:free-data`,
`prop:box-general`, `prop:box-pair` and `lem:two-minimisers`(ii) at `M_c`; then `K_⋄`, `C` (`C₀`)
and the bound `a₀` of `a_⋆`, which therefore depend on `L` and `G` only; then `a_⋆` and the bound
`c_f` of the fields; the constants `a` of `def:admissible`, `M` and the bound `b` of the decrements;
and last `γ₀`.  "For `γ` small" is `ĝ_k ≤ γ₀`.

The hypotheses on the pairs are those of `lem:wilson-configurations`
(`MinimiserConstants.IsWilsonMoveConstants`): their bases have the same gauge field `U`, they
satisfy the explicit conditions of `def:evaluation-pairs` with the radii of the system, the centres
are formed at `U` and at real fields `f` of `X` of the size `c_f` with `r_⋄ = ĝ_n^{1/2}`, and `c₁`
is defined at both pairs.

* **The hypotheses of `lem:wilson-tail` hold at the base** `U` with vanishing forms and not at `P₀`:
  the data of `c₁` there are regular with the constant `2a_⋆` (`IsWilsonPartCentreAt`).  The others
  follow: the data of `c^{(0)}_X` are regular with `2a_⋆` by the same structure, those of
  `c₃^full`, `U^r_0` and `U_{n,X}` for `γ` small by (E1) and `prop:box-general`, and near the
  complement of `X` the five data agree by their definition, so that `b = 0`.  A consumer has the
  regularity from `lem:component-hypotheses`(ii) at the pair `(U, 0)`, whose conditions follow from
  those of `P₀` and `P`, or for which `P₀` itself is this pair.
* The plaquettes of `c₁` at the base are at most `2L²B₃a_⋆` in the units of the layers
  (`thm:minimiser`).  This is the number `t_X` of the bound, with the constant in `C₀`.  The Core
  uses here that `t_X` tends to zero; the factor `b₀` suffices.
* The rate is `δ₂/32` and the condition on `M_c` is `128 log L ≤ 27δ₂M_c`.  The brackets at complex
  data are bounded by their values at real data, by an estimate of a holomorphic function which
  keeps a quarter of the rate, in the place of `lem:two-moves-comparison`.
* The tests use the mean transports, as in the construction.

`sorry`: open, issue #339; it follows from the five brackets, from
`Label.AreSmallOld.HasWilsonPartMoves.norm_wilsonOuterCoupling_sub_le` and from
`HasSupportMovedMinimiser.exists_hasWilsonPartMoves`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonTail_sub_le [ConnectedSpace G.carrier]
    (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      128 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
      ∃ Kc C₀ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∃ cf : ℝ, 0 < cf ∧ ∀ (a : AdmissibleConstants) (M : ℕ) (b : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
        {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
      𝔫.HasSystemNumbers n → P.aStar = aStar → P.depth = S.depth a ĝ n →
      ℓ.Separated → ∀ {φ : ℕ → Site S.size → ℝ}, ℓ.AreCutoffs φ →
      ∀ {β : ℝ}, β ≤ b → (∀ i, P.oldOrder n ≤ i → i ≤ n →
        |(S.coupling (i - 1) ^ 2)⁻¹ - (S.coupling i ^ 2)⁻¹| ≤ β) →
      ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U : SupportField G Y}
        {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (S.pi n ℓ.ord_le).Idx →
          Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ √(ĝ n) (2 * aStar) (U.extend 1) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ cf) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ cf) →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q₀ : PairOn N Y} {A₀ : Form1 N S.size}
        {F₀ : SecondEntryForms N S.size},
      IsLayerPairRep S.toCubeSystem G βd Br (h𝒳.chainNewSeq hL).Ω n bd q₀ U A₀ F₀ →
      (∀ i ≤ n, bd.plaq i ≤ S.α₀ i) → (∀ i ≤ n, bd.form i ≤ S.α₁ i) →
      ∀ {βd' Br' : ℝ} {bd' : LayerBounds} {q : PairOn N Y} {A' : Form1 N S.size}
        {F : SecondEntryForms N S.size},
      IsLayerPairRep S.toCubeSystem G βd' Br' (h𝒳.chainNewSeq hL).Ω n bd' q U A' F →
      (∀ i ≤ n, bd'.plaq i ≤ S.α₀ i) → (∀ i ≤ n, bd'.form i ≤ S.α₁ i) →
      ∀ {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size},
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f q₀.toConfig H₁ H₂ H₃ →
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f q.toConfig H₁' H₂' H₃' →
      ‖h𝒳.wilsonTail hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX φ 𝒵 q.toConfig f H₁' H₂' H₃' -
          h𝒳.wilsonTail hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX φ 𝒵 q₀.toConfig f H₁ H₂ H₃‖ ≤
        wilsonTailComplexBound S.toCubeSystem P n C₀ Q.δ₂ C₂₄ Kc (S.coupling n) β
          (ℓ.wilsonCount P.toOperationParams X
            (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc) √(ĝ n) := by
  -- the difference without the local part, and the five brackets, each at one pair
  have _ := @Label.AreSmallOld.wilsonPart_sub_localInner_eq
  have _ := @HasSupportMovedMinimiser.exists_norm_wilsonInner_centred_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_wilsonFree_centred_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_wilsonBox_centred_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_wilsonOuter_centred_sub_le
  have _ := @HasSupportMovedMinimiser.exists_norm_wilsonCollar_centred_sub_le
  -- the term with the change of the coupling, for the moves of the configurations
  have _ := @Label.AreSmallOld.HasWilsonPartMoves.norm_wilsonOuterCoupling_sub_le
  have _ := @HasSupportMovedMinimiser.exists_hasWilsonPartMoves
  -- the hypotheses of the brackets: the data at the centres and at the pair
  have _ := @Label.AreSmallOld.IsWilsonPartCentreAt.wilsonTailDataAgree
  have _ := @MinimiserConstants.IsBoxGeneralConstants.exists_wilsonTailRegular
  have _ := @Label.AreSmallOld.wilsonTailPairAgree
  sorry

end CoreLean.WilsonLoop
