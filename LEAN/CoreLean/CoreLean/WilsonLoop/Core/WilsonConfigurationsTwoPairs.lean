module

public import CoreLean.WilsonLoop.Core.LabelMoveSize
public import CoreLean.WilsonLoop.Core.LayerMove
public import CoreLean.WilsonLoop.Core.WilsonConfigurationMoves
public import CoreLean.WilsonLoop.Core.WilsonConfigurationsAtPair

/-!
# The configurations of the Wilson part at two pairs — `lem:wilson-configurations`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:wilson-configurations`: let `P₀` and `P` be
pairs whose bases have the same gauge field `U`.  Then each configuration of the Wilson part of a
component `X` at `P` is a move `(e^{ia₀A}c)^w` of its value `c` at `P₀`, with
`a_i‖A(x)‖ + ‖w(x) - 1‖ ≤ C_m b₀`.

The proof here goes through the centres of the body, formed at `U` and at the fields `f` of the
component (`IsWilsonCentreAt`).  At a pair `Q` with the gauge field `U` each configuration is a
smooth move of the field of its centre, of the size `C_m b₀` (`HasWilsonMoves`,
`HasSupportMovedMinimiser.exists_hasWilsonMoves`).  This is used at `P₀` as well as at `P`: the
averages of both pairs are within `Cτ` of those of `U` by (E3) of `def:evaluation-pairs`, and the
fields `f` are the same.  The move from `P₀` to `P` is the composition
(`HasWilsonMoves.isLayerMove`).

The first differences are bounded in the moves of the centre only.  A bound of the action which
needs them, as that of one plaquette in the proof of `lem:weighted-action`, is to be taken from
there; it then reads the plaquettes of the centre, and not those of the configuration at `P₀`.

This file has four of the five configurations: `U_{n,X}(M^n(𝐔))`, `c₃^full`, `U^r_0[𝐔]` and
`c^{(0)}_X[𝐔]`.  For them the bound holds on the whole support.  For `c₁` it holds near `X` only:
see `Core/WilsonPartMoves.lean`, which states the lemma for all five.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonCentreAt`: the centres of the body at a gauge
  field.
* `CoreLean.WilsonLoop.IsWilsonMoveSmall`: the smallness of the numbers.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasWilsonMoves`: the four configurations are defined and
  are smooth moves of their centres.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasWilsonMoves`: the moves at one pair.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isWilsonCentreAt`: the centres exist.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasWilsonMoves.isLayerMove`: the moves at two pairs.

## References

* Core, `lem:wilson-configurations`, `lem:real-point`, `lem:label-data-complex`,
  `lem:label-data-real`, `prop:box-pair`, `def:evaluation-pairs`, `lem:weighted-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The smallness of the numbers of `lem:wilson-configurations`** (Core): `ε` satisfies the
smallness of `prop:box-pair` with the constants `c₁₀` and `c`, the radius `r_⋄ ≤ ε` has
`b₀ ≤ c`, the plaquettes `α` of the gauge field of the bases have `2L²α ≤ ε`, and the forms `τ` of
the pairs have `C_ττ ≤ r_⋄`.  In the Core `α` and `τ` are the numbers `θρ_{0,i}` and `θρ_{1,i}` of
(E1) and (E3), powers of the coupling up to logarithms, and all this holds for `γ` small. -/
structure IsWilsonMoveSmall (C : CubeSystem) (n : ℕ) (P : OperationParams)
    (c₁₀ c Kc C₂₄ Cτ ε rc α τ : ℝ) : Prop where
  /-- `r_⋄` is positive. -/
  rc_pos : 0 < rc
  /-- `r_⋄ ≤ ε`. -/
  rc_le : rc ≤ ε
  /-- The first line of `eq:box-general-smallness`. -/
  pow_mul_le : (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀
  /-- The second line of `eq:box-general-smallness`. -/
  pow_mul_R_le : (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀
  /-- The smallness of `prop:box-pair`. -/
  box_le : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c
  /-- `b₀` is small. -/
  labelMoveSize_le : labelMoveSize C P Kc C₂₄ rc ≤ c
  /-- The plaquettes are not negative numbers. -/
  plaq_nonneg : 0 ≤ α
  /-- The plaquettes of the gauge field of the bases are small against `ε`. -/
  plaq_le : 2 * ((C.L : ℝ) ^ 2 * α) ≤ ε
  /-- The forms are not negative numbers. -/
  form_nonneg : 0 ≤ τ
  /-- The averages of the pairs are within `r_⋄` of those of the gauge field. -/
  form_le : Cτ * τ ≤ rc

/-- The smallness of the numbers for larger bounds `c₁₀` and `c`, a smaller number `C_τ`, and a
number `K_⋄` which gives a smaller size `b₀` (`labelMoveSize_mono`). -/
theorem IsWilsonMoveSmall.of_le {C : CubeSystem} {n : ℕ} {P : OperationParams}
    {c₁₀ c₁₀' c c' Kc Kc' C₂₄ Cτ Cτ' ε rc α τ : ℝ}
    (h : IsWilsonMoveSmall C n P c₁₀ c Kc C₂₄ Cτ ε rc α τ) (hc₁₀ : c₁₀ ≤ c₁₀') (hc : c ≤ c')
    (hb : labelMoveSize C P Kc' C₂₄ rc ≤ labelMoveSize C P Kc C₂₄ rc) (hCτ : Cτ' ≤ Cτ) :
    IsWilsonMoveSmall C n P c₁₀' c' Kc' C₂₄ Cτ' ε rc α τ :=
  { h with
    pow_mul_le := h.pow_mul_le.trans (by linarith)
    pow_mul_R_le := h.pow_mul_R_le.trans (by linarith)
    box_le := h.box_le.trans hc
    labelMoveSize_le := hb.trans (h.labelMoveSize_le.trans hc)
    form_le := (mul_le_mul_of_nonneg_right hCτ h.form_nonneg).trans h.form_le }

/-- The smallness of the numbers for a larger bound `c` and a smaller number `C_τ`. -/
theorem IsWilsonMoveSmall.mono {C : CubeSystem} {n : ℕ} {P : OperationParams}
    {c₁₀ c c' Kc C₂₄ Cτ Cτ' ε rc α τ : ℝ} (h : IsWilsonMoveSmall C n P c₁₀ c Kc C₂₄ Cτ ε rc α τ)
    (hc : c ≤ c') (hCτ : Cτ' ≤ Cτ) : IsWilsonMoveSmall C n P c₁₀ c' Kc C₂₄ Cτ' ε rc α τ :=
  h.of_le le_rfl hc le_rfl hCτ

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)

/-- **The centres of the body at a gauge field `U`** (Core, `lem:wilson-configurations`: the base of
the configurations at both pairs), for a component `X` with the fields `f`: those of the box and of
the data of the label are at `M^n(U)` (`IsLabelCentreAt`), that of `c₃^full` at the averages of `U`
and that of `U_{n,X}` at the straight extension data of `M^n(U)`. -/
structure IsWilsonCentreAt {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (c₉ B₈ ε : ℝ) (U : GField G C.size) : Prop where
  /-- The centres of the box and of the data of the label. -/
  label : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε (Data.averages 𝔫.cubeTest.hr U n)
  /-- The centre of `c₃^full`. -/
  full : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentreAt 𝔫.cubeTest.hr
    𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
      (Data.averages 𝔫.cubeTest.hr U) 𝒵.full
  /-- The centre of `U_{n,X}`. -/
  free : (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsCentreAt
    𝔫.cubeTest.hr 𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
      (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (Data.averages 𝔫.cubeTest.hr U n)) 𝒵.free

/-- **The configurations at `𝐔` are defined and are smooth moves of their centres** (Core,
`lem:wilson-configurations`), of the size `t` in the units of the layers, for `U_{n,X}(M^n(𝐔))`,
`c₃^full`, `U^r_0[𝐔]` and `c^{(0)}_X[𝐔]`.  The Core states the lemma where they are defined; here
this is a part of the conclusion. -/
structure HasWilsonMoves (t : ℝ) (U : Config N C.size) : Prop where
  /-- `U_{n,X}(M^n(𝐔))` is defined. -/
  free_defined : (𝔫.cubeTest.freeSeq n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v 𝒵.free
        (C.complexStraightData n ℓ.ord_le (C.complexAverages U n))
  /-- `U_{n,X}(M^n(𝐔))` is a move of its centre. -/
  free : ∃ H w, (𝔫.cubeTest.freeSeq n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X)).IsSmoothLayerMove G univ 𝒵.free.field.toConfig (fun _ ↦ t) H w
      (𝒵.freeConfig 𝔫 X U)
  /-- `c₃^full` is defined. -/
  full_defined : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
    (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined 𝔫.cubeTest.hG
      (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝒵.full (C.complexAverages U)
  /-- `c₃^full` is a move of its centre. -/
  full : ∃ H w, (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsSmoothLayerMove G univ
    𝒵.full.field.toConfig (fun _ ↦ t) H w (h𝒳.fullConfig hL 𝔫 X 𝒵 U)
  /-- The objects of the box are defined. -/
  box_defined : 𝔫.cubeTest.IsBoxPairDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (𝒵.box X)
      (C.complexAverages U n)
  /-- `U^r_0[𝐔]` is a move of its centre. -/
  box : ∃ H w, (𝔫.cubeTest.freeSeq n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X)).IsSmoothLayerMove G univ (𝒵.box X).field.toConfig
      (fun _ ↦ t) H w (𝒵.boxConfig 𝔫 R s X U)
  /-- The data of the label are defined. -/
  label_defined : (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
    (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
      (f X).box (f X).old.toComplex) ((f X).starForms ℓ X)
  /-- The data `𝖵^{(0)}_X[𝐔]` of the label are a move of those of the centre. -/
  label_data : ∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
    (((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0).toComplex i) t
    ((h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
      (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
        (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 i)
  /-- `c^{(0)}_X[𝐔]` is a move of its centre. -/
  label : ∃ H w, ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).IsSmoothLayerMove G univ
    ((𝒵.label X).field 0).toConfig (fun _ ↦ t) H w (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f)

variable {h𝒳 hL 𝔫 R s hX 𝒵 f}

/-- Moves of a size are moves of a larger one. -/
theorem HasWilsonMoves.mono {t t' : ℝ} {U : Config N C.size}
    (h : h𝒳.HasWilsonMoves hL 𝔫 R s hX 𝒵 f t U) (ht : t ≤ t') :
    h𝒳.HasWilsonMoves hL 𝔫 R s hX 𝒵 f t' U where
  free_defined := h.free_defined
  free := let ⟨H, w, h⟩ := h.free; ⟨H, w, h.mono subset_rfl fun _ _ ↦ ht⟩
  full_defined := h.full_defined
  full := let ⟨H, w, h⟩ := h.full; ⟨H, w, h.mono subset_rfl fun _ _ ↦ ht⟩
  box_defined := h.box_defined
  box := let ⟨H, w, h⟩ := h.box; ⟨H, w, h.mono subset_rfl fun _ _ ↦ ht⟩
  label_defined := h.label_defined
  label_data i hi := (h.label_data i hi).mono subset_rfl ht
  label := let ⟨H, w, h⟩ := h.label; ⟨H, w, h.mono subset_rfl fun _ _ ↦ ht⟩

/-- **The configurations of the Wilson part at two pairs** (Core, `lem:wilson-configurations`, for
the four configurations of `HasWilsonMoves`): if at `𝐔₀` and at `𝐔` they are moves of the same
centres, of the size `t ≤ 1/32`, then each configuration at `𝐔` is a move of its value at `𝐔₀`, of
the size `64t` in the units of the layers. -/
theorem HasWilsonMoves.isLayerMove {t : ℝ} (ht : t ≤ 1 / 32) {U₀ U : Config N C.size}
    (h₀ : h𝒳.HasWilsonMoves hL 𝔫 R s hX 𝒵 f t U₀) (h : h𝒳.HasWilsonMoves hL 𝔫 R s hX 𝒵 f t U) :
    (∃ A w, (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsLayerMove G univ
      (𝒵.freeConfig 𝔫 X U₀) (fun _ ↦ 64 * t) A w (𝒵.freeConfig 𝔫 X U)) ∧
    (∃ A w, (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsLayerMove G univ
      (h𝒳.fullConfig hL 𝔫 X 𝒵 U₀) (fun _ ↦ 64 * t) A w (h𝒳.fullConfig hL 𝔫 X 𝒵 U)) ∧
    (∃ A w, (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsLayerMove G univ
      (𝒵.boxConfig 𝔫 R s X U₀) (fun _ ↦ 64 * t) A w (𝒵.boxConfig 𝔫 R s X U)) ∧
    ∃ A w, ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).IsLayerMove G univ (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U₀ f)
      (fun _ ↦ 64 * t) A w (h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f) :=
  ⟨DomainSeq.exists_isLayerMove_of_smooth 𝔫.cubeTest.hG (fun _ _ ↦ ht) h₀.free h.free,
    DomainSeq.exists_isLayerMove_of_smooth 𝔫.cubeTest.hG (fun _ _ ↦ ht) h₀.full h.full,
    DomainSeq.exists_isLayerMove_of_smooth 𝔫.cubeTest.hG (fun _ _ ↦ ht) h₀.box h.box,
    DomainSeq.exists_isLayerMove_of_smooth 𝔫.cubeTest.hG (fun _ _ ↦ ht) h₀.label h.label⟩

end Label.AreSmallOld

section Main

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The configurations of the Wilson part at a pair are moves of their centres** (Core,
`lem:wilson-configurations`, at one pair): there are `K_⋄, C_m, C_τ ≥ 1` and `c₀ > 0`, and for every
`a_⋆ ≤ c₀/2` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, with the following property.  Let
the numbers be small (`IsWilsonMoveSmall`), let the centres of the body be formed at a gauge field
`U₀` whose restriction to `Y ⊇ 𝖻_X^{∼2}` is `U`, and at real fields `f` of the component of size at
most `c`, and let `𝐔 = e^{ia₀A'}U` be a pair with the explicit conditions of `def:evaluation-pairs`
for the new sequence, with the bounds `α` of the plaquettes of `U` and `τ` of `A'`.  Then the
configurations are defined at `𝐔`, and they are smooth moves of their centres of the size
`C_m b₀ ≤ 1/32`, as `HasWilsonMoves.isLayerMove` asks at two pairs.

For the pairs of the Core the conditions on `U` are (E1), and no regularity of the averages of `U`
is assumed: `lem:label-data-complex` is used with `V = M^n(U₀)`, whose plaquettes in `X` are at most
`2α` by (E1). -/
theorem HasSupportMovedMinimiser.exists_hasWilsonMoves
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ Kc Cm Cτ c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cm ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesAxialOrMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c Kc C₂₄ Cτ ε rc α τ →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε U₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c) →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {F : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      Cm * labelMoveSize C P.toOperationParams Kc C₂₄ rc ≤ 1 / 32 ∧
      h𝒳.HasWilsonMoves hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f
        (Cm * labelMoveSize C P.toOperationParams Kc C₂₄ rc) q.toConfig := by
  obtain ⟨cA, Cτ, hcA, hCτ, HA⟩ :=
    Label.AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨c₁, Cg₁, hc₁, hCg₁, Hfree⟩ := hS.exists_isMovedConfig_freeConfig hK hMc
  obtain ⟨c₂, Cg₂, hc₂, hCg₂, Hfull⟩ := hS.exists_isMovedConfig_fullConfig hK hMc
  obtain ⟨c₁₀'', c₃, Cg₃, h₁₀, h₁₀le, h₁₀le', hc₃, hCg₃, Hbox⟩ :=
    hS.exists_isMovedConfig_boxConfig hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨Kc, Cg₄, c₀, hKc, hCg₄, hc₀, Hlabel⟩ :=
    hS.exists_isMovedConfig_labelConfig hK hMc hc₁₄ hC₂₄ hbox
  have hB₆ := Kd.B₆_nonneg
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have ha₁ := K.a₁v_pos
  -- the sizes of the four moves
  set Cg := max (max Cg₁ Cg₂) (max Cg₃ Cg₄)
  have hg₁ : Cg₁ ≤ Cg := (le_max_left _ _).trans (le_max_left _ _)
  have hg₂ : Cg₂ ≤ Cg := (le_max_right _ _).trans (le_max_left _ _)
  have hg₃ : Cg₃ ≤ Cg := (le_max_left _ _).trans (le_max_right _ _)
  have hg₄ : Cg₄ ≤ Cg := (le_max_right _ _).trans (le_max_right _ _)
  set Cm := max 1 ((1 + Cg) * (2 * Kd.B₆))
  have hCm : 1 ≤ Cm := le_max_left _ _
  refine ⟨Kc, Cm, max 1 Cτ, c₀, hKc, hCm, le_max_left _ _, hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c₄, hc₄, Hlabel⟩ := Hlabel a ha ha₀
  set c₁₂ := min c₁ c₂
  have hc₁₂ : 0 < c₁₂ := lt_min hc₁ hc₂
  refine ⟨c₁₀'', min (min cA c₃) (min (min (min c₀ c₄) (1 / (32 * Cm)))
    (min (K.a₁v / Kd.Cd') (min (c₁₂ / K.B₃) (c₁₂ / (Kd.B₆ + 1))))), h₁₀, h₁₀le, h₁₀le',
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm Y hY U₀ U hU R f 𝒵 h𝒵 hB hA βd Br bd q A' F hq
    hbα hbτ
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hrc := hsm.rc_pos
  have hε : 0 < ε := hrc.trans_le hsm.rc_le
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  have hεc := (le_mul_of_one_le_left hε.le (one_le_mul_of_one_le_of_one_le hC₂₄ hM)).trans
    hsm.box_le
  have hbox₀ := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  simp only [le_min_iff] at hεc hbox₀ hlab hB hA
  obtain ⟨⟨hεA, -⟩, -, hεa, hεB, hεB₆⟩ := hεc
  rw [le_div_iff₀' hCd'] at hεa
  rw [le_div_iff₀' hB₃] at hεB
  rw [le_div_iff₀' (by linarith)] at hεB₆
  have hαε := hsm.plaq_le
  have hα := hsm.plaq_nonneg
  have hαL : α ≤ (C.L : ℝ) ^ 2 * α := le_mul_of_one_le_left hα hL₁
  have hτrc : τ ≤ rc :=
    (le_mul_of_one_le_left hsm.form_nonneg (le_max_left 1 Cτ)).trans hsm.form_le
  have hCτrc : Cτ * τ ≤ rc :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 Cτ) hsm.form_nonneg).trans hsm.form_le
  have hrcε := hsm.rc_le
  have hrcCd : rc ≤ Kd.Cd * ε := hrcε.trans (le_mul_of_one_le_left hε.le hCd)
  have hB₆rc : (Kd.B₆ + 1) * rc ≤ c₁₂ := (mul_le_mul_of_nonneg_left hrcε (by linarith)).trans hεB₆
  have hB₆rc₀ : 0 ≤ Kd.B₆ * rc := mul_nonneg hB₆ hrc.le
  have hrc₁₂ : rc ≤ c₁₂ := by linarith
  have hB₆rc' : Kd.B₆ * rc ≤ c₁₂ := by linarith
  -- the averages of the pair
  obtain ⟨hV, hreg, htop, hlay, -⟩ := HA rfl h𝔟 h𝔫.isMinimalOrbit h𝒳 hL hX hY hU hq hα (by linarith)
    hsm.form_nonneg (by linarith) hbα hbτ
  have hV' := hV.mono (show 2 * α ≤ ε by linarith)
  have hout := htop.mono (T' := C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X)) (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1) hCτrc
  -- the sizes
  set b₀ := labelMoveSize C P.toOperationParams Kc C₂₄ rc with hb₀
  have hxb : (1 + C₂₄ * (C.M : ℝ) ^ 7) * rc ≤ b₀ := le_labelMoveSize hKc hC₂₄' hrc.le
  have hx₀ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * rc := by positivity
  have hrcb : rc ≤ b₀ := by linarith
  have hb₀' : 0 ≤ b₀ := hrc.le.trans hrcb
  have hsize {Cg' t : ℝ} (hg : Cg' ≤ Cg) (ht₀ : 0 ≤ t) (ht : t ≤ Kd.B₆ * (2 * b₀)) :
      t + Cg' * t ≤ Cm * b₀ := by
    calc t + Cg' * t ≤ (1 + Cg) * t := by linarith [mul_le_mul_of_nonneg_right hg ht₀]
      _ ≤ (1 + Cg) * (Kd.B₆ * (2 * b₀)) := by gcongr
      _ = (1 + Cg) * (2 * Kd.B₆) * b₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb₀'
  have hmove {e : ℕ} {he : e ≤ C.mT} {R' : ℕ} {D : DomainSeq C.toScales e he R'}
      {V : GField G C.size} {U : Config N C.size} {Cg' t : ℝ} (hg : Cg' ≤ Cg) (ht₀ : 0 ≤ t)
      (ht : t ≤ Kd.B₆ * (2 * b₀)) (h : D.IsMovedConfig V t (Cg' * t) U) :
      ∃ H w, D.IsSmoothLayerMove G univ V.toConfig
        (fun _ ↦ Cm * b₀) H w U := by
    obtain ⟨H, w, h⟩ := h.exists_isSmoothLayerMove univ
    exact ⟨H, w, h.mono subset_rfl fun _ _ ↦ hsize hg ht₀ ht⟩
  have ht₁ : Kd.B₆ * rc ≤ Kd.B₆ * (2 * b₀) := mul_le_mul_of_nonneg_left (by linarith) hB₆
  -- the four configurations
  have h₁ := Hfree h𝔫 hε.le hεa (hεB.trans (min_le_left _ _)) hV' h𝒵.free hrc.le hrcCd
    (hrc₁₂.trans (min_le_left _ _)) (hB₆rc'.trans (min_le_left _ _)) (htop.mono subset_rfl hCτrc)
  have h₂ := Hfull h𝔫 hε.le hεa (hεB.trans (min_le_right _ _)) (hreg.mono hαε) h𝒵.full hrc.le hrcCd
    (hrc₁₂.trans (min_le_right _ _)) (hB₆rc'.trans (min_le_right _ _))
    fun i hi ↦ (hlay i hi).mono subset_rfl hCτrc
  have h₃ := Hbox h𝔫 h𝔱 (h𝒳 X hX) hrc hrcε hsm.pow_mul_le hsm.pow_mul_R_le hbox₀.1.2 hV'
    h𝒵.label.box_eq hout
  have h₄ := Hlabel h𝔫 h𝔱 hPa hrc hrcε (hsm.pow_mul_le.trans (by linarith))
    (hsm.pow_mul_R_le.trans (by linarith)) hbox₀.2.1.1.1 hV'
    (fun i hi b hb ↦ ⟨(hB i hi b hb).1, (hB i hi b hb).2.2.1.1.1⟩) (fun m hm ↦ (hA m hm).2.1.1.1)
    h𝒵.label hlab.2.1.1.2 hout
  have hlab' := hlab.2.1.2
  rw [le_div_iff₀ (by positivity)] at hlab'
  refine ⟨by linarith, ?_⟩
  exact {
    free_defined := h₁.1
    free := hmove hg₁ hB₆rc₀ ht₁ h₁.2
    full_defined := h₂.1
    full := hmove hg₂ hB₆rc₀ ht₁ h₂.2
    box_defined := h₃.1
    box := hmove hg₃ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hB₆) h₃.2
    label_defined := h₄.1
    label_data := fun i hi ↦ (h₄.2.1 i hi).mono subset_rfl (le_mul_of_one_le_left hb₀' hCm)
    label := hmove hg₄ (mul_nonneg hB₆ hb₀')
      (mul_le_mul_of_nonneg_left (by linarith) hB₆) h₄.2.2 }

/-- **The centres of the body at a gauge field exist** (Core, `lem:wilson-configurations`, by
`lem:label-data-real`(i)): there are `a₀, δ > 0`, and for every `a_⋆ ≤ a₀` numbers `0 < c₁₀'' ≤ c₁₀`
and `c_X > 0`, with the following property.  Let `U` be a gauge field and `f` the fields of the
component `X`, which satisfy the hypotheses of `lem:label-data-real` with `V = M^n(U)`
(`IsRealFields`), of size at most `c_X`.  Then there are centres of the body at `U` and `f`, with
any given centre of the chain.

Of `V = M^n(U)` the hypotheses contain only the bound of the plaquettes in `X`.  For the gauge field
of the base of a pair it is (E1), by `Label.AreSmallOld.exists_averages_of_isLayerPairRep`. -/
theorem HasSupportMovedMinimiser.exists_isWilsonCentreAt
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Kd' : BackgroundFieldNumbers}
    {Q : LocalisedBackgroundConstants} (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀'' cX : ℝ, 0 < c₁₀'' ∧
      c₁₀'' ≤ c₁₀ ∧ 0 < cX ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a → ∀ {ε : ℝ}, 0 < ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      Label.labelDataSize C P n δ ε ≤ cX → ∀ {U : GField G C.size}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {Ar : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG},
      Ar.toForms = (f X).starForms ℓ X → (h𝒳 X hX).IsRealFields hL 𝔫 ε
        (Data.averages 𝔫.cubeTest.hr U n) (f X).old (f X).box Ar →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
        (𝒵₀ : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG),
      ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG, 𝒵.chain = 𝒵₀.chain ∧
        h𝒳.IsWilsonCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε U := by
  classical
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  refine ⟨a₀, δ, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hc₁le, hcX, H⟩ := H a ha haa
  refine ⟨c₁, cX, hc₁, hc₁le, hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε hε h16 h5 hsize U f Ar hAr hF R 𝒵₀
  obtain ⟨W, hW, hreg⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X (h𝒳 X hX) hPa ε hε h16 h5 hsize (R X) _ _ _ _ hF
  obtain ⟨Z, rfl, rfl, hZ⟩ := (h𝒳 X hX).exists_isRegularCentre hL 𝔫 Kd hreg
  obtain ⟨Z₃, hZ₃⟩ := (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).exists_isCentreAt
    𝔫.cubeTest.hr 𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v Kd ε (Data.averages 𝔫.cubeTest.hr U)
  obtain ⟨Z₀, hZ₀⟩ := (𝔫.cubeTest.freeSeq n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X)).exists_isCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
        (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (Data.averages 𝔫.cubeTest.hr U n))
  refine ⟨{ chain := 𝒵₀.chain
            label := Function.update 𝒵₀.label X Z
            box := fun _ ↦ ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε
              (Data.averages 𝔫.cubeTest.hr U n)
            full := Z₃
            free := Z₀ }, rfl, ⟨rfl, ?_, ?_, ?_⟩, hZ₃, hZ₀⟩
  · simpa using hW
  · simpa using hAr
  · simpa using hZ

end Main

end CoreLean.WilsonLoop
