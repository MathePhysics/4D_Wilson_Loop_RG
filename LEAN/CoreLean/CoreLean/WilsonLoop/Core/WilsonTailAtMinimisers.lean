module

public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.OldRegionWeight
public import CoreLean.WilsonLoop.Core.WilsonTailAtBody
public import CoreLean.WilsonLoop.Core.WilsonTailAtData

/-!
# The configurations of the Wilson tail are minimisers — `lem:component-hypotheses`(ii)

`lem:wilson-tail` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares five minimisers
near a small and old component `X`: `c₁`, `c₃^full`, `c^{(0)}_X`, `U^r_0` and `U_{n,X}`.  It asks
that each is minimal and in the axial gauge for its data, and that the data are regular with the
constant `2a_⋆`.  This file proves both at the new background, the second from bounds of the
plaquettes of two gauge fields.

* The regularity of the data gives the minimality: `thm:minimiser` holds on each support, and each
  configuration is the minimiser in the axial gauge for its data.
* The averages of a gauge field with plaquettes at most `ρ₀(a₀/a_j)²` on the layers are regular with
  `2L²ρ₀` (`lem:two-minimisers`(i)); so are the straight extensions of `M^n(F)` on `X`, a subset of
  the last layer.  The condition on the numbers is `L²ρ₀ ≤ a_⋆`.
* The data of the body are the averages of `c₁`, and regular if the plaquettes of `c₁` have the same
  bound (`Core/WilsonTailAtBody.lean`).
* The data of the label are regular by `lem:label-data-real`(i), and those of the box by the bound
  of the plaquettes of `V^r_Λ` in `prop:box-general`(i).

## Main definitions and statements

* `DomainSeq.MinimiserUniquenessHyp.plaqDev_le_of_isMinimal`: the plaquettes of a minimal field.
* `Label.AreSmallOld.WilsonTailRegular`: the five data are regular with a constant `a`.
* `Label.AreSmallOld.WilsonTailRegular.isWilsonTailAt`: the hypotheses of `lem:wilson-tail`, with
  `b = 0` and `t = 2L²B₃a_⋆`, from the agreement of the data, the minimality and the regularity with
  `2a_⋆`.
* `Label.AreSmallOld.WilsonTailRegular.wilsonTailMinimisers`: the five configurations are
  minimisers in the axial gauge for data regular with a constant `a ≤ a^v_1`, if `c₁` and `c₃` are.
* `Label.RChoice.ChainHyp.wilsonTailMinimisers`: at the new background the five configurations are
  minimisers in the axial gauge, if the data are regular with a constant `a ≤ a^v_1`.
* `Label.AreSmallOld.wilsonTailRegular`: the regularity with `2a_⋆`, from that of the data of the
  label and the bounds of the plaquettes.
* `HasSupportMovedMinimiser.exists_isRegularData_labelSeqOn`: that of the label.

## Implementation notes

* **The bound of the plaquettes is a hypothesis of its own.**  (H1) of the chain gives plaquettes at
  most `B₃ε₁(a₀/a_j)²`, but the smallness of the chain also asks that `ε₁` is larger than `B₃a_⋆`
  times a number `≥ L²`.  So `L²B₃ε₁ ≤ a_⋆` is impossible, and the regularity with `2a_⋆` cannot be
  had from (H1).  The Core uses the bound (E1) of the gauge field of a pair, `ρ_{0,j}(a₀/a_j)²`,
  with `ρ_{0,j} ≤ ρ_{0,n}` for the lower layers; `ρ₀` stands for `ρ_{0,n}`, which is small with the
  coupling at a fixed `a_⋆`.
* **The minimality** needs only the regularity with `a^v_1`, which the centre of the third link
  gives for the data of the body (`DomainSeq.IsCentreFor`).

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-tail`, `thm:minimiser`, `prop:chain-real`,
  `lem:two-minimisers`(i), `lem:label-data-real`(i), `prop:box-general`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A field which is the minimiser in the axial gauge on a set is minimal and in the axial gauge**
(Core, `thm:minimiser`(i), `lem:axial-representative`), for data regular with `a^v_1` and one of the
Core's transport rules. -/
theorem DomainSeq.MinimiserUniquenessHyp.isMinimal_and_isAxialGaugeOn [NeZero N] {S : Scales}
    {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) {𝔱 : TransportRule G S}
    {τ : RetainedGauge.TransportRule} (h𝔱 : 𝔱 = TransportRule.ofRetained S hr hG τ) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) {F : GField G S.size}
    (hF : restrict W F = axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :
    IsMinimal hr D W hG a₀v V (restrict W F) ∧
      ∃ τ, D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG τ) hr V (restrict W F) := by
  rw [hF]
  exact ⟨H.isMinimal_axialMinimiser 𝔱 hV, τ, h𝔱 ▸ H.isAxialGaugeOn_axialMinimiser 𝔱 hV⟩

/-- **The plaquettes of a minimal field** (Core, `thm:minimiser`(i)): for data regular with a
constant `0 ≤ ε ≤ a^v_1` they are at most `L²B₃ε (a₀/a_i)²`, `i` the layer of the base point.  The
factor `L²` is there because a corner can lie in the layer below. -/
theorem DomainSeq.MinimiserUniquenessHyp.plaqDev_le_of_isMinimal [NeZero N] {S : Scales}
    {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {Y : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}
    (H : D.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) {ε : ℝ} (hε : 0 ≤ ε)
    (hεa : ε ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D Y V ε) {c : GField G S.size}
    (hc : IsMinimal hr D Y hG a₀v V (restrict Y c)) (p) (hp : p ∈ plaquettesIn Y) :
    (plaqDev c p : ℝ) ≤
      (S.L : ℝ) ^ 2 * (B₃ * ε) * (S.spacing 0 / S.spacing (D.toDomSeq.sc p.1)) ^ 2 := by
  have hreg := H.minimalOrbit.mem_regularFields_of_isMinimal hε hεa hV hc
  have h := D.plaqDev_extend_le_of_mem_regularFields_sc hG (mul_nonneg hB₃ hε) hreg c hp
  rwa [extend_restrict] at h

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Regular

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Y₁" => Label.bodyDomain ℓ X 0
local notation "Y₃" => Label.bodyDomain ℓ X 2
local notation "S" => 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W
local notation "E" => h𝒳.newSeqOn 𝔟 hL Y₃

/-- **The five data of the Wilson tail are regular with the constant `a`** (Core, `lem:wilson-tail`,
`lem:component-hypotheses`(ii)), each for its sequence and on its support: the data `V₁` of the
body, the averages of `F`, the data `V₀` of the component, and the straight extensions of the field
`V` of the box and of `M^n(F)`. -/
structure AreSmallOld.WilsonTailRegular (a : ℝ) (F : GField G C.size) (V₁ V₀ : Data G C.toScales)
    (V : GField G (C.cellNum n)) : Prop where
  /-- The data of the body. -/
  body : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ ℓ.supportPlus) V₁ a
  /-- The averages of `F` for the new sequence. -/
  full : IsRegularData 𝔟.hr E (Y₃ ∩ ℓ.chainNewSupport 𝒳) (Data.averages 𝔟.hr F) a
  /-- The data of the label in the component. -/
  label : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 W) (ℓ.componentSupport X) V₀ a
  /-- The straight extension of the field of the box. -/
  box : IsRegularData 𝔟.hr S W (cubeData C 𝔟.hr n ℓ.ord_le V) a
  /-- The straight extension of `M^n(F)`. -/
  free : IsRegularData 𝔟.hr S W (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n)) a

variable {h𝒳 hL 𝔟 X} {a : ℝ} {F : GField G C.size} {V₁ V₀ : Data G C.toScales}
  {V : GField G (C.cellNum n)}

/-- Regularity with a constant gives it with every larger one. -/
theorem AreSmallOld.WilsonTailRegular.mono {a' : ℝ}
    (h : h𝒳.WilsonTailRegular hL 𝔟 X a F V₁ V₀ V) (ha : a ≤ a') :
    h𝒳.WilsonTailRegular hL 𝔟 X a' F V₁ V₀ V :=
  ⟨h.body.mono ha, h.full.mono ha, h.label.mono ha, h.box.mono ha, h.free.mono ha⟩

/-- **The hypotheses of `lem:wilson-tail` from the agreement, the minimality and the regularity of
the data** (Core, the proof of `lem:component-hypotheses`(ii)): the five pairs of data are equal on
the common bonds of the shell, so they satisfy the condition with `b = 0`.  The configurations `c₁`
and `c₀` are minimal for data regular with `2a_⋆`, so by `thm:minimiser`, which holds at the numbers
of `𝔟`, their plaquettes satisfy the bound with `t = 2L²B₃a_⋆`.  What remains are the values of the
configurations on their supports, and that `c₁` and `c₀` agree at the bonds of the layer zero
(`hzero`, `WilsonTailDataAgree.layerZero_eq`).

The Core has `t = 2B₃a_⋆`, which seems to be a gap there: its derivation gives the factor `L²`.  By
`def:regular-fields`(i) and `def:bonds`(v), `thm:minimiser`(i) bounds a plaquette in the layer `j`
only when all its corners lie in `Ω_j`, while the proof of `lem:wilson-tail` charges a plaquette to
the layer of its base point.  Near the complement of `X`, where the domains of the label localised
to `X` shrink, a corner can lie in the layer below.  This changes constants only. -/
theorem AreSmallOld.WilsonTailRegular.isWilsonTailAt [NeZero N] {K : MinimiserConstants G 𝔟.r C.L}
    {aStar : ℝ} {c₁ c₃ c₀ U₀ Uₙ : GField G C.size} {body full box free : Config N C.size}
    (h : h𝒳.WilsonTailRegular hL 𝔟 X (2 * aStar) F V₁ V₀ V) (h𝔟 : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (ha₀ : 0 ≤ aStar) (ha : 2 * aStar ≤ 𝔟.a₁v)
    (hA : ℓ.WilsonTailDataAgree P X 𝔟 F V₁ V₀ V)
    (hM : h𝒳.WilsonTailMinimisers hL 𝔟 X F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V) (hX : X ∈ 𝒳)
    (hzero : ∀ b ∈ bondsIn W, b.2 ∉ ℓ.Ω 1 → b.2 + unit _ b.1 ∉ ℓ.Ω 1 → c₁ b.1 b.2 = c₀ b.1 b.2)
    (hbody : EqOnBondsIn Y₁ body c₁.toConfig) (hfull : EqOnBondsIn Y₃ full c₃.toConfig)
    (hbox : EqOnBondsIn W box U₀.toConfig) (hfree : EqOnBondsIn W free Uₙ.toConfig) :
    h𝒳.IsWilsonTailAt hL 𝔟 X aStar 0 (2 * (C.L : ℝ) ^ 2 * K.B₃ * aStar) F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V
      body full box free := by
  have hB₃ := K.B₃_nonneg
  -- a minimal configuration of data regular with `2a_⋆` has plaquettes at most `2L²B₃a_⋆`
  have key {D : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} {Y : Finset (Site C.size)}
      (HD : D.MinimiserHyp 𝔟.hr Y 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃) {V' : Data G C.toScales}
      (hV : IsRegularData 𝔟.hr D Y V' (2 * aStar)) {c : GField G C.size}
      (hc : IsMinimal 𝔟.hr D Y 𝔟.hG 𝔟.a₀v V' (restrict Y c)) (p) (hp : p ∈ plaquettesIn Y) :
      (plaqDev c p : ℝ) ≤ 2 * (C.L : ℝ) ^ 2 * K.B₃ * aStar *
        (C.spacing 0 / C.spacing (D.toDomSeq.sc p.1)) ^ 2 :=
    (HD.plaqDev_le_of_isMinimal hB₃ (by positivity) ha hV hc p hp).trans_eq (by ring)
  have H₁ := h𝔟.minimiserHyp_labelSeqOn (ℓ := ℓ) (Y := Y₁) hK
    (𝔟.isUnion_grid_of_isUnion_pi isUnion_bodyDomain)
  have H₀ := h𝔟.minimiserHyp_labelSeqOn (ℓ := ℓ) (Y := W) hK
    (𝔟.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites X))
  have hWX := ℓ.componentSupport_subset X
  exact {
    toWilsonTailDataAgree := hA
    toWilsonTailMinimisers := hM
    mem := hX
    body_eq := hbody
    full_eq := hfull
    box_eq := hbox
    free_eq := hfree
    innerData := hA.inner (h𝒳 X hX) hL hWX h.body h.label
    freeData := h𝒳.isWilsonTailData_free hX hL h.full h.free
    boxData := hA.box (h𝒳 X hX) (𝔟.toCubeTestParams.freeSeq_Ω_succ n ℓ.ord_le _) h.box h.free
    outerData := hA.body h𝒳 hX hL h.full h.body
    collarData := hA.collar (h𝒳 X hX) hWX h.label h.box
    layerZero_eq := hzero
    body_plaq := fun p hp _ ↦ key H₁ h.body hM.body_min p hp
    label_plaq := fun p hp _ ↦ key H₀ h.label hM.label_min p hp }

/-- **The data of the Wilson tail are regular with the constant `2a_⋆`** (Core, the proof of
`lem:component-hypotheses`(ii)): let `thm:minimiser` hold at the numbers of `𝔟`, let `X ∈ 𝒳`, let
the data agree (`Label.WilsonTailDataAgree`), those of the body being the averages of a gauge field
`c₁`, and let the data `V₀` of the label be regular with `2a_⋆`.  If the plaquettes of `F` are at
most `ρ₀(a₀/a_j)²` on the layers of the new sequence localised to `Y₃` (`hF`, the bound (E1) of a
pair), those of `c₁` at most `ρ₀(a₀/a_j)²` in `W⁺ ∩ Ω_j` (`hc₁`, `prop:history-regular`(ii)), and
those of the field `V` of the box at most `ε_p` in `X`, with `L²ρ₀ ≤ a_⋆` and `ε_p ≤ 2a_⋆ ≤ a^v_1`,
then all five data are regular with `2a_⋆`.

The condition of the Core on `ρ₀` has no factor `L²`: `prop:regular-averages`(ii) gives the constant
`2ρ₀`, and `isRegularData_averages`, for plaquettes across two layers too, `2L²ρ₀`.  Both hold for
small couplings.  The bound `ε_p` is that of `prop:box-general`(i)
(`CubeTestParams.BoxBackgroundProperty.plaqSmallOn`). -/
theorem AreSmallOld.wilsonTailRegular [NeZero N] {K : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hX : X ∈ 𝒳)
    {c₁ : GField G C.size} {aStar ρ₀ εp : ℝ}
    (hA : ℓ.WilsonTailDataAgree P X 𝔟 F (Data.averages 𝔟.hr c₁) V₀ V)
    (hlabel : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 W) (ℓ.componentSupport X) V₀ (2 * aStar))
    (hρ₀ : 0 ≤ ρ₀)
    (hF : ∀ j ≤ C.k, ∀ x ν κ, plaqCorners x ν κ ⊆ (Y₃ ∩ ℓ.chainNewSupport 𝒳) ∩ (E).Ω j →
      (plaqDev F (x, ν, κ) : ℝ) ≤ ρ₀ * (C.spacing 0 / C.spacing j) ^ 2)
    (hc₁ : ∀ j ≤ C.k, ∀ x ν κ, plaqCorners x ν κ ⊆ ℓ.supportPlus ∩ ℓ.Ω j →
      (plaqDev c₁ (x, ν, κ) : ℝ) ≤ ρ₀ * (C.spacing 0 / C.spacing j) ^ 2)
    (hρa : (C.L : ℝ) ^ 2 * ρ₀ ≤ aStar) (ha : 2 * aStar ≤ 𝔟.a₁v)
    (hV : C.PlaqSmallOn n ℓ.ord_le (W) εp V) (hεp : εp ≤ 2 * aStar) :
    h𝒳.WilsonTailRegular hL 𝔟 X (2 * aStar) F (Data.averages 𝔟.hr c₁) V₀ V := by
  have ha₀ : 0 ≤ aStar := le_trans (by positivity) hρa
  have hfull := h𝔟.isRegularData_averages (h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (Y := Y₃)
    isUnion_bodyDomain) hρ₀ hF hρa ha
  have hW : (C.cells n ℓ.ord_le).IsUnion W :=
    (CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hfree : C.PlaqSmallOn n ℓ.ord_le (W) (2 * aStar) (Data.averages 𝔟.hr F n) :=
    hfull.plaqSmallOn (h𝒳.unionSites_subset_newSeqOn_Ω hX 𝔟 hL)
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)
      (subset_inter unionSites_subset_bodyDomain
        ((unionSites_subset_treatedRegion hX).trans subset_union_right))
  exact {
    body := isRegularData_averages_bodyDomain h𝔟 hK hρ₀ hc₁ hρa ha
    full := hfull
    label := hlabel
    box := CubeTestParams.isRegularData_cubeData_freeSeq _ (hV.mono hεp) (by positivity) hW
    free := CubeTestParams.isRegularData_cubeData_freeSeq _ hfree (by positivity) hW }

/-- **On the bonds of the layer zero in `X` the background of the label and the configuration
`c^{(0)}_X` agree** (Core, the convention after `def:successive-sequences`, the proof of
`lem:component-hypotheses`(ii)), if the data of the body are the averages of `c₁` and agree with
those of the component (`WilsonTailDataAgree`): at the bonds with no end in `Ω₁` both are the
prescribed datum, on `X ∩ W⁺` by the constraint and off it by the continuation. -/
theorem WilsonTailDataAgree.layerZero_eq {c₁ c₀ : GField G C.size}
    (hA : ℓ.WilsonTailDataAgree P X 𝔟 F (Data.averages 𝔟.hr c₁) V₀ V) (hX : ℓ.IsSmallOld P X)
    (hc₀ : restrict (ℓ.componentSupport X) c₀ ∈
      fieldsWithData 𝔟.hr (ℓ.labelSeqOn 𝔟 W) (ℓ.componentSupport X) V₀)
    (hoff : c₀ = (restrict (ℓ.componentSupport X) c₀).extend V₀.background)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn W) (h₀ : b.2 ∉ ℓ.Ω 1)
    (h₁ : b.2 + unit _ b.1 ∉ ℓ.Ω 1) : c₁ b.1 b.2 = c₀ b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  have hn : 0 < n := Nat.zero_lt_of_lt hX.oldOrder_lt
  have hΩ : (ℓ.labelSeqOn 𝔟 W).Ω 1 ⊆ ℓ.Ω 1 := DomainSeq.localisedSeq_Ω_subset 1
  -- the bond is one of the layer zero of the label in `X^{∼-1}`
  have hin {y : Site C.size} (hy : y ∈ W) (hyΩ : y ∉ ℓ.Ω 1) : y ∈ ℓ.componentInterior X :=
    hX.unionSites_sdiff_Ω_subset_componentInterior hn (mem_sdiff.2 ⟨hy, hyΩ⟩)
  have hc := C.centre_cells_zero_cast x
  have hce := C.centre_cells_zero_cast_add_unit x μ
  have hl : (μ, x.cast C.cellNum_zero.symm) ∈ ℓ.toDomainSeq.layerBonds 0 (Nat.zero_le _) := by
    rw [DomainSeq.mem_layerBonds]
    exact ⟨.inl (DomainSeq.Ω_zero _ ▸ mem_univ _),
      fun h ↦ h₀ (Eq.subst (motive := (· ∈ ℓ.Ω 1)) hc h),
      fun h ↦ h₁ (Eq.subst (motive := (· ∈ ℓ.Ω 1)) hce h)⟩
  have hI : (μ, x.cast C.cellNum_zero.symm) ∈
      C.bondsWithin 0 (Nat.zero_le _) (ℓ.componentInterior X) :=
    Scales.mem_bondsWithin.2 ⟨Eq.subst (motive := (· ∈ ℓ.componentInterior X)) hc.symm (hin hx h₀),
      Eq.subst (motive := (· ∈ ℓ.componentInterior X)) hce.symm (hin hx' h₁)⟩
  have key := (hA.chain 0 (Nat.zero_le _) _ hl (Scales.bondsWithin_mono ((componentInterior_subset
    X).trans unionSites_subset_bodyDomain) hI)).trans (ite_eq_left hI)
  have hdat (V' : Data G C.toScales) :
      V'.background μ x = V' 0 μ (x.cast C.cellNum_zero.symm) :=
    GField.cast_apply_eq C.cellNum_zero _ μ x
  calc c₁ μ x = (Data.averages 𝔟.hr c₁).background μ x := by rw [Data.background_averages]
    _ = V₀.background μ x := by rw [hdat, hdat, key]
    _ = c₀ μ x := by
      rw [hoff, extend_background_apply_of_notMem_Ω_one hc₀ (fun h ↦ h₀ (hΩ h)) fun h ↦ h₁ (hΩ h)]

end Regular

/-! ### The five configurations -/

/-- **The five configurations of the Wilson tail are minimisers in the axial gauge** (Core,
`lem:component-hypotheses`(ii), `lem:wilson-tail`), at gauge fields: let the tests be formed with
the numbers of `thm:minimiser` and the mean transports, let the five data be regular with a constant
`a ≤ a^v_1`, and let `c₁` be on `Y₁ ∩ W⁺` the minimiser in the axial gauge for the data `V₁`
of the body, and `c₃` on `Y₃ ∩ (W⁺ ∪ 𝒵)` that for the averages of `F`.  The data `V₀` of the label
are those of the recursion for some data `Z` of the last stage and coordinates `B`, and `V` is the
background `V^r_Λ` of the box at some field `Vb`; the other three configurations are the real ones
for them. -/
theorem AreSmallOld.WilsonTailRegular.wilsonTailMinimisers [NeZero N] {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} (h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K')
    {eMc : ℕ} (hS : 𝔫.MinimiserSetting K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) {F c₁ c₃ : GField G C.size} {V₁ Z : Data G C.toScales}
    {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {R : SignedPerm (Fin 4)} {s : ℝ}
    {Vb : GField G (C.cellNum n)} {a : ℝ} (ha : a ≤ 𝔫.cubeTest.a₁v)
    (h : h𝒳.WilsonTailRegular hL 𝔫.toBoundaryParams X a F V₁
      ((h𝒳 X hX).realLabelData hL 𝔫 Z B 0) (ℓ.boxBackgroundAt P X 𝔫 R s Vb))
    (hc₁ : restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) c₁ = axialMinimiser 𝔫.cubeTest.hr
      (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)) _ 𝔫.cubeTest.hG 𝔫.𝔱 𝔫.cubeTest.a₀v
        𝔫.cubeTest.a₁v V₁)
    (hc₃ : restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) c₃ = axialMinimiser 𝔫.cubeTest.hr
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) _ 𝔫.cubeTest.hG 𝔫.𝔱 𝔫.cubeTest.a₀v
        𝔫.cubeTest.a₁v (Data.averages 𝔫.cubeTest.hr F)) :
    h𝒳.WilsonTailMinimisers hL 𝔫.toBoundaryParams X F c₁ c₃
      ((h𝒳 X hX).realLabelField hL 𝔫 Z B 0) ((ℓ.boxMinimiserAt P X 𝔫 R s Vb).extend 1)
      ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (Data.averages 𝔫.cubeTest.hr F n)).extend 1)
      V₁ ((h𝒳 X hX).realLabelData hL 𝔫 Z B 0) (ℓ.boxBackgroundAt P X 𝔫 R s Vb) := by
  replace h := h.mono ha
  have hK := hS.isMinimalOrbit
  have hτ : 𝔫.𝔱 = TransportRule.ofRetained C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG .mean := by
    rw [h𝔱.transport_eq, TransportRule.ofRetained_mean]
  have hY₁ := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X)
    (k := 0))
  obtain ⟨b₁, b₂⟩ := (h𝔟.minimiserHyp_labelSeqOn hK hY₁).isMinimal_and_isAxialGaugeOn hτ h.body hc₁
  obtain ⟨f₁, f₂⟩ := (h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL
    isUnion_bodyDomain).isMinimal_and_isAxialGaugeOn hτ h.full hc₃
  have HD := hS.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL 0
  have hc : restrict (ℓ.componentSupport X) ((h𝒳 X hX).realLabelField hL 𝔫 Z B 0) =
        axialMinimiser 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 0) _ 𝔫.cubeTest.hG 𝔫.𝔱
          𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v ((h𝒳 X hX).realLabelData hL 𝔫 Z B 0) := by
    rw [IsSmallOld.restrict_realLabelField, IsSmallOld.realLabelConfig, IsSmallOld.localMinimiser,
      HD.measurableAxialMinimiser_eq]
  rw [(h𝒳 X hX).stageLocalSeq_zero hL 𝔫] at HD hc
  obtain ⟨l₁, l₂⟩ := HD.isMinimal_and_isAxialGaugeOn hτ h.label hc
  have hMc : K'.R₂ * C.L ^ K'.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc := h𝔟.R₂_mul_M₁_le
  have HS := hS.minimiserHyp hS.eMc_eq.ge (𝔫.cubeTest.freeSeq n ℓ.ord_le _)
    (𝔫.cubeTest.freeSeqSupport (heM₁ := hS.eM₁_le) K'.R₂_pos hS.cubeTest_M₁_pos hMc
      (hS.eMc_eq.trans_le hS.eMc_le_eM₂) (CubeGrid.isUnion_unionSites X))
  obtain ⟨x₁, x₂⟩ := HS.isMinimal_and_isAxialGaugeOn hτ h.box (restrict_extend _ _)
  obtain ⟨e₁, e₂⟩ := HS.isMinimal_and_isAxialGaugeOn hτ h.free (restrict_extend _ _)
  exact {
    body_min := b₁, full_min := f₁, label_min := l₁, box_min := x₁, free_min := e₁
    body_ax := b₂, full_ax := f₂, label_ax := l₂, box_ax := x₂, free_ax := e₂ }

/-! ### The new background -/

variable [NeZero N] {P : ROperationParams} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P.toOperationParams} {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ V' : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **At the new background the five configurations of the Wilson tail are minimisers in the axial
gauge** (Core, `lem:component-hypotheses`(ii), `lem:wilson-tail`): let (H1)-(H3) hold, let `U`
continue the new background `U_n`, and let the tests be formed with the numbers of `thm:minimiser`
and the mean transports.  If the five data are regular with a constant `a ≤ a^v_1`, then for
regular data `V'` of the label and every treated component `X`

* `c₁ = U^{(0)}_n` is minimal and in the axial gauge for its averages on `Y₁ ∩ W⁺`,
* `c₃^full = U_n` for its averages on `Y₃ ∩ (W⁺ ∪ 𝒵)`,
* `c^{(0)}_X` for the data `𝖵^{(0)}_X` on `X ∩ W⁺`, whatever the data `Z` and the coordinates `B`
  are,
* `U^r_0` and `U_{n,X}` for the straight extensions of `V^r_Λ` and of `M^n(U)`, on `X`. -/
theorem RChoice.ChainHyp.wilsonTailMinimisers
    (H : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hV' : IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V' 𝔫.cubeTest.a₁v)
    {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn)
    (hX : X ∈ ρ.treated) {Z : Data G C.toScales}
    {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {R : SignedPerm (Fin 4)} {s : ℝ}
    {Vb : GField G (C.cellNum n)} {a : ℝ} (ha : a ≤ 𝔫.cubeTest.a₁v)
    (h : hρ.WilsonTailRegular hL 𝔫.toBoundaryParams X a U
      (Data.averages 𝔫.cubeTest.hr (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V'))
      ((hρ X hX).realLabelData hL 𝔫 Z B 0) (ℓ.boxBackgroundAt P X 𝔫 R s Vb)) :
    hρ.WilsonTailMinimisers hL 𝔫.toBoundaryParams X U (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V') U
      ((hρ X hX).realLabelField hL 𝔫 Z B 0) ((ℓ.boxMinimiserAt P X 𝔫 R s Vb).extend 1)
      ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (Data.averages 𝔫.cubeTest.hr U n)).extend 1)
      (Data.averages 𝔫.cubeTest.hr (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V'))
      ((hρ X hX).realLabelData hL 𝔫 Z B 0) (ℓ.boxBackgroundAt P X 𝔫 R s Vb) := by
  replace h := h.mono ha
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hρ X hX).oldOrder_lt
  have h𝔟 := H.isOfMinimiser
  have hK := hS.isMinimalOrbit
  have hY₁ := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X)
    (k := 0))
  exact h.wilsonTailMinimisers hX h𝔟 hS h𝔱 le_rfl
    (restrict_backgroundField_eq_axialMinimiser h𝔟 hK hn hY₁ hV' h.body)
    (H.restrict_eq_axialMinimiser_averages hK hU isUnion_bodyDomain h.full)

end Label

/-- **The data of the label in a component are regular with `2a_⋆`** (Core,
`lem:label-data-real`(i), as used in `lem:component-hypotheses`(ii)), for the sequence of the label
localised to `X`: `exists_isRegularData_realLabelData` at the stage `0`, for all data `W` of the
last stage at the real pair. -/
theorem HasSupportMovedMinimiser.exists_isRegularData_labelSeqOn [NeZero N] {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
    {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧
      0 < cX ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∀ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex →
        IsRegularData 𝔫.cubeTest.hr
          (ℓ.labelSeqOn 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X))
          (ℓ.componentSupport X) (hX.realLabelData hL 𝔫 W B 0) (2 * P.aStar) := by
  obtain ⟨a₀, δ, ha₀, hδ, h⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  refine ⟨a₀, δ, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hc₁le, hcX, h⟩ := h a ha haa
  refine ⟨c₁, cX, hc₁, hc₁le, hcX, fun C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hs R V F B'
    B hF W hW ↦ ?_⟩
  obtain ⟨W', hW', h⟩ := h C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hs R V F B' B hF
  obtain rfl := Data.toComplex_injective (hW.trans hW'.symm)
  exact hX.stageLocalSeq_zero hL 𝔫 ▸ h 0 (P.oldOrder_le n)

end CoreLean.WilsonLoop
