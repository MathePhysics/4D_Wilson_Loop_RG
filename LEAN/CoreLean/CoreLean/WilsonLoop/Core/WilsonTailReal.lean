module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.WilsonPartReal
public import CoreLean.WilsonLoop.Core.WilsonTailAgree
public import CoreLean.WilsonLoop.Core.WilsonTailInner
public import CoreLean.WilsonLoop.Core.WilsonTailOuter

/-!
# The tail of the Wilson part at a real pair — `lem:wilson-tail`

## Main definitions and statements

* `Label.WilsonTailDataAgree`: the agreements of the data of the five configurations.
* `Label.AreSmallOld.WilsonTailMinimisers`: they are minimisers in the axial gauge.
* `Label.AreSmallOld.IsWilsonTailAt` collects the real configurations and data of one component.
* `Label.wilsonLayer` gives the units of the common site count.
* `MinimiserConstants.exists_norm_wilsonPart_sub_local_le` bounds the tail at the given forms.
* `MinimiserConstants.exists_norm_wilsonPart_sub_local_le_of_cascadeFactorBounds` is the same
  estimate with the depth bounded by `eq:cascade-factor-bounds`.

## Implementation notes

Identify the configurations of the Wilson part with the real minimisers only on their
supports. The identification at parameters one (`prop:chain-real` at the new background)
is input. The comparison on the five pairs needs no identity at truncated parameters.

## References

Core, `lem:wilson-tail`, `def:wilson-part`, `def:chain-pair`, `def:label-data`, `def:box-pair`,
`prop:chain-real`, `eq:cascade-factor-bounds`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace Label

section DataAgree

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} [CompactSpace G.carrier]

variable (ℓ P X) in
/-- **The agreements of the data of the Wilson tail** (Core, `lem:wilson-tail`,
`lem:component-hypotheses`(ii), `def:chain-pair`(i), `def:label-data`(i), (iii), `def:box-pair`),
for a gauge field `F`, the data `V₁` of the body, the data `V₀` of the component and the field `V`
of the box. -/
structure WilsonTailDataAgree (𝔟 : BoundaryParams C G) (F : GField G C.size)
    (V₁ V₀ : Data G C.toScales) (V : GField G (C.cellNum n)) : Prop where
  /-- Chain data on the original layers in the body, including the shared field on `W_h^{∼1}`
  (`def:chain-pair`(i), `def:label-data`(i),(iii)): `V₁` is `V₀` in `X^{∼-1}`, and the averages of
  `F` elsewhere. -/
  chain : ∀ i (hi : i ≤ C.k), ∀ c ∈ ℓ.toDomainSeq.layerBonds i hi,
    c ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
    V₁ i c.1 c.2 = if c ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i c.1 c.2
      else Data.averages 𝔟.hr F i c.1 c.2
  /-- On the bonds of the layers of the label localised to `X` with no end in the second shrink
  `X^{∼-2}`, `V₀` is the straight extension of `M^n(F)`. -/
  label : ∀ i (hi : i ≤ C.k),
    ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
    c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
    c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
      V₀ i c.1 c.2 = cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n) i c.1 c.2
  /-- The top datum of the box agrees with the averages off the box: on the bonds of `T^{(n)}` in
  `X` with no end in `Λ_X`, `V` is `M^n(F)`. -/
  outer : ∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
    V c.1 c.2 = Data.averages 𝔟.hr F n c.1 c.2

namespace WilsonTailDataAgree

variable {𝔟 : BoundaryParams C G} {F : GField G C.size} {V₁ V₀ : Data G C.toScales}
  {V : GField G (C.cellNum n)} (h : ℓ.WilsonTailDataAgree P X 𝔟 F V₁ V₀ V)
include h

/-- **The agreements of data with values in the group are those of their embedding** in the
matrices (Core, `lem:wilson-tail`): the straight data in the order `n` are the same
(`toComplex_cubeData_apply`). -/
theorem toPairAgree : ℓ.WilsonTailPairAgree P X 𝔟 (Data.averages 𝔟.hr F).toComplex V₁.toComplex
    V₀.toComplex V.toConfig where
  chain i hi c hc hY :=
    (congrArg Subtype.val (h.chain i hi c hc hY)).trans (apply_ite Subtype.val _ _ _)
  label i hi c hc hw ho :=
    (congrArg Subtype.val (h.label i hi c hc hw ho)).trans (congrFun₂ (toComplex_cubeData_apply 𝔟.hr
      C ℓ.ord_le (Data.averages 𝔟.hr F n) (DomainSeq.le_of_mem_layerBonds
        (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hc)) c.1 c.2)
  outer c hc := congrArg Subtype.val (h.outer c hc)

/-- **The top data of the body off the second shrink** (Core, `lem:wilson-tail`(4),
`def:label-data`(i),(iii)): they are those of `F`, in the first shrink since the label data are. -/
theorem body_top (hL : 28 ≤ C.L) (c) (hc : c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le)
    (hY : c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0))
    (ho : c ∉ C.bondsMeeting n ℓ.ord_le (ℓ.componentInterior X 2)) :
    V₁ n c.1 c.2 = Data.averages 𝔟.hr F n c.1 c.2 :=
  Subtype.ext (h.toPairAgree.body_top hL c hc hY ho)

/-- **The data of the body and of the component** (Core, `lem:wilson-tail`(1)) agree on the bonds of
the label in `X`, and at the new bonds those of the component are the straight extension.  The
number `b` is there for the interface of the bracket only: the deviation at the new bonds is `0`. -/
theorem innerBonds (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (b : ℝ) :
    (∀ i (hi : i ≤ C.k),
      ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
      c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
      c ∈ ℓ.toDomainSeq.layerBonds i hi → V₁ i c.1 c.2 = V₀ i c.1 c.2) ∧
    ∀ i (hi : i ≤ C.k),
      ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
      c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
      c ∉ ℓ.toDomainSeq.layerBonds i hi →
      bondDeviation (V₀ i) (cubeData C 𝔟.hr n ℓ.ord_le (V₁ n) i) c ≤ ENNReal.ofReal b := by
  obtain ⟨h₁, h₂⟩ := h.toPairAgree.innerBonds hX hL
  refine ⟨fun i hi c hc hw hl ↦ Subtype.ext (h₁ i hi c hc hw hl), fun i hi c hc hw hl ↦ ?_⟩
  rw [bondDeviation_congr (Subtype.ext ((h₂ i hi c hc hw hl).trans (congrFun₂
    (toComplex_cubeData_apply 𝔟.hr C ℓ.ord_le (V₁ n) (DomainSeq.le_of_mem_layerBonds
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hc)) c.1 c.2).symm)) rfl, bondDeviation_self]
  exact zero_le

/-- **The data of the component and of the box** (Core, `lem:wilson-tail`(5)) agree on the bonds of
the label localised to `X` off the second shrink: both are the straight extension of `M^n(F)`. -/
theorem collarBonds (hX : ℓ.IsSmallOld P X) (i) (hi : i ≤ C.k)
    (c) (hc : c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi)
    (hw : c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (ho : c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2)) :
    cubeData C 𝔟.hr n ℓ.ord_le V i c.1 c.2 = V₀ i c.1 c.2 :=
  Subtype.ext ((congrFun₂ (toComplex_cubeData_apply 𝔟.hr C ℓ.ord_le V
    (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hc)) c.1
      c.2).trans (h.toPairAgree.collarBonds hX i hi c hc hw ho))

/-- **The data of the box and the free data** (Core, `lem:wilson-tail`(3), `def:box-pair`) agree at
the bonds in `X` with no end in `Λ_X`, for a sequence with `Ω_{n+1} = ∅`. -/
theorem boxBonds (hX : ℓ.IsSmallOld P X) {e R : ℕ} {he : e ≤ C.mT}
    {S : DomainSeq C.toScales e he R} (hS : S.Ω (n + 1) = ∅) (i) (hi : i ≤ C.k)
    (c) (hc : c ∈ S.layerBonds i hi) (hw : c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (ho : c ∉ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n) i c.1 c.2 =
      cubeData C 𝔟.hr n ℓ.ord_le V i c.1 c.2 :=
  have hin := DomainSeq.le_of_mem_layerBonds hS hc
  Subtype.ext ((congrFun₂ (toComplex_cubeData_apply 𝔟.hr C ℓ.ord_le _ hin) c.1 c.2).trans
    ((h.toPairAgree.boxBonds hX hS i hi c hc hw ho).trans
      (congrFun₂ (toComplex_cubeData_apply 𝔟.hr C ℓ.ord_le V hin) c.1 c.2).symm))

end WilsonTailDataAgree

/-- **The trivial data agree** (Core, `lem:wilson-tail`): all fields and data `1`. -/
theorem wilsonTailDataAgree_one [NeZero N] (𝔟 : BoundaryParams C G) :
    ℓ.WilsonTailDataAgree P X 𝔟 1 1 1 1 := by
  have h : Data.averages 𝔟.hr (1 : GField G C.size) = 1 := Data.averages_one
  refine ⟨fun i hi c _ _ ↦ ?_, fun i hi c _ _ _ ↦ ?_, fun c _ ↦ ?_⟩ <;> rw [h]
  · exact (ite_self _).symm
  · exact (congrFun₂ (congrFun (cubeData_one C 𝔟.hr n ℓ.ord_le) i) c.1 c.2).symm
  · rfl

end DataAgree

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Y₁" => Label.bodyDomain ℓ X 0
local notation "Y₃" => Label.bodyDomain ℓ X 2
local notation "D" => Label.labelSeqOn ℓ 𝔟 W
local notation "B" => Label.labelSeqOn ℓ 𝔟 Y₁
local notation "S" => 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W
local notation "E" => h𝒳.newSeqOn 𝔟 hL Y₃

variable (ℓ) in
/-- **The units of `𝒩_𝖻`** (Core, `lem:wilson-tail`). On `X` use the label localised to
`X`, the finer of the two label sequences. Elsewhere use the label of the body. -/
def wilsonLayer (x : Site C.size) : ℕ :=
  if x ∈ W then (D).toDomSeq.sc x else (B).toDomSeq.sc x

/-- **Comparison of the layer indices in the five brackets** (Core, `lem:wilson-tail`).
Each site is counted once. On `X` the localised layer is no higher than either the
original layer or the layer of the minimal sequence. -/
theorem wilsonLayer_le (x : Site C.size) :
    ℓ.wilsonLayer 𝔟 X x ≤ (B).toDomSeq.sc x ∧ ℓ.wilsonLayer 𝔟 X x ≤ n ∧
      (x ∈ W → ℓ.wilsonLayer 𝔟 X x ≤ ℓ.toDomainSeq.toDomSeq.sc x ∧
        ℓ.wilsonLayer 𝔟 X x ≤ (S).toDomSeq.sc x) := by
  have hd := ((D).toDomSeq.mem_iff x _).2 le_rfl
  have hb : ℓ.wilsonLayer 𝔟 X x ≤ (B).toDomSeq.sc x := by
    unfold wilsonLayer
    split
    · exact ((B).toDomSeq.mem_iff x _).1
        (DomainSeq.localisedSeq_Ω_mono (fun _ ↦ Subset.rfl) unionSites_subset_bodyDomain _ hd)
    · exact le_rfl
  have hn : (B).Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  refine ⟨hb, hb.trans (DomainSeq.le_of_mem_Ω hn
    (((B).toDomSeq.mem_iff x _).2 le_rfl)), fun hx ↦ ?_⟩
  rw [wilsonLayer, ite_eq_left hx]
  exact ⟨ℓ.le_sc_iff.2 (DomainSeq.localisedSeq_Ω_subset _ hd),
    ((S).toDomSeq.mem_iff _ _).1 (DomainSeq.localisedSeq_Ω_subset_minimalSeq _ hd)⟩

variable [CompactSpace G.carrier] [NeZero N]

/-- **The five configurations of the Wilson tail are minimisers in the axial gauge** (Core,
`lem:wilson-tail`, `lem:component-hypotheses`(ii)): `c₁` for the data `V₁` of the body, `c₃` for the
averages of `F`, `c₀` for the data `V₀` of the component, and `U₀`, `Uₙ` for the straight extensions
of `V` and of `M^n(F)`, each for its sequence and on its support. -/
structure AreSmallOld.WilsonTailMinimisers (F c₁ c₃ c₀ U₀ Uₙ : GField G C.size)
    (V₁ V₀ : Data G C.toScales) (V : GField G (C.cellNum n)) : Prop where
  /-- Minimality of the third link. -/
  body_min : IsMinimal 𝔟.hr B (Y₁ ∩ ℓ.supportPlus) 𝔟.hG 𝔟.a₀v V₁
    (restrict (Y₁ ∩ ℓ.supportPlus) c₁)
  /-- Minimality for the full averages. -/
  full_min : IsMinimal 𝔟.hr E (Y₃ ∩ ℓ.chainNewSupport 𝒳) 𝔟.hG 𝔟.a₀v (Data.averages 𝔟.hr F)
    (restrict (Y₃ ∩ ℓ.chainNewSupport 𝒳) c₃)
  /-- Minimality for the data of the label in the component. -/
  label_min : IsMinimal 𝔟.hr D (ℓ.componentSupport X) 𝔟.hG 𝔟.a₀v V₀
    (restrict (ℓ.componentSupport X) c₀)
  /-- Minimality for the box datum. -/
  box_min : IsMinimal 𝔟.hr S W 𝔟.hG 𝔟.a₀v (cubeData C 𝔟.hr n ℓ.ord_le V) (restrict W U₀)
  /-- Minimality for the free datum. -/
  free_min : IsMinimal 𝔟.hr S W 𝔟.hG 𝔟.a₀v
    (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n)) (restrict W Uₙ)
  /-- Axial gauge of the third link. -/
  body_ax : ∃ τ, (B).IsAxialGaugeOn (Y₁ ∩ ℓ.supportPlus)
    (TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG τ) 𝔟.hr V₁
    (restrict (Y₁ ∩ ℓ.supportPlus) c₁)
  /-- Axial gauge of the full configuration. -/
  full_ax : ∃ τ, (E).IsAxialGaugeOn (Y₃ ∩ ℓ.chainNewSupport 𝒳)
    (TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG τ) 𝔟.hr (Data.averages 𝔟.hr F)
    (restrict (Y₃ ∩ ℓ.chainNewSupport 𝒳) c₃)
  /-- Axial gauge of the label minimiser. -/
  label_ax : ∃ τ, (D).IsAxialGaugeOn (ℓ.componentSupport X)
    (TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG τ) 𝔟.hr V₀ (restrict (ℓ.componentSupport X) c₀)
  /-- Axial gauge of the box minimiser. -/
  box_ax : ∃ τ, (S).IsAxialGaugeOn W (TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG τ)
    𝔟.hr (cubeData C 𝔟.hr n ℓ.ord_le V) (restrict W U₀)
  /-- Axial gauge of the free minimiser. -/
  free_ax : ∃ τ, (S).IsAxialGaugeOn W (TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG τ)
    𝔟.hr (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n)) (restrict W Uₙ)

/-- **The five real minimisers of a component** (Core, `lem:wilson-tail`).
The four configuration arguments are the values in `def:wilson-part` at the given forms.
Their identification on the supports at parameters one is a hypothesis. The fifth
minimiser, `c₀` of `def:label-data`, enters only the local part. Each `IsWilsonTailData`
records regularity with `2a_⋆` and discrepancy at most `b` on the common layer bonds in
the shell on the grid `𝗋_n`. Only the five pairs used by the proof are needed.

Outside `W_h` the plaquettes of `c₁` have the bound `t` everywhere on the body in `W⁺`, and those of
`c_X^{(0)}` everywhere on `X ∩ W⁺`, as in the Core. The Wilson tail uses the first in `X^{∼1}` only,
and the terms of the cubes of `def:left-behind`(K4) outside `X^{∼1}` use it there (`ω'_T` of
`prop:lumped-real`); it uses the second near the complement of `X` only, where the weight
`χ_X - χ_in` of the coupling error does not vanish. Off `W⁺` both configurations are the datum of
the layer `0` (`layerZero_eq`), so the plaquettes there do not enter the coupling error. -/
structure AreSmallOld.IsWilsonTailAt (aStar b t : ℝ)
    (F c₁ c₃ c₀ U₀ Uₙ : GField G C.size) (V₁ V₀ : Data G C.toScales)
    (V : GField G (C.cellNum n)) (body full box free : Config N C.size) : Prop
    extends ℓ.WilsonTailDataAgree P X 𝔟 F V₁ V₀ V,
      h𝒳.WilsonTailMinimisers hL 𝔟 X F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V where
  /-- The component belongs to the family. -/
  mem : X ∈ 𝒳
  /-- The third link at parameters one on the body (`def:chain-pair`(v)). -/
  body_eq : EqOnBondsIn Y₁ body c₁.toConfig
  /-- The full minimiser of the new sequence on the enlarged body. -/
  full_eq : EqOnBondsIn Y₃ full c₃.toConfig
  /-- The configuration of the box (`def:box-pair`(ii)). -/
  box_eq : EqOnBondsIn W box U₀.toConfig
  /-- The free configuration at the top averages of `F`. -/
  free_eq : EqOnBondsIn W free Uₙ.toConfig
  /-- Data of (1) on the two localisations of the label. -/
  innerData : ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar b B D (Y₁ ∩ ℓ.supportPlus)
    (ℓ.componentSupport X) V₁ V₀
  /-- Data of (2) for the full and free minimisers. -/
  freeData : ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar b E S (Y₃ ∩ ℓ.chainNewSupport 𝒳) W
    (Data.averages 𝔟.hr F) (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n))
  /-- Data of (3) on the minimal sequence of the component. -/
  boxData : ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar b S S W W (cubeData C 𝔟.hr n ℓ.ord_le V)
    (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n))
  /-- Data of (4) on the two body supports. -/
  outerData : ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar b E B (Y₃ ∩ ℓ.chainNewSupport 𝒳)
    (Y₁ ∩ ℓ.supportPlus) (Data.averages 𝔟.hr F) V₁
  /-- Data of (5) on the component. -/
  collarData : ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar b D S (ℓ.componentSupport X) W V₀
    (cubeData C 𝔟.hr n ℓ.ord_le V)
  /-- At the bonds of `X` with no end in `Ω₁` the third link and the configuration of the label have
  one value: these are bonds of the layer `0`, where both are the prescribed datum `V₀` of the
  label, in `W⁺` by the constraint and off `W⁺` by the continuation. -/
  layerZero_eq : ∀ b ∈ bondsIn W, b.2 ∉ ℓ.Ω 1 → b.2 + unit _ b.1 ∉ ℓ.Ω 1 →
    c₁ b.1 b.2 = c₀ b.1 b.2
  /-- Plaquettes of `c₁` on the body outside the old region, in the layer of the base point. -/
  body_plaq : ∀ p ∈ plaquettesIn (Y₁ ∩ ℓ.supportPlus), p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 →
    (plaqDev c₁ p : ℝ) ≤ t * (C.spacing 0 / C.spacing ((B).toDomSeq.sc p.1)) ^ 2
  /-- Plaquettes of `c_X^{(0)}` on `X` outside the old region, in its own layer units. -/
  label_plaq : ∀ p ∈ plaquettesIn (ℓ.componentSupport X), p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 →
    (plaqDev c₀ p : ℝ) ≤ t * (C.spacing 0 / C.spacing ((D).toDomSeq.sc p.1)) ^ 2

/-- **The trivial field** (Core, `lem:wilson-tail`). For any positive regularity
parameter the identity configurations and data work with `b = t = 0`. -/
theorem AreSmallOld.isWilsonTailAt_one (hX : X ∈ 𝒳) {aStar : ℝ} (ha : 0 < aStar)
    (hv : 0 ≤ 𝔟.a₀v) (τ : RetainedGauge.TransportRule) :
    h𝒳.IsWilsonTailAt hL 𝔟 X aStar 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 := by
  have ax (d : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) (Y : Finset (Site C.size)) :
      d.IsAxialGaugeOn Y (TransportRule.ofRetained C.toScales 𝔟.hr 𝔟.hG τ)
        𝔟.hr 1 (restrict Y 1) := by
    change d.IsAxialGaugeOn Y _ 𝔟.hr 1 (1 : SupportField G Y)
    rw [DomainSeq.IsAxialGaugeOn, Data.background_one, extend_one_one]
    exact d.isAxialGauge_one _ 𝔟.hr (TransportRule.ofRetained_transportsOne 𝔟.hr 𝔟.hG τ)
  constructor
  on_goal 2 => constructor
  all_goals
    try simp only [Data.averages_one, show (1 : Data G C.toScales) n =
      (1 : GField G (C.cellNum n)) from rfl, cubeData_one, plaqDev_one, zero_mul]
  all_goals first
    | exact hX
    | exact wilsonTailDataAgree_one 𝔟
    | exact ℓ.isWilsonTailData_one X 𝔟.hr 𝔟.hG ha.le _ _ _ _
    | exact isMinimal_one 𝔟.hr _ _ 𝔟.hG hv
    | exact ⟨τ, ax _ _⟩
    | intros; exact le_rfl
    | intros; trivial

variable {h𝒳 hL 𝔟 X} {a b t : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
  {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)} {body full box free : Config N C.size}

namespace AreSmallOld.IsWilsonTailAt

variable (h : h𝒳.IsWilsonTailAt hL 𝔟 X a b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free)
include h

omit [NeZero N] in
/-- **Replacing the four values by their real representatives** (Core, `lem:wilson-tail`).
Only the bonds in the specified supports enter the actions. -/
theorem brackets_add_error_eq (g : ℕ → ℝ) (φ : ℕ → Site C.size → ℝ) :
    ℓ.wilsonBrackets X g φ body full c₀.toConfig box free +
      ℓ.wilsonCouplingError X g φ body c₀.toConfig =
    ℓ.wilsonBrackets X g φ c₁.toConfig c₃.toConfig c₀.toConfig U₀.toConfig Uₙ.toConfig +
      ℓ.wilsonCouplingError X g φ c₁.toConfig c₀.toConfig := by
  have he : plaquetteActionOn W 1 box = plaquetteActionOn W 1 U₀.toConfig :=
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) (by rw [Config.gauge_one]; exact h.box_eq)
  rw [← wilsonActions_sub_local_eq, ← wilsonActions_sub_local_eq,
    weightedAction_congr_of_bondsIn h.body_eq (fun _ hx _ _ hμν ↦
      plaqCorners_subset_bodyDomain (Set.mem_of_indicator_ne_zero hx) hμν.ne),
    weightedAction_congr_of_bondsIn h.full_eq (fun _ hx _ _ hμν ↦
      plaqCorners_subset_bodyDomain (Set.mem_of_indicator_ne_zero hx) hμν.ne),
    plaquetteAction_congr_of_eqOnBondsIn (ζ := ℓ.boxActionWeight X)
      (fun _ ↦ boxActionWeight_eq_zero_of_not_subset) h.box_eq,
    plaquetteAction_congr_of_eqOnBondsIn (ζ := ℓ.boxActionWeight X)
      (fun _ ↦ boxActionWeight_eq_zero_of_not_subset) h.free_eq,
    localWilsonPart, he, localWilsonPart]

/-- **The coupling error in the common count** (Core, `lem:wilson-tail`). On `X` the
body plaquette bound also holds in the possibly finer units of the local label. -/
theorem norm_couplingError_le (hsep : ℓ.Separated) {φ : ℕ → Site C.size → ℝ}
    (hφ : ℓ.AreCutoffs φ) {g : ℕ → ℝ} {β : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β) :
    ‖ℓ.wilsonCouplingError X g φ c₁.toConfig c₀.toConfig‖ ≤
      6 * (P.depth + 1) * β * ℓ.wilsonCount P X (ℓ.wilsonLayer 𝔟 X) * t ^ 2 := by
  have hX := h𝒳 X h.mem
  -- a plaquette based in `Ω₁` lies in `W⁺`
  have hW : ∀ {p : Site C.size × Fin 4 × Fin 4}, p.2.1 < p.2.2 → p.1 ∈ ℓ.Ω 1 →
      plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus := fun hp hΩ z hz ↦ by_contra fun hzW ↦
    ℓ.hasCollar_supportPlus.notMem_Ω_one_of_mem_plaqCorners hp.ne hz hzW
      (mem_plaqCorners_self _ _ _) hΩ
  refine hX.norm_wilsonCouplingError_le hsep hφ hβ (ℓ.wilsonLayer 𝔟 X) c₁ c₀ ?_ ?_
  · intro p hp hx _
    obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
    -- the base point lies in `Ω₁`: in `X` off `W_h`, or in the collar of `X`
    have hΩ : p.1 ∈ ℓ.Ω 1 := by
      by_cases hxX : p.1 ∈ W
      · exact by_contra fun h' ↦ hx' (hX.sdiff_Ω_one_subset_oldNbhd 0 (mem_sdiff.2 ⟨hxX, h'⟩))
      · exact ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hX.oldOrder_lt)
          (hX.mem_Ω_of_mem_componentNbhd_of_notMem hx hxX)
    have ht := h.body_plaq p (mem_plaquettesIn.2 ⟨hp,
      subset_inter (plaqCorners_subset_bodyDomain hx hp.ne) (hW hp hΩ)⟩) hx'
    have hs := C.spacing_pos
    have ht₀ := nonneg_of_mul_nonneg_left ((plaqDev c₁ p).coe_nonneg.trans ht)
      (pow_pos (div_pos (hs _) (hs _)) _)
    exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (hs _).le (hs _).le) (div_le_div_of_nonneg_left (hs _).le (hs _)
        (C.spacing_monotone (wilsonLayer_le (ℓ := ℓ) 𝔟 X p.1).1)) _) ht₀)
  · intro p hp hx hw
    obtain ⟨hxX, hx'⟩ := mem_sdiff.1 hx
    have hc := (hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p) id hp hw).1
    -- the base point lies in `Ω₁`, since `X \ Ω₁ ⊆ W_h`
    have hΩ : p.1 ∈ ℓ.Ω 1 :=
      by_contra fun h' ↦ hx' (hX.sdiff_Ω_one_subset_oldNbhd 0 (mem_sdiff.2 ⟨hxX, h'⟩))
    rw [wilsonLayer, ite_eq_left hxX]
    exact h.label_plaq p (mem_plaquettesIn.2 ⟨hp, fun z hz ↦
      mem_componentSupport.2 ⟨hc hz, hW hp hΩ hz⟩⟩) hx'

end AreSmallOld.IsWilsonTailAt

end Label

namespace MinimiserConstants

open Label

/-- **The five signs and one common bound** (Core, `lem:wilson-tail`).
Only the first bracket needs the extra contribution `y` of the old region. -/
private theorem norm_five_brackets_le {u v w z q : ℂ} {A₁ A₂ A₃ A₄ A₅ g x y f e : ℝ}
    (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) (h₅ : 0 ≤ A₅)
    (hy : 0 ≤ y) (hf : 0 ≤ f) (he : 0 ≤ e)
    (hu : ‖u‖ ≤ A₁ * (g * x + y) * f * e) (hv : ‖v‖ ≤ A₂ * g * x * f * e)
    (hw : ‖w‖ ≤ A₃ * g * x * f * e) (hz : ‖z‖ ≤ A₄ * g * x * f * e)
    (hq : ‖q‖ ≤ A₅ * g * x * f * e) :
    ‖-u + v - w + z + q‖ ≤ (A₁ + A₂ + A₃ + A₄ + A₅) * (g * x + y) * f * e := by
  have lift {a : ℝ} (ha : 0 ≤ a) : a * g * x * f * e ≤ a * (g * x + y) * f * e := by
    rw [mul_assoc a g]
    gcongr
    exact le_add_of_nonneg_right hy
  simp only [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hq.trans (lift h₅)))
  refine (norm_add_le _ _).trans (add_le_add ?_ (hz.trans (lift h₄)))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hw.trans (lift h₃)))
  exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).le.trans hu) (hv.trans (lift h₂)))

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **Common thresholds** (Core, `lem:wilson-tail`). A larger required straight
constant and a smaller allowed plaquette radius suffice for each bracket. -/
theorem IsWilsonTailNumbers.mono {K : MinimiserConstants G r L} {Q : LocalisedBackgroundConstants}
    {Kd : BackgroundFieldNumbers} {eMc M₁ : ℕ} {Cs cs Cs' cs' a b : ℝ}
    (h : K.IsWilsonTailNumbers Q Kd C eMc M₁ Cs cs a b) (hC : Cs' ≤ Cs) (hc : cs ≤ cs') :
    K.IsWilsonTailNumbers Q Kd C eMc M₁ Cs' cs' a b :=
  { h with Cs_le := hC.trans h.Cs_le, two_mul_B₃_mul_le := h.two_mul_B₃_mul_le.trans hc }

/-- **The thresholds at smaller regularity parameters** (Core, `lem:wilson-tail`): they hold at
`0 ≤ a' ≤ a` and `b' ≤ b` if they hold at `a` and `b`. Both the regularity `a_⋆` and the size `b₀`
of the difference of the data become smaller. -/
theorem IsWilsonTailNumbers.mono_aStar {K : MinimiserConstants G r L}
    {Q : LocalisedBackgroundConstants} {Kd : BackgroundFieldNumbers} {eMc M₁ : ℕ}
    {Cs cs a b a' b' : ℝ} (h : K.IsWilsonTailNumbers Q Kd C eMc M₁ Cs cs a b) (ha₀ : 0 ≤ a')
    (ha : a' ≤ a) (hb : b' ≤ b) :
    K.IsWilsonTailNumbers Q Kd C eMc M₁ Cs cs a' b' := by
  have hB := K.B₃_nonneg
  have hQ := Q.Cs_nonneg
  have h₁ : 2 * K.B₃ * a' ≤ 2 * K.B₃ * a := by gcongr
  have h₂ : 4 * Q.Cs * K.B₃ * a' ≤ 4 * Q.Cs * K.B₃ * a := by gcongr
  exact { h with
    aStar_nonneg := ha₀
    two_mul_le_a₁v := by linarith [h.two_mul_le_a₁v]
    two_mul_B₃_mul_le := h₁.trans h.two_mul_B₃_mul_le
    operationClass := {
      nonneg := by positivity
      le_twoMinimisersThreshold := h₁.trans h.operationClass.le_twoMinimisersThreshold
      le_regAvgSmallConst := (by gcongr : (L : ℝ) ^ 2 * (2 * K.B₃ * a') ≤ _).trans
        h.operationClass.le_regAvgSmallConst
      le_εStar := (by gcongr : 2 * ((L : ℝ) ^ 2 * (2 * K.B₃ * a')) ≤ _).trans
        h.operationClass.le_εStar }
    le_aCirc := by linarith [h.le_aCirc]
    le_radius := by linarith [h.le_radius] }

open Filter Topology in
/-- **The numbers of the Wilson tail for small regularity parameters** (Core, `lem:wilson-tail`,
`eq:a-star`, `eq:operation-class`): for `C_s` below that of `lem:two-minimisers` and every `c_s > 0`
there is a bound of `a_⋆` and `b`, for every lattice whose block sizes fit. -/
theorem exists_isWilsonTailNumbers (hr : G.IsLogRadius r) (K : MinimiserConstants G r L)
    (Q : LocalisedBackgroundConstants) (Kd : BackgroundFieldNumbers) (eMc : ℕ) {Cs cs : ℝ}
    (hCs : Cs ≤ Q.Cs) (hcs : 0 < cs) :
    ∃ a₀ > (0 : ℝ), ∀ {C : CubeSystem} {M₁ : ℕ} {a : ℝ}, C.L = L → 28 ≤ C.L →
      K.R₂ * K.M₁ ≤ C.L ^ eMc → 0 < M₁ → eMc ≤ C.eM₂ → 0 ≤ a → a ≤ a₀ →
      K.IsWilsonTailNumbers Q Kd C eMc M₁ Cs cs a a := by
  have ev (B : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ a in 𝓝[>] (0 : ℝ), B * a ≤ d := by
    have : Tendsto (fun a : ℝ ↦ B * a) (𝓝[>] 0) (𝓝 (B * 0)) :=
      (tendsto_id.const_mul B).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds hd)
  have hB := K.B₃_pos
  have hQ := Q.Cs_pos
  have hQa := Q.aCirc_pos
  obtain ⟨a₀, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := (eventually_mem_nhdsWithin.and
    ((ev 2 K.a₁v_pos).and ((ev (2 * K.B₃) hcs).and
    ((ev (2 * K.B₃) (twoMinimisersThreshold_pos (N := N))).and
    ((ev ((L : ℝ) ^ 2 * (2 * K.B₃)) (regAvgSmallConst_pos (G := G) hr.pos K.L_pos)).and
    ((ev (2 * ((L : ℝ) ^ 2 * (2 * K.B₃))) (K.εStar_pos Kd eMc)).and
    ((ev (1 + 4 * Q.Cs * K.B₃) (by positivity : 0 < 4 * Q.Cs * K.B₃ * Q.aCirc)).and
      (ev (4 * Q.Cs * K.B₃ + 1) hr.pos)))))))).exists
  refine ⟨a₀, h₀, fun {C M₁ a} hL hL28 hR hM₁ heM ha₀ ha ↦ ?_⟩
  have mono {B d : ℝ} (hB : 0 ≤ B) (h : B * a₀ ≤ d) : B * a ≤ d :=
    (mul_le_mul_of_nonneg_left ha hB).trans h
  replace h₁ := mono (by positivity) h₁
  replace h₂ := mono (by positivity) h₂
  replace h₃ := mono (by positivity) h₃
  replace h₄ := mono (by positivity) h₄
  replace h₅ := mono (by positivity) h₅
  replace h₆ := mono (by positivity) h₆
  replace h₇ := mono (by positivity) h₇
  exact {
    L_eq := hL
    le_L := hL28
    R₂_mul_M₁_le := hR
    M₁_pos := hM₁
    eMc_le_eM₂ := heM
    Cs_le := hCs
    aStar_nonneg := ha₀
    two_mul_le_a₁v := h₁
    two_mul_B₃_mul_le := h₂
    operationClass := ⟨by positivity, h₃, by linarith, by linarith⟩
    le_aCirc := by linarith
    le_radius := by linarith }

/-- **The tail of the Wilson part at a real pair** (Core, `lem:wilson-tail`).
The forms in `def:wilson-part` are given. The real minimisers at parameters one are
identified on their supports by `IsWilsonTailAt` (`prop:chain-real` at the new background).
The count uses the layer of the local label in `X` and that of the body elsewhere.
The constant and the two comparison thresholds precede the lattice and the fields, and the
thresholds also precede the comparison `Q`.
The depth enters through the third bound of `eq:cascade-factor-bounds` at the order `n` only;
`exists_norm_wilsonPart_sub_local_le_of_cascadeFactorBounds` takes it from the structure. -/
theorem exists_norm_wilsonPart_sub_local_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {P : ROperationParams} {b : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs P.aStar b),
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
      {s : StepNumbers} {T : ThresholdData} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible T C → 𝔫.g = s.g →
      (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) →
      T.γ ≤ Real.exp (-(9 * β)) →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {s₀ t : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {H₁ H₂ H₃ : Form1 N C.size} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
      {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)},
      h𝒳.IsWilsonTailAt hnum.le_L 𝔫.toBoundaryParams X P.aStar b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V
        (h𝒳.bodyConfig hnum.le_L 𝔫 R s₀ X 𝒵 F.toConfig f H₁ H₂ H₃)
        (h𝒳.fullConfig hnum.le_L 𝔫 X 𝒵 F.toConfig)
        (𝒵.boxConfig 𝔫 R s₀ X F.toConfig) (𝒵.freeConfig 𝔫 X F.toConfig) →
      ‖h𝒳.wilsonPart hnum.le_L 𝔫 R s₀ X φ 𝒵 F.toConfig f H₁ H₂ H₃ -
        ℓ.localWilsonPart X 𝔫.g φ c₀.toConfig (𝒵.boxConfig 𝔫 R s₀ X F.toConfig)‖ ≤
      A * ((𝔫.g n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X
          (ℓ.wilsonLayer 𝔫.toBoundaryParams X) +
        P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
        (P.aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
      6 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
        (ℓ.wilsonLayer 𝔫.toBoundaryParams X) * t ^ 2 := by
  obtain ⟨B₁, hb₁, d₁, hd₁, H₁⟩ := exists_norm_wilsonInner_sub_le hr hG K
  obtain ⟨B₂, -, d₂, hd₂, H₂⟩ := exists_norm_wilsonFree_sub_le hr hG K
  obtain ⟨B₃, -, d₃, hd₃, H₃⟩ := exists_norm_wilsonBox_sub_le hr hG K
  obtain ⟨B₄, -, d₄, hd₄, H₄⟩ := exists_norm_wilsonOuter_sub_le hr hG K
  obtain ⟨B₅, -, d₅, hd₅, H₅⟩ := exists_norm_wilsonCollar_sub_le hr hG K
  refine ⟨max B₁ (max B₂ (max B₃ (max B₄ B₅))), hb₁.trans (le_max_left ..),
    min d₁ (min d₂ (min d₃ (min d₄ d₅))), by positivity, fun Q ↦ ?_⟩
  obtain ⟨A₁, ha₁, H₁⟩ := H₁ Q
  obtain ⟨A₂, ha₂, H₂⟩ := H₂ Q
  obtain ⟨A₃, ha₃, H₃⟩ := H₃ Q
  obtain ⟨A₄, ha₄, H₄⟩ := H₄ Q
  obtain ⟨A₅, ha₅, H₅⟩ := H₅ Q
  refine ⟨A₁ + A₂ + A₃ + A₄ + A₅, by positivity, ?_⟩
  intro C 𝔫 eMc Kd hS hcomp P b hnum hδ n ℓ 𝒳 h𝒳 s T β φ hsep hφ hs hg hβ hdepth hγ
    X R s₀ t 𝒵 f J₁ J₂ J₃ F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V h
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hK := hS.isMinimalOrbit
  let 𝔟 := 𝔫.toBoundaryParams
  let j := ℓ.wilsonLayer 𝔟 X
  have hj := wilsonLayer_le (ℓ := ℓ) 𝔟 X
  have hjn : ∀ x, j x ≤ n := fun x ↦ (hj x).2.1
  have hX := h𝒳 X h.mem
  have m₁ := h.body_min
  have m₃ := h.full_min
  have m₀ := h.label_min
  have mB := h.box_min
  have mF := h.free_min
  have ha₀ : 𝔫.toBoundaryParams.a₀v = K.a₀v := hS.a₀v_eq
  rw [ha₀] at m₁ m₃ m₀ mB mF
  obtain ⟨_, ax₁⟩ := h.body_ax
  obtain ⟨_, ax₃⟩ := h.full_ax
  obtain ⟨_, ax₀⟩ := h.label_ax
  obtain ⟨_, axB⟩ := h.box_ax
  obtain ⟨_, axF⟩ := h.free_ax
  rw [AreSmallOld.wilsonPart_sub_local_eq, h.brackets_add_error_eq, hg]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.norm_couplingError_le hsep hφ hβ))
  unfold wilsonBrackets
  refine norm_five_brackets_le ha₂ ha₃ ha₄ ha₅ (by positivity) (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ ?_
  · exact H₁ 𝔟 hK hcomp (hnum.mono (by simp) (by simp))
      hδ h𝒳 h.mem hsep hφ hs hβ hdepth hγ (V := V₁) (V' := V₀)
      (h.innerBonds hX hnum.le_L b).1 (h.innerBonds hX hnum.le_L b).2 h.innerData
      m₁ m₀ ax₁ ax₀ h.layerZero_eq j (fun x hx ↦ ((hj x).2.2 hx).1)
  · exact H₂ 𝔟 hK hcomp (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff]))
      h𝒳 h.mem (fun _ _ _ ↦ by rw [cubeData_self])
      (fun _ _ _ _ _ ↦ (bondDeviation_self _ _).trans_le zero_le) h.freeData
      m₃ mF ax₃ axF j hjn (s.g n)
  · have hm : 𝔫.cubeTest.M₁ = K.M₁ := hS.M₁_eq
    specialize H₃ hK hcomp (C := C) (he := 𝔫.cubeTest.heMc) (aStar := P.aStar) (b := b)
    rw [← hm] at H₃
    exact H₃ (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff])) hX
      (h.boxBonds hX minimalSeq_Ω_succ) h.boxData mB mF axB axF j hjn (s.g n)
  · exact H₄ 𝔟 hK hcomp (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff]))
      h𝒳 h.mem (V := V₁) (fun c hc ↦
        have hc := hX.mem_layerBonds_of_mem_outerRegion 𝔟 hc
        h.body_top hnum.le_L c hc.1 hc.2.1 hc.2.2) h.outerData
      m₃ m₁ ax₃ ax₁ j hjn (s.g n)
  · exact H₅ 𝔟 hK hcomp (hnum.mono (by simp [le_max_iff]) (by simp [min_le_iff]))
      hX (h.collarBonds hX) h.collarData m₀ mB ax₀ axB j (fun x hx ↦ ((hj x).2.2 hx).2) (s.g n)

/-- **The tail of the Wilson part at a real pair, at the depth of the Core** (Core,
`lem:wilson-tail`, `eq:cascade-factor-bounds`): `exists_norm_wilsonPart_sub_local_le` for the
constants `a` of `def:admissible`, where the bounds of `lem:cascade-factor`(ii) hold at the
order `n` for the depth of the operation. For small `γ` they hold at all orders at which a
component can be small and old (`ParameterSystem.IsAdmissible.cascadeFactorBounds`). -/
theorem exists_norm_wilsonPart_sub_local_le_of_cascadeFactorBounds (hr : G.IsLogRadius r)
    (hG : G.LieInput) (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {P : ROperationParams} {b : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs P.aStar b),
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
      {s : StepNumbers} {a : AdmissibleConstants} {β κs : ℝ} {N₀ : ℕ}
      {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible a.thresholdData C → 𝔫.g = s.g →
      (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      a.CascadeFactorBounds C.L s.ĝ κs P.depth N₀ n →
      a.γ ≤ Real.exp (-(9 * β)) →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {s₀ t : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {H₁ H₂ H₃ : Form1 N C.size} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
      {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)},
      h𝒳.IsWilsonTailAt hnum.le_L 𝔫.toBoundaryParams X P.aStar b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V
        (h𝒳.bodyConfig hnum.le_L 𝔫 R s₀ X 𝒵 F.toConfig f H₁ H₂ H₃)
        (h𝒳.fullConfig hnum.le_L 𝔫 X 𝒵 F.toConfig)
        (𝒵.boxConfig 𝔫 R s₀ X F.toConfig) (𝒵.freeConfig 𝔫 X F.toConfig) →
      ‖h𝒳.wilsonPart hnum.le_L 𝔫 R s₀ X φ 𝒵 F.toConfig f H₁ H₂ H₃ -
        ℓ.localWilsonPart X 𝔫.g φ c₀.toConfig (𝒵.boxConfig 𝔫 R s₀ X F.toConfig)‖ ≤
      A * ((𝔫.g n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X
          (ℓ.wilsonLayer 𝔫.toBoundaryParams X) +
        P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
        (P.aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
      6 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
        (ℓ.wilsonLayer 𝔫.toBoundaryParams X) * t ^ 2 := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonPart_sub_local_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔫 eMc Kd hS hcomp P b hnum hδ n ℓ 𝒳 h𝒳 s a β κs N₀ φ hsep hφ hs hg hβ hF hγ
  exact H 𝔫 hS hcomp hnum hδ h𝒳 hsep hφ hs hg hβ (hF.sqrt_depth_le n (Nat.sub_le _ _) le_rfl) hγ

end MinimiserConstants

end CoreLean.WilsonLoop
