module

public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainSecondBonds
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.GaugedMoveSequences
public import CoreLean.WilsonLoop.Core.TwoGaugesOfBox

/-!
# The data of the second configuration are those of a link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
transformation, the field, and the function" and "The form of the data": the data `𝖣₂` of the second
configuration of the chain have the form `eq:link-data` of `lem:chain-link`, over the configuration
`W₃` before the link, with a transformation `h`, the form `𝒜°` of `eq:second-objects` and a function
`E°` on the layers, which satisfies the bounds (ii) of the proposition.

## Main definitions

* `Label.secondTransform`: the transformation `h`, which is `v` on `𝒵''` and `u₀[𝐔] k₃` elsewhere.
* `Label.secondExponent`: the function `E°`.
* `Label.secondLinkArgument`: the data of the second configuration for `lem:chain-link`.
* `Label.IsFirstConfigInBox`: the first configuration in the box of one component.
* `Label.AreSmallOld.IsSecondFrame`: what the proof uses of the first configuration and of the two
  gauges of the boxes.

## Main statements

* `Label.AreSmallOld.IsSecondFrame.exists_secondExponent`: the bounds (ii), and `𝖵^c[𝐔]` as the
  data of a link on the inner bonds.
* `Label.AreSmallOld.IsSecondFrame.linkData_eq_transform`: `𝖣₂ = h𝖥h⁻¹`.
* `Label.secondTransform_of_mem`, `Label.AreSmallOld.IsSecondFrame.gauge_expMul_innerForm_eq`:
  `h = v` on `𝒵''`, and `(e^{ia₀𝒜°}W₃)^v = e^{ia₀(1 - θ_∂)𝔞}` in a box (iv).

## Implementation notes

* **The function `E°`** is defined by `e^{iE°(c)} = h(c₋)⁻¹𝖵^c[𝐔](c)h(c₊) M^i(e^{ia₀𝒜°}W₃)(c)⁻¹` on
  the bonds with an end in `𝒵''`, and is `0` on the others, as in the Core, which defines it "on the
  way" for each kind of bonds.
* **The transformation on the outer bonds.**  The Core has `h(y) = k₃(y₀)` at a point `y` of the
  refinement which is not one of the old determining set, `y₀` the point of that set whose block
  contains `y`, as its gauged move is transformed by `k̄₃` (`lem:gauged-covariance`).  The gauged
  move of the formalisation has the other normalisation and is transformed by `k₃` itself
  (`DomainSeq.exists_gaugedMove_gauge`), so that `h(y) = k₃(y)` there.

## References

* Core, `prop:second-configuration` (ii) and its proof, `eq:second-objects`, `eq:link-data`,
  `eq:first-averages`, `eq:box-gauges-close`, `def:chain-pair`(iv), `def:box-pair`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo CubeGrid Label

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The objects of the second link -/

section Defs

variable (ℓ P 𝒳)

/-- **The transformation `h` of the second link** (Core, the proof of `prop:second-configuration`,
after `eq:second-objects`): the gauge `v` of the boxes on `𝒵''`, and `u₀[𝐔] k₃` elsewhere. -/
def secondTransform (u₀ k₃ v : Site C.size → GLN) (x : Site C.size) : GLN :=
  if x ∈ ℓ.chainReducedRegion P 𝒳 then v x else u₀ x * k₃ x

open Classical in
/-- **The function `E°` of the second link** (Core, the proof of `prop:second-configuration`, "The
form of the data"): `e^{iE°(c)} = h(c₋)⁻¹𝖵^c[𝐔](c)h(c₊) M^i(W)(c)⁻¹`, for `W = e^{ia₀𝒜°}W₃`, on the
bonds of `T^{(i)}` with an end in `𝒵''`, and `E° = 0` on the others. -/
def secondExponent (h : Site C.size → GLN) (V₀ : ComplexData N C.toScales) (U W : Config N C.size) :
    LayerValues Mat C.toScales := fun i μ y ↦
  if ∃ hi, (μ, y) ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳) then
    bondRows ((ℓ.pairCutData P 𝒳 V₀ U).transform (fun x ↦ (h x)⁻¹) i) (C.complexAverages W i) (μ, y)
  else 0

/-- **The data of the second configuration for `lem:chain-link`** (Core,
`prop:second-configuration`): the base `W₀`, the field `𝔄 = 𝔶₃` of the first configuration, so that
the configuration before the link is `W₃ = e^{ia₀𝔶₃}W₀`, the form `𝒜° = -θ_∂ Ad_v⁻¹𝔞`, the form
`𝐇'₂ = Ad_{k₃}⁻¹𝐇₂`, and the function `E°`. -/
def secondLinkArgument (B : FlowBase N C.toScales) (y₃ H₂ 𝔞 : Form1 N C.size)
    (θ : Site C.size → ℝ) (u₀ k₃ v : Site C.size → GLN) (V₀ : ComplexData N C.toScales)
    (U : Config N C.size) : LinkArgument N C.toScales where
  toFlowBase := B
  fluctuation := y₃
  inner := innerForm θ v 𝔞
  outer := AdF1 (fun x ↦ (k₃ x)⁻¹) H₂
  exponent := ℓ.secondExponent P 𝒳 (ℓ.secondTransform P 𝒳 u₀ k₃ v) V₀ U
    (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) (expMul (C.spacing 0 : ℂ) y₃ B.config))

end Defs

/-- **`h = v` on `𝒵''`** (Core, `prop:second-configuration`(iv)): the transformation of the second
link is the gauge `v` of a box at the sites of `𝒵'' ∩ X`, in particular at the points of the
determining set. -/
theorem secondTransform_of_mem {u₀ k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {x : Site C.size} (hx : x ∈ ℓ.chainReducedRegion P 𝒳) :
    ℓ.secondTransform P 𝒳 u₀ k₃ v x = v x :=
  ite_eq_left hx

section Exponent

variable {h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {V₀ : ComplexData N C.toScales}
  {U W : Config N C.size} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- `E°` vanishes on the bonds with no end in `𝒵''`. -/
theorem secondExponent_of_notMem (hb : b ∉ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)) :
    ℓ.secondExponent P 𝒳 h V₀ U W i b.1 b.2 = 0 :=
  ite_eq_right fun ⟨_, h⟩ ↦ hb h

theorem secondExponent_of_mem (hb : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)) :
    ℓ.secondExponent P 𝒳 h V₀ U W i b.1 b.2 =
      bondRows ((ℓ.pairCutData P 𝒳 V₀ U).transform (fun x ↦ (h x)⁻¹) i) (C.complexAverages W i) b :=
  ite_eq_left ⟨hi, hb⟩

end Exponent

/-! ### The first configuration in a box -/

/-- **The first configuration in the box of a component** (Core, the proof of
`prop:second-configuration`, "The gauge of the base in a box" and "The two gauges of a box"), for
the configuration `W = W₃` before the link, the transformations `u₀ = u₀[𝐔]` and `k₃`, a gauge `v`
of the box `Λ_X` and a form `𝔞`. -/
structure IsFirstConfigInBox (ℓ : Label C n) (G : GaugeGroup N)
    (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (W : Config N C.size)
    (u₀ k₃ v : Site C.size → GLN) (𝔞 : Form1 N C.size) (t δ : ℝ) : Prop where
  /-- The gauge `v` has its values in `G`. -/
  gauge_mem : ∀ x ∈ ℓ.treatedBox P X, v x ∈ G.carrier
  /-- `W₃^v = e^{ia₀𝔞}` in the box. -/
  gauge_eq : EqOnBondsIn (ℓ.treatedBox P X) (W.gauge v) (moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞))
  /-- `𝔞` has its values in `𝔤^c`, and `a_n ‖𝔞‖ ≤ t`. -/
  form_le : ∀ b ∈ bondsIn (ℓ.treatedBox P X),
    𝔞 b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔞 b.1 b.2‖ ≤ t
  /-- `eq:box-gauges-close`: `Q = u₀[𝐔]k₃v⁻¹` is near `1` at the points of `T^{(n)}` in the box. -/
  close : ∀ y ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P X),
    u₀ ((C.cells n ℓ.ord_le).centre y) * k₃ ((C.cells n ℓ.ord_le).centre y) *
        (v ((C.cells n ℓ.ord_le).centre y))⁻¹ ∈ G.complexified ⊔ G.carrier ∧
      ‖((u₀ ((C.cells n ℓ.ord_le).centre y) * k₃ ((C.cells n ℓ.ord_le).centre y) *
        (v ((C.cells n ℓ.ord_le).centre y))⁻¹ : GLN) : Mat) - 1‖ ≤ δ

section InBox

variable {G : GaugeGroup N} {X : Finset (C.pi n ℓ.ord_le).Idx} {W : Config N C.size}
  {u₀ k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔞 𝔞' : Form1 N C.size} {t δ t' δ' : ℝ}

/-- The first configuration in a box with larger constants. -/
theorem IsFirstConfigInBox.mono
    (h : ℓ.IsFirstConfigInBox G P X W u₀ k₃ v 𝔞 t δ) (ht : t ≤ t') (hδ : δ ≤ δ') :
    ℓ.IsFirstConfigInBox G P X W u₀ k₃ v 𝔞 t' δ' :=
  { h with
    form_le := fun b hb ↦ (h.form_le b hb).imp_right (·.trans ht)
    close := fun y hy ↦ (h.close y hy).imp_right (·.trans hδ) }

/-- Only the values of the form `𝔞` on the bonds of the box are used. -/
theorem IsFirstConfigInBox.congr_form
    (h : ℓ.IsFirstConfigInBox G P X W u₀ k₃ v 𝔞 t δ)
    (h𝔞 : ∀ b ∈ bondsIn (ℓ.treatedBox P X), 𝔞' b.1 b.2 = 𝔞 b.1 b.2) :
    ℓ.IsFirstConfigInBox G P X W u₀ k₃ v 𝔞' t δ :=
  { h with
    gauge_eq := fun b hb ↦ (h.gauge_eq b hb).trans
      (by simp only [moveC, Pi.smul_apply, h𝔞 b hb])
    form_le := fun b hb ↦ h𝔞 b hb ▸ h.form_le b hb }

end InBox

namespace AreSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **What the second link uses of the first configuration and of the boxes** (Core, the proof of
`prop:second-configuration`): the four facts about the first configuration on `Y₂`, "The gauge of
the base in a box" and "The two gauges of a box", for the first configuration `c₃`, the
configuration `W = W₃` before the link, the configuration `𝐔` of the pair, the fields
`VΛ = V^r_Λ[𝐔]` and `V₀ = V₀[𝐔]` of the boxes, and the cut-off `θ = θ_∂`. -/
structure IsSecondFrame (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (Y : Finset (C.pi n ℓ.ord_le).Idx) (Y₃ : Finset (Site C.size)) (W c₃ U : Config N C.size)
    (VΛ : Config N (C.cellNum n)) (V₀ : ComplexData N C.toScales)
    (θ : Site C.size → ℝ) (u₀ k₃ v : Site C.size → GLN) (𝔞 : Form1 N C.size) (t δ : ℝ) :
    Prop where
  isHoleCutoff : IsHoleCutoff C.toScales 𝔟.eMc (P.oldOrder n) (ℓ.chainNbhd P 𝒳 2) θ
  /-- `c₃ = W₃^{k₃}` on the part of `Y₂` in `W' ∪ 𝒵`, where the configurations are formed. -/
  config_eq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) c₃
    (W.gauge k₃)
  /-- The averages of `c₃` are its data `𝖵^Λ[𝐔]`. -/
  average_eq : ∀ i hi, ∀ b ∈ (h𝒳.newSeqOn 𝔟 hL Y₃).layerBonds i hi,
    b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
    C.complexAverage i hi c₃ b.1 b.2 = ℓ.pairBoxData P 𝒳 VΛ U i b.1 b.2
  /-- `V₀[𝐔](c) = u₀[𝐔](c₋)V^r_Λ[𝐔](c)u₀[𝐔](c₊)⁻¹` on the bonds with an end in a box. -/
  reference_eq : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳),
    b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y) →
    V₀ n b.1 b.2 = u₀ ((C.cells n ℓ.ord_le).centre b.2) * VΛ b.1 b.2 *
      (u₀ ((C.cells n ℓ.ord_le).centre (b.2 + unit _ b.1)))⁻¹
  /-- `u₀[𝐔] = 1` outside the boxes. -/
  frame_eq_one : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y, x ∉ ℓ.treatedBoxRegion P 𝒳 → u₀ x = 1
  /-- The first configuration in the boxes. -/
  isFirstConfigInBox : ∀ X ∈ 𝒳, X ⊆ Y → ℓ.IsFirstConfigInBox G P X W u₀ k₃ v 𝔞 t δ

/-! ### The data `𝖵^c[𝐔]` -/

section CutData

omit [CompactSpace G.carrier]

variable {V₀ : ComplexData N C.toScales} {U : Config N C.size} {i : ℕ} {hi : i ≤ C.k}
  {b : Fin 4 × Site (C.cellNum i)}

/-- `𝖵^c[𝐔] = 1` on the bonds of `chainCutTrivialBonds`. -/
theorem _root_.CoreLean.WilsonLoop.Label.pairCutData_of_mem_chainCutTrivialBonds
    (hb : b ∈ ℓ.chainCutTrivialBonds P 𝒳 i hi) : ℓ.pairCutData P 𝒳 V₀ U i b.1 b.2 = 1 := by
  have hin := (mem_chainCutTrivialBonds.1 hb).1
  rw [pairCutData, ComplexData.piecewise_apply_of_notMem hi
    fun h ↦ hin.ne (mem_chainBoxBonds.1 h).1, ComplexData.piecewise_apply_of_mem hi hb]
  rfl

end CutData

namespace IsSecondFrame

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y : Finset (C.pi n ℓ.ord_le).Idx} {Y₃ : Finset (Site C.size)} {W c₃ U : Config N C.size}
  {VΛ : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales} {θ : Site C.size → ℝ}
  {u₀ k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔞 : Form1 N C.size} {t δ : ℝ}
  (F : h𝒳.IsSecondFrame 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t δ)
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

include F

section InBox

omit [CompactSpace G.carrier]

variable {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y)

include hX hXY

/-- The gauge `v` of a box has its values in `G`. -/
theorem gauge_mem {x : Site C.size} (hx : x ∈ ℓ.treatedBox P X) : v x ∈ G.carrier :=
  (F.isFirstConfigInBox X hX hXY).gauge_mem x hx

/-- `W₃^v = e^{ia₀𝔞}` in a box. -/
theorem gauge_eq : EqOnBondsIn (ℓ.treatedBox P X) (W.gauge v)
    (moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞)) :=
  (F.isFirstConfigInBox X hX hXY).gauge_eq

/-- `𝔞` has its values in `𝔤^c`, and `a_n ‖𝔞‖ ≤ t`, on the bonds of a box. -/
theorem form_le {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.treatedBox P X)) :
    𝔞 b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔞 b.1 b.2‖ ≤ t :=
  (F.isFirstConfigInBox X hX hXY).form_le b hb

end InBox

omit [CompactSpace G.carrier] in
/-- **`eq:first-averages`** (Core, the proof of `prop:second-configuration`): the datum of the first
link at a bond of its layers in `Y₂` is `k₃(c₋)M^i(W₃)(c)k₃(c₊)⁻¹`. -/
theorem pairBoxData_eq (hin : i ≤ n) (hb : b ∈ (h𝒳.newSeqOn 𝔟 hL Y₃).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))) :
    ℓ.pairBoxData P 𝒳 VΛ U i b.1 b.2 = k₃ ((C.cells i hi).centre b.2) *
      C.complexAverage i hi W b.1 b.2 * (k₃ ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  have hU : (C.cells i hi).IsUnion ((C.pi n ℓ.ord_le).unionSites Y) :=
    (isUnion_unionSites Y).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
  have hcells : C.bondCells hi b ⊆
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    subset_inter (C.bondCells_subset hi hU (mem_inter.1 h₁).1 (mem_inter.1 h₂).1)
      ((h𝒳.hasCollar_linkSupport_union hL).bondCells_subset_of_mem_layerBonds
        C.two_mul_L_le_mul_pow_eM (DomainSeq.localisedSeq_Ω_subset ·) hb
          (Scales.mem_bondsWithin.2 ⟨(mem_inter.1 h₁).2, (mem_inter.1 h₂).2⟩))
  rw [← F.average_eq i hi b hb hbY, Scales.complexAverage_congr fun d hd ↦
    F.config_eq d (bondsIn_mono hcells hd),
    Scales.complexAverage_gauge]
  rfl

/-- **The datum `𝖵^c[𝐔]` where it comes from the first link** (Core, the proof of
`prop:second-configuration`, the second, the third and the last kind of bonds): it is
`u₀k₃(c₋) M^i(W₃)(c) (u₀k₃)(c₊)⁻¹` on the bonds of the layer `n`, and on those of a layer `i < n`
with no end in `𝒵''`. -/
theorem pairCutData_eq
    (hY₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ⊆ Y₃)
    (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi)
    (hbO : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳))
    (hbY : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)))
    (hbZ : i = n ∨ b ∉ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)) :
    ℓ.pairCutData P 𝒳 V₀ U i b.1 b.2 =
      (u₀ ((C.cells i hi).centre b.2) * k₃ ((C.cells i hi).centre b.2)) *
        C.complexAverage i hi W b.1 b.2 *
          (u₀ ((C.cells i hi).centre (b.2 + unit _ b.1)) *
            k₃ ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (chainOuterSeq_Ω_succ _ _) hb
  have hbY₂ : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y) :=
    Scales.bondsWithin_mono inter_subset_left hbY
  have key := F.pairBoxData_eq hin (mem_layerBonds_newSeqOn_of_chainOuterSeq hY₃ hb hbO hbY₂ hbZ)
    hbY
  by_cases hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳)
  · obtain rfl : i = n := by
      refine hbZ.elim id fun hbZ ↦ ?_
      rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hb hbO hbΛ with h | h
      exacts [h, absurd (mem_chainCutTrivialBonds.1 h.2.1).2.1 hbZ]
    have hb' : b ∈ ℓ.chainBoxBonds P 𝒳 i hi := mem_chainBoxBonds.2 ⟨rfl, hbΛ⟩
    rw [pairBoxData, ComplexData.piecewise_apply_of_mem hi hb', ComplexData.ofLayer,
      Pi.mulSingle_eq_same] at key
    rw [pairCutData, ComplexData.piecewise_apply_of_mem hi hb', F.reference_eq b hbΛ hbY₂, key]
    group
  · have hb' : b ∉ ℓ.chainBoxBonds P 𝒳 i hi := fun h ↦ hbΛ (mem_chainBoxBonds.1 h).2
    have hb'' : b ∉ ℓ.chainCutTrivialBonds P 𝒳 i hi := fun h ↦ by
      obtain ⟨h₁, h₂, -⟩ := mem_chainCutTrivialBonds.1 h
      exact hbZ.elim h₁.ne fun h ↦ h h₂
    have hbY' := Scales.mem_bondsWithin.1 hbY₂
    have hbΛ' := mt Scales.mem_bondsMeeting.2 hbΛ
    push Not at hbΛ'
    rw [pairBoxData, ComplexData.piecewise_apply_of_notMem hi hb'] at key
    rw [pairCutData, ComplexData.piecewise_apply_of_notMem hi hb',
      ComplexData.piecewise_apply_of_notMem hi hb'', key, F.frame_eq_one _ hbY'.1 hbΛ'.1,
      F.frame_eq_one _ hbY'.2 hbΛ'.2, one_mul, one_mul]

omit [CompactSpace G.carrier] in
/-- **`𝒜°` is not seen by the average at a bond which leaves `𝒵''`** (Core, the proof of
`prop:second-configuration`: "the blocks of its ends do not meet the support of `𝒜°`"). -/
theorem complexAverage_expMul_innerForm (hin : i ≤ n)
    (hb : b ∉ C.bondsWithin i hi (ℓ.chainReducedRegion P 𝒳)) :
    C.complexAverage i hi (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2 =
      C.complexAverage i hi W b.1 b.2 :=
  Scales.complexAverage_congr fun d hd ↦ by
    rw [expMul, innerForm_eq_zero F.isHoleCutoff
      (h𝒳.notMem_siteNbhd_of_notMem_bondsWithin_chainReducedRegion hL 𝔟.eMc_add_two_le hin hb
        (mem_bondsIn.1 hd).1), smul_zero, expU_zero, one_mul]

omit [CompactSpace G.carrier] in
/-- **`(e^{ia₀𝒜°}W₃)^v = e^{ia₀(1 - θ_∂)𝔞}` on the bonds of a box** (Core,
`prop:second-configuration`(iv)), for the form `𝒜° = -θ_∂ Ad_v⁻¹𝔞` of the second link. -/
theorem gauge_expMul_innerForm_eq {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) :
    EqOnBondsIn (ℓ.treatedBox P X)
      ((expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W).gauge v)
      (moveC 1 (((C.spacing 0 : ℝ) : ℂ) • fun μ x ↦ ((1 - θ x : ℝ) : ℂ) • 𝔞 μ x)) :=
  fun d hd ↦ by
    rw [gauge_expMul_innerForm (𝔞 := 𝔞) ((F.gauge_eq hX hXY d hd).trans
      (moveC_one_smul_apply _ _ _ _)), moveC_one_smul_apply]

omit [CompactSpace G.carrier] in
/-- **`M^i(e^{ia₀𝒜°}W₃)` in the gauge `v`** (Core, the proof of `prop:second-configuration`, the
bonds of the layers `i < n` with an end in `𝒵''`), at a bond whose blocks lie in a box. -/
theorem complexAverage_expMul_innerForm_of_subset {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (hXY : X ⊆ Y) (hb : C.bondCells hi b ⊆ ℓ.treatedBox P X) :
    C.complexAverage i hi (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2 =
      (v ((C.cells i hi).centre b.2))⁻¹ *
        C.complexAverage i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
          fun μ x ↦ ((1 - θ x : ℝ) : ℂ) • 𝔞 μ x)) b.1 b.2 *
            v ((C.cells i hi).centre (b.2 + unit _ b.1)) :=
  Scales.complexAverage_eq_of_gauge_eq fun d hd ↦
    F.gauge_expMul_innerForm_eq hX hXY d (bondsIn_mono hb hd)

variable [NeZero N]

omit F in
/-- **The function `E°` of the second link** (Core, `prop:second-configuration`(ii), and the proof,
"The form of the data"): there are `c > 0` and `K ≥ 1`, depending on `G` and `L` only, with the
following property.  In the setting of the second link, for `1 ≤ h < n`, a domain `Y₂` of `𝐃_n`
which contains the components of `𝒳` which it meets and `Y_2^∼ ⊂ Y₃`, let the first configuration
and the boxes be as in `IsSecondFrame` with `t ≤ c` and `δ ≤ c`.  Then at every bond `c` of a layer
`i` of the localised sequence in `(Y₂ ∖ 𝒲₂) ∩ W'`

* `E°(c)` lies in `𝔤^c`, and vanishes if `c` is not a bond of the same layer of the old sequence;
* `‖E°(c)‖ ≤ K t a_i/a_n` for `i < n`, and `‖E°(c)‖ ≤ K δ` for `i = n`;
* `𝖵^c[𝐔](c) = h(c₋)e^{iE°(c)}M^i(e^{ia₀𝒜°}W₃)(c)h(c₊)⁻¹` if `c` is an inner bond. -/
theorem exists_secondExponent (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
      {Y : Finset (C.pi n ℓ.ord_le).Idx} {Y₃ : Finset (Site C.size)} {W c₃ U : Config N C.size}
      {VΛ : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales} {θ : Site C.size → ℝ}
      {u₀ k₃ v : Site C.size → GLN} {𝔞 : Form1 N C.size} {t δ : ℝ},
      1 ≤ 𝔟.eMc → 1 ≤ P.oldOrder n → P.oldOrder n < n → Y.Nonempty →
      Cubes.IsUnionOfComponents 𝒳 Y →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y) ⊆ Y₃ →
      h𝒳.IsSecondFrame 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t δ → 0 ≤ t → t ≤ c → 0 ≤ δ → δ ≤ c →
      ∀ {i : ℕ} {hi : i ≤ C.k},
      ∀ b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi,
        b ∈ C.bondsWithin i hi
          (((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P 𝒳 2) ∩ ℓ.linkSupport) →
      ∀ E, E = ℓ.secondExponent P 𝒳 (ℓ.secondTransform P 𝒳 u₀ k₃ v) V₀ U
        (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) i b.1 b.2 →
      E ∈ G.lieC ∧ (b ∉ (h𝒳.chainOldSeq hL).layerBonds i hi → E = 0) ∧
        (i < n → ‖E‖ ≤ K * t * (C.spacing i / C.spacing n)) ∧ (i = n → ‖E‖ ≤ K * δ) ∧
        (b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi → ℓ.pairCutData P 𝒳 V₀ U i b.1 b.2 =
          ℓ.secondTransform P 𝒳 u₀ k₃ v ((C.cells i hi).centre b.2) *
            (expU (Complex.I • E) * C.complexAverage i hi
              (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2) *
            (ℓ.secondTransform P 𝒳 u₀ k₃ v ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹) := by
  obtain ⟨c₁, hc₁, hrow⟩ := exists_bondRows_mem_lieC G
  obtain ⟨c₂, hc₂, K₁, hK₁, hav⟩ := Scales.exists_complexAverages_near_one G L
  refine ⟨min (c₁ / 8) (min c₂ (min (1 / (4 * K₁)) (c₁ / (2 * K₁)))), by positivity,
    16 * K₁, by linarith, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t δ he h1 hn hYc hY hY₃ F ht htc hδ
    hδc i hi b hb hbYW E hE
  simp only [le_min_iff] at htc hδc
  obtain ⟨-, ht₂, ht₃, ht₄⟩ := htc
  obtain ⟨hδ₁, -, hδ₃, -⟩ := hδc
  rw [le_div_iff₀ (by positivity)] at ht₃ ht₄ hδ₃
  have hK₀ : 0 < K₁ := by linarith
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have ha : 0 ≤ C.spacing i / C.spacing n := (div_pos (C.spacing_pos i) (C.spacing_pos n)).le
  have ha' : C.spacing i / C.spacing n ≤ 1 :=
    (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin)
  have hbYW' := And.intro (mem_inter.1 (Scales.mem_bondsWithin.1 hbYW).1).1
    (mem_inter.1 (Scales.mem_bondsWithin.1 hbYW).2).1
  have hbT : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) :=
    Scales.bondsWithin_mono (inter_subset_inter sdiff_subset subset_union_left) hbYW
  have hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y) := Scales.mem_bondsWithin.2
    ⟨(mem_sdiff.1 hbYW'.1).1, (mem_sdiff.1 hbYW'.2).1⟩
  have hbO : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳) := Scales.mem_bondsWithin.2
    ⟨mem_compl.2 (mem_sdiff.1 hbYW'.1).2, mem_compl.2 (mem_sdiff.1 hbYW'.2).2⟩
  have hbY' := Scales.mem_bondsWithin.1 hbY
  by_cases hbZ : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P 𝒳)
  swap
  · -- the bonds with no end in `𝒵''`
    rw [secondExponent_of_notMem hbZ] at hE
    subst hE
    refine ⟨(G.lieCSubmodule hG).zero_mem, fun _ ↦ rfl, fun _ ↦ ?_, fun _ ↦ ?_, fun hbD ↦ ?_⟩
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity
    · have hbZ' := mt Scales.mem_bondsMeeting.2 hbZ
      push Not at hbZ'
      rw [F.pairCutData_eq hY₃ hbD hbO hbT (.inr hbZ), secondTransform, secondTransform,
        ite_eq_right hbZ'.1, ite_eq_right hbZ'.2, smul_zero, expU_zero, one_mul,
        F.complexAverage_expMul_innerForm hin fun h ↦ hbZ'.1 (Scales.mem_bondsWithin.1 h).1]
  -- the box of the bond
  obtain ⟨X, hX, hbX, hcells⟩ := h𝒳.exists_bondCells_subset_treatedBox hin hbZ
  have hbX' := Scales.mem_bondsWithin.1 hbX
  have hXY : X ⊆ Y := hY.subset_of_mem_unionSites hX
    ((h𝒳 X hX).treatedBox_subset_unionSites hbX'.1) hbY'.1
  have hv := (F.isFirstConfigInBox X hX hXY).gauge_mem
  have hbD := mem_layerBonds_chainOuterSeq_of_mem_bondsMeeting h1 hn hYc hY hin hb hbY hbZ
  -- it suffices to know the rows
  have key {η : ℝ} (hη : η ≤ c₁) (hmem : (ℓ.pairCutData P 𝒳 V₀ U).transform
        (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i b.1 b.2 * (C.complexAverage i hi
          (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2)⁻¹ ∈ G.complexified ⊔ G.carrier)
      (hle : ‖(((ℓ.pairCutData P 𝒳 V₀ U).transform
        (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i b.1 b.2 * (C.complexAverage i hi
          (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ η) :
      E ∈ G.lieC ∧ ‖E‖ ≤ 2 * η ∧ ℓ.pairCutData P 𝒳 V₀ U i b.1 b.2 =
          ℓ.secondTransform P 𝒳 u₀ k₃ v ((C.cells i hi).centre b.2) *
            (expU (Complex.I • E) * C.complexAverage i hi
              (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2) *
            (ℓ.secondTransform P 𝒳 u₀ k₃ v ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
    rw [secondExponent_of_mem hbZ] at hE
    rw [← Scales.complexAverages_of_le _ hi] at hmem hle
    obtain ⟨h₁, h₂, h₃⟩ := hrow (V := (ℓ.pairCutData P 𝒳 V₀ U).transform
      (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i) (V₀ := C.complexAverages
        (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) i) (b := b) hmem hle hη
    refine ⟨hE ▸ h₁, hE ▸ h₂, ?_⟩
    rw [← Scales.complexAverages_of_le _ hi, hE, h₃, ComplexData.transform, dite_eq_left hi]
    group
  -- the averages of `e^{ia₀𝔟}` for a multiple `𝔟` of `𝔞`
  have hcU : (C.cells i hi).IsUnion (C.bondCells hi b) := C.isUnion_bondCells hi b
  have hMnear {w : Site C.size → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) :
      C.complexAverage i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
          fun μ x ↦ (w x : ℂ) • 𝔞 μ x)) b.1 b.2 ∈ G.complexified ∧
        ‖((C.complexAverage i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
          fun μ x ↦ (w x : ℂ) • 𝔞 μ x)) b.1 b.2 : GLN) : Mat) - 1‖ ≤
            K₁ * (t * (C.spacing i / C.spacing n)) := by
    have h := hav (S := C.toScales) hCL hmT hcU (U := moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
        fun μ x ↦ (w x : ℂ) • 𝔞 μ x)) (P := 1) (𝔞 := fun μ x ↦ (w x : ℂ) • 𝔞 μ x) (p := 0)
      (t := t * (C.spacing i / C.spacing n)) hc₂.le (by positivity)
      ((mul_le_of_le_one_right ht ha').trans ht₂) (fun x _ ↦ ⟨G.complexified.one_mem, by simp⟩)
      (fun d hd ↦ ?_) (fun d _ ↦ by simp [Config.gauge]) le_rfl (hi := hi) (b := b)
      (Scales.mem_bondsWithin.2
        ⟨C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b⟩)
    · rwa [zero_add, Scales.complexAverages_of_le _ hi] at h
    · obtain ⟨h₁, h₂⟩ := F.form_le hX hXY (bondsIn_mono hcells hd)
      refine ⟨(G.lieCSubmodule hG).smul_mem _ h₁, ?_⟩
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw _).1]
      have h₃ : C.spacing i = C.spacing i / C.spacing n * C.spacing n :=
        (div_mul_cancel₀ _ (C.spacing_pos n).ne').symm
      calc C.spacing i * (w d.2 * ‖𝔞 d.1 d.2‖) ≤ C.spacing i * (1 * ‖𝔞 d.1 d.2‖) := by
            gcongr
            exacts [(C.spacing_pos i).le, (hw _).2]
        _ = C.spacing i / C.spacing n * (C.spacing n * ‖𝔞 d.1 d.2‖) := by
            rw [one_mul, ← mul_assoc, ← h₃]
        _ ≤ C.spacing i / C.spacing n * t := by gcongr
        _ = _ := mul_comm _ _
  have hmemG {x : GLN} (hx : x ∈ G.carrier) : x ∈ G.complexified ⊔ G.carrier :=
    Subgroup.mem_sup_right hx
  have hunit {g : GLN} (hg : g ∈ G.carrier) (x : GLN) :
      ‖((g⁻¹ * x * g : GLN) : Mat) - 1‖ = ‖(x : Mat) - 1‖ := by
    have := LatticePaths.norm_conj_sub_one' (g := g⁻¹) (h := x) (G.unitary _ (inv_mem hg))
    rwa [inv_inv] at this
  rcases hin.lt_or_eq with hlt | rfl
  · -- the bonds of the layers `i < n` with an end in `𝒵''`
    obtain ⟨hbZ', hbc⟩ := mem_bondsWithin_chainReducedRegion_of_lt hlt hbD hbO hbZ
    have hbZ'' := Scales.mem_bondsWithin.1 hbZ'
    have hθ (x) : 1 - θ x ∈ Set.Icc (0 : ℝ) 1 := by
      have := F.isHoleCutoff.mem_Icc x
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    obtain ⟨hM₁, hM₂⟩ := hMnear hθ
    have hlay : (ℓ.pairCutData P 𝒳 V₀ U).transform
        (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i b.1 b.2 * (C.complexAverage i hi
          (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2)⁻¹ =
        (v ((C.cells i hi).centre b.2))⁻¹ * (C.complexAverage i hi
          (moveC 1 (((C.spacing 0 : ℝ) : ℂ) • fun μ x ↦ ((1 - θ x : ℝ) : ℂ) • 𝔞 μ x)) b.1 b.2)⁻¹ *
          v ((C.cells i hi).centre b.2) := by
      rw [ComplexData.transform, dite_eq_left hi, pairCutData_of_mem_chainCutTrivialBonds hbc,
        F.complexAverage_expMul_innerForm_of_subset hX hXY hcells, secondTransform, secondTransform,
        ite_eq_left hbZ''.1, ite_eq_left hbZ''.2]
      group
    have hsmall : K₁ * (t * (C.spacing i / C.spacing n)) ≤ K₁ * t :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht ha') hK₀.le
    obtain ⟨g₁, g₂, g₃⟩ := key (η := 2 * (K₁ * (t * (C.spacing i / C.spacing n)))) (by nlinarith)
      (hlay ▸ mul_mem (mul_mem (inv_mem (hmemG (hv _ hbX'.1)))
        (inv_mem (Subgroup.mem_sup_left hM₁)))
        (hmemG (hv _ hbX'.1)))
      (by
        rw [hlay, hunit (hv _ hbX'.1)]
        exact Units.norm_inv_sub_one_le_two_mul _ hM₂ (by nlinarith))
    refine ⟨g₁, fun hbo ↦ ?_, fun _ ↦ g₂.trans ?_, fun h ↦ absurd h hlt.ne, fun _ ↦ g₃⟩
    · -- next to `𝒲₂` the cut-off is one
      obtain ⟨hih, hnear⟩ := (exists_end_or_mem_bondsWithin_secondSetting h1 hn hYc hY hb hbY
        hbo).resolve_left fun h ↦ h.1 hbD
      have h6 := CubeSystem.bondCells_subset_siteNbhd_six hL he hih.le hnear
      have hM : C.complexAverage i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
          fun μ x ↦ ((1 - θ x : ℝ) : ℂ) • 𝔞 μ x)) b.1 b.2 = 1 := by
        rw [Scales.complexAverage_congr (U' := 1) fun d hd ↦ ?_, Scales.complexAverage_one]
        · rfl
        · rw [moveC_one_smul_apply, F.isHoleCutoff.eq_one _ (h6 (mem_bondsIn.1 hd).1)]
          simp
      rw [hM, inv_one, mul_one, inv_mul_cancel, mul_inv_eq_one] at hlay
      rw [hE, secondExponent_of_mem hbZ]
      refine bondRows_eq_of_eq_expU_mul (by simpa using Real.log_pos one_lt_two) ?_
      rw [smul_zero, expU_zero, one_mul, hlay, Scales.complexAverages_of_le _ hi]
    · have : 0 ≤ t * (C.spacing i / C.spacing n) := by positivity
      nlinarith
  · -- the bonds of the layer `n` with an end in `𝒵''`: only one end lies there
    have hbn := notMem_bondsWithin_chainReducedRegion_self hbD
    have hcut := F.pairCutData_eq hY₃ hbD hbO hbT (.inl rfl)
    have hinner := F.complexAverage_expMul_innerForm le_rfl hbn
    obtain ⟨hQ₁, hQ₂⟩ := (F.isFirstConfigInBox X hX hXY).close b.2 (mem_pointsIn.2 hbX'.1)
    obtain ⟨hR₁, hR₂⟩ :=
      (F.isFirstConfigInBox X hX hXY).close (b.2 + unit _ b.1) (mem_pointsIn.2 hbX'.2)
    suffices h : (ℓ.pairCutData P 𝒳 V₀ U).transform
        (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i b.1 b.2 * (C.complexAverage i hi
          (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2)⁻¹ ∈ G.complexified ⊔ G.carrier ∧
        ‖(((ℓ.pairCutData P 𝒳 V₀ U).transform
          (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i b.1 b.2 * (C.complexAverage i hi
            (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ 8 * δ by
      obtain ⟨g₁, g₂, g₃⟩ := key (η := 8 * δ) (by linarith) h.1 h.2
      refine ⟨g₁, fun hbo ↦ ?_, fun h ↦ absurd h (lt_irrefl _), fun _ ↦ g₂.trans ?_, fun _ ↦ g₃⟩
      · obtain ⟨hih, -⟩ := (exists_end_or_mem_bondsWithin_secondSetting h1 hn hYc hY hb hbY
          hbo).resolve_left fun h ↦ h.1 hbD
        omega
      · nlinarith
    have hends := mt Scales.mem_bondsWithin.2 hbn
    rcases Scales.mem_bondsMeeting.1 hbZ with hz | hz
    · have hz' := fun h ↦ hends ⟨hz, h⟩
      have hlay : (ℓ.pairCutData P 𝒳 V₀ U).transform
          (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i b.1 b.2 * (C.complexAverage i hi
            (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2)⁻¹ =
          (v ((C.cells i hi).centre b.2))⁻¹ * (u₀ ((C.cells i hi).centre b.2) *
            k₃ ((C.cells i hi).centre b.2) * (v ((C.cells i hi).centre b.2))⁻¹) *
            v ((C.cells i hi).centre b.2) := by
        rw [ComplexData.transform, dite_eq_left hi, hcut, hinner, secondTransform, secondTransform,
          ite_eq_left hz, ite_eq_right hz']
        group
      rw [hlay, hunit (hv _ hbX'.1)]
      exact ⟨mul_mem (mul_mem (inv_mem (hmemG (hv _ hbX'.1))) hQ₁) (hmemG (hv _ hbX'.1)),
        hQ₂.trans (by linarith)⟩
    · have hz' := fun h ↦ hends ⟨h, hz⟩
      obtain ⟨hM₁, hM₂⟩ := hMnear (w := fun _ ↦ 1) fun _ ↦ by simp
      rw [div_self (C.spacing_pos i).ne', mul_one] at hM₂
      have hW := Scales.complexAverage_eq_of_gauge_eq (hn := hi) (b := b) (W := W) (v := v)
        (F := moveC 1 (((C.spacing 0 : ℝ) : ℂ) • fun μ x ↦ ((1 : ℝ) : ℂ) • 𝔞 μ x)) fun d hd ↦ by
          rw [F.gauge_eq hX hXY d (bondsIn_mono hcells hd)]
          simp
      set M := C.complexAverage i hi (moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
        fun μ x ↦ ((1 : ℝ) : ℂ) • 𝔞 μ x)) b.1 b.2
      have hlay : (ℓ.pairCutData P 𝒳 V₀ U).transform
          (fun x ↦ (ℓ.secondTransform P 𝒳 u₀ k₃ v x)⁻¹) i b.1 b.2 * (C.complexAverage i hi
            (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2)⁻¹ =
          (v ((C.cells i hi).centre b.2))⁻¹ * (M * (u₀ ((C.cells i hi).centre (b.2 + unit _ b.1)) *
            k₃ ((C.cells i hi).centre (b.2 + unit _ b.1)) *
              (v ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹)⁻¹ * M⁻¹) *
            v ((C.cells i hi).centre b.2) := by
        rw [ComplexData.transform, dite_eq_left hi, hcut, hinner, secondTransform, secondTransform,
          ite_eq_right hz', ite_eq_left hz, hW]
        group
      rw [hlay, hunit (hv _ hbX'.1)]
      have hM₁' := Subgroup.mem_sup_left (T := G.carrier) hM₁
      refine ⟨mul_mem (mul_mem (inv_mem (hmemG (hv _ hbX'.1)))
        (mul_mem (mul_mem hM₁' (inv_mem hR₁)) (inv_mem hM₁'))) (hmemG (hv _ hbX'.1)), ?_⟩
      have h₁ := Units.norm_inv_sub_one_le_two_mul _ hR₂ (by nlinarith)
      have h₂ := Units.norm_mul_norm_inv_le_two (by simp) M (hM₂.trans (by linarith))
      exact (Units.norm_conj_sub_one_le M h₂ h₁).trans (by linarith)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data of the second configuration are those of a link** (Core, the proof of
`prop:second-configuration`, "The form of the data"): `𝖣₂ = h𝖥h⁻¹` at a bond of a layer of the
localised sequence in `(Y₂ ∖ 𝒲₂) ∩ W'`, `𝖥` the data `eq:link-data` of `Label.secondLinkArgument`, if this
holds for `𝖵^c[𝐔]` at the inner bonds (`exists_secondExponent`) and, at the outer ones, the gauged
move of the old sequence is covariant under `k₃` on the blocks of the bond
(`lem:gauged-covariance`). -/
theorem linkData_eq_transform {B : FlowBase N C.toScales} {y₃ H₂ : Form1 N C.size}
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hYc : Y.Nonempty)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hW : W = expMul (C.spacing 0 : ℂ) y₃ B.config)
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbYW : b ∈ C.bondsWithin i hi
      (((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P 𝒳 2) ∩ ℓ.linkSupport))
    (hinner : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi → ℓ.pairCutData P 𝒳 V₀ U i b.1 b.2 =
      ℓ.secondTransform P 𝒳 u₀ k₃ v ((C.cells i hi).centre b.2) *
        (expU (Complex.I • ℓ.secondExponent P 𝒳 (ℓ.secondTransform P 𝒳 u₀ k₃ v) V₀ U
          (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) i b.1 b.2) * C.complexAverage i hi
            (expMul (C.spacing 0 : ℂ) (innerForm θ v 𝔞) W) b.1 b.2) *
        (ℓ.secondTransform P 𝒳 u₀ k₃ v ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹)
    (houter : b ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n
        ((C.pi n ℓ.ord_le).unionSites Y) i hi →
      EqOnBondsIn (C.bondCells hi b) ((h𝒳.chainOldSeq hL).gaugedMove H₂ c₃)
        (((h𝒳.chainOldSeq hL).gaugedMove (AdF1 (fun x ↦ (k₃ x)⁻¹) H₂) W).gauge k₃)) :
    outerSeq[h𝒳, hL, 𝔟].linkData (ℓ.pairCutData P 𝒳 V₀ U) H₂ c₃ i b.1 b.2 =
      ((h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).linkData n
        ((C.pi n ℓ.ord_le).unionSites Y)
          (ℓ.secondLinkArgument P 𝒳 B y₃ H₂ 𝔞 θ u₀ k₃ v V₀ U)).transform
            (ℓ.secondTransform P 𝒳 u₀ k₃ v) i b.1 b.2 := by
  subst hW
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hbYW' := And.intro (mem_inter.1 (Scales.mem_bondsWithin.1 hbYW).1).1
    (mem_inter.1 (Scales.mem_bondsWithin.1 hbYW).2).1
  have hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y) := Scales.mem_bondsWithin.2
    ⟨(mem_sdiff.1 hbYW'.1).1, (mem_sdiff.1 hbYW'.2).1⟩
  have hiff := mem_boundaryBonds_secondSetting h1 hn hYc hY hb hbY
  rw [ComplexData.transform, dite_eq_left hi, LocalisedSetting.linkData]
  by_cases hbD : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi
  · rw [DomainSeq.linkData_of_mem hi hbD, ComplexData.piecewise_apply_of_notMem hi
      fun h ↦ hiff.1 h hbD, hinner hbD, ← Scales.complexAverages_of_le _ hi]
    rfl
  · have hbB := hiff.2 hbD
    have hends := mt Scales.mem_bondsMeeting.2
      (notMem_bondsMeeting_treatedBoxRegion_of_mem_boundaryBonds hY hin hbB hbY)
    push Not at hends
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hh {x : Site C.size} (hx : x ∉ ℓ.treatedBoxRegion P 𝒳)
        (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) : ℓ.secondTransform P 𝒳 u₀ k₃ v x = k₃ x := by
      rw [secondTransform, ite_eq_right fun h ↦ hx
        (h𝒳.chainReducedRegion_subset_treatedBoxRegion h), F.frame_eq_one x hxY hx, one_mul]
    rw [DomainSeq.linkData_of_notMem hi hbD, ComplexData.piecewise_apply_of_mem hi hbB,
      hh hends.1 hbY'.1, hh hends.2 hbY'.2, Scales.complexAverages_of_le _ hi,
      Scales.complexAverage_congr fun d hd ↦
        (DomainSeq.gaugedMove_congr_seq H₂ c₃
          (fun x hx ↦ sc_chainOuterSeq_eq_of_mem_boundaryBonds hY hin hbB hbY hx) d hd).trans
            (houter hbB d hd), Scales.complexAverage_gauge]
    rfl

end IsSecondFrame

end AreSmallOld

end Label

end CoreLean.WilsonLoop
