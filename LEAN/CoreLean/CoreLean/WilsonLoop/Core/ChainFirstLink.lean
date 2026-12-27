module

public import CoreLean.WilsonLoop.Core.BoxPairTransform
public import CoreLean.WilsonLoop.Core.ChainFirstRowsNear
public import CoreLean.WilsonLoop.Core.ChainFirstSetting
public import CoreLean.WilsonLoop.Core.ChainPairDomains

/-!
# The data of the first configuration are those of a link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:first-configuration`: the data
`𝖣₃` of the first configuration of the chain have the form `eq:link-data` of `lem:chain-link`, with
the transformation `hd⁻¹` in the boxes, continued by `1`, the form `𝒜° = 0`, and the function `E°`
with `F^d(c) = e^{iE°(c)}M^n(𝐔)(c)` on the bonds with an end in a box; and the regular data of its
centre are `h₀𝖥^rh₀⁻¹`, with data `𝖥^r` near the averages of the reference field.

## Main definitions

* `Label.glueTransform`: transformations of the components of `𝒳` as one function on the sites.
* `Label.boxTransform`: `hd⁻¹` in the boxes, continued by `1`.
* `Label.firstExponent`: the function `E°`.
* `Label.firstLinkArgument`: the data of the first configuration for `lem:chain-link`.

## Main statements

* `Label.AreSmallOld.transform_glueTransform`: the transform of data on the bonds of the localised
  sequence, bond by bond.
* `Label.AreSmallOld.linkData_eq_transform`: the data `𝖣₃` as the data of a link.
* `Label.AreSmallOld.isLinkCentre_firstLink`: the centre of the first configuration as the centre of
  a link.

## References

* Core, `prop:first-configuration` (the proof), `eq:link-data`, `def:box-pair`(i),
  `def:chain-pair`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### Transformations of the components as one function -/

section Glue

variable (𝒳) in
open Classical in
/-- **Transformations of the components as one function on the sites**: `T X` at the point of
`T^{(n)}` whose cell contains the site, for the sites of a component `X` of `𝒳`, and `1` elsewhere.
For small and old components a site lies in one of them at most
(`AreSmallOld.glueTransform_of_mem`). -/
def glueTransform (T : Finset (C.pi n ℓ.ord_le).Idx → Site (C.cellNum n) → GLN)
    (x : Site C.size) : GLN :=
  if h : ∃ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X then
    T h.choose ((C.cells n ℓ.ord_le).cubeOf x) else 1

variable {T : Finset (C.pi n ℓ.ord_le).Idx → Site (C.cellNum n) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

theorem AreSmallOld.glueTransform_of_mem (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    ℓ.glueTransform 𝒳 T x = T X ((C.cells n ℓ.ord_le).cubeOf x) := by
  have h : ∃ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X := ⟨X, hX, hx⟩
  have e : h.choose = X := by_contra fun hne ↦ disjoint_left.1
    ((h𝒳 _ h.choose_spec.1).disjoint_unionSites (h𝒳 X hX) hne) h.choose_spec.2 hx
  rw [glueTransform, dite_eq_left h, e]

/-- Off the components the function is `1`. -/
theorem glueTransform_of_notMem {x : Site C.size}
    (hx : ∀ X ∈ 𝒳, x ∉ (C.pi n ℓ.ord_le).unionSites X) : ℓ.glueTransform 𝒳 T x = 1 :=
  dite_eq_right fun ⟨X, hX, hxX⟩ ↦ hx X hX hxX

/-- The function has a property at a site if `1` has it and the transformations of the components
have it. -/
theorem AreSmallOld.glueTransform_induction (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {p : GLN → Prop} (h1 : p 1) {x : Site C.size}
    (h : ∀ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X → p (T X ((C.cells n ℓ.ord_le).cubeOf x))) :
    p (ℓ.glueTransform 𝒳 T x) := by
  by_cases hx : ∃ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X
  · obtain ⟨X, hX, hxX⟩ := hx
    exact h𝒳.glueTransform_of_mem hX hxX ▸ h X hX hxX
  · push Not at hx
    exact glueTransform_of_notMem hx ▸ h1

/-- The function is `1` at a site off the boxes, if the transformations of the components are `1`
off their boxes. -/
theorem AreSmallOld.glueTransform_of_notMem_box (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {x : Site C.size} (hT : ∀ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X →
      ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X), T X y = 1)
    (hx : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳) : ℓ.glueTransform 𝒳 T x = 1 :=
  h𝒳.glueTransform_induction (p := (· = 1)) rfl fun X hX hxX ↦ hT X hX hxX _ fun h ↦
    hx (mem_treatedBoxRegion.2 ⟨X, hX, by
      have hU : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) :=
        (h𝒳 X hX).isUnion_treatedBox.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_left _ _))
      have h' := hU _ (CubeGrid.mem_pointsIn.1 h)
      rw [CubeGrid.cubeOf_centre] at h'
      exact h' (CubeGrid.mem_sites.2 rfl)⟩)

omit T in
/-- A component which shares a site with the domain lies in it, if the domain contains the
components with which it shares a cube. -/
theorem subset_of_mem_unionSites {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) : X ⊆ Y :=
  hY X hX ⟨_, mem_inter.2 ⟨CubeGrid.mem_unionSites.1 hx, CubeGrid.mem_unionSites.1 hxY⟩⟩

/-- **The transform of data by the function** (Core, the proof of `prop:first-configuration`), at a
bond of a layer of the sequence localised to a domain `Y` which contains the components which it
meets: `T X` acts on the bonds with an end in the box of `X`, which are bonds of `T^{(n)}`, and on
the other bonds the data do not change. -/
theorem AreSmallOld.transform_glueTransform {G : GaugeGroup N}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (hT : ∀ X ∈ 𝒳, X ⊆ Y → ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn
      (ℓ.treatedBox P.toOperationParams X), T X y = 1) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y))
    {V F : ComplexData N C.toScales}
    (hin : ∀ X ∈ 𝒳, X ⊆ Y → ∀ c ∈ ℓ.treatedBoxBonds P X,
      c ∈ (h𝒳.chainNewSeq hL).layerBonds n ℓ.ord_le →
      V n c.1 c.2 = T X c.2 * F n c.1 c.2 * (T X (c.2 + unit _ c.1))⁻¹)
    (hout : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) →
      V i b.1 b.2 = F i b.1 b.2) :
    V i b.1 b.2 = F.transform (ℓ.glueTransform 𝒳 T) i b.1 b.2 := by
  rw [ComplexData.transform, dite_eq_left hi]
  have hiN := le_of_mem_layerBonds_newSeqOn hb
  by_cases hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  · obtain ⟨X, hX, hXY, hbX, hbW⟩ := h𝒳.exists_mem_bondsWithin hY hiN hbΛ
      (Scales.mem_bondsWithin.1 hbY).1
    obtain ⟨rfl, hbD⟩ := mem_layerBonds_of_mem_bondsMeeting_box hX hXY hb hbX
    have hbW := Scales.mem_bondsWithin.1 hbW
    rw [h𝒳.glueTransform_of_mem hX hbW.1, h𝒳.glueTransform_of_mem hX hbW.2]
    erw [CubeGrid.cubeOf_centre, CubeGrid.cubeOf_centre]
    exact hin X hX hXY b hbX hbD
  · have h := mt Scales.mem_bondsMeeting.2 hbΛ
    push Not at h
    have hbY := Scales.mem_bondsWithin.1 hbY
    have hT' {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) :
        ∀ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X → ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn
          (ℓ.treatedBox P.toOperationParams X), T X y = 1 := fun X hX hxX ↦
      hT X hX (subset_of_mem_unionSites (ℓ := ℓ) hY hX hxX hx)
    rw [h𝒳.glueTransform_of_notMem_box (hT' hbY.1) h.1,
      h𝒳.glueTransform_of_notMem_box (hT' hbY.2) h.2, one_mul, inv_one, mul_one]
    exact hout hbΛ

end Glue

/-! ### The data of the first configuration -/

section FirstLink

variable {G : GaugeGroup N} [CompactSpace G.carrier]

section Defs

variable (ℓ P 𝒳) (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
  (s : ℝ) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)

/-- **The transformation `hd⁻¹` in the boxes, continued by `1`** (Core,
`prop:first-configuration`), at the configuration `𝐔`.  The statement of the proposition has "the
transformation `h` of `def:box-pair`(i) in the boxes"; its proof uses `hd⁻¹ = e'h₀`, which takes the
representative `F^d` to `V^r_Λ[𝐔]`, and so do we. -/
def boxTransform (U : Config N C.size) : Site C.size → GLN :=
  ℓ.glueTransform 𝒳 fun X x ↦
    ℓ.boxPairTransformAt P X 𝔫 (R X) s (z X) (C.complexAverages U n) x

/-- **The function `E°` of the first configuration** (Core, `prop:first-configuration`):
`e^{iE°(c)} = 𝖥^Λ[𝐔](c)𝖵_𝐔(c)⁻¹`, which is `F^d(c)M^n(𝐔)(c)⁻¹` on the bonds with an end in a box;
it vanishes on the others (`firstExponent_of_notMem`). -/
def firstExponent (U : Config N C.size) : LayerValues Mat C.toScales := fun i μ y ↦
  bondRows (ℓ.matchedBoxData P 𝒳 𝔫 R s z U i) (C.complexAverages U i) (μ, y)

/-- **The data of the first configuration for `lem:chain-link`** (Core, `prop:first-configuration`):
the base with its form and its transformation, `𝔄`, `𝒜° = 0`, `𝐇₃`, and the function `E°` at
`𝐔 = e^{ia₀𝔄}W₀`. -/
def firstLinkArgument (B : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) :
    LinkArgument N C.toScales where
  toFlowBase := B
  fluctuation := 𝔄
  inner := 0
  outer := H₃
  exponent := ℓ.firstExponent P 𝒳 𝔫 R s z (expMul (C.spacing 0 : ℂ) 𝔄 B.config)

end Defs

variable {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- `E°` vanishes on the bonds with no end in a box. -/
theorem firstExponent_of_notMem {U : Config N C.size} {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    ℓ.firstExponent P 𝒳 𝔫 R s z U i b.1 b.2 = 0 :=
  bondRows_eq_of_eq_expU_mul (by simpa using Real.log_pos one_lt_two) (by
    rw [matchedBoxData_apply_of_notMem hb, smul_zero, expU_zero, one_mul])

/-- `E° = E` at a bond on which `𝖥^Λ[𝐔] = e^{iE}𝖵_𝐔` with `‖E‖ < log 2`. -/
theorem firstExponent_eq {U : Config N C.size} {i : ℕ} {b : Fin 4 × Site (C.cellNum i)} {E : Mat}
    (hE : ‖E‖ < Real.log 2) (h : ℓ.matchedBoxData P 𝒳 𝔫 R s z U i b.1 b.2 =
      expU (Complex.I • E) * C.complexAverages U i b.1 b.2) :
    ℓ.firstExponent P 𝒳 𝔫 R s z U i b.1 b.2 = E :=
  bondRows_eq_of_eq_expU_mul hE h

/-- **The data `𝖣₃` of the first configuration are the data of a link** (Core, the proof of
`prop:first-configuration`: "We verify the form `eq:link-data`"), transformed by `hd⁻¹`: let the
fields `V^r_Λ[𝐔]` of the pair be the backgrounds of the boxes on the bonds with an end in the box of
a component in the domain, and let `𝖥^Λ[𝐔]` be a move of the averages of `𝐔` by less than `log 2`
there. -/
theorem AreSmallOld.linkData_eq_transform (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {hL : 28 ≤ C.L} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {B : FlowBase N C.toScales}
    {𝔄 H₃ : Form1 N C.size} {VΛ : Config N (C.cellNum n)} {U : Config N C.size}
    (hU : U = expMul (C.spacing 0 : ℂ) 𝔄 B.config)
    (hVΛ : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, VΛ b.1 b.2 =
      ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (C.complexAverages U n) b.1 b.2)
    (hE : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, ∃ E : Mat, ‖E‖ < Real.log 2 ∧
      ℓ.matchedBoxData P 𝒳 𝔫 R s z U n b.1 b.2 =
        expU (Complex.I • E) * C.complexAverages U n b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y)) :
    (h𝒳.chainNewSeq hL).linkData (ℓ.pairBoxData P.toOperationParams 𝒳 VΛ U) H₃ U i b.1 b.2 =
      ((h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).linkData n
        ((C.pi n ℓ.ord_le).unionSites Y)
          (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)).transform
            (ℓ.boxTransform P 𝒳 𝔫 R s z U) i b.1 b.2 := by
  subst hU
  set U := expMul (C.spacing 0 : ℂ) 𝔄 B.config
  set J := ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃
  have hJ₀ : expMul (C.spacing 0 : ℂ) J.inner J.before = U :=
    expMul_zero_left _ U
  -- the data of the link on the inner bonds
  have hinner {j : ℕ} {hj : j ≤ C.k} {c : Fin 4 × Site (C.cellNum j)}
      (hcD : c ∈ (h𝒳.chainNewSeq hL).layerBonds j hj) :
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).linkData n
        ((C.pi n ℓ.ord_le).unionSites Y) J j c.1 c.2 =
          expU (Complex.I • ℓ.firstExponent P 𝒳 𝔫 R s z U j c.1 c.2) *
            C.complexAverages U j c.1 c.2 := by
    rw [LocalisedSetting.linkData, ComplexData.piecewise_apply_of_notMem hj
      fun h ↦ (mem_sdiff.1 (mem_inter.1 h).1).2 hcD, hJ₀]
    rfl
  refine AreSmallOld.transform_glueTransform hY
    (fun X hX _ y hy ↦ CubeTestParams.boxPairTransform_apply_of_notMem hy) hb hbY
      (fun X hX hXY c hc hcD ↦ ?_) fun hbΛ ↦ ?_
  · obtain ⟨E, hE₂, hEe⟩ := hE X hX hXY c hc
    have hc' : c ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 n ℓ.ord_le := mem_chainBoxBonds.2
      ⟨rfl, Scales.bondsMeeting_mono
        (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hc⟩
    rw [hinner hcD, firstExponent_eq hE₂ hEe, ← hEe, h𝒳.matchedBoxData_apply_of_mem hX hc,
      DomainSeq.linkData_of_mem _ hcD, pairBoxData, ComplexData.piecewise_apply_of_mem _ hc',
      ComplexData.ofLayer, Pi.mulSingle_eq_same, hVΛ X hX hXY c hc]
    exact congrFun₂ (CubeTestParams.boxPairTransform_smul (h𝒳 X hX).isFreeDataRegion).symm c.1 c.2
  · by_cases hbD : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi
    · rw [hinner hbD, firstExponent_of_notMem hbΛ, smul_zero, expU_zero, one_mul,
        DomainSeq.linkData_of_mem hi hbD]
      exact ComplexData.piecewise_apply_of_notMem hi fun h ↦ hbΛ (mem_chainBoxBonds.1 h).2
    · rw [LocalisedSetting.linkData, ComplexData.piecewise_apply_of_mem hi
        ((mem_boundaryBonds_firstSetting hb hbY).2 hbD),
        DomainSeq.linkData_of_notMem hi hbD, Scales.complexAverages_of_le _ hi]
      rfl

variable [NeZero N]

/-- **The regular data of the first configuration are those of a link** (Core, the proof of
`prop:first-configuration`): "They are of the form `h₀𝖥^rh₀⁻¹` with data `𝖥^r` which consists of the
averages of `U` except on the bonds of the boxes, where they are within `B₈M⁶ε` of them."  Here
`Y₀ X` is the field `F₀ = e^{iB(0)}V` of the box of `X` and `h₀ X` its transformation, both with
values in `G`, and the field `V^r_Λ[U]` of the centre is the transform. -/
theorem AreSmallOld.isLinkCentre_firstLink (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {ν : FlowNumbers} {ϑf : ℝ} (hϑf : 0 ≤ ϑf)
    {Z : ℓ.ChainCentre G}
    (hZ : (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).IsRegularCentre 𝔟.hr 𝔟.hG
      ((C.pi n ℓ.ord_le).unionSites Y) ν.a₀v ν.a₁v (h𝒳.firstLink 𝔟 hL Z))
    (hρ : ν.radius ≤ Z.radius) (hB₆ : Z.bound = ν.bound)
    {Y₀ : Finset (C.pi n ℓ.ord_le).Idx → GField G (C.cellNum n)}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hY₀ : ∀ X ∈ 𝒳, X ⊆ Y → G.IsMoveOn (ℓ.treatedBoxBonds P X)
      (fieldAverage C.toScales 𝔟.hr n ℓ.ord_le Z.base).toConfig ϑf (Y₀ X).toConfig)
    (hh₀ : ∀ X ∈ 𝒳, X ⊆ Y → ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn
      (ℓ.treatedBox P.toOperationParams X), h₀ X y = 1)
    (hZb : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X,
      Z.boxField.toConfig b.1 b.2 = (h₀ X • Y₀ X).toConfig b.1 b.2) :
    (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).IsLinkCentre 𝔟.hr 𝔟.hG ν ϑf
      (SupportField.restrict _ Z.base) (ℓ.glueTransform 𝒳 fun X y ↦ (h₀ X y : GLN))
        (h𝒳.firstLink 𝔟 hL Z) where
  toIsRegularCentre := hZ
  gauge_mem _ _ := h𝒳.glueTransform_induction (p := (· ∈ G.carrier)) (one_mem _)
    fun X _ _ ↦ (h₀ X _).2
  radius_le := hρ
  bound_eq := hB₆
  exists_data := by
    set F := ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages 𝔟.hr Z.base)
      (ℓ.glueBoxes P 𝒳 Y₀ (fieldAverage C.toScales 𝔟.hr n ℓ.ord_le Z.base))
    have hFin {X} (hX : X ∈ 𝒳) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.treatedBoxBonds P X) :
        F n b.1 b.2 = Y₀ X b.1 b.2 := by
      have hb' : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 n ℓ.ord_le := mem_chainBoxBonds.2
        ⟨rfl, Scales.bondsMeeting_mono
          (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hb⟩
      exact (Data.piecewise_apply_of_mem ℓ.ord_le hb').trans
        ((congrFun₂ (Data.ofLayer_same _ _) b.1 b.2).trans (h𝒳.glueBoxes_of_mem hX hb))
    have hFout {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
        (hb : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
        F i b.1 b.2 = Data.averages 𝔟.hr Z.base i b.1 b.2 :=
      Data.piecewise_apply_of_notMem hi fun h ↦ hb (mem_chainBoxBonds.1 h).2
    refine ⟨F, fun i hi b hb ↦ ?_, fun i hi b hb hbY ↦ ?_⟩
    · obtain ⟨hb, hbY⟩ := mem_inter.1 hb
      have hin := le_of_mem_layerBonds_newSeqOn hb
      have hbY' := Scales.mem_bondsWithin.1 hbY
      have hav : Data.averages 𝔟.hr ((SupportField.restrict
          (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1) i b.1 b.2 =
            Data.averages 𝔟.hr Z.base i b.1 b.2 := by
        have hU : (C.cells i hi).IsUnion ((C.pi n ℓ.ord_le).unionSites Y) :=
          (isUnion_cells_unionSites ℓ Y).of_dvd (Scales.grid_side_dvd _ _ hin)
        have hsub := (C.bondCells_subset hi hU hbY'.1 hbY'.2).trans
          ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
        rw [Data.averages_apply_of_le _ _ hi, Data.averages_apply_of_le _ _ hi]
        exact fieldAverage_apply_congr_of_bondCells _ _ hi b fun μ x hx hx' ↦
          SupportField.extend_of_mem 1 (SupportField.restrict _ Z.base)
            (mem_bondsIn.2 ⟨hsub hx, hsub hx'⟩)
      rw [Data.toComplex_apply, Data.toComplex_apply, hav]
      by_cases hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
      · obtain ⟨X, hX, hXY, hbX, -⟩ := h𝒳.exists_mem_bondsWithin hY hin hbΛ hbY'.1
        obtain ⟨rfl, -⟩ := mem_layerBonds_of_mem_bondsMeeting_box hX hXY hb hbX
        rw [hFin hX hbX, Data.averages_apply_of_le _ _ hi]
        exact hY₀ X hX hXY b hbX
      · rw [hFout hbΛ]
        exact ⟨0, (G.lieCSubmodule 𝔟.hG).zero_mem, by simpa using hϑf, by simp⟩
    · refine transform_glueTransform (T := fun X y ↦ (h₀ X y : GLN)) hY
        (fun X hX hXY y hy ↦ congrArg Subtype.val (hh₀ X hX hXY y hy)) hb hbY
          (fun X hX hXY c hc hcD ↦ ?_) fun hbΛ ↦ ?_
      · have hc' : c ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 n ℓ.ord_le := mem_chainBoxBonds.2
          ⟨rfl, Scales.bondsMeeting_mono
            (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hc⟩
        have hc₃ : (h𝒳.firstLink 𝔟 hL Z).data n c.1 c.2 = Z.boxField c.1 c.2 :=
          (Data.piecewise_apply_of_mem ℓ.ord_le hcD).trans
            ((Data.piecewise_apply_of_mem ℓ.ord_le hc').trans
              (congrFun₂ (Data.ofLayer_same _ _) c.1 c.2))
        rw [Data.toComplex_apply, Data.toComplex_apply, hFin hX hc, hc₃]
        exact hZb X hX hXY c hc
      · have hb₃ : (h𝒳.firstLink 𝔟 hL Z).data i b.1 b.2 = Data.averages 𝔟.hr Z.base i b.1 b.2 := by
          by_cases hbD : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi
          · exact (Data.piecewise_apply_of_mem hi hbD).trans
              (Data.piecewise_apply_of_notMem hi fun h ↦ hbΛ (mem_chainBoxBonds.1 h).2)
          · exact Data.piecewise_apply_of_notMem hi hbD
        rw [Data.toComplex_apply, Data.toComplex_apply, hFout hbΛ, hb₃]

end FirstLink

end Label

end CoreLean.WilsonLoop
