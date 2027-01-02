module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.ChainLink
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.ComponentInterior
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.PiecewiseFamily

/-!
# The chain at a pair

`def:chain-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) represents the members of
the chain (`def:chain-members`) on domains `Y₁ ⊂ Y₂ ⊂ Y₃` as functions of a configuration `𝐔` with
values in `GL_N(ℂ)` near a gauge field, of the fields of the term in the components, and of three
forms `𝐇₁, 𝐇₂, 𝐇₃`.  Three configurations are formed one after the other: `c₃` on `Y₃` with the new
sequence, `c₂` on `Y₂` with the outer part of the cut sequence, and `c₁` on `Y₁` with the sequence
of the label before the operation.  Each is a link (`DomainSeq.linkMinimiser`): the minimiser in the
axial gauge of the localised sequence, at the data at the pair on the inner bonds, and the averages
of the gauged move of the configuration before it on the outer ones.

## Main definitions

* `CoreLean.WilsonLoop.Label.pairBoxData`, `Label.pairCutData`: the data `𝖵^Λ[𝐔]` and `𝖵^c[𝐔]`.
* `CoreLean.WilsonLoop.Label.gluedLabelData`: the data `𝖵^{(0)}` on `Y₁`, from the data in the
  components, the field `F` and the averages; used for values in `G` and in `GL_N(ℂ)`.
* `CoreLean.WilsonLoop.Label.ChainCentre`: the values at the real part of the pair.
* `CoreLean.WilsonLoop.Label.AreSmallOld.firstConfig`, `.secondConfig`, `.thirdConfig`: the
  configurations `c₃`, `c₂`, `c₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsChainOf`: these are the restrictions of three
  gauge fields.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.firstConfig_centre`, `.secondConfig_centre`,
  `.thirdConfig_centre`: at the real part of the pair, at vanishing forms and at the fields of the
  centre, the three configurations are the minimal configurations of the regular data.
* `CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_mono`, with
  `Label.AreSmallOld.outerSeqOn_Ω_subset_newSeqOn_Ω`, `.labelSeqOn_Ω_subset_newSeqOn`: the sequences
  of the later links refine that of the first one.
* `CoreLean.WilsonLoop.Label.AreSmallOld.gluedLabelData_eq`: the data `𝖵^{(0)}` have a value at a
  bond if the parts of which they are formed have it.

## Implementation notes

* **The objects of the boxes** `V^r_Λ[𝐔]`, `V_0[𝐔]` (`def:box-pair`) and the data `𝖵^{(0)}_X[𝐔]` of
  the components (`def:label-data`, `IsSmallOld.pairLabelData`; the predicates `HasLabelData` of
  `Core/ChainLabelData.lean` say that they are these) are arguments, as `V^r_Λ` and `W₀`
  are for the members (`Label.chainBoxData`, `Label.chainCutData`).
* **The domains.**  The conditions of the Core on `Y₁, Y₂, Y₃` are not needed to form the
  configurations; they enter the statements on them.
* **The supports.**  The Core writes `Y₃`, `Y₂ ∩ 𝒴` (the part of `Y₂` in the outer region, on which
  the outer part of the cut sequence lives, `prop:chain-domains`) and `Y₁`.  The pair of a term is
  given on the support `W⁺` of its background only: off `W⁺` and off the components the data are
  the bare field and no background is formed (the remark after `def:label`), and the objects on a
  set `X` are those on `X ∩ W` (`def:label`).  So the configurations take a set `Wp` on which the
  pair is given (`W⁺`, `Label.supportPlus`, in the use), and are formed on `Y₃ ∩ (Wp ∪ 𝒵)`,
  `Y₂ ∩ (𝒴 ∩ Wp)` and `Y₁ ∩ Wp`.  The treated components `𝒵` (`Label.treatedRegion`) are in the
  support of the first configuration since the data of the boxes are given there.  For `Wp = univ`
  the supports are those of the text (`firstConfig_univ`, `secondConfig_univ`, `thirdConfig_univ`).

## References

* Core `def:chain-pair`(i), (iii)–(v), `def:chain-members`, `def:chain-sequences`, `def:label-data`,
  `def:localised-sequence`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The complex data whose datum of the layer `j` is `V` and whose other data are trivial, as
`Data.ofLayer`. -/
def ComplexData.ofLayer {S : Scales} (j : ℕ) (V : Config N (S.cellNum j)) : ComplexData N S :=
  Pi.mulSingle (M := fun j ↦ Config N (S.cellNum j)) j V

theorem Data.toComplex_ofLayer {S : Scales} {G : GaugeGroup N} (j : ℕ)
    (V : GField G (S.cellNum j)) :
    (Data.ofLayer j V).toComplex = ComplexData.ofLayer j V.toConfig :=
  funext fun i ↦ Pi.apply_mulSingle (M := fun j ↦ GField G (S.cellNum j))
    (N := fun j ↦ Config N (S.cellNum j)) (fun _ V ↦ V.toConfig) (fun _ ↦ rfl) j V i

/-- **The minimal sequence of a smaller set refines that of a larger one** (Core,
`def:minimal-sequence`). -/
theorem minimalSeq_Ω_mono {S : Scales} {eMc M₁ n : ℕ} {he : eMc ≤ S.mT} {hn : n ≤ S.k}
    {Y Y' : Finset (Site S.size)} (hY : Y ⊆ Y') (i : ℕ) :
    (minimalSeq S eMc M₁ Y he n hn).Ω i ⊆ (minimalSeq S eMc M₁ Y' he n hn).Ω i := by
  by_cases hi : i ≤ n
  · rw [minimalSeq_Ω_of_le hi, minimalSeq_Ω_of_le hi]
    exact minimalDomain_mono hY _
  · rw [minimalSeq_Ω, minimalΩ_of_lt (lt_of_not_ge hi)]
    exact empty_subset _

/-- **Localised sequences are monotone** (Core, `def:localised-sequence`), in the sequence and in
the set to which it is localised. -/
theorem DomainSeq.localisedSeq_Ω_mono {S : Scales} {e e' R R' eMc M₁ n : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {heMc : eMc ≤ S.mT}
    {hle : eMc ≤ e} {hle' : eMc ≤ e'} {hR : 27 ≤ R} {hR' : 27 ≤ R'} {hn : n ≤ S.k}
    {Y Y' : Finset (Site S.size)} (hD : ∀ i, D.Ω i ⊆ D'.Ω i) (hY : Y ⊆ Y') (i : ℕ) :
    (D.localisedSeq eMc M₁ Y heMc hle hR n hn).Ω i ⊆
      (D'.localisedSeq eMc M₁ Y' heMc hle' hR' n hn).Ω i :=
  inter_subset_inter (hD i) (minimalSeq_Ω_mono hY i)

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-! ### The data at a pair -/

/-- **The data `𝖵^Λ[𝐔]` at a pair** (Core, `def:chain-pair`(i)): `V^r_Λ[𝐔]` on the bonds of
`T^{(n)}` with an end in `Λ_𝒳`, and the averages of `𝐔` on the other bonds; `chainBoxData` with the
averages of `𝐔` in the place of the data `V''`. -/
def pairBoxData (VΛ : Config N (C.cellNum n)) (U : Config N C.size) : ComplexData N C.toScales :=
  ComplexData.piecewise (ℓ.chainBoxBonds P 𝒳) (ComplexData.ofLayer n VΛ) (C.complexAverages U)

/-- **The data `𝖵^c[𝐔]` at a pair** (Core, `def:chain-pair`(i)): `V_0[𝐔]` on the bonds of `T^{(n)}`
with an end in `Λ_𝒳`, `1` on the bonds of the scales below `n` with an end in `𝒵''` and no end in
`𝒲₁`, and the averages of `𝐔` on the other bonds; `chainCutData` with the averages of `𝐔` in the
place of the data `V''`. -/
def pairCutData (W₀ : ComplexData N C.toScales) (U : Config N C.size) : ComplexData N C.toScales :=
  ComplexData.piecewise (ℓ.chainBoxBonds P 𝒳) W₀
    (ComplexData.piecewise (ℓ.chainCutTrivialBonds P 𝒳) 1 (C.complexAverages U))

/-- The components of `𝒳` in the domain `Y₁`. -/
def componentsIn (Y₁ : Finset (Site C.size)) : Finset (Finset (C.pi n ℓ.ord_le).Idx) :=
  𝒳.filter fun X ↦ (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁

open Classical in
/-- **The data of the label on `Y₁`** (Core, `def:chain-pair`(i)), for values in any type: the field
`F` of the label on the bonds with an end in `W_h^{∼1}` for a component `X ⊂ Y₁` of `𝒳`; the data
`VX X` on the other bonds with both ends in `X^{∼-1}` (`componentInterior`, with the cubes of
`𝗋_n`); and the averages `A` on the other bonds. -/
def gluedLabelData {α : Type*} (Y₁ : Finset (Site C.size))
    (F : ∀ i, Fin 4 → Site (C.cellNum i) → α)
    (VX : Finset (C.pi n ℓ.ord_le).Idx → ∀ i, Fin 4 → Site (C.cellNum i) → α)
    (A : ∀ i, Fin 4 → Site (C.cellNum i) → α) (i : ℕ) (μ : Fin 4) (y : Site (C.cellNum i)) : α :=
  if ∃ hi, (μ, y) ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) then F i μ y
  else Function.piecewiseFamily
    (fun X b ↦ X ∈ ℓ.componentsIn 𝒳 Y₁ ∧ ∃ hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X))
    (fun X b ↦ VX X i b.1 b.2) (fun b ↦ A i b.1 b.2) (μ, y)

variable {ℓ P 𝒳}

theorem mem_componentsIn {Y₁ : Finset (Site C.size)} {X : Finset (C.pi n ℓ.ord_le).Idx} :
    X ∈ ℓ.componentsIn 𝒳 Y₁ ↔ X ∈ 𝒳 ∧ (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ :=
  mem_filter

section Glued

variable {α : Type*} {Y₁ : Finset (Site C.size)} {F A : ∀ i, Fin 4 → Site (C.cellNum i) → α}
  {VX : Finset (C.pi n ℓ.ord_le).Idx → ∀ i, Fin 4 → Site (C.cellNum i) → α} {i : ℕ} {hi : i ≤ C.k}
  {b : Fin 4 × Site (C.cellNum i)}

/-- On the bonds with an end in `W_h^{∼1}` the data of the label are the field `F`. -/
theorem gluedLabelData_of_mem_chainNbhd
    (h : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1)) :
    ℓ.gluedLabelData P 𝒳 Y₁ F VX A i b.1 b.2 = F i b.1 b.2 :=
  ite_eq_left ⟨hi, h⟩

/-- **In a component `X ⊂ Y₁` the data of the label are those of the component**, on the bonds with
both ends in `X^{∼-1}` and no end in `W_h^{∼1}`. -/
theorem AreSmallOld.gluedLabelData_of_mem_componentInterior (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.componentsIn 𝒳 Y₁)
    (hF : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1))
    (hb : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    ℓ.gluedLabelData P 𝒳 Y₁ F VX A i b.1 b.2 = VX X i b.1 b.2 := by
  rw [gluedLabelData, ite_eq_right fun h' ↦ hF h'.2]
  refine Function.piecewiseFamily_of_unique ⟨hX, hi, hb⟩ fun Y ⟨hY, _, hbY⟩ ↦
    by_contra fun hne ↦ ?_
  exact disjoint_left.1 ((h𝒳 _ (mem_componentsIn.1 hY).1).disjoint_unionSites
    (h𝒳 _ (mem_componentsIn.1 hX).1) hne)
    (componentInterior_subset _ (Scales.mem_bondsWithin.1 hbY).1)
    (componentInterior_subset _ (Scales.mem_bondsWithin.1 hb).1)

/-- Off the components the data of the label are the averages. -/
theorem gluedLabelData_of_notMem
    (hF : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1))
    (hb : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) :
    ℓ.gluedLabelData P 𝒳 Y₁ F VX A i b.1 b.2 = A i b.1 b.2 := by
  rw [gluedLabelData, ite_eq_right fun h' ↦ hF h'.2]
  exact Function.piecewiseFamily_of_forall_not fun X ⟨hX, _, h⟩ ↦ hb X hX h

/-- **The data of the label are `t` at a bond**, if the field of the label, the data of the
component and the averages are, each where the data of the label are given by it (Core,
`def:chain-pair`(i)). -/
theorem AreSmallOld.gluedLabelData_eq (h𝒳 : ℓ.AreSmallOld P 𝒳) {t : α}
    (h₁ : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) → F i b.1 b.2 = t)
    (h₂ : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
      VX X i b.1 b.2 = t)
    (h₃ : (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) →
      A i b.1 b.2 = t) : ℓ.gluedLabelData P 𝒳 Y₁ F VX A i b.1 b.2 = t := by
  by_cases hF : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1)
  · rw [gluedLabelData_of_mem_chainNbhd hF, h₁ hF]
  by_cases h : ∃ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
  · obtain ⟨X, hX, hb⟩ := h
    rw [h𝒳.gluedLabelData_of_mem_componentInterior hX hF hb, h₂ X hX hb]
  push Not at h
  rw [gluedLabelData_of_notMem hF h, h₃ h]

/-- The data of the label commute with a map of the values, such as the embedding of `G`. -/
theorem map_gluedLabelData {β : Type*} (f : α → β) (μ : Fin 4) (y : Site (C.cellNum i)) :
    f (ℓ.gluedLabelData P 𝒳 Y₁ F VX A i μ y) =
      ℓ.gluedLabelData P 𝒳 Y₁ (fun i μ y ↦ f (F i μ y)) (fun X i μ y ↦ f (VX X i μ y))
        (fun i μ y ↦ f (A i μ y)) i μ y := by
  unfold gluedLabelData
  split_ifs
  exacts [rfl, Function.map_piecewiseFamily f _ _ _ _]

/-- The data of the label at a bond read the averages at this bond only. -/
theorem gluedLabelData_congr {A' : ∀ i, Fin 4 → Site (C.cellNum i) → α}
    (h : A i b.1 b.2 = A' i b.1 b.2) :
    ℓ.gluedLabelData P 𝒳 Y₁ F VX A i b.1 b.2 = ℓ.gluedLabelData P 𝒳 Y₁ F VX A' i b.1 b.2 := by
  unfold gluedLabelData
  split_ifs
  exacts [rfl, Function.piecewiseFamily_congr (fun _ _ ↦ rfl) fun _ ↦ h]

end Glued

/-! ### The data at a pair at the centre -/

section Centre

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {U : GField G C.size} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **At a real pair `𝖵^Λ[𝐔]` is `𝖵^Λ`** (`chainBoxData`) for the averages of `U`, at a bond at
which these are the holomorphic averages. -/
theorem pairBoxData_toConfig_apply (VΛ : GField G (C.cellNum n))
    (h : C.complexAverage i hi U.toConfig b.1 b.2 =
      (fieldAverage C.toScales hr i hi U b.1 b.2 : GLN)) :
    ℓ.pairBoxData P 𝒳 VΛ.toConfig U.toConfig i b.1 b.2 =
      ℓ.chainBoxData P 𝒳 (Data.averages hr U) VΛ i b.1 b.2 := by
  rw [← Data.toComplex_apply, chainBoxData, Data.toComplex_piecewise, Data.toComplex_ofLayer]
  exact ComplexData.piecewise_apply_congr hi fun _ ↦ Scales.complexAverages_toConfig_apply h

/-- **At a real pair `𝖵^c[𝐔]` is `𝖵^c`** (`chainCutData`) for the averages of `U`, at a bond at
which these are the holomorphic averages. -/
theorem pairCutData_toConfig_apply (W₀ : Data G C.toScales)
    (h : C.complexAverage i hi U.toConfig b.1 b.2 =
      (fieldAverage C.toScales hr i hi U b.1 b.2 : GLN)) :
    ℓ.pairCutData P 𝒳 W₀.toComplex U.toConfig i b.1 b.2 =
      ℓ.chainCutData P 𝒳 (Data.averages hr U) W₀ i b.1 b.2 := by
  rw [← Data.toComplex_apply, chainCutData, Data.toComplex_piecewise, Data.toComplex_piecewise]
  exact ComplexData.piecewise_apply_congr hi fun _ ↦ ComplexData.piecewise_apply_congr hi fun _ ↦
    Scales.complexAverages_toConfig_apply h

end Centre

/-! ### The configurations of the chain -/

variable (ℓ) in
/-- **The arguments of the chain at a pair** (Core, `def:chain-pair`): the configuration `𝐔`, the
objects at it which the components give, and the three forms. -/
structure ChainArguments (N : ℕ) where
  /-- The configuration `𝐔` of the pair. -/
  config : Config N C.size
  /-- The fields `V^r_Λ[𝐔]` of the boxes, on the bonds with an end in `Λ_𝒳`. -/
  boxField : Config N (C.cellNum n)
  /-- The reference data `V_0[𝐔]` of the boxes. -/
  cutReference : ComplexData N C.toScales
  /-- The data `𝖵^{(0)}_X[𝐔]` of the label in the components. -/
  labelData : Finset (C.pi n ℓ.ord_le).Idx → ComplexData N C.toScales
  /-- The form `𝐇₁`. -/
  form₁ : Form1 N C.size
  /-- The form `𝐇₂`. -/
  form₂ : Form1 N C.size
  /-- The form `𝐇₃`. -/
  form₃ : Form1 N C.size

variable (ℓ) in
/-- **The centre of the chain at a pair** (Core, the last sentence of `def:chain-pair`): the gauge
field `U` of the pair, the objects at it which the components give, with values in `G`, the field
`F` of the label, continuations to the torus of the configurations `c₃, c₂, c₁` at the centre, and
the radius of the polydiscs and the bound of `thm:background-field`. -/
structure ChainCentre (G : GaugeGroup N) where
  /-- The gauge field `U`. -/
  base : GField G C.size
  /-- The fields `V^r_Λ[U]` of the boxes. -/
  boxField : GField G (C.cellNum n)
  /-- The reference data `V_0[U]` of the boxes. -/
  cutReference : Data G C.toScales
  /-- The data `𝖵^{(0)}_X[U]` of the label in the components. -/
  labelData : Finset (C.pi n ℓ.ord_le).Idx → Data G C.toScales
  /-- The field `F` of the label, on the bonds with an end in `W_h^{∼1}`. -/
  oldField : Data G C.toScales
  /-- The continuation of `c₃` at the centre. -/
  field₃ : GField G C.size
  /-- The continuation of `c₂` at the centre. -/
  field₂ : GField G C.size
  /-- The continuation of `c₁` at the centre. -/
  field₁ : GField G C.size
  /-- The radius of the polydiscs of `thm:background-field`(ii). -/
  radius : ℝ
  /-- The bound `B₆` of `thm:background-field`(ii). -/
  bound : ℝ

/-- The arguments of the chain at its centre: the values there, and vanishing forms. -/
def ChainCentre.arguments {G : GaugeGroup N} (Z : ℓ.ChainCentre G) : ℓ.ChainArguments N where
  config := Z.base.toConfig
  boxField := Z.boxField.toConfig
  cutReference := Z.cutReference.toComplex
  labelData X := (Z.labelData X).toComplex
  form₁ := 0
  form₂ := 0
  form₃ := 0

variable (P 𝒳) in
/-- **The data `𝖵^{(0)}[U]` of the label on `Y₁` at the centre** (Core, `def:chain-pair`(i)). -/
def ChainCentre.realLabelData {G : GaugeGroup N} [CompactSpace G.carrier] (Z : ℓ.ChainCentre G)
    {r : ℝ} (hr : G.IsLogRadius r) (Y₁ : Finset (Site C.size)) : Data G C.toScales :=
  ℓ.gluedLabelData P 𝒳 Y₁ Z.oldField Z.labelData (Data.averages hr Z.base)

variable (P 𝒳) in
/-- **The data `𝖵^{(0)}[𝐔]` of the label on `Y₁` at the pair** (Core, `def:chain-pair`(i)). -/
def ChainCentre.pairLabelData {G : GaugeGroup N} (Z : ℓ.ChainCentre G) (A : ℓ.ChainArguments N)
    (Y₁ : Finset (Site C.size)) : ComplexData N C.toScales :=
  ℓ.gluedLabelData P 𝒳 Y₁ Z.oldField.toComplex A.labelData (C.complexAverages A.config)

/-- **At a real pair `𝖵^{(0)}[𝐔]` is `𝖵^{(0)}[U]`**, at a bond at which the averages of `U` are the
holomorphic averages. -/
theorem ChainCentre.pairLabelData_arguments_apply {G : GaugeGroup N} [CompactSpace G.carrier]
    (Z : ℓ.ChainCentre G) {r : ℝ} {hr : G.IsLogRadius r} {Y₁ : Finset (Site C.size)} {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (h : C.complexAverage i hi Z.base.toConfig b.1 b.2 =
      (fieldAverage C.toScales hr i hi Z.base b.1 b.2 : GLN)) :
    Z.pairLabelData P 𝒳 Z.arguments Y₁ i b.1 b.2 = Z.realLabelData P 𝒳 hr Y₁ i b.1 b.2 := by
  refine Eq.trans ?_ (map_gluedLabelData (Subtype.val : G.carrier → GLN) b.1 b.2).symm
  exact gluedLabelData_congr (Scales.complexAverages_toConfig_apply h)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {G : GaugeGroup N} [CompactSpace G.carrier]
  (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (Y₁ Y₂ Y₃ : Finset (Site C.size))

/-- The new sequence localised to `Y₃` (Core, `def:chain-pair`(iii)). -/
def newSeqOn : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27 :=
  (h𝒳.chainNewSeq hL).localisedSeq 𝔟.eMc 𝔟.M₁ Y₃ 𝔟.heMc 𝔟.eMc_le_eM le_rfl n ℓ.ord_le

/-- The outer part of the cut sequence localised to `Y₂` (Core, `def:chain-pair`(iv)). -/
def outerSeqOn : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27 :=
  outerSeq[h𝒳, hL, 𝔟].localisedSeq 𝔟.eMc 𝔟.M₁ Y₂ 𝔟.heMc le_rfl
    le_rfl n ℓ.ord_le

end AreSmallOld

variable (ℓ) in
/-- The sequence of the label localised to `Y₁` (Core, `def:chain-pair`(v)). -/
def labelSeqOn {G : GaugeGroup N} (𝔟 : BoundaryParams C G) (Y₁ : Finset (Site C.size)) :
    DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27 :=
  ℓ.toDomainSeq.localisedSeq 𝔟.eMc 𝔟.M₁ Y₁ 𝔟.heMc 𝔟.eMc_le_eM le_rfl n ℓ.ord_le

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {G : GaugeGroup N} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y Y' : Finset (Site C.size)}

/-- **The domains of the second link lie in those of the first** (Core, the proof of
`prop:second-configuration`, the fourth fact): the outer part of the cut sequence on a domain
refines the new sequence on a larger one. -/
theorem outerSeqOn_Ω_subset_newSeqOn_Ω (hY : Y ⊆ Y') (i : ℕ) :
    (h𝒳.outerSeqOn 𝔟 hL Y).Ω i ⊆ (h𝒳.newSeqOn 𝔟 hL Y').Ω i :=
  DomainSeq.localisedSeq_Ω_mono (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le
    𝔟.eMc_add_two_le) hY i

/-- **The domains of the third link lie in those of the first**: the sequence of the label on a
domain refines the new sequence on a larger one. -/
theorem labelSeqOn_Ω_subset_newSeqOn (hY : Y ⊆ Y') (i : ℕ) :
    (ℓ.labelSeqOn 𝔟 Y).Ω i ⊆ (h𝒳.newSeqOn 𝔟 hL Y').Ω i :=
  DomainSeq.localisedSeq_Ω_mono (fun j ↦ (h𝒳.Ω_subset_chainOldΩ j).trans
    (chainOldΩ_subset_chainNewΩ j)) hY i

end AreSmallOld

variable (P 𝒳) in
/-- The centre of the third link: the regular data of `c₁`, those of the link at `c₂` and
`𝖵^{(0)}`. -/
def thirdLink {G : GaugeGroup N} [CompactSpace G.carrier] (𝔟 : BoundaryParams C G)
    (Y₁ : Finset (Site C.size)) (Z : ℓ.ChainCentre G) : MinimiserCentre G C.toScales where
  data := ℓ.toDomainSeq.realLinkData 𝔟.hr (Z.realLabelData P 𝒳 𝔟.hr Y₁) Z.field₂
  field := Z.field₁
  radius := Z.radius
  bound := Z.bound

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {G : GaugeGroup N} [CompactSpace G.carrier]
  (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (Wp Y₁ Y₂ Y₃ : Finset (Site C.size))
  (Z : ℓ.ChainCentre G) (A : ℓ.ChainArguments N)

/-- The centre of the first link: the regular data of `c₃`, those of the link at `U` and `𝖵^Λ`. -/
def firstLink : MinimiserCentre G C.toScales where
  data := (h𝒳.chainNewSeq hL).realLinkData 𝔟.hr
    (ℓ.chainBoxData P 𝒳 (Data.averages 𝔟.hr Z.base) Z.boxField) Z.base
  field := Z.field₃
  radius := Z.radius
  bound := Z.bound

/-- The centre of the second link: the regular data of `c₂`, those of the link at `c₃` and `𝖵^c`. -/
def secondLink : MinimiserCentre G C.toScales where
  data := outerSeq[h𝒳, hL, 𝔟].realLinkData 𝔟.hr
    (ℓ.chainCutData P 𝒳 (Data.averages 𝔟.hr Z.base) Z.cutReference) Z.field₃
  field := Z.field₂
  radius := Z.radius
  bound := Z.bound

variable [NeZero N]

/-- **The first configuration** `c₃ = U^{ax}_{Y₃}(𝖣₃)` of the chain at a pair (Core,
`def:chain-pair`(iii)): the link of the new sequence, with `𝖵^Λ[𝐔]` on the inner bonds and the
averages of the gauged move `𝒢(𝐇₃; 𝐔)` on the outer ones; on the support `Y₃ ∩ (W⁺ ∪ 𝒵)`, for the
set `Wp` of the pair (`W⁺` in the use). -/
def firstConfig : Config N C.size :=
  (h𝒳.chainNewSeq hL).linkMinimiser (h𝒳.newSeqOn 𝔟 hL Y₃) 𝔟.hG
    (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) (h𝒳.firstLink 𝔟 hL Z)
    (ℓ.pairBoxData P 𝒳 A.boxField A.config) A.form₃ A.config

/-- **The second configuration** `c₂ = U^{ax}_{Y₂}(𝖣₂)` of the chain at a pair (Core,
`def:chain-pair`(iv)): the link of the outer part of the cut sequence, on `Y₂ ∩ (𝒴 ∩ W⁺)`, with
`𝖵^c[𝐔]` on the inner bonds and the averages of the gauged move `𝒢(𝐇₂; c₃)` on the outer ones. -/
def secondConfig : Config N C.size :=
  outerSeq[h𝒳, hL, 𝔟].linkMinimiser (h𝒳.outerSeqOn 𝔟 hL Y₂) 𝔟.hG
    (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp)) (h𝒳.secondLink 𝔟 hL Z)
    (ℓ.pairCutData P 𝒳 A.cutReference A.config) A.form₂ (h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A)

/-- **The third configuration** `c₁ = U^{ax}_{Y₁}(𝖣₁)` of the chain at a pair (Core,
`def:chain-pair`(v)): the link of the sequence of the label, with `𝖵^{(0)}[𝐔]` on the inner bonds
and the averages of the gauged move `𝒢(𝐇₁; c₂)` on the outer ones; on the support `Y₁ ∩ W⁺`, as
the data of the label are regular on `W⁺` only (Core, the convention after
`def:successive-sequences`).  A treated component may leave `W⁺`; there `c₁` is the continuation of
the centre, the prescribed data of layer zero. -/
def thirdConfig : Config N C.size :=
  ℓ.toDomainSeq.linkMinimiser (ℓ.labelSeqOn 𝔟 Y₁) 𝔟.hG (Y₁ ∩ Wp)
    (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z)
    (Z.pairLabelData P 𝒳 A Y₁) A.form₁ (h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A)

/-- For a pair on the torus `c₃` is formed on `Y₃`, as the Core writes it. -/
theorem firstConfig_univ : h𝒳.firstConfig 𝔟 hL univ Y₃ Z A =
    (h𝒳.chainNewSeq hL).linkMinimiser (h𝒳.newSeqOn 𝔟 hL Y₃) 𝔟.hG Y₃ (h𝒳.firstLink 𝔟 hL Z)
      (ℓ.pairBoxData P 𝒳 A.boxField A.config) A.form₃ A.config := by
  simp [firstConfig]

/-- For a pair on the torus `c₂` is formed on `Y₂ ∩ 𝒴`, as the Core writes it. -/
theorem secondConfig_univ : h𝒳.secondConfig 𝔟 hL univ Y₂ Y₃ Z A =
    outerSeq[h𝒳, hL, 𝔟].linkMinimiser (h𝒳.outerSeqOn 𝔟 hL Y₂) 𝔟.hG
      (Y₂ ∩ ℓ.chainOuterRegion P 𝒳) (h𝒳.secondLink 𝔟 hL Z)
      (ℓ.pairCutData P 𝒳 A.cutReference A.config) A.form₂ (h𝒳.firstConfig 𝔟 hL univ Y₃ Z A) := by
  simp [secondConfig]

/-- For a pair on the torus `c₁` is formed on `Y₁`, as the Core writes it. -/
theorem thirdConfig_univ : h𝒳.thirdConfig 𝔟 hL univ Y₁ Y₂ Y₃ Z A =
    ℓ.toDomainSeq.linkMinimiser (ℓ.labelSeqOn 𝔟 Y₁) 𝔟.hG Y₁ (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z)
      (Z.pairLabelData P 𝒳 A Y₁) A.form₁ (h𝒳.secondConfig 𝔟 hL univ Y₂ Y₃ Z A) := by
  simp [thirdConfig]

/-- **The three configurations of the chain are the restrictions of gauge fields** `U₃`, `U₂`, `U₁`
to their domains (Core, the conclusion of `prop:chain-real`, for `U_{n,Λ}`, `U_1`, `U^{(0)}_n`).
The domains are `Y₃`, `Y₂ ∩ 𝒴` and `Y₁` of the Core, cut with the supports: `Y₃ ∩ (W⁺ ∪ 𝒵)`,
`Y₂ ∩ (𝒴 ∩ W⁺)` and `Y₁ ∩ W⁺`, for the set `Wp` (`W⁺`) of the pair.  In the use `U₂` is
`U_{1,2}` (`AreSmallOld.chainCutField`), whose restriction to `𝒴` is the `U_1` of the Core. -/
structure IsChainOf (U₃ U₂ U₁ : GField G C.size) : Prop where
  /-- `c₃` is the restriction of `U₃`. -/
  firstConfig_eq : EqOnBondsIn (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳))
    (h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A) U₃.toConfig
  /-- `c₂` is the restriction of `U₂`. -/
  secondConfig_eq : EqOnBondsIn (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp))
    (h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A) U₂.toConfig
  /-- `c₁` is `U₁` on the bonds in `Y₁`: the restriction of `U₁` on `Y₁ ∩ Wp`, and the continuation
  by the data of layer zero off `Wp`. -/
  thirdConfig_eq : EqOnBondsIn Y₁
    (h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A) U₁.toConfig

/-! ### The chain at its centre -/

/-- **The data of the centre are regular** (Core, the last sentence of `def:chain-pair`): on each of
the three domains the regular data and the continuation of its minimal configuration are a base of
the background field, and the averages of the gauge fields which the data read are the holomorphic
averages.  The supports are those of the configurations, for the set `Wp` of the pair; for
`Wp = univ` they are `Y₃`, `Y₂ ∩ 𝒴` and `Y₁`. -/
structure IsChainCentre : Prop where
  /-- The base of the first configuration. -/
  base₃ : (h𝒳.newSeqOn 𝔟 hL Y₃).IsSupportBackgroundBase 𝔟.hG (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳))
    𝔟.a₀v (h𝒳.firstLink 𝔟 hL Z).data Z.field₃ Z.radius Z.bound
  /-- The base of the second configuration. -/
  base₂ : (h𝒳.outerSeqOn 𝔟 hL Y₂).IsSupportBackgroundBase 𝔟.hG
    (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp)) 𝔟.a₀v (h𝒳.secondLink 𝔟 hL Z).data Z.field₂ Z.radius Z.bound
  /-- The base of the third configuration. -/
  base₁ : (ℓ.labelSeqOn 𝔟 Y₁).IsSupportBackgroundBase 𝔟.hG (Y₁ ∩ Wp)
    𝔟.a₀v (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data Z.field₁ Z.radius Z.bound
  /-- The averages of `U` on the support of `c₃`. -/
  averages₃ : (h𝒳.newSeqOn 𝔟 hL Y₃).AveragesAgree 𝔟.hr (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) Z.base
  /-- The averages of `U` on the support of `c₂`. -/
  averages₂ :
    (h𝒳.outerSeqOn 𝔟 hL Y₂).AveragesAgree 𝔟.hr (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp)) Z.base
  /-- The averages of `U` on the support of `c₁`. -/
  averages₁ : (ℓ.labelSeqOn 𝔟 Y₁).AveragesAgree 𝔟.hr (Y₁ ∩ Wp) Z.base
  /-- The averages of `c₃` on the support of `c₂`. -/
  averages_field₃ :
    (h𝒳.outerSeqOn 𝔟 hL Y₂).AveragesAgree 𝔟.hr (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp)) Z.field₃
  /-- The averages of `c₂` on the outer bonds of the third link, in the support of `c₁`. The configuration `c₂` is not formed in `𝒲₂`, and the third link does not read it there. -/
  averages_field₂ :
    ℓ.toDomainSeq.OuterAveragesAgree (ℓ.labelSeqOn 𝔟 Y₁) 𝔟.hr (Y₁ ∩ Wp) Z.field₂

variable {h𝒳 𝔟 hL Wp Y₁ Y₂ Y₃ Z}

/-- **The first configuration at the centre** is the minimal configuration of its regular data. -/
theorem firstConfig_centre (H : h𝒳.IsChainCentre 𝔟 hL Wp Y₁ Y₂ Y₃ Z) :
    h𝒳.firstConfig 𝔟 hL Wp Y₃ Z Z.arguments = Z.field₃.toConfig :=
  DomainSeq.linkMinimiser_zero H.base₃ rfl H.averages₃.outer fun i hi b hb hbY _ ↦
    pairBoxData_toConfig_apply _ (H.averages₃ i hi b hb hbY)

/-- **The second configuration at the centre** is the minimal configuration of its regular data. -/
theorem secondConfig_centre (H : h𝒳.IsChainCentre 𝔟 hL Wp Y₁ Y₂ Y₃ Z) :
    h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z Z.arguments = Z.field₂.toConfig := by
  rw [secondConfig, firstConfig_centre H]
  exact DomainSeq.linkMinimiser_zero H.base₂ rfl H.averages_field₃.outer fun i hi b hb hbY _ ↦
    pairCutData_toConfig_apply _ (H.averages₂ i hi b hb hbY)

/-- **The third configuration at the centre** is the minimal configuration of its regular data. -/
theorem thirdConfig_centre (H : h𝒳.IsChainCentre 𝔟 hL Wp Y₁ Y₂ Y₃ Z) :
    h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z Z.arguments = Z.field₁.toConfig := by
  rw [thirdConfig, secondConfig_centre H]
  exact DomainSeq.linkMinimiser_zero H.base₁ rfl H.averages_field₂ fun i hi b hb hbY _ ↦
    Z.pairLabelData_arguments_apply (H.averages₁ i hi b hb hbY)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
