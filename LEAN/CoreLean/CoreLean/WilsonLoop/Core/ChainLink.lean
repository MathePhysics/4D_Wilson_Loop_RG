module

public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.LayerValues

/-!
# A link of the chain at a pair

Each of the three configurations of the chain at a pair (`def:chain-pair`(iii)–(v) of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is formed in the same way from the one before it.  Given
are a sequence of domains `𝒮`, its localisation `𝒮'` to a domain `Y'`, data `𝖵` with values in
`GL_N(ℂ)`, a form `𝐇` and a configuration `c`.  A bond of a layer of `𝒮'` is *inner* if it is a bond
of the same layer of `𝒮`, and *outer* otherwise (Core §15, the subsection on the members on
domains).  The data `𝖣` of the link are `𝖵` on the inner bonds and the averages of the gauged move
`𝒢(𝐇; c)` of `𝒮` on the outer ones, and the configuration of the link is the minimiser in the axial
gauge `U^{ax}_{Y'}(𝖣)` (`DomainSeq.complexAxialMinimiser`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.complexAverages`: the averages of all orders of a configuration.
* `CoreLean.WilsonLoop.ComplexData.piecewise`: two data pieced together along sets of bonds.
* `CoreLean.WilsonLoop.DomainSeq.linkData`: the data `𝖣` of a link.
* `CoreLean.WilsonLoop.DomainSeq.realLinkData`: the regular data `𝖣^r` of a link.
* `CoreLean.WilsonLoop.DomainSeq.linkMinimiser`: the configuration `U^{ax}_{Y'}(𝖣)` of a link.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.linkMinimiser_zero`: at a real pair and the vanishing form a link
  gives the minimal configuration of the regular data.
* `CoreLean.WilsonLoop.DomainSeq.exists_linkMinimiser_eq`: if the inner data are the averages of a
  gauge field `F`, the gauged move is `F` near the outer bonds, and `F` is on `Y'` the minimal
  configuration in the axial gauge of `𝒮'` for its own averages, then the link gives `F` on `Y'`.
  This is the step of the proof of `prop:chain-real`.

## Implementation notes

* **The data off `Y'`.**  The data of the Core live on the bonds of the layers with both ends in
  `Y'`.  The background field reads rows on all the bonds of the layers, and off `Y'` the data of a
  link are the regular data, so that the rows vanish there.

## References

* Core `def:chain-pair`, `prop:chain-domains`, `prop:chain-real`, `def:gauged-move`,
  `def:localised-sequence`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Averages and pieced data -/

section Data

variable {S : Scales}

/-- **The averages of all orders of a configuration** of the fine lattice, as complex data: `M^i(U)`
on `T^{(i)}`, `i ≤ k`, and `1` beyond `k`; as `Data.averages` for a gauge field. -/
def Scales.complexAverages (S : Scales) (U : Config N S.size) : ComplexData N S :=
  fun i ↦ if hi : i ≤ S.k then S.complexAverage i hi U else 1

theorem Scales.complexAverages_of_le (U : Config N S.size) {i : ℕ} (hi : i ≤ S.k) :
    S.complexAverages U i = S.complexAverage i hi U :=
  dite_eq_left hi

/-- **The averages of a gauge field as complex data**, at a bond at which they are the holomorphic
averages (`exists_averagesAgree`). -/
theorem Scales.complexAverages_toConfig_apply {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {U : GField G S.size} {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)}
    (h : S.complexAverage i hi U.toConfig b.1 b.2 = (fieldAverage S hr i hi U b.1 b.2 : GLN)) :
    S.complexAverages U.toConfig i b.1 b.2 = (Data.averages hr U).toComplex i b.1 b.2 := by
  rw [complexAverages_of_le _ hi, h, Data.toComplex_apply, Data.averages_apply_of_le _ _ hi]

/-- The data of a straight extension are its averages. -/
theorem Scales.complexStraightData_eq_complexAverages {n : ℕ} (hn : n ≤ S.k)
    (V : Config N (S.cellNum n)) :
    S.complexStraightData n hn V = S.complexAverages (S.complexStraightExt n hn V) :=
  rfl

namespace ComplexData

/-- **Complex data pieced together** along sets of bonds: `W` on the bonds of `B`, and `W'` on the
others; `LayerValues.piecewise` for values in `GL_N(ℂ)`, as `Data.piecewise` is for values in
`G`. -/
def piecewise (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) (W W' : ComplexData N S) :
    ComplexData N S :=
  LayerValues.piecewise B W W'

variable {B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))} {W W' W'' : ComplexData N S}
  {i : ℕ}

theorem piecewise_apply_of_mem (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (h : b ∈ B i hi) :
    piecewise B W W' i b.1 b.2 = W i b.1 b.2 :=
  LayerValues.piecewise_apply_of_mem hi h

theorem piecewise_apply_of_notMem (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (h : b ∉ B i hi) : piecewise B W W' i b.1 b.2 = W' i b.1 b.2 :=
  LayerValues.piecewise_apply_of_notMem hi h

/-- Pieced data at a bond read the second data only if the bond is not in `B`. -/
theorem piecewise_apply_congr (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (h : b ∉ B i hi → W' i b.1 b.2 = W'' i b.1 b.2) :
    piecewise B W W' i b.1 b.2 = piecewise B W W'' i b.1 b.2 :=
  LayerValues.piecewise_apply_congr hi h

end ComplexData

/-- **Pieced gauge data as complex data**: piecing commutes with the embedding of `G`
(`LayerValues.map_piecewise`). -/
theorem Data.toComplex_piecewise {B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))}
    {G : GaugeGroup N} (W W' : Data G S) :
    (Data.piecewise B W W').toComplex = ComplexData.piecewise B W.toComplex W'.toComplex := by
  rw [Data.piecewise_eq_layerValues]
  exact LayerValues.map_piecewise (Subtype.val : G.carrier → GLN) W W'

end Data

/-! ### The data of a link -/

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
  (D : DomainSeq S e he R)

/-- **The data of a link of the chain** (Core, `def:chain-pair`(iii)–(v)), for a sequence `D`: `V`
on the bonds of the layers of `D`, the inner bonds of a localisation of `D`, and the averages of the
gauged move `𝒢(H; U)` of `D` on the other bonds, among them the outer bonds. -/
def linkData (V : ComplexData N S) (H : Form1 N S.size) (U : Config N S.size) : ComplexData N S :=
  ComplexData.piecewise (fun i hi ↦ D.layerBonds i hi) V (S.complexAverages (D.gaugedMove H U))

variable {D} {V : ComplexData N S} {H : Form1 N S.size} {U : Config N S.size} {i : ℕ}
  {b : Fin 4 × Site (S.cellNum i)}

/-- On the inner bonds the data of a link are the given ones. -/
theorem linkData_of_mem (hi : i ≤ S.k) (hb : b ∈ D.layerBonds i hi) :
    D.linkData V H U i b.1 b.2 = V i b.1 b.2 :=
  ComplexData.piecewise_apply_of_mem hi hb

/-- On the outer bonds the data of a link are the averages of the gauged move. -/
theorem linkData_of_notMem (hi : i ≤ S.k) (hb : b ∉ D.layerBonds i hi) :
    D.linkData V H U i b.1 b.2 = S.complexAverage i hi (D.gaugedMove H U) b.1 b.2 := by
  rw [linkData, ComplexData.piecewise_apply_of_notMem hi hb, Scales.complexAverages_of_le]

/-- For the vanishing form the data on the outer bonds are the averages of the configuration
itself: the regular data of `def:chain-pair`. -/
theorem linkData_zero [NeZero N] : D.linkData V 0 U =
    ComplexData.piecewise (fun i hi ↦ D.layerBonds i hi) V (S.complexAverages U) := by
  rw [linkData, gaugedMove_zero]

variable {D' : DomainSeq S e' he' R'} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of a gauge field are the holomorphic averages** on the bonds of the layers of the
sequence `D'` with both ends in `Y'`: they are the averages of the configuration of the field, which
the data of a link read.  It holds for small plaquettes (`exists_averagesAgree`). -/
def AveragesAgree (D' : DomainSeq S e' he' R') (hr : G.IsLogRadius r) (Y' : Finset (Site S.size))
    (U : GField G S.size) : Prop :=
  ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
    S.complexAverage i hi U.toConfig b.1 b.2 = (fieldAverage S hr i hi U b.1 b.2 : GLN)

/-- **The averages which a link reads are the holomorphic averages** (Core, `def:chain-pair`(iii)–(v)): the data of a link are averages
of the configuration on the outer bonds only, the bonds of the layers of `D'` with both ends in `Y'` which are not bonds of
the layers of `D`. So `AveragesAgree` is needed on these bonds only. -/
def OuterAveragesAgree (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R') (hr : G.IsLogRadius r) (Y' : Finset (Site S.size)) (U : GField G S.size) : Prop :=
  ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → b ∉ D.layerBonds i hi → S.complexAverage i hi U.toConfig b.1 b.2 = (fieldAverage S hr i hi U b.1 b.2 : GLN)

/-- If the averages agree on all bonds of the layers, they agree on the outer bonds. -/
theorem AveragesAgree.outer {hr : G.IsLogRadius r} {Y' : Finset (Site S.size)} {U : GField G S.size} (h : D'.AveragesAgree hr Y' U) : D.OuterAveragesAgree D' hr Y' U :=
  fun i hi b hb hbY _ ↦ h i hi b hb hbY

/-- **The averages of a gauge field with small plaquettes are the holomorphic averages** (Core,
`def:average`, `lem:average-domain`(ii)): there is `c > 0`, depending on `G`, `r` and `L`, such that
it holds if the plaquettes on the blocks of the bonds of a layer `i` are at most `c (a₀/a_i)²`. -/
theorem exists_averagesAgree [NeZero N] (hr : G.IsLogRadius r) {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.blockRadius = h → ∀ {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
      {D' : DomainSeq S e' he' R'} {Y' : Finset (Site S.size)} {U : GField G S.size},
      (∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → S.PlaqLeOnBlocks hi b U c) →
      D'.AveragesAgree hr Y' U := by
  obtain ⟨c, hc, H⟩ := exists_fieldAverage_eq_complexAverage hr hh
  exact ⟨c, hc, fun hS _ _ _ _ _ _ hU i hi b hb hbY ↦
    (H hS hc.le le_rfl (hU i hi b hb hbY)).symm⟩

/-- **The regular data of a link** (Core, the last sentence of `def:chain-pair`): the data of the
link at a gauge field `U`, at the vanishing form and at given data `V` with values in `G`. -/
def realLinkData (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (V : Data G S)
    (U : GField G S.size) : Data G S :=
  Data.piecewise (fun i hi ↦ D.layerBonds i hi) V (Data.averages hr U)

/-- **At the centre the data of a link are the regular data**, on the bonds of the layers of `D'`
with both ends in `Y'`: for the vanishing form, a gauge field whose averages are the holomorphic
ones there, and given data `W` which are `V` on the inner bonds. -/
theorem linkData_zero_eq_realLinkData [NeZero N] {hr : G.IsLogRadius r} {Y' : Finset (Site S.size)}
    {V : Data G S} {W : ComplexData N S} {U : GField G S.size} (hU : D.OuterAveragesAgree D' hr Y' U)
    (hW : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → b ∈ D.layerBonds i hi →
      W i b.1 b.2 = V i b.1 b.2) (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i))
    (hb : b ∈ D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi Y') :
    D.linkData W 0 U.toConfig i b.1 b.2 = D.realLinkData hr V U i b.1 b.2 := by
  by_cases hbD : b ∈ D.layerBonds i hi
  · rw [linkData_of_mem hi hbD, realLinkData, Data.piecewise_apply_of_mem hi hbD]
    exact hW i hi b hb hbY hbD
  · rw [linkData_of_notMem hi hbD, gaugedMove_zero, realLinkData,
      Data.piecewise_apply_of_notMem hi hbD, Data.averages_apply_of_le _ _ hi]
    exact hU i hi b hb hbY hbD

end DomainSeq

/-! ### The configuration of a link -/

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')

/-- **The configuration `U^{ax}_{Y'}(𝖣)` of a link** (Core, `def:chain-pair`(iii)–(v)), for the
sequence `D`, its localisation `D'` to `Y'` and the centre `Z`: the minimiser in the axial gauge of
`D'` for the data of the link, which off `Y'` are the regular data. -/
def linkMinimiser [NeZero N] (hG : G.LieInput) (Y' : Finset (Site S.size)) (Z : MinimiserCentre G S)
    (V : ComplexData N S) (H : Form1 N S.size) (U : Config N S.size) : Config N S.size :=
  D'.complexAxialMinimiser hG Y' Z.data Z.field Z.radius Z.bound
    ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') (D.linkData V H U)
      Z.data.toComplex).toLayer D')

/-- **The regular data of a centre** (Core, `def:chain-pair`(ii), "regular data `𝖣^r` with the
minimal configuration `U^r` in the axial gauge"): the data are regular with the constant `a^v_1` on
the support `Y'`, the field continues their minimal configuration in the axial gauge, and the two
are a base of the background field on `Y'` (`thm:background-field` with `thm:support`). -/
structure IsRegularCentre [NeZero N] [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Y' : Finset (Site S.size)) (a₀v a₁v : ℝ) (Z : MinimiserCentre G S) :
    Prop where
  /-- The data are regular. -/
  isRegularData : IsRegularData hr D Y' Z.data a₁v
  /-- The field continues the minimal configuration of the data. -/
  restrict_field : SupportField.restrict Y' Z.field =
    axialMinimiser hr D Y' hG (TransportRule.mean S hr hG) a₀v a₁v Z.data
  /-- The data and the field are a base of the background field. -/
  isBase : D.IsSupportBackgroundBase hG Y' a₀v Z.data Z.field Z.radius Z.bound

variable {D D'} [NeZero N] {hG : G.LieInput} {Y' : Finset (Site S.size)} {Z : MinimiserCentre G S}
  {V : ComplexData N S} {H : Form1 N S.size} {U : Config N S.size} {a₀v a₁v B₃ : ℝ}

/-- **The configuration of a link reads its data on the bonds of the layers with both ends in `Y'`**
(Core, `def:chain-pair`(ii)). -/
theorem linkMinimiser_eq_of_eqOn {W : ComplexData N S}
    (h : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
      D.linkData V H U i b.1 b.2 = W i b.1 b.2) :
    D.linkMinimiser D' hG Y' Z V H U =
      D'.complexAxialMinimiser hG Y' Z.data Z.field Z.radius Z.bound
        ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') W Z.data.toComplex).toLayer
          D') := by
  rw [linkMinimiser, ComplexData.toLayer_eq_toLayer_iff.2 fun i hi b hb ↦ ?_]
  by_cases hbY : b ∈ S.bondsWithin i hi Y'
  · rw [ComplexData.piecewise_apply_of_mem hi hbY, ComplexData.piecewise_apply_of_mem hi hbY]
    exact h i hi b hb hbY
  · rw [ComplexData.piecewise_apply_of_notMem hi hbY,
      ComplexData.piecewise_apply_of_notMem hi hbY]

/-- **At the centre a link gives the minimal configuration of the regular data** (Core, the last
sentence of `def:chain-pair`): if the data of the link are the regular data on the bonds of the
layers with both ends in `Y'`. -/
theorem linkMinimiser_centre
    (hZ : D'.IsSupportBackgroundBase hG Y' a₀v Z.data Z.field Z.radius Z.bound)
    (h : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
      D.linkData V H U i b.1 b.2 = Z.data i b.1 b.2) :
    D.linkMinimiser D' hG Y' Z V H U = Z.field.toConfig := by
  have e : ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') Z.data.toComplex
      Z.data.toComplex = Z.data.toComplex := by
    rw [← Data.toComplex_piecewise, Data.piecewise_self]
  rw [linkMinimiser_eq_of_eqOn (W := Z.data.toComplex) h, e, ComplexData.toLayer_toComplex]
  exact complexAxialMinimiser_base hZ

/-- **At a real pair and the vanishing form a link gives the minimal configuration of its centre**
(Core, the last sentence of `def:chain-pair`), if the regular data of the centre are those of the
link there (`DomainSeq.realLinkData`). -/
theorem linkMinimiser_zero [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {W : Data G S}
    {U₀ : GField G S.size}
    (hZ : D'.IsSupportBackgroundBase hG Y' a₀v Z.data Z.field Z.radius Z.bound)
    (hdata : Z.data = D.realLinkData hr W U₀) (hU : D.OuterAveragesAgree D' hr Y' U₀)
    (hV : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → b ∈ D.layerBonds i hi →
      V i b.1 b.2 = W i b.1 b.2) :
    D.linkMinimiser D' hG Y' Z V 0 U₀.toConfig = Z.field.toConfig :=
  linkMinimiser_centre hZ fun i hi b hb hbY ↦ by
    rw [hdata]
    exact linkData_zero_eq_realLinkData hU hV i hi b hb hbY

/-- **A link of the chain at the new background** (Core, the proof of `prop:chain-real`): there is
`c > 0`, depending on `G`, `r` and `L`, with the following property.  Let `Y'` have the collar about
the localised sequence `D'`, and let the regular data of the centre have the minimal configuration
of the centre in the axial gauge.  Let `F` be a gauge field whose averages are regular on `Y'` with
the constant `ε₁`, `B₃ε₁ ≤ c`, and which on `Y'` is the minimal configuration in the axial gauge of
`D'` for them.  If the given data are the averages of `F` on the inner bonds, and the gauged move
`𝒢(H; U)` is `F` on the cells of the outer bonds, then the configuration of the link is the
minimiser at the averages of `F`, and it is `F` on the bonds of `Y'`. -/
theorem exists_linkMinimiser_eq [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
      {hG : G.LieInput} {Y' : Finset (Site S.size)} {a₀v a₁v B₃ ε₁ : ℝ},
      D'.MinimiserUniquenessHyp hr Y' hG a₀v a₁v B₃ → D'.HasCollar Y' → ∀ {Z : MinimiserCentre G S},
      D'.IsRegularCentre hr hG Y' a₀v a₁v Z → ∀ {F : GField G S.size}, 0 ≤ ε₁ →
      ε₁ ≤ a₁v → B₃ * ε₁ ≤ c → 0 ≤ B₃ →
      IsRegularData hr D' Y' (Data.averages hr F) ε₁ →
      SupportField.restrict Y' F =
        axialMinimiser hr D' Y' hG (TransportRule.mean S hr hG) a₀v a₁v (Data.averages hr F) →
      D'.dataRows (Data.piecewise (fun i hi ↦ S.bondsWithin i hi Y') (Data.averages hr F) Z.data)
        Z.data ∈ rowPolydisc G (LBond D'.toSeqDom) Z.radius →
      (∀ c, ‖(((Data.piecewise (fun i hi ↦ S.bondsWithin i hi Y') (Data.averages hr F)
        Z.data).toLayer D' c * (Z.data.toLayer D' c)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ) -
          1‖ < 1) →
      ∀ {V : ComplexData N S} {H : Form1 N S.size} {U : Config N S.size},
      (∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → b ∈ D.layerBonds i hi →
        V i b.1 b.2 = Data.averages hr F i b.1 b.2) →
      (∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → b ∉ D.layerBonds i hi →
        EqOnBondsIn (S.bondCells hi b) (D.gaugedMove H U) F.toConfig) →
      D.linkMinimiser D' hG Y' Z V H U = D'.complexAxialMinimiser hG Y' Z.data Z.field Z.radius
          Z.bound ((Data.piecewise (fun i hi ↦ S.bondsWithin i hi Y') (Data.averages hr F)
            Z.data).toLayer D') ∧
        ∀ b ∈ bondsIn Y', D.linkMinimiser D' hG Y' Z V H U b.1 b.2 = F b.1 b.2 := by
  obtain ⟨c, hc, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, fun {S} hS {e e' he he' R R' _ _ D D' hG Y' a₀v a₁v B₃ ε₁} hM hW {Z} hZ {F}
    hε₀ hε₁ hεc hB₃ hreg hFmin hrow hrow' {V H U} hin hout ↦ ?_⟩
  have hFreg := hM.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hε₀ hε₁ hreg
  rw [← hFmin] at hFreg
  have hblocks := hW.containsLayerBlocks hM.two_mul_L_le
  -- the data of the link are the averages of `F`
  have hdata : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
      D.linkData V H U i b.1 b.2 = (Data.averages hr F).toComplex i b.1 b.2 := by
    intro i hi b hb hbY
    by_cases hbD : b ∈ D.layerBonds i hi
    · rw [linkData_of_mem hi hbD]
      exact hin i hi b hb hbY hbD
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hcells := hblocks i hi b hb hbY'.1 hbY'.2
    rw [linkData_of_notMem hi hbD, Scales.complexAverage_congr (hout i hi b hb hbY hbD),
      ← havg hS D' hM.two_mul_L_le hG (mul_nonneg hB₃ hε₀) hεc hFreg rfl F hi b
        (Scales.mem_bondsMeeting.2 (D'.mem_layerBonds.1 hb).1) hcells, SupportField.extend_restrict,
      Data.toComplex_apply, Data.averages_apply_of_le _ _ hi]
  have heq : (Data.piecewise (fun i hi ↦ S.bondsWithin i hi Y') (Data.averages hr F)
      Z.data).EqOnLayers D' Y' (Data.averages hr F) :=
    ⟨fun i hi b _ h₁ h₂ ↦ Data.piecewise_apply_of_mem hi (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩
  have hiff {ε : ℝ} := heq.isRegularData_iff_of_containsPlaquetteBlocks (hr := hr) (ε₁ := ε)
    hM.two_mul_L_le (hW.containsPlaquetteBlocks hM.two_mul_L_le)
  have hmin := heq.axialMinimiser_eq_of_containsLayerBlocks (hG := hG)
    (𝔱 := TransportRule.mean S hr hG) (a₀v := a₀v) (a₁v := a₁v) hiff
    hblocks hW.Ω_one_subset
  rw [← hFmin] at hmin
  have hlink : D.linkMinimiser D' hG Y' Z V H U = D'.complexAxialMinimiser hG Y' Z.data Z.field
      Z.radius Z.bound ((Data.piecewise (fun i hi ↦ S.bondsWithin i hi Y') (Data.averages hr F)
        Z.data).toLayer D') := by
    rw [linkMinimiser_eq_of_eqOn hdata, ← Data.toComplex_piecewise, ComplexData.toLayer_toComplex]
  refine ⟨hlink, fun b hb ↦ ?_⟩
  rw [hlink, complexAxialMinimiser_toLayer hM hW hZ.isBase hZ.isRegularData
      hZ.restrict_field (hiff.2 (hreg.mono hε₁)) hrow hrow' hb, hmin]
  rfl

end DomainSeq

end CoreLean.WilsonLoop
