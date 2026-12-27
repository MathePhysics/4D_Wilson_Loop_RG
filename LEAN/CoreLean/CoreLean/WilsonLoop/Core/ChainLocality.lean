module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.DeterminingBlockSites
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The chain at a pair reads the pair on its domains

The configurations `c₃`, `c₂`, `c₁` of the chain at a pair (Core, `def:chain-pair`,
`Continuum Limit Drafts/BALABAN_CORE.tex`) are formed on the domains `Y₁ ⊂ Y₂ ⊂ Y₃` from the pair,
the objects of the boxes and of the components, and three forms.  This file proves that they read
all of these on the domains only.  Outside the domains the configurations take the values of the
centre, so that they agree on the whole torus.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.linkMinimiser_congr`: the configuration of a link reads the given
  data, the form and the configuration of the link before it on a union of cells which contains the
  support.
* `CoreLean.WilsonLoop.Label.AreSmallOld.firstConfig_congr`, `.secondConfig_congr`,
  `.thirdConfig_congr`: the same for `c₃`, `c₂` and `c₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.thirdConfig_congr_oldField`: `c₁` reads the field `F` of
  the label on the bonds of the layers of the label near the components in `Y₁`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.pairLabelData_apply_congr`: the data `𝖵^{(0)}[𝐔]` at a
  bond in `Y₁`.

## Implementation notes

* The domains need only be unions of cells of `T^{(n)}`.  The conditions of `def:chain-pair` on them
  (`Label.IsChainDomains`) are not used.

## References

* Core `def:chain-pair`(iii)–(v), `def:gauged-move`, `lem:average`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The averages of a configuration on a union of cells of `T^{(n)}`** read the configuration
there (Core, `lem:average`(ii)), at the bonds of the scales `i ≤ n` with both ends in it. -/
theorem Scales.complexAverages_congr {S : Scales} {n : ℕ} {hn : n ≤ S.k} {Y : Finset (Site S.size)}
    (hY : (S.cells n hn).IsUnion Y) {U U' : Config N S.size} (h : EqOnBondsIn Y U U') {i : ℕ}
    (hin : i ≤ n) {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsWithin i hi Y) :
    S.complexAverages U i b.1 b.2 = S.complexAverages U' i b.1 b.2 := by
  have hb' := Scales.mem_bondsWithin.1 hb
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
  exact complexAverage_congr (h.mono (S.bondCells_subset hi
    (hY.of_dvd (Scales.cells_side_dvd_cells hi hn hin)) hb'.1 hb'.2))

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

/-- **The configuration of a link reads its arguments on the domain** (Core,
`def:chain-pair`(iii)–(v)), for sequences of the order `n` and a union `Y` of cells of `T^{(n)}`
which contains the support `Y'`: the given data on the inner bonds in `Y'`, and the form and the
configuration of the link before it on the bonds in `Y`, through the averages of the gauged move
(`gaugedMove_congr`). -/
theorem linkMinimiser_congr [NeZero N] {hG : G.LieInput} {Y Y' : Finset (Site S.size)}
    {Z : MinimiserCentre G S} {n : ℕ} (hn : n ≤ S.k) (hD : D.Ω (n + 1) = ∅)
    (hD' : D'.Ω (n + 1) = ∅) (hY : (S.cells n hn).IsUnion Y) (hYY : Y' ⊆ Y)
    {V V' : ComplexData N S} {H H' : Form1 N S.size} {U U' : Config N S.size}
    (hV : ∀ i hi, i ≤ n → ∀ b ∈ S.bondsWithin i hi Y', b ∈ D.layerBonds i hi →
      V i b.1 b.2 = V' i b.1 b.2)
    (hH : ∀ b ∈ bondsIn Y, H b.1 b.2 = H' b.1 b.2) (hU : EqOnBondsIn Y U U') :
    D.linkMinimiser D' hG Y' Z V H U = D.linkMinimiser D' hG Y' Z V' H' U' := by
  refine linkMinimiser_eq_of_eqOn fun i hi b hb hbY ↦ ?_
  have hin := le_of_mem_layerBonds hD' hb
  by_cases hbD : b ∈ D.layerBonds i hi
  · rw [linkData_of_mem hi hbD, linkData_of_mem hi hbD]
    exact hV i hi hin b hbY hbD
  · have hblock : D.IsBlockUnion Y :=
      isBlockUnion_of_isUnion hn hY fun x _ ↦ sc_le_of_notMem (by simp [hD])
    have h := Scales.complexAverages_congr hY
      (U := D.gaugedMove H U) (U' := D.gaugedMove H' U')
      (fun c hc ↦ D.gaugedMove_congr hblock hU hH hc) hin (Scales.bondsWithin_mono hYY hbY)
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi] at h
    rw [linkData_of_notMem hi hbD, linkData_of_notMem hi hbD, h]

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- The data of the label at a bond read the field `F` of the label at this bond only, and only if
the bond has an end in `W_h^{∼1}` for a component in `Y₁`. -/
theorem gluedLabelData_congr_oldField {α : Type*} {Y₁ : Finset (Site C.size)}
    {F F' A : ∀ i, Fin 4 → Site (C.cellNum i) → α}
    {VX : Finset (C.pi n ℓ.ord_le).Idx → ∀ i, Fin 4 → Site (C.cellNum i) → α} {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (h : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) →
      F i b.1 b.2 = F' i b.1 b.2) :
    ℓ.gluedLabelData P 𝒳 Y₁ F VX A i b.1 b.2 = ℓ.gluedLabelData P 𝒳 Y₁ F' VX A i b.1 b.2 := by
  unfold gluedLabelData
  split_ifs with hb
  · exact h hb.2
  all_goals rfl

/-- **The data `𝖵^c[𝐔]` at a bond** read the reference data of the boxes at this bond, if it has an
end in a box, and otherwise the averages at this bond (Core, `def:chain-pair`(i)). -/
theorem pairCutData_apply_congr {W₀ W₀' : ComplexData N C.toScales} {U U' : Config N C.size} {i : ℕ}
    (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hW : b ∈ ℓ.chainBoxBonds P 𝒳 i hi → W₀ i b.1 b.2 = W₀' i b.1 b.2)
    (hU : b ∉ ℓ.chainBoxBonds P 𝒳 i hi →
      C.complexAverages U i b.1 b.2 = C.complexAverages U' i b.1 b.2) :
    ℓ.pairCutData P 𝒳 W₀ U i b.1 b.2 = ℓ.pairCutData P 𝒳 W₀' U' i b.1 b.2 := by
  by_cases h : b ∈ ℓ.chainBoxBonds P 𝒳 i hi
  · rw [pairCutData, pairCutData, ComplexData.piecewise_apply_of_mem hi h,
      ComplexData.piecewise_apply_of_mem hi h, hW h]
  · rw [pairCutData, pairCutData, ComplexData.piecewise_apply_of_notMem hi h,
      ComplexData.piecewise_apply_of_notMem hi h]
    exact ComplexData.piecewise_apply_congr hi fun _ ↦ hU h

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {G : GaugeGroup N} [CompactSpace G.carrier]
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Wp Y₁ Y₂ Y₃ : Finset (Site C.size)}
  {Z : ℓ.ChainCentre G} {A A' : ℓ.ChainArguments N} [NeZero N]

/-- **The first configuration of the chain reads the pair on `Y₃`** (Core, `def:chain-pair`(iii)),
a union of cells of `T^{(n)}`: the configuration, the fields of the boxes and the form `𝐇₃`. -/
theorem firstConfig_congr (hY : (C.cells n ℓ.ord_le).IsUnion Y₃)
    (hU : EqOnBondsIn Y₃ A.config A'.config)
    (hΛ : ∀ b ∈ C.bondsWithin n ℓ.ord_le Y₃,
      b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳) →
        A.boxField b.1 b.2 = A'.boxField b.1 b.2)
    (hH : ∀ b ∈ bondsIn Y₃, A.form₃ b.1 b.2 = A'.form₃ b.1 b.2) :
    h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A = h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A' := by
  refine DomainSeq.linkMinimiser_congr ℓ.ord_le h𝒳.chainNewSeq_Ω_succ
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hY inter_subset_left
    (fun i hi hin b hb _ ↦ ?_) hH hU
  have hbY := Scales.bondsWithin_mono inter_subset_left hb
  by_cases hbΛ : b ∈ ℓ.chainBoxBonds P 𝒳 i hi
  · rw [pairBoxData, pairBoxData, ComplexData.piecewise_apply_of_mem hi hbΛ,
      ComplexData.piecewise_apply_of_mem hi hbΛ]
    obtain ⟨rfl, hbΛ⟩ := mem_chainBoxBonds.1 hbΛ
    simpa [ComplexData.ofLayer] using hΛ b hbY hbΛ
  · rw [pairBoxData, pairBoxData, ComplexData.piecewise_apply_of_notMem hi hbΛ,
      ComplexData.piecewise_apply_of_notMem hi hbΛ]
    exact Scales.complexAverages_congr hY hU hin hbY

/-- **The second configuration of the chain reads the pair on `Y₂`** (Core, `def:chain-pair`(iv)),
a union of cells of `T^{(n)}`, for equal first configurations. -/
theorem secondConfig_congr (hY : (C.cells n ℓ.ord_le).IsUnion Y₂)
    (hc : h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A = h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A')
    (hU : EqOnBondsIn Y₂ A.config A'.config)
    (hΛ : ∀ b ∈ C.bondsWithin n ℓ.ord_le Y₂,
      b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳) →
        A.cutReference n b.1 b.2 = A'.cutReference n b.1 b.2)
    (hH : ∀ b ∈ bondsIn Y₂, A.form₂ b.1 b.2 = A'.form₂ b.1 b.2) :
    h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A = h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A' := by
  rw [secondConfig, secondConfig, hc]
  refine DomainSeq.linkMinimiser_congr ℓ.ord_le (h𝒳.chainOuterSeq_Ω_succ _ _)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hY inter_subset_left
    (fun i hi hin b hb _ ↦ ?_) hH fun _ _ ↦ rfl
  have hbY := Scales.bondsWithin_mono inter_subset_left hb
  refine pairCutData_apply_congr hi (fun h ↦ ?_) fun _ ↦
    Scales.complexAverages_congr hY hU hin hbY
  obtain ⟨rfl, hbΛ⟩ := mem_chainBoxBonds.1 h
  exact hΛ b hbY hbΛ

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The data `𝖵^{(0)}[𝐔]` of the label at a bond in `Y₁`** read the pair in `Y₁`, the data of the
components in `Y₁`, and the field `F` at this bond, if it has an end in `W_h^{∼1}` (Core,
`def:chain-pair`(i)). -/
theorem pairLabelData_apply_congr (h𝒳 : ℓ.AreSmallOld P 𝒳) {Z Z' : ℓ.ChainCentre G}
    (hY : (C.cells n ℓ.ord_le).IsUnion Y₁) (hU : EqOnBondsIn Y₁ A.config A'.config)
    (hV : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, A.labelData X = A'.labelData X) {i : ℕ} {hi : i ≤ C.k}
    (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)} (hbY : b ∈ C.bondsWithin i hi Y₁)
    (hF : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) →
      Z.oldField i b.1 b.2 = Z'.oldField i b.1 b.2) :
    Z.pairLabelData P 𝒳 A Y₁ i b.1 b.2 = Z'.pairLabelData P 𝒳 A' Y₁ i b.1 b.2 := by
  rw [ChainCentre.pairLabelData, ChainCentre.pairLabelData]
  by_cases hb : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1)
  · rw [gluedLabelData_of_mem_chainNbhd hb, gluedLabelData_of_mem_chainNbhd hb]
    exact congrArg Subtype.val (hF hb)
  by_cases h : ∃ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
  · obtain ⟨X, hX, hbX⟩ := h
    rw [h𝒳.gluedLabelData_of_mem_componentInterior hX hb hbX,
      h𝒳.gluedLabelData_of_mem_componentInterior hX hb hbX, hV X hX]
  · push Not at h
    rw [gluedLabelData_of_notMem hb h, gluedLabelData_of_notMem hb h]
    exact Scales.complexAverages_congr hY hU hin hbY

/-- **The third configuration of the chain reads the pair on `Y₁`** (Core, `def:chain-pair`(v)), a
union of cells of `T^{(n)}`, for equal second configurations: besides the configuration and the form
`𝐇₁` it reads the data of the label in the components of `𝒳` in `Y₁`.  The centre is one for both
sides: it holds the field `F` of the label. -/
theorem thirdConfig_congr (hY : (C.cells n ℓ.ord_le).IsUnion Y₁)
    (hc : h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A = h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A')
    (hU : EqOnBondsIn Y₁ A.config A'.config)
    (hV : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, A.labelData X = A'.labelData X)
    (hH : ∀ b ∈ bondsIn Y₁, A.form₁ b.1 b.2 = A'.form₁ b.1 b.2) :
    h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A = h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A' := by
  rw [thirdConfig, thirdConfig, hc]
  refine DomainSeq.linkMinimiser_congr ℓ.ord_le (ℓ.Ω_of_lt _ n.lt_succ_self)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hY inter_subset_left
    (fun i hi hin b hb _ ↦ ?_) hH fun _ _ ↦ rfl
  exact h𝒳.pairLabelData_apply_congr hY hU hV hin
    (Scales.bondsWithin_mono inter_subset_left hb) fun _ ↦ rfl

/-- **The third configuration reads the field `F` of the label near the components in `Y₁`** (Core,
`def:chain-pair`(i)): on the bonds of the layers of the label with an end in `W_h^{∼1}`. -/
theorem thirdConfig_congr_oldField {F F' : Data G C.toScales}
    (hF : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) →
        F i b.1 b.2 = F' i b.1 b.2) :
    h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ { Z with oldField := F } A =
      h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ { Z with oldField := F' } A := by
  have hlink : ℓ.thirdLink P 𝒳 𝔟 Y₁ { Z with oldField := F } =
      ℓ.thirdLink P 𝒳 𝔟 Y₁ { Z with oldField := F' } := by
    rw [thirdLink, thirdLink]
    congr 1
    funext i μ y
    by_cases hi : i ≤ C.k
    swap
    · exact (congrFun₂ (Data.piecewise_apply_of_not_le _ _ hi) μ y).trans
        (congrFun₂ (Data.piecewise_apply_of_not_le _ _ hi) μ y).symm
    by_cases hb : (μ, y) ∈ ℓ.toDomainSeq.layerBonds i hi
    · exact (Data.piecewise_apply_of_mem hi hb).trans ((gluedLabelData_congr_oldField
        (b := (μ, y)) (hF i hi _ hb)).trans (Data.piecewise_apply_of_mem hi hb).symm)
    · exact (Data.piecewise_apply_of_notMem hi hb).trans
        (Data.piecewise_apply_of_notMem hi hb).symm
  rw [thirdConfig, thirdConfig, hlink]
  exact DomainSeq.linkMinimiser_congr ℓ.ord_le (ℓ.Ω_of_lt _ n.lt_succ_self)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (Y := univ) (fun _ _ ↦ subset_univ _)
    (subset_univ _) (fun i hi _ b _ hb ↦ gluedLabelData_congr_oldField fun h ↦
      congrArg ((↑) : G.carrier → GLN) (hF i hi b hb h)) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end AreSmallOld

end Label

end CoreLean.WilsonLoop
