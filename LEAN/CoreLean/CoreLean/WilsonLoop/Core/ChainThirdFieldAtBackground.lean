module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ChainOuterDomain
public import CoreLean.WilsonLoop.Core.ChainThirdField
public import CoreLean.WilsonLoop.Core.CubeSourceFieldOnSupport
public import CoreLean.WilsonLoop.Core.StageLocality
public import CoreLean.WilsonLoop.Core.ThirdConstraintClose
public import CoreLean.WilsonLoop.Core.ThirdLinkInnerDomain
public import CoreLean.WilsonLoop.Core.WilsonTailAtData

/-!
# The third field of the chain at the new background

At the pair of the member `U_{1,2}` and at the parameters one the third field `𝐇₁` of the chain is
the form `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` of `lem:third-link-identity` (Core `lem:cut-source`, last
sentence).  This is the first expansion of `def:term-pieces` at the parameters one
(`lem:term-pieces`(i)).

## Main definitions

* `Label.IsThirdFieldData`: the data which `𝐇₁` reads at a pair are those at the new background.

## Main statements

* `Label.AreSmallOld.pairSource_apply_congr_supportPlus`: at the sites of `W` the source reads the
  configuration on the bonds of `W⁺`.
* `Label.RChoice.ThirdLinkHyp.exists_thirdFieldRows_mem`: the constraint field of `𝐇₁` at the bonds of the
  layers in `W⁺` lies in `𝔤` and is at most `480 L α₁`.
* `Label.RChoice.ChainHyp.thirdFieldRows_eq`: on the bonds of the layers in `W` it is
  `𝖻(𝖵^{(0)}, 𝖵^{(0)}_{1,2})`.
* `Label.RChoice.ChainHyp.exists_thirdField_eq_thirdLinkForm`: the third field.

## Implementation notes

* **The components beyond `W⁺`.**  A component of `𝒳` can contain sites outside `W⁺`, where the data
  are the prescribed data of layer zero.  All statements are on the bonds and sites of `W` and `W⁺`.
* **The Dirichlet domain** is `D`, here `Ω₁` with one layer of cubes of the side `M a₀`; the Core has
  cubes of the side `M_c a₀` (`def:chain-fields`).  The form of the third link, which is formed with
  the support `W`, is that of `D` (`thirdLinkForm_eq_solution_of_support`).

## References

* Core `def:chain-fields`, `eq:chain-fields`, `eq:cut-source`, `lem:cut-source`,
  `lem:third-link-identity`, `def:term-pieces`, `lem:term-pieces`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkFamilies WalkLocal
  RetainedVariational BlockFormDirichlet PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N}

/-! ### The source -/

/-- **At the sites of `W` the source reads the configuration on the bonds of `W⁺`, and the second
entry at the bond** (Core `eq:cut-source`).  Where `θ = 1` the source is the second entry; where
`θ ≠ 1` the sites which it reads lie in a component outside `𝒲₂`, hence in `Ω₁`. -/
theorem AreSmallOld.pairSource_apply_congr_supportPlus
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G}
    {hL : 28 ≤ C.L} {θ θ₁ : Site C.size → ℝ} {U U' : Config N C.size} {J J' : Form1 N C.size}
    (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁) (he : 1 ≤ 𝔟.eMc) {x : Site C.size} {μ : Fin 4}
    (hU : EqOnBondsIn ℓ.supportPlus U U') (hJ : J μ x = J' μ x) :
    h𝒳.pairSource 𝔟 hL θ θ₁ U J μ x = h𝒳.pairSource 𝔟 hL θ θ₁ U' J' μ x := by
  by_cases h9 : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))
  swap
  · rw [pairSource_apply_eq_zero hθ he h9, pairSource_apply_eq_zero hθ he h9]
  by_cases h1 : θ x = 1
  · rw [pairSource, pairSource, Form1.cast_apply_eq, Form1.cast_apply_eq, cutSource, cutSource,
      Form1.cast_apply_cast, Form1.cast_apply_cast, hJ]
    simp [h1]
  obtain ⟨X, hX, -, hsub⟩ := h𝒳.exists_siteNbhd_subset_unionSites 𝔟 hL h9
  refine pairSource_apply_congr he (hU.mono fun z hz ↦ ?_) hJ
  have hzY : z ∈ ℓ.chainOuterRegion P 𝒳 := by
    refine mem_compl.2 fun hzW ↦ h1 (hθ.eq_one x ?_)
    obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
    obtain rfl := mem_singleton.1 hy
    exact mem_siteNbhd.2 ⟨z, hzW, (Blocks.dinf_comm _ _).trans_le
      (hzy.trans (Nat.le_mul_of_pos_left _ (by norm_num)))⟩
  exact ℓ.hasCollar_supportPlus z z (h𝒳.treatedRegion_inter_chainOuterRegion_subset
    (mem_inter.2 ⟨mem_treatedRegion.2 ⟨X, hX, hsub hz⟩, hzY⟩)) (by simp)

/-- **The operator `G̃` reads its source on the Dirichlet domain only** (Core, the remark after
`def:chain-fields`). -/
private theorem projectedGreen_congr_source {S : SeqDom} {hG : G.LieInput}
    {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {J f f' : Form1 N (SequenceAverages.N0 S)}
    (h : ∀ i x, x ∈ S.ef ⁻¹' Ω → f i x = f' i x) :
    retainedSecondProjectedGreen hG Ω U J f = retainedSecondProjectedGreen hG Ω U J f' := by
  have hp : piF1 hG (S.ef ⁻¹' Ω) f = piF1 hG (S.ef ⁻¹' Ω) f' := funext fun i ↦
    Set.indicator_congr (s := bondsOf (S.ef ⁻¹' Ω) i) (f := fun y ↦ piProj hG (f i y))
      fun y hy ↦ congrArg (piProj hG) (h i y hy.1)
  rw [← retained_nested_projected_green_compress, hp, retained_nested_projected_green_compress]

/-! ### The constraint field -/

/-- A bond of the layers in `W⁺` lies in a union of cells of its scale in `W⁺`. -/
private theorem exists_cellRegion {eW : ℕ} {hw : eW ≤ C.eM}
    {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      C.bondsWithin c.scale c.2.1 ℓ.supportPlus) :
    ∃ Z ⊆ ℓ.supportPlus, (C.cells c.scale c.2.1).IsUnion Z ∧
      (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ C.bondsWithin c.scale c.2.1 Z := by
  by_cases h0 : c.scale = 0
  · exact ⟨_, Subset.rfl, CubeGrid.isUnion_of_side_eq_one
      ((Scales.cells_side ..).trans ((congrArg (C.L ^ ·) h0).trans (pow_zero _))) _, hc⟩
  · refine ⟨C.bondCells c.2.1 (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c),
      ℓ.hasCollar_supportPlus.bondCells_subset C.two_mul_L_le_mul_pow_eM c.2.1
        (Nat.one_le_iff_ne_zero.2 h0) le_rfl (Scales.mem_bondsMeeting.2
          ((DomainSeq.mem_layerBonds _).1
            ((ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c)).1),
      C.isUnion_bondCells _ _, Scales.mem_bondsWithin.2
        ⟨C.centre_mem_bondCells_left _ _, C.centre_mem_bondCells_right _ _⟩⟩

/-- The bonds with both ends off a set are those which do not meet it. -/
private theorem mem_bondsWithin_compl_iff {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    {Z : Finset (Site C.size)} : b ∈ C.bondsWithin i hi Zᶜ ↔ b ∉ C.bondsMeeting i hi Z := by
  rw [Scales.mem_bondsWithin, Scales.mem_bondsMeeting, not_or, mem_compl, mem_compl]

/-- **A bond which does not lie in the sets `X^{∼-1}` does not meet the sets `X^{∼-2}`** (Core, the
remark after `def:chain-fields`). -/
private theorem mem_bondsWithin_compl_of_notMem_interiorBonds
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∉ ℓ.interiorBonds 𝒳 i hi)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    b ∈ C.bondsWithin i hi (ℓ.componentInterior X 2)ᶜ := by
  refine mem_bondsWithin_compl_iff.2 fun h ↦
    hb (mem_biUnion.2 ⟨X, hX, Scales.mem_bondsWithin.2 ?_⟩)
  have hd : Blocks.dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤
      C.M * C.R n * C.L ^ n := by
    have h₀ : Blocks.dinf ((C.cells i hi).centre b.2)
        ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ i :=
      (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    have h₁ := C.two_mul_pow_le_M_mul_R_mul_pow n n
    have h₂ := Nat.pow_le_pow_right C.L_pos hin
    omega
  rcases Scales.mem_bondsMeeting.1 h with h | h
  · exact ⟨componentInterior_anti X (by norm_num) h, mem_componentInterior_of_dinf_le h hd⟩
  · exact ⟨mem_componentInterior_of_dinf_le h ((Blocks.dinf_comm _ _).trans_le hd),
      componentInterior_anti X (by norm_num) h⟩

/-- **The bonds which the constraint reads at a bond off the sets `X^{∼-1}` do not meet the sets
`X^{∼-2}`.** -/
private theorem notMem_bondsMeeting_of_uses {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {eW : ℕ}
    {hw : eW ≤ C.eM} {c b : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∉
      ℓ.interiorBonds 𝒳 c.scale c.2.1)
    (hb : criticalRegularConstraintUses (ℓ.toDomainSeq.reblock eW hw).toSeqDom c b)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    (b.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite b) ∉
      C.bondsMeeting b.scale b.2.1 (ℓ.componentInterior X 2) := by
  have hcn : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self)
    ((ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c)
  have hU : (C.cells c.scale c.2.1).IsUnion (ℓ.componentInterior X 2)ᶜ :=
    ((isUnion_cells_componentInterior X 2).of_dvd
      (Scales.cells_side_dvd_cells c.2.1 ℓ.ord_le hcn)).compl
  exact mem_bondsWithin_compl_iff.1 (DomainSeq.mem_bondsWithin_of_uses hU
    (mem_bondsWithin_compl_of_notMem_interiorBonds hcn hc hX) hb).2

/-- The regions `D_i` of the stages lie in the second shrink, for every `i`. -/
private theorem stageDomain_subset_componentInterior_two {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (i : ℕ) : ℓ.stageDomain P X i ⊆ ℓ.componentInterior X 2 := by
  rcases lt_or_ge i (P.oldOrder n) with hlt | hge
  · rw [stageDomain_eq_empty_of_lt hlt]
    exact empty_subset _
  rcases lt_or_ge i n with hlt | hge'
  · exact hX.stageDomain_subset_componentInterior_two hge hlt
  · rw [stageDomain_eq_empty_of_le hge']
    exact empty_subset _

section Rows

variable [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)}

/-- **The data which the third field reads at a pair are those at the new background** (Core
`def:chain-pair`(i), `prop:chain-real`): on the bonds of the layers of the label in `W⁺` the averages
of the configuration `c₂` are those of `U_{1,2}`, and in the sets `X^{∼-1}` the data `𝖵^{(0)}[𝐔]` are
`𝖵^{(0)}`. -/
def IsThirdFieldData (hρ : ρ.TreatsSmallOld P) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (V W₀ V₀ : Data G C.toScales) (Vc : ComplexData N C.toScales) (c₂ : Config N C.size) : Prop :=
  ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi ℓ.supportPlus →
    C.complexAverages c₂ i b.1 b.2 =
        (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toComplex i b.1 b.2 ∧
      (b ∈ ℓ.interiorBonds ρ.treated i hi → Vc i b.1 b.2 = V₀.toComplex i b.1 b.2)

variable {Vc : ComplexData N C.toScales} {c₂ : Config N C.size}

omit [NeZero N] in
/-- The constraint field at a bond in a set `X^{∼-1}`, for the data at the new background. -/
private theorem IsThirdFieldData.rows_apply (hdata : IsThirdFieldData hρ 𝔟 hL V W₀ V₀ Vc c₂)
    {eW : ℕ} {hw : eW ≤ C.eM} {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      C.bondsWithin c.scale c.2.1 ℓ.supportPlus)
    (hcX : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      ℓ.interiorBonds ρ.treated c.scale c.2.1) :
    ℓ.thirdFieldRows hw ρ.treated Vc c₂ c =
      principalConstraintField (ℓ.toDomainSeq.reblock eW hw).toSeqDom
        (V₀.toLayer (ℓ.toDomainSeq.reblock eW hw))
        ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer
          (ℓ.toDomainSeq.reblock eW hw)) c := by
  obtain ⟨Z, hZW, hZ, hcZ⟩ := exists_cellRegion hc
  obtain ⟨X, hX, hcX'⟩ := mem_biUnion.1 hcX
  have hcn : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self)
    ((ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c)
  have hXu : (C.cells c.scale c.2.1).IsUnion (ℓ.componentInterior X) :=
    (isUnion_cells_componentInterior X 1).of_dvd
      (Scales.cells_side_dvd_cells c.2.1 ℓ.ord_le hcn)
  refine (ite_eq_left hcX).trans (retained_principal_constraint_local _ _ _ _ c (fun b hb ↦ ?_)
    fun b hb ↦ ?_)
  all_goals
    have h := hdata _ b.2.1 _ ((ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite b)
      (Scales.bondsWithin_mono hZW (DomainSeq.mem_bondsWithin_of_uses hZ hcZ hb).2)
  · exact h.2 (mem_biUnion.2 ⟨X, hX, (DomainSeq.mem_bondsWithin_of_uses hXu hcX' hb).2⟩)
  · exact h.1

/-- **The constraint field of `𝐇₁` at the new background is small** (Core `eq:third-constraint`,
`lem:landau-constraint`(ii)): on the bonds of the layers in `W⁺` it lies in `𝔤`, and
`a_j‖𝔟₁‖ ≤ 480 L α₁`, if `ε₁` and `α₁` are at most a number which depends on `G` and `L` only. -/
theorem RChoice.ThirdLinkHyp.exists_thirdFieldRows_mem (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) :
    ∃ c₀ > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P}
      {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales} {Vc : ComplexData N C.toScales}
      {c₂ : Config N C.size}, ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀ →
      0 ≤ ε₁ → ε₁ ≤ c₀ → 0 ≤ α₁ → α₁ ≤ c₀ → IsThirdFieldData hρ 𝔟 hL V W₀ V₀ Vc c₂ →
      ∀ {eW : ℕ} {hw : eW ≤ C.eM} {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom},
      (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
        C.bondsWithin c.scale c.2.1 ℓ.supportPlus →
      ℓ.thirdFieldRows hw ρ.treated Vc c₂ c ∈ G.lie ∧
        c.ac * ‖ℓ.thirdFieldRows hw ρ.treated Vc c₂ c‖ ≤ 480 * L * α₁ := by
  obtain ⟨c₀, hc₀, H⟩ := DomainSeq.exists_principalConstraintField_toLayer_le G L
  refine ⟨c₀, hc₀, ?_⟩
  intro C hCL n ℓ P 𝔟 hL ρ hρ ε₁ α₀ α₁ V W₀ V₀ Vc c₂ H₀ hε hεc hα hαc hdata eW hw c hc
  by_cases hcX : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      ℓ.interiorBonds ρ.treated c.scale c.2.1
  swap
  · have h0 : ℓ.thirdFieldRows hw ρ.treated Vc c₂ c = 0 := ite_eq_right hcX
    rw [h0, norm_zero, mul_zero]
    exact ⟨G.zero_mem_lie, by positivity⟩
  obtain ⟨Z, hZW, hZ, hcZ⟩ := exists_cellRegion hc
  have hreg : V₀.IsInteriorRegular (ℓ.toDomainSeq.reblock eW hw) Z c₀ :=
    (H₀.isRegularData.isInteriorRegular 𝔟.hr hε).mono hZW hεc
  rw [hdata.rows_apply hc hcX]
  refine H (D := ℓ.toDomainSeq.reblock eW hw) hCL ?_ hα hαc hreg c hZ hcZ
    fun i hi _ b hb hbZ ↦ ?_
  · rw [DomainSeq.reblock_mul_pow C.toScales hw]
    exact C.two_mul_L_le_mul_pow_eM
  · exact (bondDeviation_le_ofReal_iff hα).2
      (H₀.norm_sub_one_le i hi b hb (Scales.bondsWithin_mono hZW hbZ))

/-- **On the bonds of the layers in `W` the constraint field of `𝐇₁` is `𝖻(𝖵^{(0)}, 𝖵^{(0)}_{1,2})`**
(Core, the remark after `def:chain-fields`): off the sets `X^{∼-1}` the averages of `U_{1,2}` are the
data `𝖵^{(0)}` (`lem:third-link-identity`), so that both fields vanish. -/
theorem RChoice.ChainHyp.thirdFieldRows_eq
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hdata : IsThirdFieldData hρ 𝔟 hL V W₀ V₀ Vc c₂) {eW : ℕ} {hw : eW ≤ C.eM}
    {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (hc : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      C.bondsWithin c.scale c.2.1 ℓ.supportPlus) :
    principalConstraintField (ℓ.toDomainSeq.reblock eW hw).toSeqDom
        ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
          (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀))).toLayer
            (ℓ.toDomainSeq.reblock eW hw))
        ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer
          (ℓ.toDomainSeq.reblock eW hw)) c =
      ℓ.thirdFieldRows hw ρ.treated Vc c₂ c := by
  obtain ⟨Z, hZW, hZ, hcZ⟩ := exists_cellRegion hc
  have hbW {b : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
      (hb : criticalRegularConstraintUses (ℓ.toDomainSeq.reblock eW hw).toSeqDom c b) :
      (b.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite b) ∈
        C.bondsWithin b.scale b.2.1 ℓ.supportPlus :=
    Scales.bondsWithin_mono hZW (DomainSeq.mem_bondsWithin_of_uses hZ hcZ hb).2
  have hpw {b : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
      (hb : criticalRegularConstraintUses (ℓ.toDomainSeq.reblock eW hw).toSeqDom c b) :
      Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
          (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)) b.scale b.1.2.2
            ((ℓ.toDomainSeq.reblock eW hw).lbondSite b) =
        V₀ b.scale b.1.2.2 ((ℓ.toDomainSeq.reblock eW hw).lbondSite b) :=
    Data.piecewise_apply_of_mem b.2.1 (hbW hb)
  by_cases hcX : (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      ℓ.interiorBonds ρ.treated c.scale c.2.1
  · rw [hdata.rows_apply hc hcX]
    exact retained_principal_constraint_local _ _ _ _ c
      (fun b hb ↦ congrArg Subtype.val (hpw hb)) fun _ _ ↦ rfl
  · refine Eq.trans ((retained_principal_constraint_local _ _ _ _ c (fun b hb ↦ ?_)
      fun _ _ ↦ rfl).trans (principalConstraintField_self _ _ c)) (ite_eq_right hcX).symm
    refine (congrArg Subtype.val (hpw hb)).trans (congrArg Subtype.val ?_)
    have hbl := (ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite b
    refine H.averages_chainCutField_eq_label H₀
      (H.isOfMinimiser.minimiserUniquenessHyp_chainCutSeq hK hρ hL) b.2.1 hbl (hbW hb)
      (fun h ↦ ?_) fun X hX h ↦ ?_
    · obtain ⟨X, hX, hbX⟩ : ∃ X ∈ ρ.treated, (b.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite b) ∈
          C.bondsMeeting b.scale b.2.1 (ℓ.treatedBox P X) := by
        rcases Scales.mem_bondsMeeting.1 h with h | h <;>
          obtain ⟨X, hX, hx⟩ := mem_treatedBoxRegion.1 h
        · exact ⟨X, hX, Scales.mem_bondsMeeting.2 (Or.inl hx)⟩
        · exact ⟨X, hX, Scales.mem_bondsMeeting.2 (Or.inr hx)⟩
      exact notMem_bondsMeeting_of_uses hcX hb hX (Scales.bondsMeeting_mono
        (hρ X hX).treatedBox_subset_componentInterior_two hbX)
    · exact notMem_bondsMeeting_of_uses hcX hb hX (Scales.bondsMeeting_mono
        (stageDomain_subset_componentInterior_two (hρ X hX) _) h)

end Rows

/-! ### The third field -/

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

omit [ConnectedSpace G.carrier] in
/-- **`D` is a support of the sequence of the label** (Core, `def:support`): it contains the sites
within `R₂ M₁ a₁ ≤ M a₀` of `Ω₁`. -/
private theorem _root_.CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_walkDomain
    {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K)
    {n : ℕ} (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support K.eM₁ h.eM₁_le K.R₂, W.sites = ℓ.walkDomain := by
  refine ⟨⟨ℓ.walkDomain, isUnion_walkDomain h.eM₁_le_eM, fun x y hy hxy ↦
    ℓ.mem_walkDomain_of_dinf_le hy (hxy.trans ?_)⟩, rfl⟩
  calc K.R₂ * C.L ^ K.eM₁ * C.L ≤ C.L ^ 𝔟.eMc * C.L := Nat.mul_le_mul_right _ h.R₂_mul_M₁_le
    _ = C.L ^ (𝔟.eMc + 1) := (pow_succ _ _).symm
    _ ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)

/-- **The third field of the chain at the pair of `U_{1,2}`** (Core, `lem:cut-source`, last sentence,
`def:chain-fields` at the parameters `(1, …, 1)`, in the proof of `lem:term-pieces`(i)).  For a block
size of the walks above a cutoff `w₀`, and given `κ`, `γ` and the radius `a` of the fixed point of
`prop:fixed-points`, there is `c > 0` with the following property.  Let the hypotheses of the chain
and of `lem:third-link-identity` hold with `ε₁, α₀, α₁ ≤ c`, let the families of the sequence of the
label have the Dirichlet domain `D`, and let `c₂` be a configuration with values in `Gᶜ` which is
`U_{1,2}` on the bonds of `W⁺`, with the data of `IsThirdFieldData`.  Then `𝐇₁` at the pair
`(c₂, J(c₂))`, with the parameters one, is `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})`. -/
theorem RChoice.ChainHyp.exists_thirdField_eq_thirdLinkForm (hG : G.LieInput) (R₀ : SeqDom)
    (hL₀ : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w → ∀ {κ γ a : ℝ}, 0 < κ → 0 < γ →
      0 < a → ∃ c > 0,
    ∀ {C : CubeSystem}, C.L = R₀.L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P}
      {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {PN : PropagatorNumbers C.L K'.R₂} {ε₁ α₀ α₁ c₀ : ℝ}
      {V W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)},
      ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn →
      ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀ → 0 < α₀ → 0 ≤ α₁ →
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → K.IsMoveSmall G C.L → 0 ≤ K.Cpf →
      HasExpansionFixedPoint K' 𝔟.hr 𝔟.hG PN K a → HasPairData 𝔟.hG C.L K'.eM₁ K'.R₂ PN.R₁ c₀ →
      HasLieValuedAverages 𝔟.hG C.L c₀ → HasBondLift G C.L c₀ → HasLieValuedBondLift G C.L c₀ →
      α₀ ≤ c₀ → ε₁ ≤ c → α₀ ≤ c → α₁ ≤ c →
      (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ W.w * R₀.L ≤ R₀.L ^ C.eM →
    ∀ (hw : W.w ≤ C.eM)
      {E : ParameterFamilies (ℓ.toDomainSeq.reblock W.w hw).toSeqDom 𝔟.hG C.eM n κ},
      W.IsSupplied γ E → E.ΩD = ℓ.supportDomain →
    ∀ {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {s₁ : (C.pi n ℓ.ord_le).Idx → ℂ},
      (∀ i ∉ ℓ.labelFieldCentre ρ.treated Y₂, s₁ i = 1) →
    ∀ {Vc : ComplexData N C.toScales} {c₂ : Config N C.size}, (∀ μ x, c₂ μ x ∈ G.complexified) →
      (∀ b ∈ bondsIn ℓ.supportPlus,
        c₂ b.1 b.2 = (hρ.chainCutField 𝔟 hL V W₀).toConfig b.1 b.2) →
      IsThirdFieldData hρ 𝔟 hL V W₀ V₀ Vc c₂ →
      AreSmallOld.thirdField hρ hL 𝔟 Y₂ s₁ E Vc
          (PairFrame.ofPair c₂ (current (C.spacing 0 : ℂ) 𝔟.hG c₂)) =
        ℓ.thirdLinkForm 𝔟 V₀ (hρ.chainCutField 𝔟 hL V W₀) (2 * α₁) K.a₅ := by
  obtain ⟨w₁, h₁⟩ := DomainSeq.exists_paramCubeSourceField_eq_solution hG R₀ hL₀
  obtain ⟨w₂, c₂', hc₂', C₀, hC₀, h₂⟩ :=
    ParameterFamilies.exists_projectedGreen_current_le hG R₀ hL₀
  obtain ⟨c₃, hc₃, h₃⟩ := RChoice.ThirdLinkHyp.exists_thirdFieldRows_mem G R₀.L
  refine ⟨max w₁ w₂, fun W hW κ γ a hκ hγ ha ↦ ?_⟩
  obtain ⟨c₁, hc₁, h⟩ := h₁ W ((le_max_left _ _).trans hW) hκ hγ ha
  have hden : 0 < C₀ + 480 * R₀.L + 1 := by positivity
  refine ⟨min (min c₁ c₂') (min c₃ (c₁ / (C₀ + 480 * R₀.L + 1))), by positivity, ?_⟩
  intro C hCL n ℓ P 𝔟 hL ρ hρ K' Kd K PN ε₁ α₀ α₁ c₀ V W₀ V₀ VΛ Vn H H₀ hα₀ hα₁ hK hKm hCpf hE hP hQ
    hI hI' hα₀c hε hα₀s hα₁s hb hw E hEs hEΩ Y₂ s₁ hs₁ Vc c₂ hc₂ hc₂U hdata
  simp only [le_min_iff] at hε hα₀s hα₁s
  obtain ⟨⟨hα₀1, hα₀2⟩, -, hα₀4⟩ := hα₀s
  obtain ⟨-, hα₁3, hα₁4⟩ := hα₁s
  rw [le_div_iff₀ hden] at hα₀4 hα₁4
  have hL0 : 0 < R₀.L := by omega
  have he : 1 ≤ 𝔟.eMc := H.isOfMinimiser.one_le_eMc hL
    (by have := PN.collar_add_six_le_R₂; omega)
  have hΩ : ∀ j, n < j → ℓ.toDomainSeq.toSeqDom.Ω j = ∅ := fun j hj ↦ by
    rw [DomainSeq.toSeqDom_Ω, show ℓ.toDomainSeq.Ω j = ∅ from ℓ.Ω_of_lt j hj, Scales.toTorus_empty]
    rfl
  have hwalk : IsWalkSupport ℓ.toDomainSeq.toSeqDom n W.w (200 * R₀.L + 1) E.ΩD
      (ℓ.toDomainSeq.toSeqDom.ef ⁻¹' C.toTorus ℓ.supportPlus) := by
    rw [hEΩ]
    refine isWalkSupport_toTorus ℓ.toDomainSeq subset_rfl le_rfl ℓ.walkDomain_subset_support
      (le_trans ?_ (hb.trans_eq (congrArg (· ^ C.eM) hCL.symm)))
    rw [hCL]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
    nlinarith only [hL₀]
  -- `U_{1,2}` is regular on `W⁺` with `α₀`, and its source term is small
  have hreg : RetainedBaseFieldBounds (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG
      (ℓ.toDomainSeq.toSeqDom.ef ⁻¹' C.toTorus ℓ.supportPlus)
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0) α₀ := by
    rw [DomainSeq.ef_preimage_toTorus]
    exact H.retainedBaseFieldBounds_chainCutField hα₀.le _ hρ.Ω_subset_chainOldΩ
  have hGJ := h₂ W.w ((le_max_right _ _).trans hW) (Q := ℓ.toDomainSeq.toSeqDom) hΩ hCL le_rfl hb hw
    (WalkLocal.retained_base_cells hw) (E := E) hwalk
    ((LatticeKappa.isGField_cast _).2 (hρ.chainCutField 𝔟 hL V W₀).isGField_toConfig) hα₀.le hα₀2
    hreg
  -- the source at `c₂` and the source of `lem:cut-source` agree on `W`
  have hθ : ℓ.IsChainCut P ρ.treated 𝔟.eMc (ℓ.chainCutoff P ρ.treated 𝔟.eMc (11 / 2))
      (ℓ.chainCutoff P ρ.treated 𝔟.eMc (15 / 2)) := isChainCut_chainCutoff
  have hsrc : retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG E.ΩD
      ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
      (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
      (Form1.cast ℓ.toDomainSeq.size_eq_N0 (AreSmallOld.smoothPairSource hρ 𝔟 hL c₂
        (current (C.spacing 0 : ℂ) 𝔟.hG c₂))) =
      retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG E.ΩD
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
        (hρ.chainLiftSource 𝔟 hL V W₀ (ℓ.chainCutoff P ρ.treated 𝔟.eMc (11 / 2))
          (ℓ.chainCutoff P ρ.treated 𝔟.eMc (15 / 2))) := by
    refine projectedGreen_congr_source (S := ℓ.toDomainSeq.toSeqDom) fun i x hx ↦ ?_
    rw [hEΩ] at hx
    have hx' : x.cast ℓ.toDomainSeq.size_eq_N0.symm ∈ ℓ.support := by
      have h' : x ∈ ℓ.toDomainSeq.toSeqDom.ef ⁻¹' C.toTorus ℓ.walkDomain := hx
      rw [DomainSeq.ef_preimage_toTorus, Site.mem_image_cast, mem_coe] at h'
      exact ℓ.walkDomain_subset_support h'
    refine (Form1.cast_apply_eq _ _ _ _).trans (Eq.trans ?_ ((congrFun (congrFun
      AreSmallOld.cast_pairSource_chainCutField i) x).symm.trans (Form1.cast_apply_eq _ _ _ _)).symm)
    refine AreSmallOld.pairSource_apply_congr_supportPlus hθ he hc₂U ?_
    refine current_congr_of_eqOnBondsIn _ _ hc₂U (b := (i, _))
      (innerBondsIn_mono (fun y hy ↦ ?_) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self _) i))
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
    obtain rfl := mem_singleton.1 hz
    exact ℓ.mem_supportPlus_of_mem_support_of_dinf_le hx'
      (hyz.trans (Nat.mul_pos (pow_pos C.L_pos _) C.L_pos))
  -- the comparison, for a domain which is a variable
  have key : ∀ Ω, Ω = E.ΩD → ∀ (C' : Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
        retainedLayerBonds ℓ.toDomainSeq.toSeqDom Ω → Matrix (Fin N) (Fin N) ℂ)
      (F : Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
        Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom) →
          Form1 N (SequenceAverages.N0 ℓ.toDomainSeq.toSeqDom)),
      IsFixedPointPair (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG Ω
        ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
        (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) a C' F →
      landauFieldNorm ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
          (fun _ ↦ 1) (retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG E.ΩD
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
            (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
              ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
            (Form1.cast ℓ.toDomainSeq.size_eq_N0 (AreSmallOld.smoothPairSource hρ 𝔟 hL c₂
              (current (C.spacing 0 : ℂ) 𝔟.hG c₂)))) ≤ c₁ →
      Form1.cast ℓ.toDomainSeq.size_eq_N0 (AreSmallOld.thirdField hρ hL 𝔟 Y₂ s₁ E Vc
          (PairFrame.ofPair c₂ (current (C.spacing 0 : ℂ) 𝔟.hG c₂))) =
        retainedNestedDirichletSolution (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG Ω
          ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
          (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)) C' F
          (principalConstraintField ℓ.toDomainSeq.toSeqDom
            ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
              (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀))).toLayer ℓ.toDomainSeq)
            ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq))
          (retainedSecondProjectedGreen (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG Ω
            ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0)
            (current (aC ℓ.toDomainSeq.toSeqDom) 𝔟.hG
              ((hρ.chainCutField 𝔟 hL V W₀).toConfig.cast ℓ.toDomainSeq.size_eq_N0))
            (Form1.cast ℓ.toDomainSeq.size_eq_N0 (AreSmallOld.smoothPairSource hρ 𝔟 hL c₂
              (current (C.spacing 0 : ℂ) 𝔟.hG c₂)))) := by
    rintro _ rfl C' F hF hsmall
    have hfield : AreSmallOld.thirdField hρ hL 𝔟 Y₂ s₁ E Vc
        (PairFrame.ofPair c₂ (current (C.spacing 0 : ℂ) 𝔟.hG c₂)) =
          (ℓ.toDomainSeq.reblock W.w hw).paramCubeSourceField E (ℓ.labelFieldCentre ρ.treated Y₂) s₁
            (PairFrame.ofPair c₂ (current (C.spacing 0 : ℂ) 𝔟.hG c₂))
            (AreSmallOld.smoothPairSource hρ 𝔟 hL c₂ (current (C.spacing 0 : ℂ) 𝔟.hG c₂))
            (ℓ.thirdFieldRows hw ρ.treated Vc c₂) := by
      rw [AreSmallOld.thirdField, PairFrame.pairConfig_ofPair, PairFrame.pairEntry_ofPair]
    rw [hfield]
    refine h hCL (D := ℓ.toDomainSeq) (hn := ℓ.ord_le) hΩ le_rfl hb C.two_mul_L_le_mul_pow_eM hw hEs
      ℓ.hasCollar_supportPlus (hEΩ.le.trans
        (Scales.toTorus_mono (ℓ.walkDomain_subset_support.trans ℓ.support_subset_supportPlus))) hwalk
      hα₀.le hα₀1 hreg hc₂ hc₂U hs₁ hF hc₁.le le_rfl (fun c hc ↦ ?_) (fun c hc ↦ ?_) hsmall
    · have hrow := h₃ hCL H₀ H.ε₁_pos.le hε.2.1 hα₁ hα₁3 hdata (hw := hw)
        (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)
      have h0 := mul_nonneg hα₁ hC₀
      refine ⟨GaugeGroup.lie_subset_lieC hrow.1, hrow.2.trans ?_⟩
      linarith only [hα₁4, h0, hα₁]
    · refine H.thirdFieldRows_eq H₀ hK hdata (hw := hw) ?_
      rw [hEΩ] at hc
      exact Scales.bondsWithin_mono (ℓ.walkDomain_subset_support.trans ℓ.support_subset_supportPlus)
        (DomainSeq.mem_retainedLayerBonds_toTorus_iff.1 hc)
  -- the form of the third link on `D`
  obtain ⟨T, hT⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_walkDomain ℓ
  obtain ⟨⟨C', F, hF⟩, hsrc', hform⟩ := H.thirdLinkForm_eq_solution_of_support H₀ hα₀ hα₁ hK hKm hCpf ha
    hE hP hQ hI hI' hα₀c hθ T (hT.subset.trans ℓ.walkDomain_subset_support)
    fun h ↦ hT.trans (ℓ.walkDomain_of_ord_eq_zero h)
  have hTΩ : C.toTorus T.sites = E.ΩD := by
    rw [hT]
    exact hEΩ.symm
  rw [← hTΩ] at hGJ hsrc
  refine (Form1.castₗ ℓ.toDomainSeq.size_eq_N0).injective
    ((key (C.toTorus T.sites) hTΩ C' F hF ?_).trans ?_)
  · rw [← hTΩ, hsrc, ← hsrc']
    have h0 : 0 ≤ α₀ * (480 * R₀.L) := by positivity
    refine hGJ.trans ?_
    linarith only [hα₀4, h0, hα₀]
  · refine Eq.trans ?_ (hform hF).symm
    exact congrArg (retainedNestedDirichletSolution (S := ℓ.toDomainSeq.toSeqDom) 𝔟.hG
      (C.toTorus T.sites) _ _ C' F _) hsrc

end CoreLean.WilsonLoop.Label

end
