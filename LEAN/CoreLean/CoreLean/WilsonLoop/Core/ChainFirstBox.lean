module

public import CoreLean.WilsonLoop.Core.BoxFrames
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.ChainFirstFrame
public import CoreLean.WilsonLoop.Core.ChainSecondLink
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.ComponentInterior

/-!
# The first configuration in one box

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
first configuration on `Y₂`", "The gauge of the base in a box" and "The two gauges of a box", for
the box `Λ_X` of one component `X ⊂ Y₃`.  The second configuration needs these facts for the
components in `Y₂` (`Label.AreSmallOld.exists_isSecondFrame`); the second field has its sources in
all the boxes of `Y₃` (the proof of `lem:boundary-field-second`: "they hold as well at the sites
within the distance `Ma_n` of such a box, and for `X`").

## Main definitions

* `Label.referenceTransform`: the transformation `u₀[𝐔]` of the boxes, continued by `1`.

## Main statements

* `Label.AreSmallOld.exists_complexAverage_firstConfig_eq`: the averages of the first configuration
  are its data, away from the boundary of `Y₃`.
* `Label.AreSmallOld.exists_isFirstConfigInBox`: the first configuration in a box, as in
  `Label.IsFirstConfigInBox`.

## References

* Core, `prop:second-configuration` (b) and its proof, `eq:second-frame-factor`,
  `eq:first-averages`, `eq:box-frame-field`, `eq:box-gauges-close`, `prop:box-pair`,
  `lem:box-gauge`, `lem:boundary-field-second`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label

variable (ℓ P 𝒳) in
/-- **The transformation `u₀[𝐔]` of the boxes** (Core, `def:box-pair`(iii), as the proof of
`prop:second-configuration` uses it), for the components of `𝒳` and continued by `1`, at the
averages of the configuration `U` and the centres `z X`. -/
def referenceTransform [NeZero N] (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (U : Config N C.size) :
    Site C.size → GLN :=
  ℓ.glueTransform 𝒳 fun X y ↦ 𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
      (LatticeSymm.ofSignedPerm (R X)) (z X) (C.complexAverages U n) y

omit [CompactSpace G.carrier] in
/-- The data `𝖵^Λ[𝐔]` on a bond of `T^{(n)}` with an end in a box are the field of the boxes. -/
theorem pairBoxData_of_mem_treatedBoxBonds {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ 𝒳) {VΛ : Config N (C.cellNum n)} {U : Config N C.size}
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.treatedBoxBonds P X) :
    ℓ.pairBoxData P.toOperationParams 𝒳 VΛ U n b.1 b.2 = VΛ b.1 b.2 := by
  have hbc : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 n ℓ.ord_le := mem_chainBoxBonds.2
    ⟨rfl, Scales.bondsMeeting_mono
      (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hb⟩
  rw [pairBoxData, ComplexData.piecewise_apply_of_mem ℓ.ord_le hbc, ComplexData.ofLayer,
    Pi.mulSingle_eq_same]

namespace AreSmallOld

/-- `u₀[𝐔]` at a point of `T^{(n)}` in a component. -/
theorem referenceTransform_centre [NeZero N] (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {U : Config N C.size}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {y : Site (C.cellNum n)}
    (hy : (C.cells n ℓ.ord_le).centre y ∈ (C.pi n ℓ.ord_le).unionSites X) :
    ℓ.referenceTransform P 𝒳 𝔫 R s z U ((C.cells n ℓ.ord_le).centre y) =
      𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) (z X)
          (C.complexAverages U n) y := by
  rw [referenceTransform, h𝒳.glueTransform_of_mem hX hy]
  exact congrArg _ (CubeGrid.cubeOf_centre (g := C.cells n ℓ.ord_le) y)

omit [CompactSpace G.carrier] in
/-- The cubes of `Y` which touch no cube outside `Y` contain the boxes of all the components in `Y`
(Core, the proof of `lem:boundary-field-second`: "a box of a component `X ⊂ Y₃` lies at a distance
of at least `6Ma_n` from the complement of `X`, hence of `Y₃`"). -/
theorem treatedBox_subset_unionSites_shrink (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {X Y : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) :
    ℓ.treatedBox P.toOperationParams X ⊆ (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y) :=
  ((h𝒳 X hX).treatedBox_subset_componentInterior_two.trans
    (componentInterior_subset_unionSites_shrink X)).trans (CubeGrid.unionSites_mono
      ((Cubes.shrink_anti_left one_le_two X).trans (Cubes.shrink_mono hXY 1)))

/-! ### The scale in a box -/

section Scale

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y X : Finset (C.pi n ℓ.ord_le).Idx}

omit [CompactSpace G.carrier] in
/-- The sites of a box have the scale `n` for the localised new sequence. -/
theorem sc_firstSetting_D'_of_mem_treatedBox (hX : X ∈ 𝒳) (hXY : X ⊆ Y) {x : Site C.size}
    (hx : x ∈ ℓ.treatedBox P.toOperationParams X) :
    (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq.sc x = n := by
  refine DomSeq.sc_eq_of_mem_of_succ_eq_empty _ (n := n) ?_ ?_
  · exact treatedBox_subset_newSeqOn_Ω hX hXY hx
  · exact coe_eq_empty.2 (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := 𝔟.eMc_le_eM) (hR := le_rfl)
      n.lt_succ_self)

omit [CompactSpace G.carrier] in
/-- The sites of a box have the scale `n` for the new sequence. -/
theorem sc_firstSetting_D_of_mem_treatedBox (hX : X ∈ 𝒳) (hXY : X ⊆ Y) {x : Site C.size}
    (hx : x ∈ ℓ.treatedBox P.toOperationParams X) :
    (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).D.toDomSeq.sc x = n := by
  refine DomSeq.sc_eq_of_mem_of_succ_eq_empty _ (n := n) ?_ ?_
  · exact (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Ω_subset _
      (treatedBox_subset_newSeqOn_Ω hX hXY hx)
  · exact coe_eq_empty.2 (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))

omit [CompactSpace G.carrier] in
/-- A point of `T^{(n)}` in a box is a point of the determining set of the localised sequence. -/
theorem bc_firstSetting_centre (hX : X ∈ 𝒳) (hXY : X ⊆ Y) {y : Site (C.cellNum n)}
    (hy : y ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X)) :
    bc (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq
      ((C.cells n ℓ.ord_le).centre y) = (C.cells n ℓ.ord_le).centre y := by
  rw [bc, sc_firstSetting_D'_of_mem_treatedBox hX hXY (mem_pointsIn.1 hy)]
  exact (C.toScales.centre_cubeOf_cells n ℓ.ord_le _).symm.trans
    (congrArg _ (CubeGrid.cubeOf_centre _))

omit [CompactSpace G.carrier] in
/-- The bonds of `T^{(n)}` with an end in a box are bonds of the layer `n` of the new sequence. -/
theorem mem_layerBonds_newSeqOn_of_mem_bondsMeeting_treatedBox (hX : X ∈ 𝒳) (hXY : X ⊆ Y)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)) :
    b ∈ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds n ℓ.ord_le := by
  have hΩ : (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  refine (DomainSeq.mem_layerBonds _).2 ⟨(Scales.mem_bondsMeeting.1 hb).imp
    (fun h ↦ treatedBox_subset_newSeqOn_Ω hX hXY h)
      fun h ↦ treatedBox_subset_newSeqOn_Ω hX hXY h, ?_, ?_⟩ <;>
  simp [hΩ]

end Scale

/-! ### The averages of the first configuration -/

variable [NeZero N]

/-- **The averages of the first configuration are its data** (Core, the proof of
`prop:second-configuration`, the third of the four facts of "The first configuration on `Y₂`"):
there is `c > 0`, depending on `G`, `r` and `L` only, such that, if `a^v_0` and the polydisc of the
centre are small in terms of `c`, the average `M^i(c₃)` is the datum `𝖵^Λ[𝐔]` of the first
configuration on the bonds of the layers of the new sequence with both ends in `Y₂ ∩ (W' ∪ 𝒵)`, for every set
`Y₂` of cubes with `Y_2^∼ ⊂ Y₃`. -/
theorem exists_complexAverage_firstConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
      {Wp : Finset (Site C.size)},
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
        (C.pi n ℓ.ord_le).unionSites Y →
      (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
        (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v c →
      ∀ {Cfl Cl e : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ : Site C.size → GLN},
      h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃ →
      ∀ (i : ℕ) (hi : i ≤ C.k),
      ∀ b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi,
      b ∈ C.bondsWithin i hi
        ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      C.complexAverage i hi (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
        ((C.pi n ℓ.ord_le).unionSites Y) Z A) b.1 b.2 =
          ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config i b.1 b.2 := by
  obtain ⟨c, hc, hav⟩ := DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L
  refine ⟨c, hc, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z Wp hY₂ hYp hcol ha₀ hBd hsm Cfl Cl e B 𝔄 y₃ A k₃ hF
    i hi b hb hbY
  have hYY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hdef := hF.isDefined
  have hsupp : (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y := hYp
  have h := hav (S := C.toScales) hCL hmT
    (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)) _
    hcol ν.a₀v (h𝒳.firstLink 𝔫.toBoundaryParams hL Z) ha₀ hsm.a₀v_le hBd hsm.radius_le
    hsm.bound_mul_radius_le _ (hsupp ▸ hdef)
    i hi b hb (bondCells_subset_firstSetting_Y (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
      hb (Scales.bondsWithin_mono (inter_subset_inter_right hYY) hbY))
  rw [Scales.complexAverages_of_le _ hi, DomainSeq.linkData_of_mem hi (by
    by_contra hbD
    exact centre_notMem_of_mem_boundaryBonds_firstSetting hY₂
      ((mem_boundaryBonds_firstSetting hb (Scales.bondsWithin_mono (inter_subset_left.trans hYY)
        hbY)).2 hbD) (.inl rfl) (mem_inter.1 hbY'.1).1)] at h
  rw [firstConfig, hsupp, DomainSeq.linkMinimiser_eq_minimiserAt]
  exact h

/-! ### The first configuration in a box -/

/-- **The first configuration in a box** (Core, the proof of `prop:second-configuration`, "The gauge
of the base in a box" and "The two gauges of a box"): there are `c > 0` and `K₅ ≥ 1`, depending on
`G`, `r` and `L` only, with the following property.  Let the first configuration `c₃` have the
properties of `prop:first-configuration` on `Y₃`, with the field `𝔶₃`, the transformation `k₃` and
the frame of `IsFirstFrame` in a set `Y₂` of cubes with `Y_2^∼ ⊂ Y₃`; let `X ⊂ Y₃` be a component of
`𝒳` whose box lies in `Y₂`; let the fields and the transformations of the box at the pair have the
properties of `prop:box-pair` with the constant `ϑ`; and let `v` and `A` be a gauge of the reference
field in the box, with the constant `t_Λ`, and `v = h₀₃` at one point of `T^{(n)}` in the box.  If
`M(ϑ + Ks + τ₀ + t_Λ) ≤ c`, then `IsFirstConfigInBox` holds for the form `𝔞` of
`eq:box-frame-field`, with `a_n‖𝔞‖ ≤ 4(Ks + τ₀ + t_Λ)` and
`‖u₀[𝐔]k₃v⁻¹ - 1‖ ≤ K₅M(ϑ + Ks + τ₀ + t_Λ)` at the points of `T^{(n)}` in the box.

`Y₂` can be the domain of the second configuration, or the set of all the cubes of `Y₃` which touch
no cube outside `Y₃`, which contains the boxes of all the components in `Y₃`
(`treatedBox_subset_unionSites_shrink`). -/
theorem exists_isFirstConfigInBox {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K₅ ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
      {Wp : Finset (Site C.size)},
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
        (C.pi n ℓ.ord_le).unionSites Y →
      (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
        (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v c →
      ∀ {Cfl Cl e K τ₀ s ϑ β t : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ A' : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ v : Site C.size → GLN}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃ →
      h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃ →
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsFlowBase
        𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ B →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳), X ⊆ Y →
      ℓ.treatedBox P.toOperationParams X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ →
      (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s₀ (z X) (C.complexAverages A.config n) ϑ →
      (∀ b ∈ ℓ.treatedBoxBonds P X, A.boxField b.1 b.2 =
        ℓ.boxPairBackgroundAt P X 𝔫 (R X) s₀ (z X) (C.complexAverages A.config n) b.1 b.2) →
      IsBoxFrame C.toScales G n β t (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A' →
      (∃ y ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X),
        v ((C.cells n ℓ.ord_le).centre y) = (h₀ X y : GLN)) →
      0 ≤ K → 0 ≤ s → 0 ≤ τ₀ → 0 ≤ ϑ → 0 ≤ t → C.M * (ϑ + K * s + τ₀ + t) ≤ c →
      ℓ.IsFirstConfigInBox G P.toOperationParams X (expMul (C.spacing 0 : ℂ) y₃ B.config)
        (ℓ.referenceTransform P 𝒳 𝔫 R s₀ z A.config) k₃ v (frameForm C.toScales v y₃ B.form A')
          (4 * (K * s + τ₀ + t)) (K₅ * (C.M * (ϑ + K * s + τ₀ + t))) := by
  obtain ⟨c₁, hc₁, haver⟩ := exists_complexAverage_firstConfig_eq (G := G) hr hG L
  obtain ⟨c₂, hc₂, K₁, hK₁, hclose⟩ := CubeSystem.exists_boxGauges_close G L
  refine ⟨min c₁ (min (c₂ / 12) (1 / 4096)), by positivity, 12 * K₁ + 4, by linarith, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z R s₀ z Zr Wp hY₂ hYp hcol ha₀ hBd hsm Cfl Cl e K
    τ₀ s ϑ β t B 𝔄 y₃ A' A k₃ v h₀ hF hK hB X hX hXY hΛY₂ hbox hboxF hv hvy hK₀ hs hτ₀ hϑ ht hsmall
  simp only [le_min_iff] at hsmall
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hKs : 0 ≤ K * s := by positivity
  set σ := ϑ + K * s + τ₀ + t with hσ
  have hσ₀ : 0 ≤ σ := by positivity
  have hσM : σ ≤ C.M * σ := le_mul_of_one_le_left hσ₀ hM
  have hσ₁ : σ ≤ 1 / 4096 := hσM.trans hsmall.2.2
  have hYY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂
  have hYX := (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y_subset_X
  have hΛX := (h𝒳 X hX).treatedBox_subset_unionSites
  have hΛZ : ℓ.treatedBox P.toOperationParams X ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := fun _ hx ↦
    mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, hΛX hx⟩)
  have hΛT : ℓ.treatedBox P.toOperationParams X ⊆
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y :=
    subset_inter (hΛY₂.trans hYY) hΛZ
  -- the field in the box
  have hform {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X)) :
      (expMul (C.spacing 0 : ℂ) y₃ B.config).gauge v b.1 b.2 =
          expU ((Complex.I * (C.spacing 0 : ℂ)) • frameForm C.toScales v y₃ B.form A' b.1 b.2) ∧
        frameForm C.toScales v y₃ B.form A' b.1 b.2 ∈ G.lieC ∧
        C.spacing n * ‖frameForm C.toScales v y₃ B.form A' b.1 b.2‖ ≤ 4 * (K * s + τ₀ + t) := by
    have hbX := mem_bondsIn.1 hb
    have hbY := hΛT hbX.1
    have hbX₃ := bondsIn_mono (hΛT.trans hYX) hb
    have hsp := congrArg C.toScales.spacing (sc_firstSetting_D_of_mem_treatedBox (h𝒳 := h𝒳)
      (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX hXY hbX.1)
    have h₁ := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le b.1).trans
      (hK.isFormBoundAt b.2 hbY).1
    have h₂ := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le b.1).trans
      (hB.isBaseRep.unitNorm_le b.2 hbY)
    rw [DomainSeq.spacingAt, hsp] at h₁ h₂
    have h := hv.gauge_frameForm 𝔫.cubeTest.hG hb (hF.form_mem b hbX₃)
      (hB.isBaseRep.form_mem b hbX₃) h₁ h₂ (by linarith)
    refine ⟨?_, h.2⟩
    rw [← h.1, Config.gauge, Config.gauge, expMul, expMul, hB.isBaseRep.eq b hbX₃, expMul, expMul]
    exact congrArg (fun V : GLN ↦ v b.2 * (_ * (_ * V)) * (v (b.2 + unit _ b.1))⁻¹)
      (SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1 b hbX₃)
  have hu := hbox.norm_gauge_sub_one_le
  refine
    { gauge_mem := hv.gauge_mem
      gauge_eq := fun b hb ↦ (hform hb).1.trans (moveC_one_smul_apply _ _ _ _).symm
      form_le := fun b hb ↦ (hform hb).2
      close := fun y hy ↦ ⟨?_, ?_⟩ }
  · have hyX := hΛX (mem_pointsIn.1 hy)
    refine mul_mem (mul_mem ?_ ?_) (Subgroup.mem_sup_right
      (inv_mem (hv.gauge_mem _ (mem_pointsIn.1 hy))))
    · rw [h𝒳.referenceTransform_centre hX hyX]
      exact Subgroup.mem_sup_left (hbox.gauge_mem y)
    · exact sup_comm G.carrier G.complexified ▸
        hF.gauge_mem _
  · -- the lemma on the gauges of a box, normalised at the point `y₀`
    obtain ⟨y₀, hy₀, hvy₀⟩ := hvy
    have hy₀X := hΛX (mem_pointsIn.1 hy₀)
    rw [h𝒳.referenceTransform_centre hX (hΛX (mem_pointsIn.1 hy))]
    have hprod {a b : Mat} {α β' : ℝ} (ha : ‖a - 1‖ ≤ α) (hb : ‖b - 1‖ ≤ β') (hβ : β' ≤ 1) :
        ‖a * b - 1‖ ≤ 2 * α + β' := by
      have e : a * b - 1 = (a - 1) * b + (b - 1) := by noncomm_ring
      have hα : 0 ≤ α := (norm_nonneg _).trans ha
      have hb₂ : ‖b‖ ≤ 2 := (norm_le_one_add_of_norm_sub_one_le (by simp) hb).trans (by linarith)
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
        ((mul_le_mul ha hb₂ (norm_nonneg _) hα).trans_eq (mul_comm _ _))) hb)
    refine (hclose hCL hmT ((h𝒳 X hX).isFreeDataRegion) (ϑ := 8 * ϑ) (t := 4 * (K * s + τ₀ + t))
      (δ := 2 * σ) (u := 𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s₀ (LatticeSymm.ofSignedPerm (R X)) (z X)
            (C.complexAverages A.config n)) (c₃ := h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
              ((C.pi n ℓ.ord_le).unionSites Y) Z A) (by positivity) (by positivity) ?_
      (by linarith) (fun b hb ↦ (hform hb).2)
      (fun b hb ↦ (hform hb).1.trans (moveC_one_smul_apply _ _ _ _).symm)
      (fun b hb ↦ hF.eq_gauge b (bondsIn_mono hΛT hb)) (fun b hb ↦ ?_) y₀ hy₀
      ?_ y hy).trans ?_
    · have h : 8 * ϑ + 4 * (K * s + τ₀ + t) ≤ 8 * σ := by linarith
      have := mul_le_mul_of_nonneg_left h (zero_le_one.trans hM)
      linarith
    · have hbX : b ∈ ℓ.treatedBoxBonds P X := Scales.mem_bondsMeeting.2
        (.inl (Scales.mem_bondsWithin.1 hb).1)
      have hbL := mem_layerBonds_newSeqOn_of_mem_bondsMeeting_treatedBox (h𝒳 := h𝒳)
        (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX hXY hbX
      have h := haver hCL hmT hY₂ hYp hcol ha₀ hBd (hsm.mono (min_le_left _ _)) hF n ℓ.ord_le b hbL
        (Scales.bondsWithin_mono (subset_inter hΛY₂ hΛZ) hb)
      rw [pairBoxData_of_mem_treatedBoxBonds hX hbX, hboxF b hbX,
        ← Scales.complexAverages_of_le _ ℓ.ord_le] at h
      rw [h]
      refine (Units.norm_mul_inv_sub_one_le _ _ (δ₁ := 2 * ϑ + ϑ) (hprod (hu _)
        (hbox.norm_background_sub_one_le b hb) (by linarith)) (hu _) (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · have hc₀ : bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq ((C.cells n ℓ.ord_le).centre y₀) =
            (C.cells n ℓ.ord_le).centre y₀ := bc_firstSetting_centre hX hXY hy₀
      have hg : B.gauge ((C.cells n ℓ.ord_le).centre y₀) = 1 := by
        have := hB.gauge_bc _ (hΛT (mem_pointsIn.1 hy₀))
        rwa [hc₀] at this
      obtain ⟨w, -, hw, hkw⟩ := hK.gauge_eq _ (mem_inter.2 ⟨hΛY₂ (mem_pointsIn.1 hy₀),
        hΛZ (mem_pointsIn.1 hy₀)⟩) 0
        (by rw [hg]; simp) (by linarith)
      rw [hvy₀, hkw, hc₀, h𝒳.glueTransform_of_mem hX hy₀X]
      have he : (h₀ X ((C.cells n ℓ.ord_le).cubeOf ((C.cells n ℓ.ord_le).centre y₀)) : GLN) =
          h₀ X y₀ := congrArg (fun a ↦ (h₀ X a : GLN)) (CubeGrid.cubeOf_centre
            (g := C.cells n ℓ.ord_le) y₀)
      rw [he, ← mul_assoc, mul_inv_cancel_right]
      rw [add_zero] at hw
      exact (hprod (hu y₀) hw (by linarith)).trans (by linarith)
    · have h : 8 * ϑ + 4 * (K * s + τ₀ + t) ≤ 8 * σ := by linarith
      have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (zero_le_one.trans hM))
        (zero_le_one.trans hK₁)
      nlinarith [mul_nonneg (zero_le_one.trans hK₁) (hσ₀.trans hσM)]

end AreSmallOld

end Label

end CoreLean.WilsonLoop
