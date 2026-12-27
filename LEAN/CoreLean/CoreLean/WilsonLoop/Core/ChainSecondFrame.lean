module

public import CoreLean.WilsonLoop.Core.BoxFrames
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.ChainFirstFrame
public import CoreLean.WilsonLoop.Core.ChainSecondLink
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages

/-!
# The frame of the second link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`: the
four facts about the first configuration on `Y₂`, "The gauge of the base in a box" and "The two
gauges of a box" give what the form of the data uses (`Label.AreSmallOld.IsSecondFrame`), for the
first configuration of `prop:first-configuration`, the fields and the transformations of
`prop:box-pair` at the pair, and the gauges of the hypothesis (b).

## Main definitions

* `Label.referenceTransform`: the transformation `u₀[𝐔]` of the boxes, continued by `1`.
* `Label.secondForm`: the form `𝔞` of the configuration `W₃` in the boxes, `0` elsewhere.
* `Label.IsSecondBoxes`: the gauges `v` of the reference field in the boxes, normalised by
  `v = h₀₃` at one point of the determining set in each box.

## Main statements

* `Label.AreSmallOld.exists_isSecondBoxes`: such gauges exist, by the hypothesis (b).
* `Label.AreSmallOld.exists_isSecondFrame`: the frame of the second link.

## References

* Core, `prop:second-configuration` (b) and its proof, `eq:second-frame-factor`,
  `eq:first-averages`, `eq:box-frame-field`, `eq:box-gauges-close`, `prop:box-pair`,
  `lem:box-gauge`.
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

variable (ℓ P 𝒳) in
open Classical in
/-- **The form `𝔞` of the boxes** (Core, the proof of `prop:second-configuration`, "The gauge of the
base in a box"): the form of `W₃^v = e^{ia₀𝔞}`, for `W₃ = e^{ia₀𝔶₃}e^{ia₀𝐒₀}U` and `U^v = e^{ia₀A}`,
at the sites of the boxes of the components in the domain `Y`, and `0` elsewhere, as `𝒜°` is `0`
there. -/
def secondForm (Y : Finset (C.pi n ℓ.ord_le).Idx) (v : Site C.size → GLN)
    (y₃ S₀ A : Form1 N C.size) : Form1 N C.size := fun μ x ↦
  if ∃ X ∈ 𝒳, X ⊆ Y ∧ x ∈ ℓ.treatedBox P.toOperationParams X then
    frameForm C.toScales v y₃ S₀ A μ x else 0

theorem secondForm_of_mem {Y X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y)
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {y₃ S₀ A : Form1 N C.size} {μ : Fin 4}
    {x : Site C.size} (hx : x ∈ ℓ.treatedBox P.toOperationParams X) :
    ℓ.secondForm P 𝒳 Y v y₃ S₀ A μ x = frameForm C.toScales v y₃ S₀ A μ x :=
  ite_eq_left ⟨X, hX, hXY, hx⟩

/-- The form `𝔞` of the boxes vanishes off the boxes of the components in the domain. -/
theorem secondForm_eq_zero {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {y₃ S₀ A : Form1 N C.size} {x : Site C.size}
    (hx : ∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P.toOperationParams X) (μ : Fin 4) :
    ℓ.secondForm P 𝒳 Y v y₃ S₀ A μ x = 0 :=
  ite_eq_right fun ⟨X, hX, hXY, h⟩ ↦ hx X hX hXY h

omit [CompactSpace G.carrier] in
variable (ℓ P 𝒳) in
/-- **The gauges of the reference field in the boxes** (Core, `prop:second-configuration`(b), and
the proof, "The gauge of the base in a box"): one function `v` with values in `G`, and a form `A`,
which are a gauge as in (b) in the box of each component in the domain, where `v = h₀₃` at one of
the points of `T^{(n)}` in the box, for the transformations `h₀` of the first link. -/
structure IsSecondBoxes (Y : Finset (C.pi n ℓ.ord_le).Idx) (β t : ℝ) (U : Config N C.size)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (v : Site C.size → GLN) (A : Form1 N C.size) : Prop where
  gauge_mem : ∀ x, v x ∈ G.carrier
  isBoxFrame : ∀ X ∈ 𝒳, X ⊆ Y →
    IsBoxFrame C.toScales G n β t (ℓ.treatedBox P.toOperationParams X) U v A
  exists_eq : ∀ X ∈ 𝒳, X ⊆ Y → ∃ y ∈ (C.cells n ℓ.ord_le).pointsIn
    (ℓ.treatedBox P.toOperationParams X), v ((C.cells n ℓ.ord_le).centre y) = (h₀ X y : GLN)

namespace AreSmallOld

omit [CompactSpace G.carrier] in
/-- **The gauges of the boxes exist**, if the hypothesis (b) of `prop:second-configuration` holds:
in the box of each component in the domain there is a gauge which concerns this box only. -/
theorem exists_isSecondBoxes (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {β t : ℝ} {U : Config N C.size}
    (hb : ∀ X ∈ 𝒳, X ⊆ Y → ∃ v A,
      IsBoxFrame C.toScales G n β t (ℓ.treatedBox P.toOperationParams X) U v A)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)) :
    ∃ v A, ℓ.IsSecondBoxes P 𝒳 Y β t U h₀ v A := by
  classical
  have hne (X) (hX : X ∈ 𝒳) : ∃ y, y ∈ (C.cells n ℓ.ord_le).pointsIn
      (ℓ.treatedBox P.toOperationParams X) := by
    obtain ⟨x, hx⟩ := (h𝒳 X hX).treatedBox_nonempty
    have hU : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) :=
      (h𝒳 X hX).isUnion_treatedBox.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_left _ _))
    exact ⟨_, mem_pointsIn.2 (hU x hx (CubeGrid.centre_mem_sites _))⟩
  choose! y hy using hne
  obtain ⟨v, A, hv, H⟩ := h𝒳.exists_boxFrames hb (y := fun X ↦ (C.cells n ℓ.ord_le).centre (y X))
    (fun X hX _ ↦ mem_pointsIn.1 (hy X hX)) (w := fun X ↦ (h₀ X (y X) : GLN))
    fun X _ _ ↦ Subtype.prop _
  exact ⟨v, A, hv, fun X hX hXY ↦ (H X hX hXY).1, fun X hX hXY ↦ ⟨y X, hy X hX, (H X hX hXY).2⟩⟩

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

end Scale

/-! ### The frame of the second link -/

variable [NeZero N]

/-- **The frame of the second link** (Core, the proof of `prop:second-configuration`): there are
`c > 0` and `K₅ ≥ 1`, depending on `G`, `r` and `L` only, with the following property.  Let the
first configuration `c₃` have the properties of `prop:first-configuration` on `Y₃`, with the field
`𝔶₃`, the transformation `k₃` and the frame of `IsFirstFrame` in a domain `Y₂` with `Y_2^∼ ⊂ Y₃`;
let the fields and the transformations of the boxes at the pair have the properties of
`prop:box-pair` with the constant `ϑ`; and let `v` and `A` be the gauges of the reference field in
the boxes, with the constant `t_Λ`.  If `M(ϑ + Ks + τ₀ + t_Λ) ≤ c`, then `IsSecondFrame` holds for
the form `𝔞` of `eq:box-frame-field`, with `a_n‖𝔞‖ ≤ 4(Ks + τ₀ + t_Λ)` and
`‖u₀[𝐔]k₃v⁻¹ - 1‖ ≤ K₅M(ϑ + Ks + τ₀ + t_Λ)` at the points of `T^{(n)}` in the boxes. -/
theorem exists_isSecondFrame {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K₅ ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
      {Wp : Finset (Site C.size)},
      (C.pi n ℓ.ord_le).unionSites Y ⊆ Wp ∪ ℓ.treatedRegion 𝒳 →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
        (C.pi n ℓ.ord_le).unionSites Y →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y) →
      0 ≤ ν.a₀v → ν.a₀v ≤ c → 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ {Cfl Cl e K τ₀ s ϑ β t : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ A' : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ v : Site C.size → GLN} {θ : Site C.size → ℝ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃ →
      h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃ →
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsFlowBase
        𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ B →
      (∀ X (hX : X ∈ 𝒳), X ⊆ Y₂ → (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s₀ (z X)
        (C.complexAverages A.config n) ϑ) →
      (∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.boxField b.1 b.2 =
        ℓ.boxPairBackgroundAt P X 𝔫 (R X) s₀ (z X) (C.complexAverages A.config n) b.1 b.2) →
      (∀ X ∈ 𝒳, X ⊆ Y₂ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s₀ (z X) (C.complexAverages A.config n) n b.1 b.2) →
      (∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) →
      ℓ.IsSecondBoxes P 𝒳 Y₂ β t Z.base.toConfig h₀ v A' →
      IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ →
      0 ≤ K → 0 ≤ s → 0 ≤ τ₀ → 0 ≤ ϑ → 0 ≤ t → C.M * (ϑ + K * s + τ₀ + t) ≤ c →
      h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ ((C.pi n ℓ.ord_le).unionSites Y)
        (expMul (C.spacing 0 : ℂ) y₃ B.config)
        (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z A) A.config
        A.boxField A.cutReference θ (ℓ.referenceTransform P 𝒳 𝔫 R s₀ z A.config) k₃ v
        (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A') (4 * (K * s + τ₀ + t))
        (K₅ * (C.M * (ϑ + K * s + τ₀ + t))) := by
  obtain ⟨c₁, hc₁, hav⟩ :=
    DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L
  obtain ⟨c₂, hc₂, K₁, hK₁, hclose⟩ := CubeSystem.exists_boxGauges_close G L
  refine ⟨min c₁ (min (c₂ / 12) (1 / 4096)), by positivity, 12 * K₁ + 4, by linarith, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z R s₀ z Zr Wp hYp hY₂ hcol ha₀ hac hBd hρ hBρ Cfl Cl e K
    τ₀ s ϑ β t B 𝔄 y₃ A' A k₃ v θ h₀ hF hK hB hbox hboxF hcut hY hv hθ hK₀ hs hτ₀ hϑ ht hsmall
  simp only [le_min_iff] at hac hρ hBρ hsmall
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hKs : 0 ≤ K * s := by positivity
  set σ := ϑ + K * s + τ₀ + t with hσ
  have hσ₀ : 0 ≤ σ := by positivity
  have hσM : σ ≤ C.M * σ := le_mul_of_one_le_left hσ₀ hM
  have hσ₁ : σ ≤ 1 / 4096 := hσM.trans hsmall.2.2
  have hYY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂
  have hYX := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)
  have hsub {X} (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) :
      ℓ.treatedBox P.toOperationParams X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ :=
    (h𝒳 X hX).treatedBox_subset_unionSites.trans (CubeGrid.unionSites_mono hXY)
  have hXY' {X : Finset (C.pi n ℓ.ord_le).Idx} (hXY : X ⊆ Y₂) : X ⊆ Y := fun a ha ↦ by
    have h := hYY (mem_unionSites.2 ((CubeGrid.cubeOf_centre (g := C.pi n ℓ.ord_le) a).symm ▸
      hXY ha : (C.pi n ℓ.ord_le).cubeOf ((C.pi n ℓ.ord_le).centre a) ∈ Y₂))
    rwa [mem_unionSites, CubeGrid.cubeOf_centre] at h
  have hu₀ (X) (hX : X ∈ 𝒳) (y : Site (C.cellNum n))
      (hy : (C.cells n ℓ.ord_le).centre y ∈ (C.pi n ℓ.ord_le).unionSites X) :
      ℓ.referenceTransform P 𝒳 𝔫 R s₀ z A.config ((C.cells n ℓ.ord_le).centre y) =
        𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s₀ (LatticeSymm.ofSignedPerm (R X)) (z X)
            (C.complexAverages A.config n) y := by
    rw [referenceTransform, h𝒳.glueTransform_of_mem hX hy]
    exact congrArg _ (CubeGrid.cubeOf_centre (g := C.cells n ℓ.ord_le) y)
  -- the averages of `c₃` are its data
  have haver (i) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
      (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y₂)) :
      C.complexAverage i hi (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
        ((C.pi n ℓ.ord_le).unionSites Y) Z A) b.1 b.2 =
          ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config i b.1 b.2 := by
    have hin := le_of_mem_layerBonds_newSeqOn hb
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hU : (C.cells i hi).IsUnion ((C.pi n ℓ.ord_le).unionSites Y) :=
      (isUnion_unionSites Y).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    have hdef := hF.isDefined
    have hsupp : (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
      (C.pi n ℓ.ord_le).unionSites Y := inter_eq_left.2 hYp
    have h := hav (S := C.toScales) hCL hmT
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
      (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)) _
      hcol
      ν.a₀v (h𝒳.firstLink 𝔫.toBoundaryParams hL Z) ha₀ hac.1 hBd hρ.1 hBρ.1 _ (hsupp ▸ hdef)
      i hi b hb (C.bondCells_subset hi hU (hYY hbY'.1) (hYY hbY'.2))
    rw [Scales.complexAverages_of_le _ hi, DomainSeq.linkData_of_mem hi (by
      by_contra hbD
      exact centre_notMem_of_mem_boundaryBonds_firstSetting hY₂
        ((mem_boundaryBonds_firstSetting hb (Scales.bondsWithin_mono hYY hbY)).2 hbD) (.inl rfl)
          hbY'.1)] at h
    rw [firstConfig, hsupp, DomainSeq.linkMinimiser_eq_minimiserAt]
    exact h
  -- the field in a box
  have hform {X} (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) {b : Fin 4 × Site C.size}
      (hb : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X)) :
      (expMul (C.spacing 0 : ℂ) y₃ B.config).gauge v b.1 b.2 =
          expU ((Complex.I * (C.spacing 0 : ℂ)) • ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A' b.1 b.2) ∧
        ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A' b.1 b.2 ∈ G.lieC ∧
        C.spacing n * ‖ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A' b.1 b.2‖ ≤ 4 * (K * s + τ₀ + t) := by
    have hbX := mem_bondsIn.1 hb
    rw [secondForm_of_mem hX hXY hbX.1]
    have hbY := hYY (hsub hX hXY hbX.1)
    have hbX₃ := bondsIn_mono (((hsub hX hXY).trans hYY).trans hYX) hb
    have hsp := congrArg C.toScales.spacing (sc_firstSetting_D_of_mem_treatedBox (h𝒳 := h𝒳)
      (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX (hXY' hXY) hbX.1)
    have h₁ := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le b.1).trans
      (hK.isFormBoundAt b.2 hbY).1
    have h₂ := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le b.1).trans
      (hB.isBaseRep.unitNorm_le b.2 hbY)
    rw [DomainSeq.spacingAt, hsp] at h₁ h₂
    have h := (hv.isBoxFrame X hX hXY).gauge_frameForm 𝔫.cubeTest.hG hb (hF.form_mem b hbX₃)
      (hB.isBaseRep.form_mem b hbX₃) h₁ h₂ (by linarith)
    refine ⟨?_, h.2⟩
    rw [← h.1, Config.gauge, Config.gauge, expMul, expMul, hB.isBaseRep.eq b hbX₃, expMul, expMul]
    exact congrArg (fun V : GLN ↦ v b.2 * (_ * (_ * V)) * (v (b.2 + unit _ b.1))⁻¹)
      (SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1 b hbX₃)
  -- the data of the boxes
  have hu (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) (y : Site (C.cellNum n)) :=
    (hbox X hX hXY).norm_gauge_sub_one_le y
  have hpts {X} {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)) :
      b.2 ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X) ∧
      b.2 + unit _ b.1 ∈ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X) :=
    (Scales.mem_bondsWithin.1 hb).imp mem_pointsIn.2 mem_pointsIn.2
  refine
    { isHoleCutoff := hθ
      config_eq := fun b hb ↦ hF.eq_gauge b (bondsIn_mono hYY hb)
      average_eq := haver
      reference_eq := fun b hb hbY ↦ ?_
      frame_eq_one := fun x hx hxΛ ↦ ?_
      gauge_mem := fun X hX hXY x hx ↦ hv.gauge_mem x
      gauge_eq := fun X hX hXY b hb ↦ (hform hX hXY hb).1.trans (moveC_one_smul_apply _ _ _ _).symm
      form_le := fun X hX hXY b hb ↦ (hform hX hXY hb).2
      close := fun X hX hXY y hy ↦ ⟨?_, ?_⟩ }
  · obtain ⟨X, hX, hXY, hbX, hbW⟩ := h𝒳.exists_mem_bondsWithin hY le_rfl hb
      (Scales.mem_bondsWithin.1 hbY).1
    have hbW' := Scales.mem_bondsWithin.1 hbW
    rw [hcut X hX hXY b hbX, hboxF X hX hXY b hbX, hu₀ X hX b.2 hbW'.1, hu₀ X hX _ hbW'.2,
      Label.boxPairReferenceAt, CubeTestParams.boxPairReference, Function.update_self,
      GaugeTransform.smul_apply]
    rfl
  · refine h𝒳.glueTransform_of_notMem_box (fun X hX _ y hy ↦ ?_) hxΛ
    exact ite_eq_right fun h ↦ hy (mem_pointsIn.2 h)
  · have hyX := (h𝒳 X hX).treatedBox_subset_unionSites (mem_pointsIn.1 hy)
    refine mul_mem (mul_mem ?_ ?_) (Subgroup.mem_sup_right (inv_mem (hv.gauge_mem _)))
    · rw [hu₀ X hX y hyX]
      exact Subgroup.mem_sup_left ((hbox X hX hXY).gauge_mem y)
    · exact sup_comm G.carrier G.complexified ▸
        hF.gauge_mem _ (hYY (CubeGrid.unionSites_mono hXY hyX))
  · -- the lemma on the gauges of a box, normalised at the point `y₀`
    obtain ⟨y₀, hy₀, hvy₀⟩ := hv.exists_eq X hX hXY
    have hΛX := (h𝒳 X hX).treatedBox_subset_unionSites
    have hy₀X := hΛX (mem_pointsIn.1 hy₀)
    rw [hu₀ X hX y (hΛX (mem_pointsIn.1 hy))]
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
      (by linarith) (fun b hb ↦ (hform hX hXY hb).2)
      (fun b hb ↦ (hform hX hXY hb).1.trans (moveC_one_smul_apply _ _ _ _).symm)
      (fun b hb ↦ hF.eq_gauge b (bondsIn_mono ((hsub hX hXY).trans hYY) hb)) (fun b hb ↦ ?_) y₀ hy₀
      ?_ y hy).trans ?_
    · have h : 8 * ϑ + 4 * (K * s + τ₀ + t) ≤ 8 * σ := by linarith
      have := mul_le_mul_of_nonneg_left h (zero_le_one.trans hM)
      linarith
    · obtain ⟨hb₁, hb₂⟩ := hpts hb
      have hbX : b ∈ ℓ.treatedBoxBonds P X := Scales.mem_bondsMeeting.2
        (.inl (mem_pointsIn.1 hb₁))
      have hbW := Scales.bondsWithin_mono (hsub hX hXY) hb
      have hbL : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds n ℓ.ord_le := by
        have hΩ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
            ((C.pi n ℓ.ord_le).unionSites Y)).Ω (n + 1) = ∅ :=
          DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
        refine (DomainSeq.mem_layerBonds _).2
          ⟨.inl (treatedBox_subset_newSeqOn_Ω hX (hXY' hXY) (mem_pointsIn.1 hb₁)), ?_, ?_⟩ <;>
        simp [hΩ]
      have hbc : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 n ℓ.ord_le := mem_chainBoxBonds.2
        ⟨rfl, Scales.bondsMeeting_mono
          (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hbX⟩
      have h := haver n ℓ.ord_le b hbL hbW
      rw [pairBoxData, ComplexData.piecewise_apply_of_mem ℓ.ord_le hbc, ComplexData.ofLayer,
        Pi.mulSingle_eq_same, hboxF X hX hXY b hbX, ← Scales.complexAverages_of_le _ ℓ.ord_le] at h
      rw [h]
      refine (Units.norm_mul_inv_sub_one_le _ _ (δ₁ := 2 * ϑ + ϑ) (hprod (hu X hX hXY _)
        ((hbox X hX hXY).norm_background_sub_one_le b hb) (by linarith)) (hu X hX hXY _)
          (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · have hc₀ : bc (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).D'.toDomSeq ((C.cells n ℓ.ord_le).centre y₀) =
            (C.cells n ℓ.ord_le).centre y₀ := bc_firstSetting_centre hX (hXY' hXY) hy₀
      have hg : B.gauge ((C.cells n ℓ.ord_le).centre y₀) = 1 := by
        have := hB.gauge_bc _ (hYY (hsub hX hXY (mem_pointsIn.1 hy₀)))
        rwa [hc₀] at this
      obtain ⟨w, -, hw, hkw⟩ := hK.gauge_eq _ (hsub hX hXY (mem_pointsIn.1 hy₀)) 0
        (by rw [hg]; simp) (by linarith)
      rw [hvy₀, hkw, hc₀, h𝒳.glueTransform_of_mem hX hy₀X]
      have he : (h₀ X ((C.cells n ℓ.ord_le).cubeOf ((C.cells n ℓ.ord_le).centre y₀)) : GLN) =
          h₀ X y₀ := congrArg (fun a ↦ (h₀ X a : GLN)) (CubeGrid.cubeOf_centre
            (g := C.cells n ℓ.ord_le) y₀)
      rw [he, ← mul_assoc, mul_inv_cancel_right]
      rw [add_zero] at hw
      exact (hprod (hu X hX hXY y₀) hw (by linarith)).trans (by linarith)
    · have h : 8 * ϑ + 4 * (K * s + τ₀ + t) ≤ 8 * σ := by linarith
      have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (zero_le_one.trans hM))
        (zero_le_one.trans hK₁)
      nlinarith [mul_nonneg (zero_le_one.trans hK₁) (hσ₀.trans hσM)]

end AreSmallOld

end Label

end CoreLean.WilsonLoop
