module

public import CoreLean.WilsonLoop.Core.ChainFirstBox

/-!
# The frame of the second link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`: the
four facts about the first configuration on `Y₂`, "The gauge of the base in a box" and "The two
gauges of a box" give what the form of the data uses (`Label.AreSmallOld.IsSecondFrame`), for the
first configuration of `prop:first-configuration`, the fields and the transformations of
`prop:box-pair` at the pair, and the gauges of the hypothesis (b).

## Main definitions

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
      ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v c →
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
  obtain ⟨c₁, hc₁, haver⟩ := exists_complexAverage_firstConfig_eq (G := G) hr hG L
  obtain ⟨c₂, hc₂, K₅, hK₅, hinBox⟩ := exists_isFirstConfigInBox (G := G) hr hG L
  refine ⟨min c₁ c₂, by positivity, K₅, hK₅, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y Y₂ Z R s₀ z Zr Wp hD hcol ha₀ hBd hsm Cfl Cl e K
    τ₀ s ϑ β t B 𝔄 y₃ A' A k₃ v θ h₀ hF hK hB hbox hboxF hcut hv hθ hK₀ hs hτ₀ hϑ ht hsmall
  have hY := hD.second.subset_of_nonempty_inter
  have hY₂ := hD.enlargeSites_subset
  have hYY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂
  refine
    { isHoleCutoff := hθ
      config_eq := fun b hb ↦ hF.eq_gauge b (bondsIn_mono (inter_subset_inter_right hYY) hb)
      average_eq := haver hCL hmT hY₂ hD.inter_union_treatedRegion hcol ha₀ hBd
        (hsm.mono (min_le_left _ _)) hF
      reference_eq := fun b hb hbY ↦ ?_
      frame_eq_one := fun x hx hxΛ ↦ ?_
      isFirstConfigInBox := fun X hX hXY ↦ ?_ }
  · obtain ⟨X, hX, hXY, hbX, hbW⟩ := h𝒳.exists_mem_bondsWithin hY le_rfl hb
      (Scales.mem_bondsWithin.1 hbY).1
    have hbW' := Scales.mem_bondsWithin.1 hbW
    rw [hcut X hX hXY b hbX, hboxF X hX hXY b hbX, h𝒳.referenceTransform_centre hX hbW'.1,
      h𝒳.referenceTransform_centre hX hbW'.2, Label.boxPairReferenceAt,
      CubeTestParams.boxPairReference, Function.update_self, GaugeTransform.smul_apply]
    rfl
  · refine h𝒳.glueTransform_of_notMem_box (fun X hX _ y hy ↦ ?_) hxΛ
    exact ite_eq_right fun h ↦ hy (mem_pointsIn.2 h)
  · exact (hinBox hCL hmT hY₂ hD.inter_union_treatedRegion hcol ha₀ hBd
      (hsm.mono (min_le_right _ _)) hF hK hB hX
      (CubeGrid.unionSites_subset_unionSites.1 ((CubeGrid.unionSites_mono hXY).trans hYY))
      ((h𝒳 X hX).treatedBox_subset_unionSites.trans (CubeGrid.unionSites_mono hXY))
      (hbox X hX hXY) (hboxF X hX hXY) (hv.isBoxFrame X hX hXY) (hv.exists_eq X hX hXY)
      hK₀ hs hτ₀ hϑ ht (hsmall.trans (min_le_right _ _))).congr_form fun b hb ↦
        secondForm_of_mem hX hXY (mem_bondsIn.1 hb).1

end AreSmallOld

end Label

end CoreLean.WilsonLoop
