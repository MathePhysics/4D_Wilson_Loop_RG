module

public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.ChainHalfData
public import CoreLean.WilsonLoop.Core.GaugeAlongChain
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground

/-!
# The data `D_h` of a term in the gauge of the boxes are regular

"The four sets of data" in the proof of `prop:chain-regular` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`) reads the regularity of the data `D_h` in a component `X` off the last
test of the operation, `def:box-fluctuation`(v), for the data in the gauge of
`def:box-fluctuation`(iv).  In that gauge the data are `V_0`, the averages of the transform of
`U^r_0` by the gauge transformation `u₀`, on the tree `T^r_0`.

Our test `χ_{h,1/2}` is formed with the averages of `U^r_0` itself, without `u₀`.  It therefore
bounds the data `D_h` transformed by `u₀⁻¹` at the points of the layers, and to come back one needs
that `u₀` is near `1` at the points of `T^{(h)}` next to `W_h`.  `prop:box-pair`(iii) says so at the
points of `T^{(n)}` only.  At the finer ones it follows from the axial gauge of `U^r_0` and from the
bound of `𝔸_0` (`TransportRule.HasCloseTransports.norm_gauge_centre_sub_one_le`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le`: the
  averages of `e^{ia₀𝔸_0}` below the scale `n` are near `1` on all the bonds in `Z''_n`, and not
  only on those of `𝐁_0`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_boxPairReference_eq_averages_near`: `u₀` is near `1`
  at the points of `T^{(i)}` in `Z''_n`, `i ≤ n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isRegularData_boxHalfData_of_boxFactor_ne_zero`: the
  data `D_h` of data in the gauge of the boxes at which the factor of the box does not vanish are
  regular with the constant `a_⋆ + C' ϑ`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isRegularData_boxHalfData_stageData`: the same at the
  fields of a term at which the function under its operation does not vanish.

## References

* Core, `prop:chain-regular`, `def:box-fluctuation`(i), (iv), (v), `def:box-pair`, `prop:box-pair`,
  `prop:box-general`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Label

variable (G) in
/-- **The averages of `e^{ia₀𝔸_0}` are near `1`** (Core, `prop:box-pair`(iv), on more bonds): there
are `c > 0` and `C' ≥ 1`, depending on `G` and `L`, such that where the box at a pair has the bounds
of `prop:box-pair` with `ϑ ≤ c`, the reference field `V_0[𝐔]` is within `C' ϑ a_i/a_n` of `1` on
every bond of `T^{(i)}`, `i < n`, with its blocks within `a_n` of `Z''_n`.  The bonds of `𝐁_0` are
among them, for which this is `BoxPairProperty.norm_reference_sub_one_le_of_lt`. -/
theorem Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le (hG : G.LieInput)
    (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
      {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {W : Config N (C.cellNum n)}
      {ϑ : ℝ}, hX.BoxPairProperty hL 𝔫 R s z W ϑ → ϑ ≤ c → ∀ (i : ℕ) (hi : i ≤ C.k), i < n →
      ∀ b, C.bondCells hi b ⊆ siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (C.L ^ n) →
        ‖(ℓ.boxPairReferenceAt P X 𝔫 R s z W i b.1 b.2 : Mat) - 1‖ ≤
          C' * ϑ * (C.spacing i / C.spacing n) := by
  obtain ⟨c, C', hc, hC', H⟩ := exists_norm_complexAverage_moveC_spacing_sub_one_le G hG L
  refine ⟨c, C', hc, hC', fun {C} hCL {n ℓ P X} hX hL {𝔫 R s z W ϑ} h hϑ i hi hin b hb ↦ ?_⟩
  have hD := h.isBoxPairDefined.form
  have e : ℓ.boxPairReferenceAt P X 𝔫 R s z W i =
      C.complexAverage i hi (AverageHolo.moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
        𝔫.cubeTest.boxPairForm 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W)) :=
    (Function.update_of_ne hin.ne _ _).trans (Scales.complexAverages_of_le _ hi)
  rw [e]
  exact (H (S := C.toScales) hCL
    (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)
    (hD.isSupportBackgroundBase.complexAxialForm_mem_lieC hD.layerRows_mem)
    ((norm_nonneg _).trans (h.norm_gauge_sub_one_le 0)) hϑ hi hin.le
    fun ν x hx ↦ h.norm_form_le ν x (hb hx)).2

@[deprecated (since := "2026-12-27")]
alias exists_norm_boxPairReference_sub_one_le :=
  Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- `W_h^{∼3} ⊂ Z''_n`. -/
theorem oldNbhd_three_subset_reducedRegion {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ ℓ.reducedRegion P X n := by
  have h : ℓ.AreSmallOld P {X} := fun Y hY ↦ mem_singleton.1 hY ▸ hX
  simpa [chainNbhd, chainReducedRegion] using h.chainNbhd_three_subset_chainReducedRegion

/-- **The gauge transformation `u_0` is near `1` at the finer points too** (Core,
`prop:box-pair`(iii), with the remark after `def:box-pair`): there are `c > 0` and `C' ≥ 1`,
depending on `G` and `L`, such that where the box at a pair has the bounds of `prop:box-pair` with
`ϑ ≤ c`, the gauge transformation `u_0` which takes the averages of `U^r_0` to the reference field
`V_0` (`Label.IsSmallOld.exists_boxPairReference_eq_averages`) is within `C' ϑ` of `1` at the points
of `T^{(i)}` in `Z''_n`, for every `i ≤ n`.  The Core has the bound for `i = n`.  For `i < n` it
follows from the axial gauge of `U^r_0` and from the averages of `(U^r_0)^{u_0} = e^{ia₀𝔸_0}`. -/
theorem exists_boxPairReference_eq_averages_near {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G}
      {t : RetainedGauge.TransportRule}, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {R : SignedPerm (Fin 4)}
      {s B₃ ϑ : ℝ} {z : BoxPairCentre C n G}, ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃ →
      𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z →
      hX.BoxPairProperty hL 𝔫 R s z z.outer.toConfig ϑ → ϑ ≤ c →
      ∃ u : Site C.size → G.carrier, (∀ x ∉ ℓ.treatedBox P.toOperationParams X, u x = 1) ∧
        (∀ i hi b, b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
          ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2 =
            (Data.averages 𝔫.cubeTest.hr
              (((ℓ.boxMinimiserAt P X 𝔫 R s z.outer).extend 1).gauge u) i b.1 b.2 : GLN)) ∧
        ∀ i (hi : i ≤ C.k), i ≤ n → ∀ y : Site (C.cellNum i),
          (C.cells i hi).centre y ∈ ℓ.reducedRegion P.toOperationParams X n →
            ‖(((u ((C.cells i hi).centre y) : G.carrier) : GLN) : Mat) - 1‖ ≤ C' * ϑ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL₀
  · exact ⟨1, 1, one_pos, le_rfl, fun {C} hC ↦ absurd hC C.L_pos.ne'⟩
  obtain ⟨c₁, hc₁, hclose⟩ := TransportRule.exists_hasCloseTransports hr hG hL₀
  obtain ⟨c₂, C₂, hc₂, hC₂, href⟩ := BoxPairProperty.exists_norm_reference_sub_one_le G hG L
  have hK : (0 : ℝ) ≤ 48 * Real.pi * L := by positivity
  refine ⟨min c₂ (c₁ / C₂), (1 + 48 * Real.pi * L) * C₂, by positivity, by nlinarith, ?_⟩
  intro C hCL 𝔫 t ht n ℓ P X hX hL R s B₃ ϑ z H hGz h hϑ
  obtain ⟨hϑ₂, hϑ₁⟩ := le_min_iff.1 hϑ
  rw [le_div_iff₀ (by positivity), mul_comm] at hϑ₁
  have hϑ₀ : 0 ≤ ϑ := (norm_nonneg _).trans (h.norm_gauge_sub_one_le 0)
  obtain ⟨u, hu, huy, huW⟩ :=
    exists_boxPairReference_eq_averages_of_mem_bondsMeeting H fun x _ ↦ hGz x
  refine ⟨u, hu, fun i hi b hb ↦ huW i hi b (hX.le_and_mem_bondsWithin_of_mem hL hb).1
    (hX.mem_bondsMeeting_treatedBox_of_mem hL hb) (hX.mem_bondsWithin_treatedBox_of_mem hL hb),
    fun j hj hjn y hxZ ↦ ?_⟩
  rw [mul_assoc]
  have hZn : (C.cells n ℓ.ord_le).IsUnion (ℓ.reducedRegion P.toOperationParams X n) :=
    (hX.isUnion_reducedRegion hX.oldOrder_lt le_rfl).of_dvd (C.cells_side_dvd_pi _)
  have hZΛ := hX.reducedRegion_self_subset_treatedBox
  set x := (C.cells j hj).centre y with hx
  -- `U^r_0`, continued as in the definition of the axial gauge on a support
  set F : GField G C.size := (ℓ.boxMinimiserAt P X 𝔫 R s z.outer).extend
    (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
        (LatticeSymm.ofSignedPerm R) z.outer)).background with hF
  have hax : (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGauge 𝔫.𝔱
      𝔫.cubeTest.hr F := (CubeTestParams.freeMinimiser_spec H.isFreeDefined).2
  have hxΩ : x ∈ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω n :=
    H.isFreeDataRegion.siteNbhd_subset_freeSeq_Ω 𝔫.cubeTest hL H.eMc_le H.M₁_le
      (subset_siteNbhd _ _ (hZΛ hxZ))
  have key := (ht ▸ hclose C.toScales hCL t : 𝔫.𝔱.HasCloseTransports c₁)
    |>.norm_gauge_centre_sub_one_le (ht ▸ TransportRule.ofRetained_transportsOne hr hG t)
      ℓ.ord_le (hr := 𝔫.cubeTest.hr) (F := F) (u := u) (by positivity) hϑ₁ (x := x)
      (fun m hm ↦ hax x m (hm.trans_le ((DomainSeq.toDomSeq _).mem_iff x n |>.1 hxΩ)))
      (fun i hi hin b hb ↦ ?_) ?_ hj hjn
  · have e : (C.cells j hj).centre ((C.cells j hj).cubeOf x) = x :=
      congrArg _ (CubeGrid.cubeOf_centre _)
    rwa [e, hCL] at key
  · have hbZ := Scales.bondsWithin_mono (hZn x hxZ) hb
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbZ
    have hcell := C.bondCells_subset hi (hZn.of_dvd
      (C.cells_side_dvd_cells hi ℓ.ord_le hin.le)) h₁ h₂
    have hbΛ := Scales.bondsWithin_mono hZΛ hbZ
    have e := huW i hi b hin.le (Scales.bondsWithin_subset_bondsMeeting _ hbΛ) fun _ ↦ hbΛ
    have e' : fieldAverage C.toScales 𝔫.cubeTest.hr i hi (F.gauge u) b.1 b.2 =
        Data.averages 𝔫.cubeTest.hr
          (((ℓ.boxMinimiserAt P X 𝔫 R s z.outer).extend 1).gauge u) i b.1 b.2 := by
      rw [Data.averages_apply_of_le _ _ hi]
      refine fieldAverage_apply_congr_of_bondCells _ _ hi b fun μ w hw hw' ↦ ?_
      have hm : (μ, w) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) := mem_bondsIn.2
        ⟨hX.treatedBox_subset_unionSites (hZΛ (hcell hw)),
          hX.treatedBox_subset_unionSites (hZΛ (hcell hw'))⟩
      simp only [GField.gauge, hF, SupportField.extend_of_mem _ _ hm]
    rw [e', ← e]
    exact href hCL hX hL h hϑ₂ i hi hin b (hcell.trans (subset_siteNbhd _ _))
  · rw [huy]
    exact (h.norm_gauge_sub_one_le _).trans (le_mul_of_one_le_left hϑ₀ hC₂)

/-- **The data `D_h` of data in the gauge of the boxes are regular** (Core, the proof of
`prop:chain-regular`, "The four sets of data", with `def:box-fluctuation`(iv), (v)): there are
`c > 0` and `C' ≥ 1`, depending on `G` and `L`, with the following property.  Let `z` be a centre
of the box of `X` at which the box has the bounds of `prop:box-pair` with `ϑ ≤ c`, and let `W` be
data at which the factor `φ_Λ` of the box does not vanish, with the outer field of `z` on the bonds
of `T^{(n)}` in `X` with no end in `Λ_X`, and in the gauge of the boxes: `W = V_0` on the tree
`T^r_0`.  Then the data `D_h` of `W` are regular on `W_h^{∼3}` with the constant `a_⋆ + C' ϑ`.

In the Core the constant is `a_⋆`, as its test is formed with `V_0`, which contains the gauge
transformation `u₀`; ours is formed without it (`Label.boxReferenceData`, ledger entry 623).  For
the numbers of the Core, `ϑ = C₂₄ M⁷ ε_n` (`MinimiserConstants.IsBoxPairConstants`), so
`C' ϑ ≤ a_⋆` for a small coupling, and the constant is at most the `2 a_⋆` of
`eq:chain-constants`. -/
theorem exists_isRegularData_boxHalfData_of_boxFactor_ne_zero {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G}
      {t : RetainedGauge.TransportRule}, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {R : SignedPerm (Fin 4)}
      {s B₃ ϑ : ℝ} {z : BoxPairCentre C n G}, 𝔫.ε (P.oldOrder n) ≠ ⊤ →
      ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃ →
      𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z →
      hX.BoxPairProperty hL 𝔫 R s z z.outer.toConfig ϑ → ϑ ≤ c → ∀ {W : Data G C.toScales},
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = W n b.1 b.2) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
        (W i b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2) →
      hX.boxFactor hL 𝔫 R s W ≠ 0 →
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
        (ℓ.boxHalfData P X W) (P.aStar + C' * ϑ) := by
  obtain ⟨c, C', hc, hC', H'⟩ := exists_boxPairReference_eq_averages_near hr hG L
  refine ⟨c, 4 * C', hc, by linarith, ?_⟩
  intro C hCL 𝔫 t ht n ℓ P X hX hL R s B₃ ϑ z hε H hGz h hϑ W hz hT hφ
  have hϑ₀ : 0 ≤ ϑ := (norm_nonneg _).trans (h.norm_gauge_sub_one_le 0)
  obtain ⟨u, hu, huW, hun⟩ := H' hCL ht hX hL H hGz h hϑ
  -- the data on the tree are the transform of the reference data by `u`
  have hdef := isBoxDefinedAt_of_boxFactor_ne_zero hφ
  have hW (i) (hi : i ≤ C.k) (b) (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi) :
      W i b.1 b.2 = (ℓ.boxReferenceData P X 𝔫 R s (W n)).gauge u i b.1 b.2 := by
    rw [boxReferenceData, ← Data.averages_gauge, ← hX.boxMinimiserAt_congr_of_outerBonds hdef hz]
    exact Subtype.ext ((hT i hi b hb).trans (huW i hi b (.inl hb)))
  have key := hX.isRegularData_boxHalfData_of_boxHalfFactor_ne_zero hL hε (by positivity) hu hW
    (fun hh y hy ↦ hun _ hh hX.oldOrder_lt.le y <| hX.oldNbhd_three_subset_reducedRegion <|
      oldNbhd_mono (by norm_num) (mem_sdiff.1 hy).1)
    (boxHalfFactor_ne_zero_of_boxFactor_ne_zero hφ)
  convert key using 1
  ring

/-- **The hypothesis on the data `D_h` at the fields of a term** (Core, the proof of
`prop:chain-regular`, "The four sets of data"): in the setting of
`exists_isRegularData_boxHalfData_of_boxFactor_ne_zero`, let `V` be a field of the label at which
the factor `Π^Θ_X` of the operation does not vanish, and whose data `V^{(N)}` are in the gauge of
the boxes, as those of `MinimiserConstants.IsStageFieldConstant.exists_gauge_boxes`.  Then the data
`D_h` of `V^{(N)}` are regular on `W_h^{∼3}` with the constant `a_⋆ + C' ϑ`.  The hypothesis `hh` of
`AreSmallOld.isRegularData_chainCutData` is about the data `D_h` of `V''` and has the constant of
`V''`.  It follows from this in two steps: `V''` is `V^{(N)}` on the bonds which `D_h` reads
(`AreSmallOld.chainOldData_of_mem_bondsMeeting`), and `a_⋆ + C' ϑ ≤ 2 a_⋆`.

`C' ϑ ≤ a_⋆` holds for a small coupling with `ϑ = C₂₄ M⁷ ε_n`, and then the constant is at most the
`2 a_⋆` of `eq:chain-constants`.  This replaces the argument of the Core, whose test is formed with
`u₀` and gives `a_⋆` (ledger entry 623). -/
theorem exists_isRegularData_boxHalfData_stageData {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G}
      {t : RetainedGauge.TransportRule}, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {R : SignedPerm (Fin 4)}
      {s B₃ ϑ : ℝ} {z : BoxPairCentre C n G}, 𝔫.ε (P.oldOrder n) ≠ ⊤ →
      ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃ →
      𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z →
      hX.BoxPairProperty hL 𝔫 R s z z.outer.toConfig ϑ → ϑ ≤ c → ∀ {V : Data G C.toScales},
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 =
          ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth i b.1 b.2 : GLN) =
          ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2) →
      ∀ {Θ : (j : ℕ) → Form1 N (C.cellNum j)}, hX.operationGaugeProduct hL 𝔫 R s V Θ ≠ 0 →
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
        (ℓ.boxHalfData P X (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth))
          (P.aStar + C' * ϑ) := by
  obtain ⟨c, C', hc, hC', H⟩ := exists_isRegularData_boxHalfData_of_boxFactor_ne_zero hr hG L
  exact ⟨c, C', hc, hC', fun hCL _ _ ht _ _ _ _ hX hL _ _ _ _ _ hε hz hGz h hϑ _ hout hT _ hΘ ↦
    H hCL ht hX hL hε hz hGz h hϑ hout hT (hX.boxFactor_ne_zero_of_operationProduct_ne_zero hΘ)⟩

end Label.IsSmallOld

end CoreLean.WilsonLoop
