module

public import CoreLean.WilsonLoop.Core.BoxSurfaceForm
public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.SecondPairField

/-!
# The second pair in its frame next to the surface

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`(i): on the bonds within
the distance `9M_c a_h` of `𝒲₂` the gauge field `U'` of the frame is trivial
(`Label.AreSmallOld.secondFrameField_eq_one`), and the form `𝔞''`, with `W₂^ṽ = e^{ia₀𝔞''}U'`,
vanishes on the bonds next to `𝒲₂` and is at most `C(s_h + ς a_h/a_n)`, with its first differences
and their modulus.  This is the supposition (b) of `lem:cut-source-size`.

**The set over which `s_h` is taken.**  The bound at a site `x` reads the sources of the second link
at the sites within the unit `a_h` of `x` (`eq:link-field-holder`, the form with the supremum), and
these lie within `9M_c a_h + a_h ≤ 10M_c a_h` of `𝒲₂`.

**The number `ς`** of `eq:second-smallness` is at least `t + τ₀ + t_Λ`, and the field `𝔶₃` is at
most `C₂₈ς`.  Here a bound `q` of the two forms `𝔶₃` and `𝐒₀` of the first configuration takes its
place, and the last term of the bound is `(q + t_Λ) a_h/a_n`.

## Main statements

* `Label.AreSmallOld.expU_move_of_mem_treatedBox`: the field of the move of the second link in a
  box, `e^{ia₀𝒜₂} = e^{ia₀𝒜°}e^{ia₀𝔶₃}`.
* `Label.AreSmallOld.isUnitBoundAt_secondFrameForm`: the bound of `𝔞''`.
* `Label.AreSmallOld.secondFrameForm_eq_zero`: `𝔞'' = 0` on the bonds between the sites within
  `M₁a₀` of `𝒲₂`.

## References

* Core, `lem:second-pair-frame`(i), `lem:cut-source-size`(b), the proof of
  `prop:third-configuration`, `lem:collar-flow`, `lem:chain-link`, `eq:link-field-holder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

/-! ### The second link next to the surface -/

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {χ θ θ' : Site C.size → ℝ} {t tΛ τ₀ s β q sh : ℝ}
  {J : LinkArgument N C.toScales} {𝒜 y : Form1 N C.size}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ g v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {r₀ r₁ : ℕ} {x : Site C.size}

/-- **The field of the move of the second link in a box** (Core, `eq:second-objects` and
`lem:chain-link`): `e^{ia₀𝒜₂} = e^{ia₀𝒜°}e^{ia₀𝔶₃}` there, since the cut-off `χ` of the outer form
vanishes in the boxes; and `𝒜°` is formed there with the gauge and the form of the box. -/
theorem expU_move_of_mem_treatedBox (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ)
    (hlink : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Zr χ τ₀ s
      J 𝒜 E υ)
    (hJ : J.inner = innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v J.fluctuation J.form A))
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X)) :
    expU ((Complex.I * (C.spacing 0 : ℂ)) • 𝒜 b.1 b.2) =
      expU ((Complex.I * (C.spacing 0 : ℂ)) • innerForm θ (ℓ.secondFrameGauge P 𝒳 Y₂ v)
        (frameForm C.toScales (ℓ.secondFrameGauge P 𝒳 Y₂ v) J.fluctuation J.form
          (ℓ.secondBoxForm P 𝒳 Y₂ A)) b.1 b.2) *
        expU ((Complex.I * (C.spacing 0 : ℂ)) • J.fluctuation b.1 b.2) := by
  have hbX := (mem_bondsIn.1 hb).1
  have hsub : ℓ.treatedBox P.toOperationParams X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ :=
    (h𝒳 X hX).treatedBox_subset_unionSites.trans (CubeGrid.unionSites_mono hXY)
  have hsub₂ : ℓ.treatedBox P.toOperationParams X ⊆ (𝔖₂).X :=
    subset_inter (hsub.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)) fun _ hz ↦
      mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).treatedBox_subset_unionSites hz⟩)
  have hχ₀ : χ b.2 = 0 := hχ.eq_zero _ (hsub₂ hbX) fun h ↦
    (h𝒳.notMem_siteNbhd_compl_of_dinf_le hL 𝔫.toBoundaryParams hY
      (mem_treatedBoxRegion.2 ⟨X, hX, hbX⟩) (hsub hbX) (z := b.2) (by simp))
      (siteNbhd_mono subset_rfl (Nat.sub_le _ 1) h)
  have h₁ := hlink.expU_move b (bondsIn_mono hsub₂ hb)
  rw [hχ₀, Complex.ofReal_zero, zero_smul, smul_zero, expU_zero, one_mul, hJ] at h₁
  rw [h₁]
  simp only [innerForm, secondForm_of_mem hX hXY hbX, frameForm, movedForm_apply, AdF1,
    secondFrameGauge_of_mem hX hXY hbX, secondBoxForm_of_mem hX hXY hb]

omit [CompactSpace G.carrier] in
/-- The box at a site `x` of `Y₂ ∖ 𝒲₂` within `9M_c a_h` of `𝒲₂`, and the bounds there of the two
fields of the second link, in the unit `a_h`, and of the two forms of the first one, in the unit
`a_n`. -/
private theorem exists_box_isUnitBoundAt (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Zr t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y g)
    (h𝔄 : ∀ z ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig J.fluctuation z z q)
    (hS₀ : ∀ z ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig J.form z z q)
    (hδ : 0 ≤ ν.rate) (hβ₀ : 0 < β) (hβ : β ≤ ν.βd) (hCfl : 0 ≤ Cfl) (hx : x ∈ (𝔖₂).Y)
    (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))
    (hsh : ∀ x' ∈ (𝔖₂).Y, x' ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
        (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x' ≤ sh) :
    (𝔖₂).D.toDomSeq.sc x = P.oldOrder n ∧ ∃ X ∈ 𝒳, X ⊆ Y₂ ∧
      (∀ z, d1 x z ≤ C.L ^ P.oldOrder n → IsInnerSite (ℓ.treatedBox P.toOperationParams X) z) ∧
      IsUnitBoundAt C.toScales Z.base.toConfig y (P.oldOrder n) (C.L ^ P.oldOrder n) β x
        (5 * ((Cfl + Cβ β) * sh)) ((Cfl + Cβ β) * sh) ∧
      IsUnitBoundAt C.toScales Z.base.toConfig 𝒜 (P.oldOrder n) (C.L ^ P.oldOrder n) β x
        (5 * sh) sh ∧
      IsUnitBoundAt C.toScales Z.base.toConfig J.fluctuation n (C.L ^ P.oldOrder n)
        ((1 + ν.βd) / 2) x q q ∧
      IsUnitBoundAt C.toScales Z.base.toConfig J.form n (C.L ^ P.oldOrder n)
        ((1 + ν.βd) / 2) x q q := by
  obtain ⟨X, hX, hbox⟩ :=
    h𝒳.exists_treatedBox_of_mem_siteNbhd hL 𝔫.toBoundaryParams.eMc_add_two_le hxW
  set h := P.oldOrder n with hh
  have hMc : 28 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hMh : 28 * C.L ^ h ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ h := Nat.mul_le_mul_right _ hMc
  have hLh : 0 < C.L ^ h := pow_pos C.L_pos _
  have hbox' {z} (hz : dinf x z ≤ C.L ^ h + 2) := hbox z (by rw [mul_assoc]; omega)
  have hxX := hbox' (z := x) (by simp)
  have hsubX := (h𝒳 X hX).treatedBox_subset_unionSites
  have hXY : X ⊆ Y₂ := hY.subset_of_mem_unionSites hX (hsubX hxX.1) (mem_sdiff.1 (mem_inter.1 hx).1).1
  have hsc : (𝔖₂).D.toDomSeq.sc x = h := h𝒳.sc_chainOldSeq_eq hL hxX.2 fun hx₁ ↦
    (mem_sdiff.1 (mem_inter.1 hx).1).2 (chainNbhd_mono one_le_two hx₁)
  have hsub₂ : ℓ.treatedBox P.toOperationParams X ⊆ (𝔖₂).X :=
    subset_inter ((hsubX.trans (CubeGrid.unionSites_mono hXY)).trans
      ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)) fun _ hz ↦
        mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, hsubX hz⟩)
  have hXY' : X ⊆ Y := unionSites_subset_unionSites.1 ((unionSites_mono hXY).trans
    ((CubeGrid.subset_enlargeSites _ 1 _).trans hY₂))
  have hin (z) (hz : d1 x z ≤ C.L ^ h) : IsInnerSite (ℓ.treatedBox P.toOperationParams X) z :=
    isInnerSite_of_forall_dinf_le (fun p hp ↦ (hbox' hp).1) ((dinf_le_d1 x z).trans hz)
  have hU₂ := (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1).mono hsub₂
  have hGU₂ : IsGField G ((U₂).extend 1).toConfig := GField.isGField_toConfig _
  have hsh' : ∀ x' ∈ (𝔖₂).Y, d1 x' x ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x →
      (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x' ≤ sh := fun x' hx' hd ↦ by
    refine hsh x' hx' ?_
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hxW
    refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle x' x w).trans ?_⟩
    rw [hsc] at hd
    have := (dinf_le_d1 x' x).trans hd
    rw [mul_assoc] at hxw ⊢
    omega
  have hD := (LocalisedSetting.unitNorm_add_unitHolder_le_linkSource hx).trans
    (hsh' x hx (by simp [d1_self]))
  have hy := hfl.unitNorm_add_unitHolder_le hδ hCfl hβ₀ hβ hx hsh'
  have pos (c : Form1 N C.size) :
      0 ≤ unitNorm ((U₂).extend 1).toConfig c ((𝔖₂).D.spacingAt x) x ∧
        0 ≤ (𝔖₂).unitHolder β ((U₂).extend 1).toConfig c x :=
    ⟨unitNorm_nonneg ((𝔖₂).D.spacingAt_pos x).le, LocalisedSetting.unitHolder_nonneg⟩
  have iD := (𝔖₂).isUnitBoundAt_of_unitHolder_le hGU₂ hβ₀.le hx
    ((le_add_of_nonneg_right (pos 𝒜).2).trans hD) ((le_add_of_nonneg_left (pos 𝒜).1).trans hD)
  have iy := (𝔖₂).isUnitBoundAt_of_unitHolder_le hGU₂ hβ₀.le hx
    ((le_add_of_nonneg_right (pos y).2).trans hy) ((le_add_of_nonneg_left (pos y).1).trans hy)
  rw [hsc] at iD iy
  have hhn : C.L ^ h ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n)
  exact ⟨hsc, X, hX, hXY, hin, iy.congr_config hin hU₂, iD.congr_config hin hU₂,
    isUnitBoundAt_of_isFormBoundAt hX hXY' hhn hin h𝔄,
    isUnitBoundAt_of_isFormBoundAt hX hXY' hhn hin hS₀⟩

/-- **The field `𝔞''` next to the surface** (Core, `lem:second-pair-frame`(i), the last condition of
the supposition (b) of `lem:cut-source-size`), at a site `x` of `Y₂ ∖ 𝒲₂` within `9M_c a_h` of `𝒲₂`:
in the unit `a_h`, which is the unit of the old sequence at `x`, and with the background field `U'`,

`N(𝔞''; x) + [𝔞'']_β(x) ≤ C(s_h + (q + t_Λ) a_h/a_n)`,

and the norm and the modulus have the same bound at the sites within `a_h` of `x`, in the form
`IsUnitBoundAt`.  Here `s_h` is a bound of the sum `S₂` of the sources of the second link at the
sites of `Y₂ ∖ 𝒲₂` within `10M_c a_h` of `𝒲₂`, and `q` a bound of the two forms `𝔶₃` and `𝐒₀` of the
first configuration `W₃ = e^{ia₀𝔶₃}e^{ia₀𝐒₀}U`, in the units of the first link and so in the unit
`a_n` next to the box.  Both numbers `q` and `t_Λ` are at most a multiple of the number `ς` of
`eq:second-smallness`.  The other conditions of the supposition (b) are on `U'`, which is trivial at
these sites (`secondFrameField_eq_one`).

The Core quotes the step of the proof of `prop:third-configuration` on the second configuration.
Here it is the identity of the four factors `expU_frameForm_scaleForm`. -/
theorem isUnitBoundAt_secondFrameForm (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ)
    (hlink : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Zr χ τ₀ s
      J 𝒜 E υ)
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Zr t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y g)
    (hJ : J.inner = innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v J.fluctuation J.form A))
    (hv : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A)
    (hθ : IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hθ' : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ')
    (h𝔄 : ∀ z ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig J.fluctuation z z q)
    (hS₀ : ∀ z ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig J.form z z q)
    (hδ : 0 ≤ ν.rate) (hβ₀ : 0 < β) (hβ : β ≤ ν.βd) (hβ₁ : ν.βd ≤ 1) (hCfl : 0 ≤ Cfl)
    (htΛ : 0 ≤ tΛ) (hx : x ∈ (𝔖₂).Y)
    (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))
    (hsh : ∀ x' ∈ (𝔖₂).Y, x' ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
        (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x' ≤ sh)
    (hsmall : (1 + Cfl + Cβ β) * sh + (q + tΛ) ≤ 1 / 50000) :
    IsUnitBoundAt C.toScales (ℓ.secondFrameField P 𝒳 Y₂ θ' v A Z.base.toConfig)
        (ℓ.secondFrameForm P 𝒳 Y₂ θ' v y J.form A) (P.oldOrder n) (C.L ^ P.oldOrder n) β x
        (11000000 *
          ((1 + Cfl + Cβ β) * sh + (q + tΛ) * (C.spacing (P.oldOrder n) / C.spacing n)))
        (11000000 *
          ((1 + Cfl + Cβ β) * sh + (q + tΛ) * (C.spacing (P.oldOrder n) / C.spacing n))) ∧
      unitNorm (ℓ.secondFrameField P 𝒳 Y₂ θ' v A Z.base.toConfig)
          (ℓ.secondFrameForm P 𝒳 Y₂ θ' v y J.form A) ((𝔖₂).D.spacingAt x) x +
        (𝔖₂).unitHolder β (ℓ.secondFrameField P 𝒳 Y₂ θ' v A Z.base.toConfig)
          (ℓ.secondFrameForm P 𝒳 Y₂ θ' v y J.form A) x ≤
        22000000 *
          ((1 + Cfl + Cβ β) * sh + (q + tΛ) * (C.spacing (P.oldOrder n) / C.spacing n)) := by
  obtain ⟨hsc, X, hX, hXY, hin, iy, iD, iY, iB⟩ :=
    exists_box_isUnitBoundAt hY hY₂ hfl h𝔄 hS₀ hδ hβ₀ hβ hCfl hx hxW hsh
  have key := (hv.isBoxFrame_secondFrameGauge hX hXY).isUnitBoundAt_frameForm_scaleForm
    (GField.isGField_toConfig _) (secondFrameGauge_mem hv.gauge_mem) hθ.isUnitCutoff
    hθ'.isUnitCutoff (P.oldOrder_le n) hβ₀.le (by linarith : β ≤ (1 + ν.βd) / 2) (by linarith) htΛ
    hin (fun b hb ↦ expU_move_of_mem_treatedBox hY hχ hlink hJ hX hXY hb) iy iD iY iB
    (by linarith)
  have e : expMul (C.spacing 0 : ℂ) (-scaleForm (fun z ↦ (θ' z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y₂ A))
      (Z.base.toConfig.gauge (ℓ.secondFrameGauge P 𝒳 Y₂ v)) =
        ℓ.secondFrameField P 𝒳 Y₂ θ' v A Z.base.toConfig := by
    rw [gauge_eq_expMul_secondFrameField (θ := θ') (A := A), expMul_neg_expMul]
  rw [e] at key
  replace key := key.mono (m' := 11000000 * ((1 + Cfl + Cβ β) * sh +
    (q + tΛ) * (C.spacing (P.oldOrder n) / C.spacing n))) (M' := 11000000 *
      ((1 + Cfl + Cβ β) * sh + (q + tΛ) * (C.spacing (P.oldOrder n) / C.spacing n)))
        (by linarith) (by linarith)
  refine ⟨key, ?_⟩
  obtain ⟨h₁, h₂⟩ := key.unitNorm_le_and_unitHolder_le key.nonneg hsc
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- **The field `𝔞''` vanishes at the surface** (Core, `lem:second-pair-frame`(i)): on the bonds of
`Y₂ ∖ 𝒲₂` with both ends at an `ℓ^∞`-distance of at most `M₁a₀` from `𝒲₂`. Only the
four size bounds at this bond are needed when the cut-offs equal one at its first end.

These bonds have no end in the first domain of the sequence of the second link, whose distance from
`𝒲₂` is greater than `M₁a₀`, so that they are bonds of its layer `0`.  They lie in the first domain
of the old sequence, since the unit of the old sequence is `a_h` at these sites and `h ≥ 1`.  So the
data `E°` of the second link vanish there (`IsLinkArgument.exponent_eq_zero`: for `h = 1` too, since
the layer `0` of the old sequence does not reach `𝒲₂`), and `E₂ = E°` away from the boundary of the
domain.  Hence `𝔶₂ = 𝒜₂` by `lem:collar-flow`, and since `θ_∂ = θ_♭ = 1` there, the product of the
four factors of `expU_frameForm_scaleForm` is trivial. -/
theorem secondFrameForm_eq_zero_of_mul_norm_le (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Y₂.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ)
    (harg : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Zr τ₀ s J)
    (hlink : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Zr χ τ₀ s
      J 𝒜 E υ)
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Zr t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y g)
    (hJ : J.inner = innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v J.fluctuation J.form A))
    {b : Fin 4 × Site C.size} (hv : v b.2 ∈ G.carrier) (hθ : θ b.2 = 1) (hθ' : θ' b.2 = 1)
    (sy : C.spacing 0 * ‖y b.1 b.2‖ ≤ 1 / 1024)
    (sY : C.spacing 0 * ‖J.fluctuation b.1 b.2‖ ≤ 1 / 1024)
    (sB : C.spacing 0 * ‖J.form b.1 b.2‖ ≤ 1 / 1024)
    (sA : C.spacing 0 * ‖A b.1 b.2‖ ≤ 1 / 1024)
    (hb : b ∈ bondsIn (𝔖₂).Y)
    (hb₁ : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁)
    (hb₂ : b.2 + unit _ b.1 ∈
      siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁) :
    ℓ.secondFrameForm P 𝒳 Y₂ θ' v y J.form A b.1 b.2 = 0 := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  obtain ⟨X, hX, hbox⟩ :=
    h𝒳.exists_treatedBox_of_mem_siteNbhd (p := x) hL 𝔫.toBoundaryParams.eMc_add_two_le hb₁
  have hMc := 𝔫.toBoundaryParams.M₁_le
  have hpos := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
  have hM := Nat.le_mul_of_pos_right (C.L ^ 𝔫.toBoundaryParams.eMc) (pow_pos C.L_pos (P.oldOrder n))
  have hxX := hbox x (by simp only [dinf_self]; omega)
  have hbX : (μ, x) ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) :=
    mem_bondsIn.2 ⟨hxX.1, (hbox (x + unit _ μ) (by have := dinf_self_add_unit x μ; omega)).1⟩
  have hXY := hY.subset_of_mem_unionSites hX ((h𝒳 X hX).treatedBox_subset_unionSites hxX.1)
    (mem_sdiff.1 (mem_inter.1 hx).1).1
  -- the bond lies in the layer `0` of the sequence of the link, and not of the old sequence
  have hΩ' {z : Site C.size}
      (hz : z ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁) :
      z ∉ (𝔖₂).D'.Ω 1 := fun h ↦ by
    rw [(isHoleRefinement_secondSetting h1 hn hYc hY).Ω_eq 1, min_eq_left h1] at h
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    exact mem_compl.1 (mem_of_mem_minimalSeq_Ω_one_of_dinf_le (heMc := 𝔫.toBoundaryParams.heMc)
      (hn := (P.oldOrder_le n).trans ℓ.ord_le) (mem_inter.1 h).2
        ((dinf_comm w z).trans_le hzw)) hw
  have hΩ : x ∈ (𝔖₂).D.Ω 1 :=
    (𝔖₂).D.Ω_anti h1 (h𝒳.chainCollar_subset_chainOldΩ (mem_chainCollar.2
      ⟨hxX.2, fun hx₁ ↦ (mem_sdiff.1 (mem_inter.1 hx).1).2 (chainNbhd_mono one_le_two hx₁)⟩))
  have hlay := DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨hΩ' hb₁, hΩ' hb₂⟩
  have hwith : (μ, x.cast C.cellNum_zero.symm) ∈ C.bondsWithin 0 (Nat.zero_le _) (𝔖₂).Y :=
    Scales.mem_bondsWithin.2 ⟨by convert hx; exact C.centre_cells_zero_cast x,
      by convert hx'; exact C.centre_cells_zero_cast_add_unit x μ⟩
  have hxY := (mem_sdiff.1 (mem_inter.1 hx).1).1
  have hSb {z : Site C.size} (hz : dinf x z ≤ 1) :
      z ∉ (𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂) :=
    h𝒳.notMem_boundarySites_of_dinf_le hY
      (mem_treatedBoxRegion.2 ⟨X, hX, (mem_bondsIn.1 hbX).1⟩) hxY
        (hz.trans (by have := pow_pos C.L_pos n; omega))
  have hE : E 0 μ (x.cast C.cellNum_zero.symm) = 0 := by
    refine (hlink.exponent_eq 0 _ _ hlay hwith fun h ↦ ?_).trans
      (harg.exponent_eq_zero 0 _ _ hlay hwith fun h ↦
        (DomainSeq.mem_layerBonds_zero_cast_iff.1 h).1 hΩ)
    exact (Scales.mem_bondsMeeting_zero_cast_iff.1 h).elim (hSb (by simp))
      (hSb (dinf_self_add_unit x μ))
  have hy𝒜 : y μ x = 𝒜 μ x := hfl.form_eq (μ, x) (bondsIn_mono (𝔖₂).Y_subset_X hb) fun _ ↦
    ⟨hΩ' hb₁, hΩ' hb₂, hE⟩
  have hv' : ℓ.secondFrameGauge P 𝒳 Y₂ v x ∈ G.carrier := by
    rw [secondFrameGauge_of_mem hX hXY hxX.1]
    exact hv
  exact frameForm_scaleForm_eq_zero hv' hθ hθ' sy sY sB
    (by rwa [secondBoxForm_of_mem hX hXY hbX]) hy𝒜
    (expU_move_of_mem_treatedBox hY hχ hlink hJ hX hXY hbX)

/-- The global bounds on the first frame and the sources imply the four bond bounds
for vanishing at the surface (Core, `lem:second-pair-frame`(i)). -/
theorem secondFrameForm_eq_zero (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Y₂.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    (hχ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ)
    (harg : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) hG ν U₂ Zr τ₀ s J)
    (hlink : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U₂ Zr χ τ₀ s
      J 𝒜 E υ)
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Zr t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y g)
    (hJ : J.inner = innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v J.fluctuation J.form A))
    (hv : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A)
    (hθ : IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hθ' : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ')
    (hr₀ : 𝔫.toBoundaryParams.M₁ ≤ r₀)
    (h𝔄 : ∀ z ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig J.fluctuation z z q)
    (hS₀ : ∀ z ∈ (𝔖₃).Y, (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig J.form z z q)
    (hδ : 0 ≤ ν.rate) (hβ₀ : 0 < β) (hβ : β ≤ ν.βd) (hCfl : 0 ≤ Cfl) (htΛ : 0 ≤ tΛ)
    (hsh : ∀ x' ∈ (𝔖₂).Y, x' ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) →
        (𝔖₂).linkSource ν.rate β ((U₂).extend 1).toConfig 𝒜 E x' ≤ sh)
    (hsmall : (1 + Cfl + Cβ β) * sh + (q + tΛ) ≤ 1 / 50000) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (𝔖₂).Y)
    (hb₁ : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁)
    (hb₂ : b.2 + unit _ b.1 ∈
      siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁) :
    ℓ.secondFrameForm P 𝒳 Y₂ θ' v y J.form A b.1 b.2 = 0 := by
  obtain ⟨μ, x⟩ := b
  have hx := (mem_bondsIn.1 hb).1
  have hM₁ : 𝔫.toBoundaryParams.M₁ ≤
      6 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n := by
    refine 𝔫.toBoundaryParams.M₁_le.trans ?_
    calc C.L ^ 𝔫.toBoundaryParams.eMc = C.L ^ 𝔫.toBoundaryParams.eMc * 1 := (mul_one _).symm
      _ ≤ 6 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (pow_pos C.L_pos _)
  have hxW := siteNbhd_mono subset_rfl hM₁ hb₁
  obtain ⟨-, X, hX, hXY, hin, iy, iD, iY, iB⟩ :=
    exists_box_isUnitBoundAt hY hY₂ hfl h𝔄 hS₀ hδ hβ₀ hβ hCfl hx
      (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
        hxW) hsh
  have hbX := (hin x (by simp [d1_self]) μ).1
  have hxx : d1 x x ≤ C.L ^ P.oldOrder n := by simp [d1_self]
  have hU : IsGField G Z.base.toConfig := GField.isGField_toConfig _
  have hF := hv.isBoxFrame X hX hXY
  have small (j : ℕ) {M : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (hε : ε ≤ 1 / 1024)
      (hM : C.spacing j * ‖M‖ ≤ ε) : C.spacing 0 * ‖M‖ ≤ 1 / 1024 :=
    ((mul_le_mul_of_nonneg_right (C.spacing_monotone j.zero_le) (norm_nonneg _)).trans hM).trans hε
  have := iy.nonneg
  have := iD.nonneg
  have := iY.nonneg
  exact secondFrameForm_eq_zero_of_mul_norm_le h1 hn hYc hY hχ harg hlink hfl hJ
    (b := (μ, x)) (hv.gauge_mem x) (hθ.eq_one x hxW)
    (hθ'.eq_one x (siteNbhd_mono subset_rfl hr₀ hb₁))
    (small _ (by linarith) (iy.mul_norm_le hU hxx μ).1)
    (small _ (by linarith) (iY.mul_norm_le hU hxx μ).1)
    (small _ (by linarith) (iB.mul_norm_le hU hxx μ).1)
    (small _ (by linarith) (hF.norm_le _ hbX)) hb hb₁ hb₂

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
