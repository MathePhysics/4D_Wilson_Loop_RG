module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.BoxAverages
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.MoveGaugeBlock
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical
public import CoreLean.WilsonLoop.Core.TorusMovedBackground

/-!
# The Landau gauge of the background of the box, for a pair of regions

`prop:box-general`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for a pair of
regions `Z ⊃ Λ` of `prop:free-data`, as `X ⊃ Λ_X` is one.  The restriction to `Λ` of the minimiser
`U^r_0 = U_{n,Z}(V^r_Λ)` in the axial gauge is minimal for its averages
(`prop:comparison`(i)), and so is a transform of `e^{ia₀𝔸_0}` (`thm:background-field`(iii) at the
trivial configuration); hence a gauge transformation `u_0` of the points of the fine lattice in `Λ`
with `(U^r_0)^{u_0} = e^{ia₀𝔸_0}` on the bonds in `Λ` (`thm:minimiser`(ii)).

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.BoxLandauProperty`: the conclusion of `prop:box-general`(iii).
* `CoreLean.WilsonLoop.BackgroundFieldNumbers.trivialRadius`: the radius of the polydisc of `ℋ` at
  the trivial pair.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.isLandauSetting`: the hypotheses under which the
  form `𝔸_0` and its gauge exist (`CubeTestParams.IsLandauSetting`) hold for `U^r_0`.
* `CoreLean.WilsonLoop.CubeTestParams.IsLandauSetting.moveGauge_boxForm_mem`: the hypothesis
  under which the `u_0` of `IsLandauSetting.exists_gauge` has its values in `G`.
* `CoreLean.WilsonLoop.CubeTestParams.IsLandauSetting.boxLandauProperty`: the bounds of
  `eq:box-landau`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_boxLandauProperty`: `prop:box-general`(iii)
  for a pair of regions.

Both are about numbers at which `lem:support-moved-minimiser` holds (`HasSupportMovedMinimiser`).
It is proved for the numbers of `thm:minimiser` beyond thresholds
(`MinimiserConstants.eventually_hasSupportMovedMinimiser` in `SupportMovedMinimiserExists`).

## References

* Core, `prop:box-general`(iii), `eq:box-landau`, `prop:comparison`(i), `lem:two-minimisers`(i),
  `thm:background-field`, `thm:minimiser`(ii), `cor:axial-straight`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete RetainedGauge SequenceAverages
  SequenceIndex WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {F : GField G C.size}

omit [NeZero N] in
/-- The averages in `Λ` are those of the field up to the order `n`. -/
theorem boxAverageData_eqOnBondsUpTo :
    (P.boxAverageData Λ F).EqOnBondsUpTo n Λ (Data.averages P.hr F) := by
  refine Data.eqOnBondsUpTo_iff.2 fun i hi _ b hb ↦ ?_
  exact Data.piecewise_apply_of_mem hi (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)

omit [NeZero N] in
/-- The averages of `F` in `Λ` on the bonds of the layers, if they are at most `ϑ` from `1`. -/
theorem norm_toLayer_boxAverageData_sub_one_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (h : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
      ‖((fieldAverage C.toScales P.hr i hi F b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ)
    (c : LBond (P.freeSeq n hn Λ).toSeqDom) :
    ‖(((P.boxAverageData Λ F).toLayer (P.freeSeq n hn Λ) c : GLN) : Mat) - 1‖ ≤ ϑ := by
  have hcn := (P.freeSeq n hn Λ).scale_le_of_Ω_succ (P.freeSeq_Ω_succ n hn Λ) c
  have key : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b : Fin 4 × Site (C.cellNum i),
      ‖((P.boxAverageData Λ F i b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ := fun i hi hin b ↦ by
    by_cases hb : b ∈ C.bondsWithin i hi Λ
    · rw [boxAverageData, Data.piecewise_apply_of_mem hi hb, Data.averages_apply_of_le _ _ hi]
      exact h i hi hin b hb
    · rw [boxAverageData, Data.piecewise_apply_of_notMem hi hb]
      exact (by simp : ‖((1 : GLN) : Mat) - 1‖ = 0).trans_le hϑ
  exact key c.scale c.2.1 hcn (c.1.2.2, (P.freeSeq n hn Λ).lbondSite c)

omit [NeZero N] in
/-- The logarithms of the averages of `F` in `Λ` are at most `2ϑ`, if the averages are at most `ϑ`
from `1` (Core, `lem:logarithm`(iii)). -/
theorem norm_dataRows_boxAverageData_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hϑr : ϑ ≤ P.r)
    (h : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
      ‖((fieldAverage C.toScales P.hr i hi F b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ)
    (c : LBond (P.freeSeq n hn Λ).toSeqDom) :
    ‖(P.freeSeq n hn Λ).dataRows (P.boxAverageData Λ F) 1 c‖ ≤ 2 * ϑ := by
  have hc := norm_toLayer_boxAverageData_sub_one_le hϑ h c
  rw [← DomainSeq.layerRows_toLayer, layerRows,
    show ((1 : Data G C.toScales).toLayer (P.freeSeq n hn Λ) c)⁻¹ = 1 from inv_one, mul_one]
  have h₁ := P.hr.norm_smul_logM_le (Data.toLayer_mem _ _ c) (hc.trans hϑr)
  rw [one_div, Complex.inv_I] at h₁
  exact h₁.trans (mul_le_mul (by linarith [Real.pi_le_four]) hc (norm_nonneg _) zero_le_two)

/-- **The setting of the Landau gauge on the box** (Core, the proof of `prop:box-general`(iii)): let
`F` be a field whose restriction to `Z` is minimal for regular data, lies in `𝔘_Z(α)`, and has
averages at most `ϑ` from `1` on the bonds in `Λ`, for a pair of regions `Z ⊃ Λ` of
`prop:free-data`.  Then the restriction of `F` to `Λ` is minimal for its averages
(`prop:comparison`(i)), these are regular with the constant `2L²α` (`lem:two-minimisers`(i)), and
the trivial configuration is a base of the background field on `Λ`. -/
theorem _root_.CoreLean.WilsonLoop.HasSupportMovedMinimiser.isLandauSetting {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (h : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    {eMc : ℕ} {heMc : eMc ≤ C.mT} (hMc : L * K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (hR : C.IsFreeDataRegion n hn Z Λ) {α : ℝ} (hα : 0 ≤ α) (hα₁ : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.a₁v)
    (hc : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r C.L)
    (hreg : SupportField.restrict Z F ∈
      regularFields ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z hG α)
    {V : Data G C.toScales}
    (hV : IsRegularData hr ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z V K.a₁v)
    (hF : IsMinimal hr ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z hG K.a₀v V
      (SupportField.restrict Z F))
    {ϑ ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hϑ₀ : 0 ≤ ϑ) (hϑr : ϑ ≤ r)
    (hϑ : 2 * ϑ ≤ Kd.Cd * ε)
    (hav : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
        ‖((fieldAverage C.toScales hr i hi F b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ) :
    (K.cubeTestParams hr hG C eMc heMc).IsLandauSetting n hn Λ F (Kd.Cd * ε) Kd.B₆ K.B₃ := by
  subst hL
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    le_trans (by nlinarith [C.L_pos, Nat.zero_le (K.R₂ * K.M₁)]) hMc
  have hfZ := K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn) (Z := Z) rfl hMc'
  have hfΛ := K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn) (Z := Λ) rfl hMc'
  let WZ := (K.cubeTestParams hr hG C eMc heMc).freeSeqSupport
    (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfZ) K.R₂_pos (pow_pos C.L_pos _) hMc' hM₂
      (hR.isUnion.of_dvd (C.pi_side_dvd_r _))
  let WΛ := (K.cubeTestParams hr hG C eMc heMc).freeSeqSupport
    (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfΛ) K.R₂_pos (pow_pos C.L_pos _) hMc' hM₂
      hR.isUnion_box
  have hZ : ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).MinimiserHyp hr Z hG K.a₀v K.a₁v
    K.B₃ := hK.minimiserHyp hfZ WZ
  have hΛ : ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Λ).MinimiserHyp hr Λ hG K.a₀v K.a₁v
    K.B₃ := hK.minimiserHyp hfΛ WΛ
  have hΛc : (C.cells n hn).IsUnion Λ := hR.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)
  have hΩ (j) : ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Λ).Ω j ⊆
      ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).Ω j := by
    rcases le_or_gt j n with hj | hj
    · rw [minimalSeq_Ω_of_le hj, minimalSeq_Ω_of_le hj]
      exact minimalDomain_mono hR.subset j
    · rw [minimalSeq_Ω, minimalΩ_of_lt hj]
      exact empty_subset _
  have hFe : (SupportField.restrict Z F).extend F = F := SupportField.extend_restrict F
  have hregΛ := isRegularData_averages_extend_of_mem_regularFields hr
    ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Λ) hΛ.two_mul_L_le hΛ.hasCollar
    ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) hΩ hR.subset hG hα hc hreg F
  rw [hFe] at hregΛ
  have hEq := boxAverageData_eqOnBondsUpTo (P := K.cubeTestParams hr hG C eMc heMc) (n := n)
    (Λ := Λ) (F := F)
  have htop := (K.cubeTestParams hr hG C eMc heMc).freeSeq_Ω_succ n hn Λ
  have hcrit := hZ.minimalOrbit.isCritical_of_isMinimal hZ.a₁v_nonneg le_rfl hV hF
  have hmin := hΛ.minimalOrbit.criticalOrbit.isMinimal_restrict_of_Ω_subset hΩ hZ.two_mul_L_le
    hΛ.two_mul_L_le hZ.hasCollar hΛ.hasCollar hR.subset hΛ.containsLayerBlocks hcrit
      (restrict_mem_fieldsWithData_averages hr _ Λ F) (by positivity) hα₁ hregΛ
  have hn₁ := norm_toLayer_boxAverageData_sub_one_le (P := K.cubeTestParams hr hG C eMc heMc)
    (hn := hn) hϑ₀ hav
  have hinv (c) : (((K.cubeTestParams hr hG C eMc heMc).boxAverageData Λ F).toLayer
      ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Λ) c *
        ((1 : Data G C.toScales).toLayer _ c)⁻¹ : GLN) =
      ((K.cubeTestParams hr hG C eMc heMc).boxAverageData Λ F).toLayer _ c := by
    rw [show ((1 : Data G C.toScales).toLayer
      ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Λ) c)⁻¹ = 1 from inv_one, mul_one]
  exact {
    uniqueness := hΛ.toMinimiserUniquenessHyp
    hasCollar := hΛ.hasCollar
    isBase_box := h.isSupportBackgroundBase_one hfΛ hMc le_rfl WΛ hε hCd'
    isRegularData := (hEq.isRegularData_iff hn hΛc htop).2 (hregΛ.mono hα₁)
    isMinimal := (isMinimal_congr (hΛ.containsLayerBlocks.fieldsWithData_congr
      (hEq.eqOnLayers htop)) _).2 hmin
    dataRows_mem := DomainSeq.dataRows_mem_rowPolydisc hr
      (mul_nonneg (zero_le_one.trans Kd.one_le_Cd) hε) (fun c ↦ by
        rw [hinv]; exact (hn₁ c).trans hϑr) fun c ↦
        (norm_dataRows_boxAverageData_le (P := K.cubeTestParams hr hG C eMc heMc) hϑ₀ hϑr hav
          c).trans hϑ
    norm_sub_one_lt := fun c ↦ (hn₁ c).trans_lt (hϑr.trans_lt hr.lt_one) }

/-! ### The form `𝔸_0` and its gauge -/

variable (P n hn Λ) in
/-- **The conclusion of `prop:box-general`(iii)** (Core) for a field `F` (a continuation of
`U^r_0` in the axial gauge), with the bound `b` and the set `T` (the Core's `Z''_n`) on which the
form `𝔸_0` is bounded. -/
structure BoxLandauProperty (T : Finset (Site C.size)) (F : GField G C.size) (ρ B₆ b : ℝ) :
    Prop where
  /-- `‖M^i(U^r_0)(c) - 1‖ ≤ b` for `i ≤ n` and the bonds `c` in `Λ`. -/
  norm_fieldAverage_sub_one_le : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ c ∈ C.bondsWithin i hi Λ,
    ‖((fieldAverage C.toScales P.hr i hi F c.1 c.2 : GLN) : Mat) - 1‖ ≤ b
  /-- `𝔸_0` takes its values in `𝔤`. -/
  mem_lie : ∀ μ x, P.boxForm n hn Λ F ρ B₆ μ x ∈ G.lie
  /-- There is a gauge transformation `u_0` of the points of the fine lattice in `Λ` with
  `(U^r_0)^{u_0} = e^{ia₀𝔸_0}` on the bonds in `Λ`. -/
  exists_gauge : ∃ u : GaugeTransform G.carrier C.size, (∀ x ∉ Λ, u x = 1) ∧
    ∀ c ∈ bondsIn Λ, ((u • F) c.1 c.2 : GLN) =
      moveC 1 (((C.spacing 0 : ℝ) : ℂ) • P.boxForm n hn Λ F ρ B₆) c.1 c.2
  /-- `a_n|𝔸_0| ≤ b` on `T` (`eq:box-landau`). -/
  norm_le : ∀ μ, ∀ x ∈ T, C.spacing n * ‖P.boxForm n hn Λ F ρ B₆ μ x‖ ≤ b
  /-- `a_n²|∇𝔸_0| ≤ b` on `T`. -/
  norm_Dfw_le : ∀ ν μ, ∀ x ∈ T, C.spacing n ^ 2 *
    ‖Dfw ((C.spacing 0 : ℝ) : ℂ) 1 ν (P.boxForm n hn Λ F ρ B₆ μ) x‖ ≤ b
  /-- `a_n³|D*D𝔸_0| ≤ b` on `T`. -/
  norm_Ds2_D1_le : ∀ μ, ∀ x ∈ T, C.spacing n ^ 3 *
    ‖Ds2 ((C.spacing 0 : ℝ) : ℂ) 1 (D1 ((C.spacing 0 : ℝ) : ℂ) 1
      (P.boxForm n hn Λ F ρ B₆)) μ x‖ ≤ b

/-- The conclusion of `prop:box-general`(iii) with a larger bound. -/
theorem BoxLandauProperty.mono {T : Finset (Site C.size)} {ρ B₆ b b' : ℝ}
    (H : P.BoxLandauProperty n hn Λ T F ρ B₆ b) (h : b ≤ b') :
    P.BoxLandauProperty n hn Λ T F ρ B₆ b' where
  norm_fieldAverage_sub_one_le i hi hin c hc :=
    (H.norm_fieldAverage_sub_one_le i hi hin c hc).trans h
  mem_lie := H.mem_lie
  exists_gauge := H.exists_gauge
  norm_le μ x hx := (H.norm_le μ x hx).trans h
  norm_Dfw_le ν μ x hx := (H.norm_Dfw_le ν μ x hx).trans h
  norm_Ds2_D1_le μ x hx := (H.norm_Ds2_D1_le μ x hx).trans h

namespace IsLandauSetting

variable {ρ B₆ B₃ : ℝ}

/-- `𝔸_0` takes its values in `𝔤`, the logarithms of the averages being in `𝔤`. -/
theorem boxForm_mem_lie (H : P.IsLandauSetting n hn Λ F ρ B₆ B₃) (μ : Fin 4)
    (x : Site C.size) : P.boxForm n hn Λ F ρ B₆ μ x ∈ G.lie := by
  have h := (H.isBase_box.isLandauFamilyOn_supportBackgroundField.real _ H.dataRows_mem).mem_lie μ
    (x.cast (P.freeSeq n hn Λ).size_eq_N0)
  have e := Form1.cast_apply_cast (P.freeSeq n hn Λ).size_eq_N0 (P.boxForm n hn Λ F ρ B₆) μ x
  rw [boxForm, DomainSeq.cast_complexAxialForm] at e
  exact (congrArg (· ∈ G.lie) e).mp h

/-- **The norm of `𝔸_0`** (Core, `eq:background-bounds`). -/
theorem backgroundFieldNorm_boxForm_le (H : P.IsLandauSetting n hn Λ F ρ B₆ B₃)
    (hB₆ : 0 ≤ B₆) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ‖(P.freeSeq n hn Λ).dataRows (P.boxAverageData Λ F) 1 c‖ ≤ t) :
    backgroundFieldNorm 1 (Form1.cast (P.freeSeq n hn Λ).size_eq_N0
      (P.boxForm n hn Λ F ρ B₆)) ≤ B₆ * t := by
  have h' := (H.isBase_box.isLandauFamilyOn_supportBackgroundField.complex _
    (rowPolydisc_subset_rowPolydiscC H.dataRows_mem)).backgroundFieldNorm_le
  rw [GField.toConfig_one, Config.cast_one] at h'
  rw [boxForm, DomainSeq.cast_complexAxialForm]
  exact h'.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg ht).2 h) hB₆)

/-- **The gauge transformation of the gauged move of `1` by `𝔸_0` has its values in `G`** (Core,
`lem:admissible-explicit`, `prop:box-general`(iii)): when the logarithms of the averages are at most
`t` with `B₆ t ≤ ρ'`, `ρ'` the radius of `DomainSeq.exists_moveGauge_one_mem` (`hg`). -/
theorem moveGauge_boxForm_mem (H : P.IsLandauSetting n hn Λ F ρ B₆ B₃) (hB₆ : 0 ≤ B₆)
    {t ρ' : ℝ} (ht : 0 ≤ t) (htρ : B₆ * t ≤ ρ')
    (hg : ∀ A : Form1 N C.size, (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, vectorBlockSpacing
        (P.freeSeq n hn Λ).toSeqDom (x.cast (P.freeSeq n hn Λ).size_eq_N0) * ‖A μ x‖ ≤ ρ') →
      ∀ x, (P.freeSeq n hn Λ).moveGauge A 1 x ∈ G.carrier)
    (h : ∀ c, ‖(P.freeSeq n hn Λ).dataRows (P.boxAverageData Λ F) 1 c‖ ≤ t) (x : Site C.size) :
    (P.freeSeq n hn Λ).moveGauge (P.boxForm n hn Λ F ρ B₆) 1 x ∈ G.carrier :=
  hg _ H.boxForm_mem_lie (fun μ y ↦ by
    rw [← Form1.cast_apply_cast (P.freeSeq n hn Λ).size_eq_N0 (P.boxForm n hn Λ F ρ B₆)]
    exact (mul_norm_le_backgroundFieldNorm (V := 1) le_rfl μ).trans
      ((H.backgroundFieldNorm_boxForm_le hB₆ ht h).trans htρ)) x

/-- **`prop:box-general`(iii) in the setting of the Landau gauge** (Core): the averages and the
three quantities of `eq:box-landau` are at most `b ≥ max (ϑ, 2B₆ϑ)`, on a set `T` in the domain
`Ω_n` of the sequence of `Λ`. -/
theorem boxLandauProperty (H : P.IsLandauSetting n hn Λ F ρ B₆ B₃) (hB₆ : 0 ≤ B₆)
    {T : Finset (Site C.size)} (hT : T ⊆ (P.freeSeq n hn Λ).Ω n) {ϑ b ρ' : ℝ} (hϑ : 0 ≤ ϑ)
    (hϑr : ϑ ≤ P.r) (hϑb : ϑ ≤ b) (hb : B₆ * (2 * ϑ) ≤ b) (hρ' : B₆ * (2 * ϑ) ≤ ρ')
    (hg : ∀ A : Form1 N C.size, (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, vectorBlockSpacing
        (P.freeSeq n hn Λ).toSeqDom (x.cast (P.freeSeq n hn Λ).size_eq_N0) * ‖A μ x‖ ≤ ρ') →
      ∀ x, (P.freeSeq n hn Λ).moveGauge A 1 x ∈ G.carrier)
    (h : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ c ∈ C.bondsWithin i hi Λ,
      ‖((fieldAverage C.toScales P.hr i hi F c.1 c.2 : GLN) : Mat) - 1‖ ≤ ϑ) :
    P.BoxLandauProperty n hn Λ T F ρ B₆ b := by
  have hrows := norm_dataRows_boxAverageData_le (hn := hn) hϑ hϑr h
  have h2 : 0 ≤ 2 * ϑ := by positivity
  have hnorm := H.backgroundFieldNorm_boxForm_le hB₆ h2 hrows
  have hsp {x : Site C.size} (hx : x ∈ T) : C.spacing n ≤ vectorBlockSpacing
      (P.freeSeq n hn Λ).toSeqDom (x.cast (P.freeSeq n hn Λ).size_eq_N0) :=
    (P.freeSeq n hn Λ).spacing_le_vectorBlockSpacing hn (by simpa using hT hx)
  have hn₀ : 0 ≤ C.spacing n := (C.spacing_pos n).le
  have h1 : (1 : Config N C.size).cast (P.freeSeq n hn Λ).size_eq_N0 = 1 := Config.cast_one _
  have ha : aC (P.freeSeq n hn Λ).toSeqDom = ((C.spacing 0 : ℝ) : ℂ) := by
    rw [aC, (P.freeSeq n hn Λ).a0_toSeqDom]
  exact {
    norm_fieldAverage_sub_one_le := fun i hi hin c hc ↦ (h i hi hin c hc).trans hϑb
    mem_lie := H.boxForm_mem_lie
    exists_gauge := by
      obtain ⟨u, hu, -, hF, hu'⟩ := H.exists_gauge
      have hu' := hu' fun x _ ↦ H.moveGauge_boxForm_mem hB₆ h2 hρ' hg hrows x
      exact ⟨GaugeTransform.ofFun fun x ↦ ⟨u x, hu' x⟩, fun x hx ↦ Subtype.ext (hu x hx),
        fun c hc ↦ (congrArg Subtype.val (GaugeTransform.smul_apply _ _ _ _)).trans (hF c hc)⟩
    norm_le := fun μ x hx ↦ by
      rw [← Form1.cast_apply_cast (P.freeSeq n hn Λ).size_eq_N0 (P.boxForm n hn Λ F ρ B₆)]
      exact (mul_norm_le_backgroundFieldNorm (V := 1) (hsp hx) μ).trans (hnorm.trans hb)
    norm_Dfw_le := fun ν μ x hx ↦ by
      rw [← Dfw_cast (P.freeSeq n hn Λ).size_eq_N0, h1, ← ha]
      exact (sq_mul_norm_Dfw_le_backgroundFieldNorm hn₀ (hsp hx) ν μ).trans (hnorm.trans hb)
    norm_Ds2_D1_le := fun μ x hx ↦ by
      rw [← Ds2_D1_cast (P.freeSeq n hn Λ).size_eq_N0, h1, ← ha]
      exact (pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm hn₀ (hsp hx) μ).trans
        (hnorm.trans hb) }

end IsLandauSetting

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A set at the distance `M a_n` from the complement of `Λ` lies in the last domain** of the
minimal sequence of `Λ` (Core, the proof of `prop:box-general`(iii): "this layer contains `Z''_n`,
whose distance from the complement of `Λ_X` is `M a_n ≥ 4M_c a_n`"). -/
theorem subset_freeSeq_Ω_of_distGE (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc)
    {T : Finset (Site C.size)} (h : DistGE (C.M * C.L ^ n) T Λᶜ) :
    T ⊆ (P.freeSeq n hn Λ).Ω n :=
  (subset_siteNbhd _ _).trans (P.siteNbhd_subset_freeSeq_Ω_of_distGE h hL hMc hM₁)

end CubeTestParams

/-! ### The numbers of `prop:box-general`(iii) -/

/-- The radius of the polydisc of the background field at the trivial pair: the largest at which
`thm:background-field` holds for the trivial data. -/
def BackgroundFieldNumbers.trivialRadius (Kd : BackgroundFieldNumbers) (a₁v : ℝ) : ℝ :=
  Kd.Cd * (a₁v / Kd.Cd')

/-- **`prop:box-general`(iii) for a pair of regions** (Core): there are numbers `C ≥ 1` and `c > 0`,
depending on the numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only, such that
the following holds for every pair of regions `Z ⊃ Λ` of `prop:free-data`.  If the conclusion of
`prop:box-general`(i) holds with the bounds `ε_p ≤ a^v_1`, `ε_b` and `α`, `α + ε_b ≤ c`, then for
`U^r_0` in the axial gauge of the transports `ax` or `m`, every continuation `F` of `U^r_0` to the
torus, and every set `T` at the distance `M a_n` from the complement of `Λ`, the conclusion of
`prop:box-general`(iii) holds with the bound `C(α + ε_b)`. -/
theorem HasSupportMovedMinimiser.exists_boxLandauProperty {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem), C.L = L → ∀ (eMc : ℕ)
      (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)),
      C.IsFreeDataRegion n hn Z Λ → ∀ (s : ℝ) (V : GField G (C.cellNum n)) (εp εb α : ℝ),
      (K.cubeTestParams hr hG C eMc heMc).BoxBackgroundProperty
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z Λ s V εp εb α →
      εp ≤ K.a₁v → 0 ≤ εb → 0 ≤ α → α + εb ≤ c →
      ∀ (σ : Equiv.Perm (Fin 4)) (η : Fin 4 → Bool) (F : GField G C.size),
      SupportField.restrict Z F = (K.cubeTestParams hr hG C eMc heMc).boxMinimiser
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z Λ s (LatticeSymm.signedPerm σ η) V →
      ∀ T : Finset (Site C.size), DistGE (C.M * C.L ^ n) T Λᶜ →
      (K.cubeTestParams hr hG C eMc heMc).BoxLandauProperty n hn Λ T F
        (Kd.trivialRadius K.a₁v) Kd.B₆ (C' * (α + εb)) := by
  obtain ⟨Cs, hCs, cs, hcs, hav⟩ := exists_norm_fieldAverage_freeMinimiser_sub_one_le hr hG
  obtain ⟨ρ', hρ', hgauge⟩ := DomainSeq.exists_moveGauge_one_mem (N := N) hG L
  simp only [DomainSeq.spacingAt_eq_vectorBlockSpacing] at hgauge
  have hCs₀ : 0 < Cs := zero_lt_one.trans_le hCs
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have hB₆ := Kd.B₆_nonneg
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have ha₁ := K.a₁v_pos
  have hreg : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos K.L_pos
  have hrad : 0 < Kd.trivialRadius K.a₁v := mul_pos hCd (div_pos ha₁ hCd')
  set c := min (min cs (min (K.a₁v / (2 * L ^ 2)) (regAvgSmallConst G r L / L ^ 2)))
    (min (r / Cs) (min (Kd.trivialRadius K.a₁v / (2 * Cs)) (ρ' / (2 * (Kd.B₆ + 1) * Cs)))) with hc
  have hrpos := hr.pos
  refine ⟨(1 + 2 * Kd.B₆) * Cs, by nlinarith, c, by positivity, ?_⟩
  intro C hL eMc heMc hM₂ hMc t n hn Z Λ hR s V εp εb α H hεp hεb hα hsum σ η F hF T hT
  subst hL
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    le_trans (by nlinarith [C.L_pos, Nat.zero_le (K.R₂ * K.M₁)]) hMc
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc'
  have hα' : α ≤ α + εb := by linarith
  have h₁ : α ≤ cs := hα'.trans (hsum.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h₂ : α ≤ K.a₁v / (2 * C.L ^ 2) := hα'.trans (hsum.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have h₃ : α ≤ regAvgSmallConst G r C.L / C.L ^ 2 := hα'.trans (hsum.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have h₄ : α + εb ≤ r / Cs := hsum.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₅ : α + εb ≤ Kd.trivialRadius K.a₁v / (2 * Cs) := hsum.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h₆ : α + εb ≤ ρ' / (2 * (Kd.B₆ + 1) * Cs) := hsum.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at h₂ h₃ h₄ h₅ h₆
  have hle : Cs * α + εb ≤ Cs * (α + εb) := by nlinarith
  have hϑ : 0 ≤ Cs * (α + εb) := by positivity
  have hZ := hK.minimiserHyp (K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn)
    (Z := Z) rfl hMc') ((K.cubeTestParams hr hG C eMc heMc).freeSeqSupport
      (heM₁ := DomainSeq.FitsBlock.eM₁_le_add (K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc)
        (hn := hn) (Z := Z) rfl hMc'))
      K.R₂_pos (pow_pos C.L_pos _) hMc' hM₂ (hR.isUnion.of_dvd (C.pi_side_dvd_r _)))
  have hdef := hR.isFreeDefined_of_plaqSmallOn (P := K.cubeTestParams hr hG C eMc heMc)
    (𝔱 := TransportRule.ofRetained C.toScales hr hG t) hZ.toMinimiserUniquenessHyp
    (H.plaqSmallOn σ η) hεp
  have hregF := H.mem_regularFields σ η
  rw [← hF] at hregF
  have hmin := (CubeTestParams.freeMinimiser_spec hdef).1
  have hav' : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
      ‖((fieldAverage C.toScales hr i hi F b.1 b.2 : GLN) : Mat) - 1‖ ≤ Cs * (α + εb) :=
    fun i hi hin b hb ↦ (hav C.L K C hL28 eMc heMc hM₂ hM₁ t n hn Z Λ hR _ hdef F hF α εb hα h₁ hεb
      hregF (H.norm_sub_one_le σ η) i hi hin b hb).trans hle
  have hset := hS.isLandauSetting hK rfl hMc hM₂ hR (F := F) hα (by nlinarith) (by nlinarith)
    hregF hdef.1 (hF ▸ hmin) (ε := K.a₁v / Kd.Cd') (by positivity)
    (mul_div_cancel₀ _ hCd'.ne').le hϑ (by nlinarith) (by
      change _ ≤ Kd.trivialRadius K.a₁v
      nlinarith) hav'
  refine hset.boxLandauProperty hB₆ (CubeTestParams.subset_freeSeq_Ω_of_distGE hL28 hM₂ hM₁ hT) hϑ
    (by change _ ≤ r; nlinarith) ?_ ?_ (ρ' := ρ') ?_ (fun A hA hA' ↦ hgauge rfl _ ?_ A hA hA') hav'
  · nlinarith [mul_nonneg hB₆ hϑ]
  · nlinarith [mul_nonneg hB₆ hϑ]
  · nlinarith [mul_nonneg hB₆ hϑ]
  · exact hset.uniqueness.two_mul_L_le

end CoreLean.WilsonLoop
