module

public import CoreLean.WilsonLoop.Core.ChainBoxAtTerm
public import CoreLean.WilsonLoop.Core.ChainCutRegular
public import CoreLean.WilsonLoop.Core.ChainNewRegularData
public import CoreLean.WilsonLoop.Core.ChainOuterBound
public import CoreLean.WilsonLoop.Core.ChainRegularGauge
public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers

/-!
# The hypotheses of the chain at the data of a term: `prop:chain-regular`

The identities of the chain (`prop:chain-identities` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) have the hypotheses (H1)–(H3) on the data of its members
(`Label.RChoice.ChainHyp`).  `prop:chain-regular` proves them for the data `V''` of a term
(`Label.chainOldData`), in the gauge of the boxes.  This file puts its parts together: the
hypotheses which remain are the inequalities between the numbers, the data in the gauge of the boxes
(`Label.RChoice.IsInGaugeOfBoxes`), and the field `V_n` after the operation.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsChainRegularSmall`: the inequalities between the numbers
  of the proof of `prop:chain-regular`.
* `CoreLean.WilsonLoop.Label.RChoice.IsNewFieldAtBoxes`: the field `V_n` after the operation, with
  the fields `V^r_Λ` and `V₀` of the boxes.
* `CoreLean.WilsonLoop.Label.RChoice.IsChainDataRegular`: the four sets of data `V''`, `𝖵^c`, `𝖵^Λ`
  and `𝖵^n` are regular with one constant.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_isChainRegularSmall`: these inequalities can hold
  together, with `a_⋆` and `α₁` small against the numbers of `thm:minimiser`, and the errors of the
  boxes small against `a_⋆`.
* `CoreLean.WilsonLoop.Label.RChoice.exists_chainHyp_chainOldData`: (H1)–(H3) for data in the gauge
  of the boxes, and the four sets of data are regular with `2a_⋆`.
* `CoreLean.WilsonLoop.Label.RChoice.exists_chainInvariantHyp_chainOldData`: for the data of the
  term itself, those of (H1)–(H3) which do not see the gauge, and the others in the gauge of the
  boxes, as `Label.RChoice.exists_chainConfig_gauge_eq` asks for them.
* `CoreLean.WilsonLoop.Label.RChoice.thirdLinkHyp_chainOldData`: the hypotheses of
  `lem:third-link-identity` at the data of the term, but for the bound `α₁`.

## Implementation notes

* **The numbers of the boxes.**  `ϑ` bounds the fields of `prop:box-pair` (`5C₂₄M⁷ε_n` in the use),
  `η` the plaquettes of `V^r_Λ` (`5B₈M⁶ε_n`, `prop:box-background`(i)), and `t` the field `B_Λ`
  (`(1 + κ_s)M₀ε_n`, from the weight `eq:box-weight`).  In the Core all three are multiples of
  `ε_n`, and `eq:chain-regular-smallness` asks that their sum be at most `a_⋆`.
* **The number `α₀`.**  The Core has `α₀ = 4C_hC_sB₃a_⋆`.  Here it is any number of at least
  `2C_u a_⋆` with the factor `C_u` of `MinimiserConstants.IsCutConstant`.
* **The bound `α₁`** of `lem:third-link-identity`, on the distance of the data of the label from the
  averages of `U_{1,2}`, is a hypothesis of `thirdLinkHyp_chainOldData`.  The Core proves it with
  that lemma.

## References

* Core, `prop:chain-regular`, (H1)–(H3), `eq:chain-constants`, `eq:chain-regular-smallness`,
  `eq:a-star`, `lem:term-data`, `prop:box-background`(i), `prop:box-pair`, `eq:box-weight`,
  `lem:third-link-identity`, `sec:constants`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The numbers -/

namespace MinimiserConstants

/-- **The inequalities between the numbers of `prop:chain-regular`** (Core, its proof), at the
numbers `K` of `thm:minimiser`, `Kd` of `thm:background-field` and `Kc` of
`lem:critical-expansion`, and the block size `M_c = L^{eMc}`.  The numbers `Cs`, `cs` are those of
the axial gauge (`Label.RChoice.exists_outerField_bounds`), `Cu`, `a₂` those of `U_{1,2}`
(`MinimiserConstants.IsCutConstant`).  The errors of the boxes are `ϑ`, `η`, `t` (see the
implementation notes). -/
structure IsChainRegularSmall {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers) (eMc : ℕ)
    (Cs cs Cu a₂ aStar ϑ η t ε₁ α₀ α₁ : ℝ) : Prop where
  /-- `a_⋆ > 0`. -/
  aStar_pos : 0 < aStar
  /-- `2a_⋆ ≤ a^v_1` (`eq:a-star`). -/
  two_mul_aStar_le_a₁v : 2 * aStar ≤ K.a₁v
  /-- `B₃a_⋆ ≤ c_s` (`eq:a-star`). -/
  B₃_mul_aStar_le : K.B₃ * aStar ≤ cs
  /-- `2L²B₃a_⋆ ≤ c₂` (`eq:a-star`). -/
  L_sq_mul_le : (L : ℝ) ^ 2 * (K.B₃ * (2 * aStar)) ≤ regAvgSmallConst G r L
  /-- `2a_⋆ ≤ a₂`, the range of `U_{1,2} ∈ 𝔘(C_u a)` (`eq:a-star`). -/
  two_mul_aStar_le_a₂ : 2 * aStar ≤ a₂
  /-- `ε₁ ≥ max{4L², 5C_s}B₃a_⋆` (`eq:chain-constants`). -/
  mul_le_ε₁ : max (4 * (L : ℝ) ^ 2) (5 * Cs) * (K.B₃ * aStar) ≤ ε₁
  /-- `ε₁ ≤ ε_⋆` ((H1), `eq:a-star`). -/
  ε₁_le : ε₁ ≤ K.εStar Kd eMc
  /-- `α₀ ≥ 2C_u a_⋆` (`eq:chain-constants`). -/
  mul_le_α₀ : Cu * (2 * aStar) ≤ α₀
  /-- `eq:critical-expansion-smallness` for `α₀`, `α₁` ((H3), `eq:a-star`,
  `eq:chain-regular-smallness`). -/
  isSmall : Kc.IsSmall L (L ^ eMc) K.M₁ α₀ α₁
  /-- `ϑ ≥ 0`. -/
  ϑ_nonneg : 0 ≤ ϑ
  /-- `η ≥ 0`. -/
  η_nonneg : 0 ≤ η
  /-- `t ≥ 0`. -/
  t_nonneg : 0 ≤ t
  /-- `η + 8ϑ + 4t ≤ a_⋆` (`eq:chain-regular-smallness`). -/
  add_le_aStar : η + 8 * ϑ + 4 * t ≤ aStar

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {Kc : CriticalExpansionNumbers} {eMc : ℕ}

/-- **The inequalities of `prop:chain-regular` can hold together** (Core, `sec:constants`,
`eq:a-star`, `eq:chain-constants`, `eq:chain-regular-smallness`), in the order in which the numbers
are chosen.  At given numbers `K`, `Kd`, `Kc` and a given block size `M_c` there is a factor `C₀`,
and a bound `b₁` of `α₁` which does not depend on `a_⋆`, so that for every small `a_⋆` one can take
`ε₁ = α₀ = C₀a_⋆`; and for every such `a_⋆` they hold for all `ϑ`, `η`, `t ≥ 0` with
`η + 8ϑ + 4t ≤ a_⋆`, which are multiples of `ε_n` and small with the couplings.  So `a_⋆` is bounded
from above only, except against numbers which are chosen after it. -/
theorem exists_isChainRegularSmall (hr : G.IsLogRadius r) (hKc : Kc.IsPos) (Cs Cu : ℝ) {cs a₂ : ℝ}
    (hcs : 0 < cs) (ha₂ : 0 < a₂) :
    ∃ C₀ > 0, ∃ a₁ > 0, ∃ b₁ > 0, ∀ {aStar ϑ η t α₁ : ℝ}, 0 < aStar → aStar ≤ a₁ → 0 ≤ ϑ → 0 ≤ η →
      0 ≤ t → η + 8 * ϑ + 4 * t ≤ aStar → α₁ ≤ b₁ →
        K.IsChainRegularSmall Kd Kc eMc Cs cs Cu a₂ aStar ϑ η t (C₀ * aStar) (C₀ * aStar) α₁ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 K.L_pos
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have ha₁v := K.a₁v_pos
  have hc₂ := regAvgSmallConst_pos G hr.pos K.L_pos
  have hεs := K.εStar_pos Kd eMc
  obtain ⟨α, hα, hsmall⟩ := hKc.exists_isSmall K.L_pos (L ^ eMc) K.M₁
  obtain ⟨C₀, hC₀, h₁, h₂⟩ : ∃ C₀ > 0, max (4 * (L : ℝ) ^ 2) (5 * Cs) * K.B₃ ≤ C₀ ∧
      Cu * 2 ≤ C₀ :=
    ⟨max (max (4 * (L : ℝ) ^ 2) (5 * Cs) * K.B₃) (Cu * 2),
      lt_max_of_lt_left (mul_pos (lt_max_of_lt_left (by positivity)) hB₃),
        le_max_left _ _, le_max_right _ _⟩
  refine ⟨C₀, hC₀, min (min (K.a₁v / 2) (a₂ / 2)) (min (min (cs / K.B₃)
    (regAvgSmallConst G r L / (2 * (L : ℝ) ^ 2 * K.B₃))) (min (K.εStar Kd eMc / C₀) (α / C₀))),
      by positivity, α, hα, fun {aStar ϑ η t α₁} ha ha' hϑ hη ht hsum hα₁ ↦ ?_⟩
  simp only [le_min_iff] at ha'
  obtain ⟨⟨h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, h₈⟩ := ha'
  rw [le_div_iff₀' (by positivity)] at h₅ h₆ h₇ h₈
  exact {
    aStar_pos := ha
    two_mul_aStar_le_a₁v := by linarith
    B₃_mul_aStar_le := h₅
    L_sq_mul_le := by linarith
    two_mul_aStar_le_a₂ := by linarith
    mul_le_ε₁ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ ha.le
    ε₁_le := h₇
    mul_le_α₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ ha.le
    isSmall := hsmall _ _ h₈ hα₁
    ϑ_nonneg := hϑ
    η_nonneg := hη
    t_nonneg := ht
    add_le_aStar := hsum }

end MinimiserConstants

/-! ### The hypotheses of the chain -/

namespace Label.RChoice

section NewField

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} (ρ : ℓ.RChoice)

/-- **The field after the operation, at the boxes** (Core, the paragraph before
`eq:chain-box-field`, `prop:chain-regular`), for the data `V` of the label and a field `Vt` of
`T^{(n)}`, at which the boxes of the treated components are read.  `V_Λ` is the background `V^r_Λ`
of the boxes and `W₀` their reference data `V₀`.  The field `V_n` is `V''` in `𝒵` off the boxes, and
in them `B_Λ = (1/i) log(V_n(V^r_Λ)⁻¹)` is defined and at most `t`; where the weight `eq:box-weight`
does not vanish, `t = (1 + κ_s)M₀ε_n`. -/
structure IsNewFieldAtBoxes (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V W₀ : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) (t : ℝ) : Prop where
  /-- `V_Λ = V^r_Λ` on the bonds of `T^{(n)}` with an end in a box. -/
  background_eq : ∀ X ∈ ρ.treated,
    ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
      VΛ b.1 b.2 = 𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm (R X)) Vt b.1 b.2
  /-- `W₀ = V₀` on these bonds. -/
  reference_eq : ∀ X ∈ ρ.treated,
    ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
      (W₀ n b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2
  /-- `V_n = V''` on the bonds of `T^{(n)}` with an end in `𝒵` and none in a box. -/
  newField_eq : ℓ.EqOffTreatedBoxes P.toOperationParams ρ.treated
    (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn
  /-- `B_Λ` is defined on the bonds of `T^{(n)}` with an end in a box. -/
  bondDeviation_lt_one : ∀ b ∈ C.bondsMeeting n ℓ.ord_le
    (ℓ.treatedBoxRegion P.toOperationParams ρ.treated), bondDeviation Vn VΛ b < 1
  /-- `‖B_Λ(b)‖ ≤ t` on these bonds. -/
  norm_bondLog_le : ∀ b ∈ C.bondsMeeting n ℓ.ord_le
    (ℓ.treatedBoxRegion P.toOperationParams ρ.treated), ‖bondLog Vn VΛ b‖ ≤ t

variable {ρ}

/-- The fields at the boxes do not see a gauge transformation of the data which is `1` off the
boxes. -/
theorem IsNewFieldAtBoxes.gauge {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt VΛ Vn : GField G (C.cellNum n)}
    {V W₀ : Data G C.toScales} (H : ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt V W₀ VΛ Vn t)
    (v : Site C.size → G.carrier)
    (hv : ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams ρ.treated, v x = 1) :
    ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt (V.gauge v) W₀ VΛ Vn t :=
  { H with
    newField_eq := fun b hb hbΛ ↦ by
      rw [chainOldData_gauge, Data.gauge_apply_of_notMem_bondsMeeting hv _ hbΛ]
      exact H.newField_eq b hb hbΛ }

end NewField

/-- **The four sets of data of the chain are regular with the constant `a`** (Core,
`prop:chain-regular`: "the data `V''`, `𝖵^c`, `𝖵^Λ`, and `𝖵^n` are regular with the constant
`2a_⋆`"), at data `V''`, `W₀`, `V_Λ` and a field `V_n` after the operation. -/
structure IsChainDataRegular {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (V W₀ : Data G C.toScales) (VΛ Vn : GField G (C.cellNum n)) (a : ℝ) : Prop where
  /-- `V''` is regular with `a` for the old sequence on `W⁺` (`lem:term-data`). -/
  old : IsRegularData 𝔟.hr (hρ.chainOldSeq hL) ℓ.supportPlus V a
  /-- `𝖵^c` is regular with `a` for the cut sequence on `W⁺`. -/
  cut : IsRegularData 𝔟.hr cutSeq[hρ, hL, 𝔟] ℓ.supportPlus (ℓ.chainCutData P ρ.treated V W₀) a
  /-- `𝖵^Λ` is regular with `a` for the new sequence on `W⁺ ∪ 𝒵`. -/
  box : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
    (ℓ.chainBoxData P ρ.treated V VΛ) a
  /-- `𝖵^n` is regular with `a` for the new sequence on `W⁺ ∪ 𝒵`. -/
  new : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) (ρ.newData V Vn) a

open MinimiserConstants

/-- **`prop:chain-regular`: the hypotheses (H1)–(H3) of the chain at the data of a term, in the
gauge of the boxes** (Core).  There are `C_s ≥ 1` and `c_s > 0`, which depend on `G` and `r_G` only,
with the following property.  Let the numbers of the stages be those of `thm:minimiser` at `K'`
(`IsStageSetting`, `BoundaryParams.IsOfMinimiser`), with a constant `C_u` for `U_{1,2}`
(`IsCutConstant`), and let the inequalities `IsChainRegularSmall` hold.  Let the data `V` of the
label be in the gauge of the boxes, with `V''` and the data `D_h` regular with `2a_⋆`
(`IsInGaugeOfBoxes`; `lem:term-data`, `prop:box-background`(i), `prop:box-pair`), and let `V_n` be a
field after the operation, with the background `V^r_Λ` and the reference data `V₀` of the boxes
(`IsNewFieldAtBoxes`).  Then the four sets of data are regular with `2a_⋆`
(`IsChainDataRegular`), and the hypotheses of the chain hold at `V''`. -/
theorem exists_chainHyp_chainOldData {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
      (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r →
      -- the numbers
      ∀ {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
        {K : CriticalExpansionNumbers} {eMc : ℕ} {c₀ Cu a₂ ϑ η t ε₁ α₀ α₁ : ℝ},
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c₀ 𝔫 P n →
      𝔫.toBoundaryParams.IsOfMinimiser K' →
      K'.IsCutConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG Cu a₂ 𝔫.cubeTest.eMc →
      K'.IsChainRegularSmall Kd K 𝔫.cubeTest.eMc Cs cs Cu a₂ P.aStar ϑ η t ε₁ α₀ α₁ →
      -- the data of the term, in the gauge of the boxes
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ εb α : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
        {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)},
      IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ η εb α z Vt V (2 * P.aStar) →
      ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt V W₀ VΛ Vn t →
      IsChainDataRegular hρ 𝔫.toBoundaryParams hL
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) W₀ VΛ Vn (2 * P.aStar) ∧
        ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) W₀ VΛ Vn := by
  obtain ⟨Cs, hCs, cs, hcs, Hout⟩ := exists_outerField_bounds hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C n ℓ P ρ hρ hL 𝔫 h𝔫r K' Kd K eMc c₀ Cu a₂ ϑ η t ε₁ α₀ α₁ hS hM hCu hN R s B₃ εb α z Vt V
    W₀ VΛ Vn H HV
  have ha := hN.aStar_pos.le
  have ha₂ : 0 ≤ 2 * P.aStar := by linarith
  have hsum := hN.add_le_aStar
  have hϑ := hN.ϑ_nonneg
  have hη := hN.η_nonneg
  have ht := hN.t_nonneg
  have hK := hS.minimiserSetting.isMinimalOrbit
  -- `ε₁` is at least `4L²B₃a_⋆`, `5C_sB₃a_⋆` and `2a_⋆`
  have hBa : P.aStar ≤ K'.B₃ * P.aStar := le_mul_of_one_le_left ha K'.one_le_B₃
  have hε₄ : 4 * (C.L : ℝ) ^ 2 * (K'.B₃ * P.aStar) ≤ ε₁ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha.trans hBa)).trans hN.mul_le_ε₁
  have hε₅ : 5 * Cs * (K'.B₃ * P.aStar) ≤ ε₁ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (ha.trans hBa)).trans hN.mul_le_ε₁
  have hε₂ : 2 * P.aStar ≤ ε₁ := by nlinarith
  have hε₁ : 0 < ε₁ := by linarith [hN.aStar_pos]
  have hCd : ε₁ ≤ Kd.Cd * ε₁ := le_mul_of_one_le_left hε₁.le Kd.one_le_Cd
  -- the data `𝖵^Λ`, `𝖵^n`, `𝖵^c`, `𝖵^Λ_𝒴`
  have hbox := (H.isRegularData_chainBoxData HV.background_eq).mono (max_le le_rfl (by linarith))
  have hnear := H.isNearBoxFields HV.background_eq HV.reference_eq
  have hnew : IsRegularData _ _ _ _ (2 * P.aStar) := (isRegularData_newData hρ hL ht H.isRegularData
    (fun X hX ↦ H.plaqSmallOn_chainBoxData HV.background_eq hX) HV.newField_eq
      fun b hb ↦ bondDeviation_le_of_norm_bondLog_le (HV.bondDeviation_lt_one b hb)
        (HV.norm_bondLog_le b hb)).mono
        (max_le le_rfl (by linarith))
  have hcut : IsRegularData _ _ _ _ (2 * P.aStar) :=
    (AreSmallOld.isRegularData_chainCutData (𝔟 := 𝔫.toBoundaryParams) hρ hL rfl ha₂ (by linarith)
      H.isRegularData H.isRegularData_boxHalfData
        (fun X hX ↦ H.plaqSmallOn_chainBoxData HV.background_eq hX) hnear).mono
          (max_le le_rfl (by linarith))
  have houter := AreSmallOld.isRegularData_averages_chainBoxField hρ hM hK ha₂
    hN.two_mul_aStar_le_a₁v hN.L_sq_mul_le hbox
  obtain ⟨hB₁, hB₁'⟩ := Hout hρ (𝔟 := 𝔫.toBoundaryParams) h𝔫r hL hM hK
    hS.transport_eq_ofRetained_mean (Kd := Kd) ha hN.two_mul_aStar_le_a₁v hN.B₃_mul_aStar_le
      (hε₅.trans hCd) hbox (hnear.mono (by linarith))
  exact ⟨⟨H.isRegularData, hcut, hbox, hnew⟩, {
    newField_eq := HV.newField_eq
    isOfMinimiser := hM
    ε₁_pos := hε₁
    ε₁_le := hN.ε₁_le
    isRegularData_box := hbox.mono hε₂
    isRegularData_new := hnew.mono hε₂
    isRegularData_outer := houter.mono (le_of_eq_of_le (by ring) hε₄)
    bondDeviation_box_lt_one := HV.bondDeviation_lt_one
    norm_boxField_le := fun b hb ↦ (HV.norm_bondLog_le b hb).trans (by linarith)
    bondDeviation_outer_lt_one_of_mem_bondsWithin := hB₁
    norm_outerField_le_of_mem_bondsWithin := hB₁'
    isRegularData_cut := hcut.mono hε₂
    chainCutMember_mem := regularFields_mono hN.mul_le_α₀
      (hCu.chainCutMember_mem_regularFields (𝔫 := 𝔫) ⟨rfl, 𝔫.cubeTest.heMc, hM.eq_cubeTestParams⟩
        hρ hL ha₂ hN.two_mul_aStar_le_a₂ hcut)
    isSmall := hM.M₁_eq ▸ hN.isSmall }⟩

/-- **`prop:chain-regular` at the fields of the term** (Core).  The proposition is stated at the
fields of the term and proved "in the gauge of `def:box-fluctuation`(iv)".  In the setting of
`exists_chainHyp_chainOldData`, let `v` be a gauge transformation which is `1` off the boxes, such
that the data `V^v` are in the gauge of the boxes
(`Label.RChoice.exists_isInGaugeOfBoxes`).  Then

* at the data `V''` of the term the hypotheses on `U_n`, `U_{n,Λ}` and `B_1` hold
  (`ChainInvariantHyp`): they do not see `v` (`chainInvariantHyp_gauge_iff`);
* at `V''^v` those on `U_{1,2}` hold (`ChainCutHyp`), and `α₀`, `α₁` are small;
* the four sets of data formed at `V''^v` are regular with `2a_⋆` (`IsChainDataRegular`).

The first two are the hypotheses of `exists_chainConfig_gauge_eq` on the data of the term. -/
theorem exists_chainInvariantHyp_chainOldData {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
      (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r →
      ∀ {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
        {K : CriticalExpansionNumbers} {eMc : ℕ} {c₀ Cu a₂ ϑ η t ε₁ α₀ α₁ : ℝ},
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c₀ 𝔫 P n →
      𝔫.toBoundaryParams.IsOfMinimiser K' →
      K'.IsCutConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG Cu a₂ 𝔫.cubeTest.eMc →
      K'.IsChainRegularSmall Kd K 𝔫.cubeTest.eMc Cs cs Cu a₂ P.aStar ϑ η t ε₁ α₀ α₁ →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ εb α : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
        {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {v : Site C.size → G.carrier},
      (∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams ρ.treated, v x = 1) →
      IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ η εb α z Vt (V.gauge v) (2 * P.aStar) →
      ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt V W₀ VΛ Vn t →
      ChainInvariantHyp hρ 𝔫.toBoundaryParams hL K' Kd ε₁
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) W₀ VΛ Vn ∧
        ChainCutHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀
          ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ ∧
        K.IsSmall C.L (C.L ^ 𝔫.toBoundaryParams.eMc) 𝔫.toBoundaryParams.M₁ α₀ α₁ ∧
        IsChainDataRegular hρ 𝔫.toBoundaryParams hL
          ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ VΛ Vn
          (2 * P.aStar) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_chainHyp_chainOldData hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C n ℓ P ρ hρ hL 𝔫 h𝔫r K' Kd K eMc c₀ Cu a₂ ϑ η t ε₁ α₀ α₁ hS hM hCu hN R s B₃ εb α z Vt V
    W₀ VΛ Vn v hv hbox HV
  obtain ⟨hreg, h⟩ := H hρ hL h𝔫r hS hM hCu hN hbox (HV.gauge v hv)
  rw [chainOldData_gauge] at hreg h
  exact ⟨(chainInvariantHyp_gauge_iff hv).1 h.toChainInvariantHyp, h.toChainCutHyp, h.isSmall,
    hreg⟩

/-- **The hypotheses of `lem:third-link-identity` at the data of a term** (Core,
`prop:chain-regular`, `def:successive-sequences`(ii), `thm:minimiser`(i)), but for the bound `α₁`,
which is a hypothesis.  Let the data `V` of the label be regular with a constant
`0 ≤ a ≤ min{ε₁, a^v_1}` with `B₃a ≤ α₀` (`prop:history-regular`(i); `a = 2a_⋆` in the use).  Then
`V''` is `V` on the layers of the label, and the background of the label lies in `𝔘(α₀)`. -/
theorem thirdLinkHyp_chainOldData {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L)
    {𝔫 : StageNumbers C G} {r : ℝ} {L : ℕ} {K' : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.MinimiserSetting K' hr hG eMc) (hn : n ≠ 0)
    {ε₁ α₀ α₁ a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 𝔫.cubeTest.a₁v) (haε : a ≤ ε₁) (haα : K'.B₃ * a ≤ α₀)
    {V W₀ : Data G C.toScales}
    (hV : IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V a)
    (hα₁ : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi ℓ.supportPlus →
        ‖(((V i b.1 b.2 * (Data.averages 𝔫.cubeTest.hr (hρ.chainCutField 𝔫.toBoundaryParams hL
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) W₀) i b.1 b.2)⁻¹ :
            G.carrier) : GLN) : Mat) - 1‖ ≤ α₁) :
    ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ α₁
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) W₀ V where
  data_eq _ hi _ hb _ _ := (chainOldData_of_mem_layerBonds hi hb).symm
  isRegularData := hV.mono haε
  background_mem := regularFields_mono (by rwa [max_eq_left ha])
    (hS.background_mem_regularFields hn ℓ ha₁ hV).1
  norm_sub_one_le := hα₁

end Label.RChoice

end CoreLean.WilsonLoop
