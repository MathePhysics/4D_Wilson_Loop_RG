module

public import CoreLean.WilsonLoop.Core.BoxGauge
public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground

/-!
# The gauge transformation `u₀` at the data of `prop:box-background`(iv)

`Core/BoxGauge.lean` defines the gauge transformation `u₀` of the box, `CubeTestParams.boxGauge`, as
a function of all fields, and `Core/OperationFactors.lean` forms with it the reference data of the
box of a component, `Label.boxReferenceData`.  This file shows that at the data of
`prop:box-background`(iv) of the Core it is the Core's `u₀`, and compares the averages of
`(U^r_0)^{u₀}` with the reference field `V_0[U]` of the box at a pair.

## Main statements

* `HasSupportMovedMinimiser.exists_isBoxGaugeAt`: `boxGauge` is the Core's `u₀` at the data of
  `prop:box-background`(iv).
* `CubeTestParams.IsBoxPairCentre.boxPairReference_eq_averages_boxGauge`: then the averages of
  `(U^r_0)^{u₀}` are the reference field `V_0[U]` of the box at a pair, at the gauge field `U`;
  `Label.IsBoxPairCentreAt.boxPairReferenceAt_eq_boxReferenceData`: the same for the box of a
  component.
* `Label.IsSmallOld.BoxPairProperty.exists_isBoxGaugeAt`: `boxGauge` is the Core's `u₀` at a centre
  with the bounds of `prop:box-pair`.

## References

* Core, `prop:box-background`(iv), `prop:box-general`(iii), `def:box-fluctuation`(i),
  `lem:admissible-explicit`, `def:box-pair` and the remark after it.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} [NeZero N]

/-! ### The box at a pair -/

namespace IsBoxPairCentre

variable {𝔱 : TransportRule G C.toScales} {s : ℝ} {h : LatticeSymm (C.cellNum n)}
  {z : BoxPairCentre C n G} {B₃ : ℝ} {u : GaugeTransform G.carrier C.size}

/-- The values of `u₀` at the points of `T^{(n)}` are those of the gauge transformation `u_0[U]` of
the box at a pair, at the gauge field `U` (Core, `def:box-pair`(iii) and the remark after it). -/
theorem coe_apply_centre_eq_boxPairGauge (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    (hu : P.IsBoxGauge n hn Λ z.field z.boxRadius z.bound u) (y : Site (C.cellNum n)) :
    (u ((C.cells n hn).centre y) : GLN) = P.boxPairGauge 𝔱 n hn Z Λ s h z z.outer.toConfig y := by
  rw [boxPairGauge, H.boxPairForm_eq, GaugeTransform.ofFun_apply]
  split_ifs with hy
  · exact hu.centre_eq y hy
  · rw [hu.eq_one_of_notMem _ hy]
    rfl

/-- **`V_0[U]` is the averages of `(U^r_0)^{u₀}` with `u₀ = boxGauge`** (Core, the remark after
`def:box-pair`, `def:box-fluctuation`(i)), for every continuation `F` of `U^r_0`, where `boxGauge`
is the Core's `u₀` (`exists_isBoxGauge`): on the bonds of the scale `n` with an end in `Λ_X`, and
on those of a lower scale in `Λ_X`. -/
theorem boxPairReference_eq_averages_boxGauge (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    (hu : P.IsBoxGauge n hn Λ z.field z.boxRadius z.bound (P.boxGauge n hn Λ z.field))
    {F : GField G C.size} (hF : SupportField.restrict Z F = P.boxMinimiser 𝔱 n hn Z Λ s h z.outer)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : b ∈ C.bondsMeeting i hi Λ) (hb' : i < n → b ∈ C.bondsWithin i hi Λ) :
    P.boxPairReference 𝔱 n hn Z Λ s h z z.outer.toConfig i b.1 b.2 =
      (Data.averages P.hr (F.gauge ⇑(P.boxGauge n hn Λ F)) i b.1 b.2 : GLN) := by
  have hFz : EqOnBondsIn Λ z.field F := fun e he ↦
    congrFun (H.restrict_field.trans hF.symm) ⟨e, bondsIn_mono H.isFreeDataRegion.subset he⟩
  rw [← boxGauge_congr (H.isFreeDataRegion.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)) hFz]
  exact H.boxPairReference_eq_averages (H.coe_apply_centre_eq_boxPairGauge hu) hu.gauge_eq hF hi hin
    hb hb'

end IsBoxPairCentre

end CubeTestParams

variable [NeZero N]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}
  {z : BoxPairCentre C n G}

variable (ℓ P X 𝔫 z) in
/-- **At the centre `z` of the box of `X`, `boxGauge` is the gauge transformation `u₀` of the Core**
(`prop:box-general`(iii), `prop:box-background`(iv)): `CubeTestParams.IsBoxGauge` for the field and
the numbers of `z`.  It holds at small data (`IsSmallOld.BoxPairProperty.exists_isBoxGaugeAt`). -/
abbrev IsBoxGaugeAt : Prop :=
  𝔫.cubeTest.IsBoxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z.field z.boxRadius z.bound
    (𝔫.cubeTest.boxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z.field)

variable {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}

/-- **At a gauge field the reference field of the box at a pair is the reference data `V_0` of the
box** (Core, the remark after `def:box-pair`, `def:box-fluctuation`(i)), on the bonds of `𝐁_0` and
of the tree `T^r_0`, the only ones on which the tests of the box read them. -/
theorem IsBoxPairCentreAt.boxPairReferenceAt_eq_boxReferenceData {B₃ : ℝ}
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃) (hu : ℓ.IsBoxGaugeAt P X 𝔫 z)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) :
    ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2 =
      (ℓ.boxReferenceData P X 𝔫 R s z.outer i b.1 b.2 : GLN) := by
  rw [boxReferenceData, boxReferenceField, boxGaugeAt_eq]
  exact H.boxPairReference_eq_averages_boxGauge hu (SupportField.restrict_extend _ _) hi
    (hX.le_and_mem_bondsWithin_of_mem hL hb).1 (hX.mem_bondsMeeting_treatedBox_of_mem hL hb)
      (hX.mem_bondsWithin_treatedBox_of_mem hL hb)

/-- **`boxGauge` is the Core's `u₀` at a centre with the bounds of `prop:box-pair`** (Core,
`prop:box-general`(iii)): there is `c > 0`, depending on `G` and `L` only, such that this holds
where the bounds hold with `ϑ ≤ r_G` and `B₆ ϑ ≤ c`, as the averages of `U^r_0` in `Λ_X` are within
`ϑ` of `1` by `prop:box-pair`(ii). -/
theorem IsSmallOld.BoxPairProperty.exists_isBoxGaugeAt (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X}
      {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s B₃ ϑ : ℝ}
      {z : BoxPairCentre C n G}, ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃ →
      hX.BoxPairProperty hL 𝔫 R s z z.outer.toConfig ϑ → 0 ≤ z.bound → ϑ ≤ 𝔫.cubeTest.r →
      z.bound * ϑ ≤ c → ℓ.IsBoxGaugeAt P X 𝔫 z := by
  obtain ⟨c, hc, h⟩ := CubeTestParams.exists_isBoxGauge (G := G) hG L
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro C hCL n ℓ P X hX hL 𝔫 R s B₃ ϑ z H hp hz hr hϑ
  have hϑ₀ : 0 ≤ ϑ := (norm_nonneg _).trans (hp.norm_gauge_sub_one_le 0)
  have hav (i) (hi : i ≤ C.k) (hin : i ≤ n) (b)
      (hb : b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :
      ‖((fieldAverage C.toScales 𝔫.cubeTest.hr i hi z.field b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϑ := by
    have key := hp.config.norm_complexAverage_sub_one_le i hi hin b hb
    rwa [H.boxPairConfig_eq, H.complexAverage_field i hi hin b hb] at key
  refine h hCL _ H.toIsLandauSetting hz ((mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (CubeTestParams.norm_dataRows_boxAverageData_le hϑ₀ hr hav)) hz).trans ?_)
  linarith

end Label

/-- **At the data of `prop:box-background`(iv) `boxGauge` is the Core's `u₀`** (Core,
`prop:box-general`(iii), `prop:box-background`(iv)): let `K` be numbers of `thm:minimiser`, `Kd`
numbers of `thm:background-field`, `M_c ≥ L R₂ M₁`, `c₉`, `B₈` numbers of `prop:free-data` and
`c₁₀`, `C₁₄` numbers of `prop:box-general`.  There is `0 < c₁₀' ≤ c₁₀` such that for every small and
old component `X` of a label, every `ε > 0` with `M^{16} ε ≤ 5 c₁₀'` and `M^5 R_n ε ≤ 5 c₁₀'`
(`eq:box-smallness` for `ε = 5ε_n`), every field `V` whose plaquettes in `X` are at most `ε`, and
every continuation `F` of `U^r_0`, the gauge transformation `boxGauge` of `F` is `1` off `Λ_X`,
takes `F` to `e^{ia₀𝔸_0}` on the bonds in `Λ_X`, and is the site factor at the points of `T^{(n)}`
in `Λ_X` (`CubeTestParams.IsBoxGauge`). -/
theorem HasSupportMovedMinimiser.exists_isBoxGaugeAt {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) (Pn : PropagatorNumbers L K.R₂) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hl : K.IsBoxLandauConstants hr hG Kd eMc c₉ c₁₀ C₁₄) :
    ∃ c₁₀' : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ t : RetainedGauge.TransportRule, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (F : GField G C.size),
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
        ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V →
      𝔫.cubeTest.IsBoxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) F
        (Kd.trivialRadius K.a₁v) Kd.B₆
        (𝔫.cubeTest.boxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) F) := by
  obtain ⟨c, hc₀, H⟩ := CubeTestParams.exists_isBoxGauge (G := G) hG L
  obtain ⟨a, ha, ha', Hz⟩ := hS.exists_isBoxPairCentreAt hL28 hK Pn hMc hc hb
  have hr₀ := hr.pos
  have hB₆ := Kd.B₆_nonneg
  set D := max C₁₄ 1 with hD
  have hD₁ : 1 ≤ D := le_max_right _ _
  set b := min (r / D) (c / (2 * (Kd.B₆ + 1) * D)) with hb'
  refine ⟨min a b, by positivity, (min_le_left _ _).trans ha', ?_⟩
  intro C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16 h5 V hV R F hF
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h16a := h16.trans (mul_le_mul_of_nonneg_left (min_le_left a b) (by norm_num))
  have h5a := h5.trans (mul_le_mul_of_nonneg_left (min_le_left a b) (by norm_num))
  have hz := (Hz C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16a h5a V hV R).1
  -- the averages are at most `ϑ = D M⁷ ε / 5` from `1`
  set ϑ := D * ((C.M : ℝ) ^ 7 * ε) / 5 with hϑ
  have h7 : (C.M : ℝ) ^ 7 * ε ≤ 5 * b :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16).trans
      (mul_le_mul_of_nonneg_left (min_le_right a b) (by norm_num))
  have hϑ₀ : 0 ≤ ϑ := by positivity
  have hϑb : ϑ ≤ D * b := by rw [hϑ]; nlinarith
  have hb₁ : D * b ≤ r := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left (r / D) (c / (2 * (Kd.B₆ + 1) * D)))
    linarith
  have hb₂ : b * (2 * (Kd.B₆ + 1) * D) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (min_le_right (r / D) (c / (2 * (Kd.B₆ + 1) * D)))
  have hF' := hF
  rw [Label.boxMinimiserAt, h𝔫.cubeTest_eq, ht] at hF'
  have hav (i) (hi : i ≤ C.k) (hin : i ≤ n) (e)
      (he : e ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :
      ‖((fieldAverage C.toScales hr i hi F e.1 e.2 : GLN) : Mat) - 1‖ ≤ ϑ := by
    refine ((hl C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ t n ℓ P.toOperationParams X hX ε hε
      (h16a.trans (by linarith)) (h5a.trans (by linarith)) V hV R.perm
      (fun μ ↦ decide (R.sign μ = 1)) F hF').norm_fieldAverage_sub_one_le i hi hin e he).trans ?_
    rw [hϑ, mul_assoc]
    gcongr
    exact le_max_left _ _
  have hΛ : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) :=
    hX.isFreeDataRegion.isUnion_box.of_dvd (C.cells_side_dvd_pi _)
  refine H h𝔫.L_eq _ (hz.toIsLandauSetting.congr hΛ fun e he ↦ ?_) hB₆ ?_
  · exact congrFun (hz.restrict_field.trans hF.symm) ⟨e, bondsIn_mono hX.isFreeDataRegion.subset he⟩
  · rw [h𝔫.cubeTest_eq]
    refine (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (CubeTestParams.norm_dataRows_boxAverageData_le
        (P := K.cubeTestParams hr hG C eMc h𝔫.eMc_le_mT) hϑ₀ (hϑb.trans hb₁) hav)) hB₆).trans ?_
    nlinarith

end CoreLean.WilsonLoop
