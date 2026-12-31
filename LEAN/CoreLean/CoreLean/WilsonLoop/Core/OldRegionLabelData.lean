module

public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.OldRegionStepA
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData

/-!
# The first stage of the label at the averages `e^{i𝔠}V` and at `V`

Step 1 of the proof of `prop:wilson-local-complex` of the Core compares the data of the stages of a
small and old component at the averages `e^{i𝔠}V` with those at `V` and the same real fields `B'`,
`B_j` and `F`.  Here the comparison is put in the form in which Step A uses it: at the stage `0`,
the data at `V` have values in `G` and are regular, and those at `e^{i𝔠}V` are a move of them with
the bounds of `Label.IsSmallOld.IsFirstStageMove`.

## Main definitions

* `CoreLean.WilsonLoop.Label.pairReference`: the reference field `V_0[·]` of the box as a function
  of the averages, for the radius `r`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.labelConfigFamily`: the configurations `c^{(m)}_X` as a
  function of the coordinates of `lem:label-data-complex`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsRealPoint`: a real point of these coordinates, with the
  data of the last stage there and the real centre with vanishing fields.
* `CoreLean.WilsonLoop.labelRowBound`: the bound `b_+` of Step 1.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isFirstStageMove`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_labelDataFamily_zero_eq`: at a real point and
  `𝔠 = 0` the recursion about the centre with vanishing fields is that with values in `G`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_lastStageData_pairReference_eq`: at a gauge
  field the data of the last stage do not depend on the radius of the reference field.

## Implementation notes

The centre of the recursion is the point `𝔠 = 0`, `B' = 0`, `B_j = 0`, as in
`cor:label-data-orders`(ii), and not the real point: so all the parts of the lumped action refer to
one family of configurations.

## References

* Core, `prop:wilson-local-complex` (Step 1), `lem:label-data-complex`, `lem:label-data-real`(i),
  `def:label-data`, `def:box-pair`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The families -/

section Family

variable {C : CubeSystem} {n : ℕ} {r : ℝ} {L : ℕ}

/-- **The reference field `V_0[·]` of the box of `X` at a pair, as a function of the averages**
(Core, `def:box-pair`(iv)), about the centre of `prop:box-pair` for the gauge field `V` and the
radius `ε`, with the numbers `c₉`, `B₈` of `prop:free-data`. -/
abbrev Label.pairReference (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (R : SignedPerm (Fin 4)) (c₉ B₈ ε : ℝ)
    (V : GField G (C.cellNum n)) : Config N (C.cellNum n) → ComplexData N C.toScales :=
  ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
    (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V)

variable {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hG : G.LieInput}

/-- **The configurations `c^{(m)}_X` in the coordinates of `lem:label-data-complex`** at the real
centre with the averages `V` and vanishing fields (Core, `def:label-data`), for the data
`labelDataFamily`. -/
def Label.IsSmallOld.labelConfigFamily (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales) (m : ℕ)
    (p : ℓ.OuterCoordinates P X hG × hX.OrderCoordinates hL hG) : Config N C.size :=
  hX.pairMinimiser hL 𝔫 Z m (hX.labelDataFamily hL 𝔫 Z V V₀ F m p)

/-- **A real point of the coordinates of `lem:label-data-complex`** (Core,
`prop:wilson-local-complex`, the setting): `x = (B', gB)` is real, with the coordinates `B` with
values in `𝔤`, `W` are the data of the last stage at `V` and `x`, and `Z` is the centre with the
averages `V` and vanishing fields, whose data are regular with the constant `a` at every stage. -/
structure Label.IsSmallOld.IsRealPoint (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Kd : BackgroundFieldNumbers) (a : ℝ) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (x : hX.OrderCoordinates hL hG)
    (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (W : Data G C.toScales) : Prop where
  centre_data : Z.data.toComplex = hX.lastStageData hL 𝔫 V.toConfig (V₀ V.toConfig) 0 F
  centre_coord : Z.coord = fun _ _ ↦ 0
  isRegularCentre : hX.IsRegularCentre hL 𝔫 Kd a Z
  data_eq : W.toComplex = hX.lastStageData hL 𝔫 V.toConfig (V₀ V.toConfig) x.1.toField F
  coord_eq : x.2.toForms = B.toForms

/-- The data of the stages at a real point, for the averages `V`, as the recursion from `W` and
`B`. -/
theorem Label.IsSmallOld.IsRealPoint.labelDataFamily_eq {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {Kd : BackgroundFieldNumbers} {a : ℝ} {V : GField G (C.cellNum n)}
    {V₀ : Config N (C.cellNum n) → ComplexData N C.toScales} {F : ComplexData N C.toScales}
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {x : hX.OrderCoordinates hL hG}
    {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {W : Data G C.toScales}
    (h : hX.IsRealPoint hL 𝔫 Kd a V V₀ F Z x B W) (m : ℕ) :
    hX.labelDataFamily hL 𝔫 Z V V₀ F m (0, x) =
      hX.pairLabelData hL 𝔫 Z W.toComplex B.toForms m := by
  rw [Label.IsSmallOld.labelDataFamily, Label.OuterCoordinates.move_zero, h.data_eq, h.coord_eq]

/-- **The bound `b_+` of Step 1 of `prop:wilson-local-complex`** (Core), in the form of
`HasSupportMovedMinimiser.exists_labelDataFamily_eq`:
`C₁ (C₂₄M⁷ρ θ + K_⋄^{N+1}(1 + C₂₄M⁷) ρ (y/r_⋄))`, for `‖𝔠‖_∞ ≤ ρ`, the size `y` of the fields and
the factor `θ = a_i/a_n` of the layer. -/
def labelRowBound (C : CubeSystem) (P : OperationParams) (C₁ C₂₄ Kc rd ρ y θ : ℝ) : ℝ :=
  C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ * θ +
    Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * ρ) * (y / rd))

section RowBound

variable {C : CubeSystem} {P : OperationParams} {C₁ C₂₄ Kc rd ρ y θ : ℝ}

/-- The two parts of the bound `b_+`. -/
theorem labelRowBound_eq_add : labelRowBound C P C₁ C₂₄ Kc rd ρ y θ =
    C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) * θ + labelRowBound C P C₁ C₂₄ Kc rd ρ y 0 := by
  unfold labelRowBound
  ring

theorem labelRowBound_nonneg (hC₁ : 0 ≤ C₁) (hC₂₄ : 0 ≤ C₂₄) (hKc : 0 ≤ Kc) (hrd : 0 ≤ rd)
    (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (hθ : 0 ≤ θ) : 0 ≤ labelRowBound C P C₁ C₂₄ Kc rd ρ y θ := by
  unfold labelRowBound
  positivity

/-- For `θ ≤ 1` the bound `b_+` is at most `2C₁` times the bound of `lem:label-data-complex`. -/
theorem labelRowBound_le (hC₁ : 0 ≤ C₁) (hC₂₄ : 0 ≤ C₂₄) (hKc : 1 ≤ Kc) (hrd : 0 < rd)
    (hρ : 0 ≤ ρ) (hρrd : ρ ≤ rd) (hy : y ≤ rd) (hθ : θ ≤ 1) :
    labelRowBound C P C₁ C₂₄ Kc rd ρ y θ ≤
      2 * C₁ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd)) := by
  set q := C₂₄ * (C.M : ℝ) ^ 7 with hq
  have hq₀ : 0 ≤ q := by positivity
  set A := Kc ^ (P.depth + 1) * ((1 + q) * rd) with hA
  have h₁ : q * ρ * θ ≤ A := by
    calc q * ρ * θ ≤ q * ρ := mul_le_of_le_one_right (by positivity) hθ
      _ ≤ (1 + q) * rd := by
        gcongr
        linarith
      _ ≤ A := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKc)
  have h₂ : Kc ^ (P.depth + 1) * ((1 + q) * ρ) * (y / rd) ≤ A :=
    (mul_le_of_le_one_right (by positivity) ((div_le_one hrd).2 hy)).trans
      (by rw [hA]; gcongr)
  have := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC₁
  rw [labelRowBound]
  linarith

end RowBound

end Family

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **At a gauge field the data of the last stage do not depend on the radius of the reference
field** (Core, the remark after `def:box-pair`): there the reference field `V_0[V]` is on the bonds
of `𝐁_0` the reference data of the box, for every radius `ε` with `eq:box-general-smallness`. -/
theorem HasSupportMovedMinimiser.exists_lastStageData_pairReference_eq (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X) {ε ε' : ℝ}, 0 < ε → ε ≤ ε' →
      (C.M : ℝ) ^ 16 * ε' ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε' ≤ 5 * c₁₀' →
      ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat)
        (F : ComplexData N C.toScales),
      hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F =
        hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε' R V V.toConfig B' F := by
  obtain ⟨c₁, C₀, hc₁, hle, -, H⟩ := hS.exists_lastStageFields hL28 hK hMc hc hb
  refine ⟨c₁, hc₁, hle, fun {C} hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε ε' hε hεε h16 h5 V hV R B' F ↦ ?_⟩
  obtain ⟨h, -⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε
    ((mul_le_mul_of_nonneg_left hεε (by positivity)).trans h16)
    ((mul_le_mul_of_nonneg_left hεε (by positivity)).trans h5) V hV R
  obtain ⟨h', -⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε' (hε.trans_le hεε) h16 h5 V (hV.mono hεε) R
  funext i μ y
  unfold Label.IsSmallOld.lastStageDataAt Label.IsSmallOld.lastStageData
  by_cases hi : i ≤ C.k
  swap
  · exact (congrFun₂ (LayerValues.piecewise_apply_of_not_le hi) μ y).trans
      (congrFun₂ (LayerValues.piecewise_apply_of_not_le hi) μ y).symm
  by_cases hb : (μ, y) ∈ hX.stageDataBonds hL 𝔫 P.depth i hi
  swap
  · rw [ComplexData.piecewise_apply_of_notMem hi hb, ComplexData.piecewise_apply_of_notMem hi hb]
  rw [ComplexData.piecewise_apply_of_mem hi hb, ComplexData.piecewise_apply_of_mem hi hb]
  by_cases hB : (μ, y) ∈ hX.boxBonds hL i hi
  · rw [ComplexData.piecewise_apply_of_mem hi hB, ComplexData.piecewise_apply_of_mem hi hB]
    exact congrArg _ ((h i hi _ hB).trans (h' i hi _ hB).symm)
  · rw [ComplexData.piecewise_apply_of_notMem hi hB, ComplexData.piecewise_apply_of_notMem hi hB]

variable {c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The recursion about the centre with vanishing fields at a real point** (Core,
`lem:label-data-real`(i), `def:label-data`, `cor:label-data-orders`(ii)): there are `K_⋄ ≥ 1`,
`a₀ > 0` and `δ > 0`, and for every `a_⋆ ≤ a₀` numbers `c₁₀'', c_X, c_⋄ > 0`, chosen before the
lattice, the label and the fields, with the following property.  Let `r_⋄` satisfy
`eq:box-general-smallness` with `c₁₀''` and `b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, let the plaquettes
of `V` in `X` be at most `r_⋄`, and let `(B', gB)` be a real point (`IsRealPoint`) with
`‖(B', gB)‖_∞ < r_⋄` and the bounds of `lem:label-data-real`, of a size of at most `c_X`.  Then at
every stage the data at `𝔠 = 0` are data with values in `G`, regular with the constant `2a_⋆` and a
move of those of the centre by at most `b₀`, and the configuration is their minimal configuration
with values in `G`. -/
theorem HasSupportMovedMinimiser.exists_labelDataFamily_zero_eq
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc a₀ δ : ℝ, 1 ≤ Kc ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ {rd : ℝ}, 0 < rd → (C.M : ℝ) ^ 16 * rd ≤ 5 * c₁₀'' →
      (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c₁₀'' → Label.labelDataSize C P n δ rd ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {R : SignedPerm (Fin 4)} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {x : hX.OrderCoordinates hL hG}
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {W : Data G C.toScales},
      hX.IsRealFields hL 𝔫 rd V F x.1.toField B →
      hX.IsRealPoint hL 𝔫 Kd (2 * a) V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex Z x B
        W → ‖x‖ < rd → ∀ m, P.oldOrder n + m ≤ n →
      hX.labelDataFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex m (0, x) =
          (hX.realLabelData hL 𝔫 W B m).toComplex ∧
        IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
          (hX.realLabelData hL 𝔫 W B m) (2 * a) ∧
        (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
          ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i)
          (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd))
          ((hX.realLabelData hL 𝔫 W B m).toComplex i)) ∧
        ∀ b (hb : b ∈ bondsIn (ℓ.componentSupport X)),
          hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex m
            (0, x) b.1 b.2 = (hX.realLabelConfig hL 𝔫 W B m ⟨b, hb⟩ : GLN) := by
  obtain ⟨Kc, Cgm, c₂, hKc, -, hc₂, hdata⟩ := hS.exists_labelData_complex hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨c₃, A, hc₃, -, hreal⟩ := hS.exists_pairLabelData_eq_of_isMoveOn
  replace hreal := @hreal eMc hMc
  obtain ⟨a₁, δ, ha₁, hδ, hreg⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  refine ⟨Kc, min a₁ (min (c₂ / 2) (c₃ / 2)), δ, hKc, by positivity, hδ, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₁, haa₃, haa₄⟩ := haa
  obtain ⟨c₅, hc₅, hdata⟩ := hdata a ha (by linarith)
  obtain ⟨c₆, cX, hc₆, hc₆', hcX, hreg⟩ := hreg a ha haa₁
  refine ⟨min c₆ c₁₀', cX, min (min c₅ c₂) (min c₃ a), by positivity,
    (min_le_left _ _).trans hc₆', min_le_right _ _, hcX, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa rd hrd h16 h5 hsize hsm R V F Z x B W hF hpt hx
  simp only [le_min_iff] at hsm
  obtain ⟨⟨hsm₅, hsm₂⟩, hsm₃, hsma⟩ := hsm
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [h𝔫.𝔱_eq h𝔱, TransportRule.ofRetained_mean]
  set q : ℝ := C₂₄ * (C.M : ℝ) ^ 7 with hq
  have hq₀ : 0 < q := mul_pos (by linarith)
    (pow_pos (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)) _)
  obtain ⟨y, hy⟩ : ∃ y, y = Kc ^ (P.depth + 1) * ((1 + q) * rd) := ⟨_, rfl⟩
  have hqy : (1 + q) * rd ≤ y := hy ▸ le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKc)
  have hqrd : q * rd ≤ y := (by linarith : q * rd ≤ (1 + q) * rd).trans hqy
  have hrdy : rd ≤ y := (by nlinarith : rd ≤ (1 + q) * rd).trans hqy
  have hZc₀ m hm : ‖Z.coord.toForms m hm‖ = 0 := by
    simp only [hpt.centre_coord, Label.StageCoordinates.toForms, map_zero, norm_zero]
  have hle (m : ℕ) (hm : P.oldOrder n + m ≤ n) : m ≤ P.depth := by
    have := hX.isActive.depth_lt
    unfold OperationParams.oldOrder at hm
    omega
  -- the data at `V` are a move of those of the centre
  have hmove (m : ℕ) (hm : P.oldOrder n + m ≤ n) (i : ℕ) (hi : i ≤ C.k) :
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) y
        (hX.pairLabelData hL 𝔫 Z W.toComplex B.toForms m i) := by
    rw [← hpt.labelDataFamily_eq]
    have hnear := Label.IsSmallOld.isNearRealFields_zero (hX := hX) (hL := hL) (r := rd) V
      (c := (0 : ℓ.OuterCoordinates P.toOperationParams X hG)) (by rw [norm_zero]; exact hrd.le)
      hx.le
    rw [hy]
    exact (((hdata C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX rd rd hrd
      le_rfl (h16.trans (by linarith [min_le_right c₆ c₁₀']))
      (h5.trans (by linarith [min_le_right c₆ c₁₀'])) ((hy ▸ hqrd).trans hsm₂) V hF.plaqSmallOn R
      F.toComplex 0 (fun j hj b' _ ↦ ⟨(G.lieSubmodule hG).zero_mem, by simpa using hc₂.le⟩) Z
      hpt.centre_data hpt.isRegularCentre (fun m' hm' ↦ (hZc₀ m' hm').trans_le hc₂.le) hsm₅
      _ _ _ (by rw [hpt.centre_coord]; exact hnear)).2 m (hle m hm)).isMoveOn i hi).mono subset_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) (by positivity))
  rw [← hy] at hsm₃ hsma ⊢
  have hdat := hreal h𝔫 h𝔱 (by linarith : (0 : ℝ) ≤ 2 * a) (by linarith) hpt.isRegularCentre
    (V := W) (B := B) (fun m hm ↦ by
      rw [← hpt.coord_eq]
      exact (x.2.norm_toForms_le m hm).trans ((norm_snd_le x).trans (hx.le.trans
        (hrdy.trans hsm₃)))) (hrd.le.trans hrdy) (by linarith) hmove
  obtain ⟨W', hW', hW'reg⟩ := hreg C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa rd hrd
    (h16.trans (by linarith [min_le_left c₆ c₁₀'])) (h5.trans (by linarith [min_le_left c₆ c₁₀']))
    hsize R V F _ B hF
  obtain rfl : W' = W := Data.toComplex_injective (hW'.trans hpt.data_eq.symm)
  intro m hm
  refine ⟨(hpt.labelDataFamily_eq m).trans (hdat m).1, hPa ▸ hW'reg m hm, fun i hi ↦ ?_,
    fun b hb ↦ ?_⟩
  · have := hmove m hm i hi
    rwa [(hdat m).1] at this
  · rw [Label.IsSmallOld.labelConfigFamily, hpt.labelDataFamily_eq]
    exact ((hdat m).2 hm).2 b hb

omit [NeZero N] [CompactSpace G.carrier] in
/-- Data with values in `G` which are a move by at most `η ≤ 1` of `V₀` on the bonds of the layers
are there within `2η` of `V₀`. -/
private theorem Data.norm_toLayer_mul_inv_sub_one_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {V V₀ : Data G S} {η : ℝ} (hη : η ≤ 1)
    (h : ∀ (j : ℕ) (hj : j ≤ S.k),
      G.IsMoveOn (D.layerBonds j hj) (V₀.toComplex j) η (V.toComplex j))
    (c : SequenceIndex.LBond D.toSeqDom) :
    ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * η :=
  ((h _ c.2.1).norm_mul_inv_sub_one_le hη (D.mem_layerBonds_lbondSite c)).trans le_rfl

omit [NeZero N] in
/-- A move of the first stage from the bounds of the rows of the layers and a move of the real data
from those of the centre: `s` is the bound of the first part of the rows at the layer `n`. -/
private theorem Label.IsSmallOld.isFirstStageMove_of_rows {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a y s β₂ : ℝ}
    {V' : Data G C.toScales} {W : ComplexData N C.toScales} (hs : 0 ≤ s) (hβ₂ : 0 ≤ β₂)
    (hy : 0 ≤ y) (hy₁ : y ≤ 1) (hsum : 2 * (2 * y) + 9 * (s + β₂) ≤ a)
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0)
      (ℓ.componentSupport X) V' a)
    (hmove : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 0).layerBonds i hi)
      ((hX.realLabelData hL 𝔫 Z.data Z.coord 0).toComplex i) y (V'.toComplex i))
    (hrow : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi,
      ∃ Y ∈ G.lieC, ‖Y‖ ≤ s + β₂ ∧
        (i < P.baseOrder C n → b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X) →
          ‖Y‖ ≤ s * (C.spacing i / C.spacing n) + β₂) ∧
        (b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → Y = 0) ∧
        W i b.1 b.2 = expU (Complex.I • Y) * V'.toComplex i b.1 b.2) :
    hX.IsFirstStageMove hL 𝔫 Z a (2 * y) V' W (s / C.spacing n) β₂ := by
  have hsn := C.spacing_pos n
  have hβn : s / C.spacing n * C.spacing n = s := div_mul_cancel₀ _ hsn.ne'
  refine
    { nonneg_left := by positivity
      nonneg_right := hβ₂
      isRegularData := hreg
      nonneg_deviation := by positivity
      deviation_le := Data.norm_toLayer_mul_inv_sub_one_le hy₁ hmove
      small := by rwa [hβn]
      isMoveOn := fun i hi b hbm ↦ ?_
      isMoveOn_treatedBox := fun i hi hin b hbm ↦ ?_
      eq_of_mem_oldNbhd := fun i hi b hbm hbW ↦ ?_ }
  · obtain ⟨Y, hY, hYn, -, -, hYe⟩ := hrow i hi b hbm
    exact ⟨Y, hY, by rwa [hβn], hYe⟩
  · obtain ⟨hbm, hbΛ⟩ := mem_inter.1 hbm
    obtain ⟨Y, hY, -, hYn, -, hYe⟩ := hrow i hi b hbm
    exact ⟨Y, hY, (hYn hin hbΛ).trans (le_of_eq (by ring)), hYe⟩
  · obtain ⟨Y, -, -, -, hY, hYe⟩ := hrow i hi b hbm
    rw [hYe, hY hbW, smul_zero, expU_zero, one_mul]

/-- **The first stage at the averages `e^{i𝔠}V` is a move of the real one** (Core,
`prop:wilson-local-complex`, Step 1, with `lem:label-data-real`(i)): there are `C₁ ≥ 1` and `ϱ`,
depending on the numbers `K` and `Kd` only.  For the constants of the box at a block size
`M_c ≥ ϱ` and numbers `Kd'`, `Q` with `lem:two-minimisers`(ii), there are `K_⋄ ≥ 1`, `a₀ > 0` and
`δ > 0`, and for every `a_⋆ ≤ a₀` numbers `c₁₀'', c_X, c_⋄ > 0`, chosen before the lattice, the
label and the fields, with the following property.  Let `r_⋄` satisfy `eq:box-general-smallness`
with `c₁₀''` and `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, let the plaquettes of `V` in `X` be at most `r_⋄`,
and let `(B', gB)` be a real point with `‖(B', gB)‖_∞ < r_⋄` and the bounds of
`lem:label-data-real`, of a size of at most `c_X`.  Then

* the data of the stage `0` at `𝔠 = 0` have values in `G`, and `c^{(0)}_X` is there on the bonds in
  the support `X ∩ W⁺` the minimal configuration with values in `G`;
* for `‖𝔠‖_∞ ≤ ρ < r_⋄` the data of the stage `0` at `e^{i𝔠}V` are a move of those at `V`, which
  have values in `G` and are regular with the constant `2a_⋆` (`Label.IsSmallOld.IsFirstStageMove`),
  with `β a_i + β₂` the bound `b_+` of the layer `i` (`labelRowBound`). -/
theorem HasSupportMovedMinimiser.exists_isFirstStageMove [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 1 ≤ C₁ ∧ ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∀ {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants},
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∃ Kc a₀ δ : ℝ, 1 ≤ Kc ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ {rd : ℝ}, 0 < rd → (C.M : ℝ) ^ 16 * rd ≤ 5 * c₁₀'' →
      (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c₁₀'' → Label.labelDataSize C P n δ rd ≤ cX →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {R : SignedPerm (Fin 4)} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {x : hX.OrderCoordinates hL hG}
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG} {W : Data G C.toScales},
      hX.IsRealFields hL 𝔫 rd V F x.1.toField B →
      hX.IsRealPoint hL 𝔫 Kd (2 * a) V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex Z x B
        W → ‖x‖ < rd →
      hX.labelDataFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0 (0, x) =
          (hX.realLabelData hL 𝔫 W B 0).toComplex ∧
      (∀ b (hb : b ∈ bondsIn (ℓ.componentSupport X)),
        hX.labelConfigFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0 (0, x)
          b.1 b.2 = (hX.realLabelConfig hL 𝔫 W B 0 ⟨b, hb⟩ : GLN)) ∧
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {ρ : ℝ}, 0 < ρ → ρ < rd → ‖𝔠‖ ≤ ρ →
        ∃ t, hX.IsFirstStageMove hL 𝔫 Z (2 * a) t (hX.realLabelData hL 𝔫 W B 0)
          (hX.labelDataFamily hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ rd V) F.toComplex 0
            (𝔠, x))
          (C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ) / C.spacing n)
          (labelRowBound C P.toOperationParams C₁ C₂₄ Kc rd ρ ‖x‖ 0) := by
  obtain ⟨C₁, ϱ, hC₁, hfam⟩ := hS.exists_labelDataFamily_eq hK
  refine ⟨C₁, ϱ, hC₁, fun {eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄} hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
    Kd' Q hQ ↦ ?_⟩
  obtain ⟨Kc₁, c₁, hKc₁, hc₁, hfam⟩ := hfam hMc hϱ hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₂, a₂, δ, hKc₂, ha₂, hδ, hreal⟩ :=
    hS.exists_labelDataFamily_zero_eq hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨max Kc₁ Kc₂, min a₂ (c₁ / 2), δ,
    hKc₁.trans (le_max_left _ _), by positivity, hδ, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₁, haa₂⟩ := haa
  obtain ⟨c₄, hc₄, hfam⟩ := hfam a ha (by linarith)
  obtain ⟨c₆, cX, c₅, hc₆, hc₆', hc₆'', hcX, hc₅, hreal⟩ := hreal a ha haa₁
  refine ⟨c₆, cX, min (min c₄ c₅) (min c₁ (min 1 (a / (11 * C₁)))),
    hc₆, hc₆', hc₆'', hcX, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa rd hrd h16 h5 hsize hsm R V F Z x B W hF hpt hx
  simp only [le_min_iff] at hsm
  obtain ⟨⟨hsm₄, hsm₅⟩, hsm₁, hsm1, hsma⟩ := hsm
  set q : ℝ := C₂₄ * (C.M : ℝ) ^ 7 with hq
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max Kc₁ Kc₂ ^ (P.depth + 1) := ⟨_, rfl⟩
  rw [← hκ] at hsm₄ hsm₅ hsm₁ hsm1 hsma
  obtain ⟨y, hy⟩ : ∃ y, y = κ * ((1 + q) * rd) := ⟨_, rfl⟩
  have hq₀ : 0 < q := mul_pos (by linarith)
    (pow_pos (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)) _)
  have hκ₁ : 1 ≤ κ := hκ ▸ one_le_pow₀ (hKc₁.trans (le_max_left _ _))
  have hκ₀ : 0 < κ := by linarith
  have hκc₁ : Kc₁ ^ (P.depth + 1) * ((1 + q) * rd) ≤ κ * ((1 + q) * rd) :=
    mul_le_mul_of_nonneg_right (hκ ▸ pow_le_pow_left₀ (by linarith) (le_max_left _ _) _)
      (by positivity)
  have hκc₂ : Kc₂ ^ (P.depth + 1) * ((1 + q) * rd) ≤ κ * ((1 + q) * rd) :=
    mul_le_mul_of_nonneg_right (hκ ▸ pow_le_pow_left₀ (by linarith) (le_max_right _ _) _)
      (by positivity)
  have hqrd : q * rd ≤ y := (by linarith : q * rd ≤ (1 + q) * rd).trans
    (hy ▸ le_mul_of_one_le_left (by positivity) hκ₁)
  have hy₀ : 0 < y := hy ▸ by positivity
  have key := hreal hL h𝔫 h𝔱 hX hPa hrd h16 h5 hsize (hκc₂.trans hsm₅) hF hpt hx 0
    (P.oldOrder_le n)
  refine ⟨key.1, key.2.2.2, fun {𝔠 ρ} hρ hρrd h𝔠 ↦ ⟨2 * y, ?_⟩⟩
  -- the numbers of the move
  obtain ⟨ω, hω⟩ : ∃ ω, ω = κ * ((1 + q) * ρ) * (‖x‖ / rd) := ⟨_, rfl⟩
  have hω₀ : 0 ≤ ω := hω ▸ by positivity
  have hωy : ω ≤ y := by
    rw [hω, hy]
    refine (mul_le_of_le_one_right (by positivity) ((div_le_one hrd).2 hx.le)).trans ?_
    gcongr
  have hω' : Kc₁ ^ (P.depth + 1) * ((1 + q) * ρ) * (‖x‖ / rd) ≤ ω := by
    rw [hω, hκ]
    gcongr
    exact le_max_left _ _
  have hβ₂ : labelRowBound C P.toOperationParams C₁ C₂₄ (max Kc₁ Kc₂) rd ρ ‖x‖ 0 = C₁ * ω := by
    rw [labelRowBound, mul_zero, zero_add, hω, hκ]
  rw [← hy] at hsm1 hsma
  rw [le_div_iff₀ (by positivity)] at hsma
  have hqρ : q * ρ ≤ y := (mul_le_mul_of_nonneg_left hρrd.le hq₀.le).trans hqrd
  have hC₁ω := mul_le_mul_of_nonneg_left hω' (by linarith : 0 ≤ C₁)
  rw [hβ₂]
  refine Label.IsSmallOld.isFirstStageMove_of_rows (by positivity) (by positivity) hy₀.le hsm1 ?_
    key.2.1 (fun i hi ↦ (key.2.2.1 i hi).mono subset_rfl (hκc₂.trans hy.ge)) fun i hi b hbm ↦ ?_
  · have h1 := mul_le_mul_of_nonneg_left hqρ (by linarith : 0 ≤ C₁)
    have h2 := mul_le_mul_of_nonneg_left hωy (by linarith : 0 ≤ C₁)
    have h3 := mul_le_mul_of_nonneg_right hC₁ hy₀.le
    linarith
  obtain ⟨Y, hY, hYn, hYΛ, hY₀, hYe⟩ := hfam hL h𝔫 h𝔱 hX hrd le_rfl (h16.trans (by linarith))
    (h5.trans (by linarith)) ((hy ▸ hqrd).trans hsm₁) hF.plaqSmallOn R F.toComplex hpt.centre_data
    hpt.centre_coord hpt.isRegularCentre (hκc₁.trans hsm₄) hρ hρrd h𝔠 hx 0 (Nat.zero_le _) i hi b
    hbm
  rw [key.1] at hYe
  rw [mul_add] at hYn
  refine ⟨Y, hY, hYn.trans (by linarith), fun hin hbΛ ↦ (hYΛ hin hbΛ).trans ?_, hY₀, hYe⟩
  rw [mul_add, ← mul_assoc]
  linarith

end CoreLean.WilsonLoop
