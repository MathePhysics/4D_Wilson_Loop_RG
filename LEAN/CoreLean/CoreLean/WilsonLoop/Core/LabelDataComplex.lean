module

public import CoreLean.WilsonLoop.Core.LabelDataComplexLast
public import CoreLean.WilsonLoop.Core.LabelDataComplexStep

/-!
# The data of the label at a complex pair — `lem:label-data-complex`

Near a real centre, at complex averages `M^n(𝐔) = e^{i𝔠}V` and complex fields `B'`, `B_j` of a small
and old component `X`, the recursion of `def:label-data` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) is defined, and at every stage the data and the
configuration are moves of those at the centre.  The bound of the move grows by a fixed factor
`K_⋄` from one stage to the next.

The proof is the downward induction of the Core.  The data of the last stage are in
`Core/LabelDataComplexLast.lean`, and the configuration of a stage at a move of its data is in
`Core/LabelDataCentre.lean`.  The step from `m + 1` to `m` is in `Core/LabelDataComplexStep.lean`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsNearRealFields`: the set `𝒫` of the fields.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsLabelDataDefined`: the objects of `def:label-data` are
  defined.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsMovedStage`: the data and the configuration of a stage
  are moves of those of the centre.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsStageDataMove` and
  `CoreLean.WilsonLoop.Label.IsSmallOld.IsStageDataAnalyticAt`: the move and the holomorphy on the
  layer of scale `j = h + m`, used in `cor:label-data-orders`(iii).

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMovedStage`: the recursion at any data of
  the last stage which are a move of those of the centre.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_labelData_complex`: the lemma.

The holomorphy is in `Core/LabelDataComplexAnalytic.lean`.

## Implementation notes

* **The smallness.**  The Core takes `c_⋄` depending on `L`, `G` and `a_⋆` only, and asks for the
  hypotheses of `lem:label-data-real`, with small `a_⋆`, `B'_r` and `g_jB_{j,r}`.  Here a number
  `c₀` bounds these.  The numbers depend on `K`, `Kd`, `eMc` and the numbers of the box, which are
  functions of `L` and `G` in the Core.
* **The two bounds of `ℋ_m`.**  The Core states the bound `B₆ b_m` for the sum
  `a_i‖ℋ_m‖ + a_i²‖∇ℋ_m‖`; its proof, by `eq:background-bounds`, gives it for each term, as here.

## References

* Core, `lem:label-data-complex`, `def:label-data`, `lem:label-data-real`, `eq:moved-minimiser`,
  `thm:background-field`, `lem:gauged-bound`, `prop:box-pair`, `prop:unit-linearising`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L)

/-- **The set `𝒫`** (Core, `lem:label-data-complex`): the averages `Vn = M^n(𝐔)`, the field `B = B'`
and the coordinates `A = (g_jB_j)_j` lie within `r = r_⋄` of the real fields `V`, `Br = B'_r` and
`Ar = (g_jB_{j,r})_j`, with values in `𝔤^c`:

* `Vn = e^{i𝔠}V` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, `‖𝔠‖_∞ ≤ r`,
* `‖B' - B'_r‖ ≤ r` on `𝐁_0`,
* `‖g_jB_j - g_jB_{j,r}‖_∞ ≤ r`, for forms on the unit lattice (the Core's `B_j` lives on `D*_j`;
  its extension by zero is such a form).

The Core has the strict inequalities; the closed set contains its set. -/
structure IsNearRealFields {hG : G.LieInput} (V : GField G (C.cellNum n))
    (Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
    (Ar : ℓ.StageCoordinates P X hG) (r : ℝ)
    (Vn : Config N (C.cellNum n))
    (B : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
    (A : StageForms N C n P) : Prop where
  /-- `M^n(𝐔) = e^{i𝔠}V` with `𝔠` in `𝔤^c` and `‖𝔠‖_∞ ≤ r`. -/
  isMoveOn : G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P X)) V.toConfig r Vn
  /-- `B'` has values in `𝔤^c`, and `‖B' - B'_r‖_∞ ≤ r`. -/
  box : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B i b ∈ G.lieC ∧ ‖B i b - Br i b‖ ≤ r
  /-- The coordinates have values in `𝔤^c`. -/
  coord_mem : ∀ m hm μ y, A m hm μ y ∈ G.lieC
  /-- `g_j‖B_j - B_{j,r}‖_∞ ≤ r`. -/
  norm_coord_sub_le : ∀ m hm, ‖A m hm - Ar.toForms m hm‖ ≤ r

variable (𝔫 : StageNumbers C G)

/-- **The objects of `def:label-data` are defined** (Core, `def:label-data`, last sentence, and the
text after it), for the data `W = 𝖵^{(N)}_X[𝐔]` and the coordinates `A = (g_jB_j)_j`, about the
centre `Z`: the minimiser `c^{(m)}_X` is defined at the data `𝖵^{(m)}_X`, for every stage, and the
step to the stage `m < N` is defined at the configuration `c^{(m+1)}_X`. -/
structure IsLabelDataDefined (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales)
    (A : StageForms N C n P) : Prop where
  /-- The minimiser of every stage is defined. -/
  config : ∀ m, P.oldOrder n + m ≤ n →
    (hX.stageLocalSeq hL 𝔫 m).IsComplexAxialMinimiserDefined 𝔫.cubeTest.hG
      (ℓ.componentSupport X) 𝔫.cubeTest.a₀v (hX.realLabelData hL 𝔫 Z.data Z.coord m)
      (Z.field m) Z.radius Z.bound ((hX.pairLabelData hL 𝔫 Z W A m).toLayer _)
  /-- The step to every stage below the last one is defined. -/
  step : ∀ m (hm : P.oldOrder n + m < n), ℓ.IsStageStepDefined P X G 𝔫.cubeTest.r
    (P.oldOrder n + m) hm (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) (A m hm)

/-- **The stage `m` is a move of the stage `m` of the centre** (Core, `lem:label-data-complex`),
with the bounds `b = b_m`, `B₆` and `C_gm`:

* the data `𝖵^{(m)}_X` are `e^{iB̂_m}𝖵^{(m)}_{X,r}` on the bonds of the layers of `𝒮^X_m`, with
  `B̂_m` in `𝔤^c` and `‖B̂_m‖_∞ ≤ b`.  By the definition of `pairLabelConfig`, `c^{(m)}_X` is the
  configuration `eq:moved-minimiser` at the base `c^{(m)}_{X,r}` and the function `B̂_m`;
* `c^{(m)}_X = (e^{ia₀ℋ_m}c^{(m)}_{X,r})^{w_m}`, `ℋ_m` in `𝔤^c`, `a_i‖ℋ_m‖ ≤ B₆b` and
  `a_i²‖∇ℋ_m‖ ≤ B₆b` at the sites of the layer `i`, and `w_m` in `G^c` within `C_gm B₆ b` of `1`. -/
structure IsMovedStage (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales)
    (A : StageForms N C n P) (B₆ Cgm : ℝ) (m : ℕ) (b : ℝ) : Prop where
  /-- `𝖵^{(m)}_X = e^{iB̂_m}𝖵^{(m)}_{X,r}`. -/
  isMoveOn : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) b (hX.pairLabelData hL 𝔫 Z W A m i)
  /-- `c^{(m)}_X = (e^{ia₀ℋ_m}c^{(m)}_{X,r})^{w_m}`. -/
  isMovedConfig : (hX.stageLocalSeq hL 𝔫 m).IsMovedConfig (Z.field m) (B₆ * b) (Cgm * (B₆ * b))
    (hX.pairLabelConfig hL 𝔫 Z W A m)

/-- The data at a complex pair are a move of size at most `b` of the real data on the layer
`j = h + m` of `𝒮^X_m` (Core, `lem:label-data-complex`). This is the part of `IsMovedStage`
used for the gauge fixing and the Jacobian in `cor:label-data-orders`(iii). -/
def IsStageDataMove (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales)
    (A : StageForms N C n P) {m : ℕ} (hm : P.oldOrder n + m < n) (b : ℝ) : Prop :=
  G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
    ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex (P.oldOrder n + m)) b
    (hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m))

/-- The data at a family `W` of complex pairs are holomorphic at `p` on the layer `j = h + m` of
`𝒮^X_m`, at fixed forms `A` (Core, `lem:label-data-complex`). It accompanies `IsStageDataMove` in
`cor:label-data-orders`(iii). -/
def IsStageDataAnalyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : E → ComplexData N C.toScales)
    (A : StageForms N C n P) {m : ℕ} (hm : P.oldOrder n + m < n) (p : E) : Prop :=
  ∀ d ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le,
    AnalyticAt ℂ (fun q ↦ (hX.pairLabelData hL 𝔫 Z (W q) A m (P.oldOrder n + m) d.1 d.2 :
      Matrix (Fin N) (Fin N) ℂ)) p

variable {hX hL 𝔫} in
/-- Restrict the move of `lem:label-data-complex` to the layer of the current stage. -/
theorem IsMovedStage.isStageDataMove {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
    {W : ComplexData N C.toScales} {A : StageForms N C n P} {B₆ Cgm b : ℝ} {m : ℕ}
    (h : hX.IsMovedStage hL 𝔫 Z W A B₆ Cgm m b) (hm : P.oldOrder n + m < n) :
    hX.IsStageDataMove hL 𝔫 Z W A hm b :=
  h.isMoveOn _ (hm.trans_le ℓ.ord_le).le

variable {hX hL 𝔫}

/-- A move with a bound is one with a larger bound. -/
theorem IsMovedStage.mono {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
    {A : StageForms N C n P} {B₆ Cgm : ℝ} {m : ℕ} {b b' : ℝ}
    (h : hX.IsMovedStage hL 𝔫 Z W A B₆ Cgm m b) (hB₆ : 0 ≤ B₆) (hCgm : 0 ≤ Cgm) (hb : b ≤ b') :
    hX.IsMovedStage hL 𝔫 Z W A B₆ Cgm m b' where
  isMoveOn i hi := (h.isMoveOn i hi).mono subset_rfl hb
  isMovedConfig := by
    obtain ⟨H, w, hU, hb₁, hb₂, hw⟩ := h.isMovedConfig.exists_form
    have hB := mul_le_mul_of_nonneg_left hb hB₆
    exact ⟨H, w, hU, fun μ x ↦ (hb₁ μ x).trans hB, fun ν μ x ↦ (hb₂ ν μ x).trans hB,
      fun x ↦ (hw x).trans (mul_le_mul_of_nonneg_left hB hCgm)⟩

end IsSmallOld

end Label

section Statement

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

/-- **The data of the label at data near those of a real centre** (Core, the proof of
`lem:label-data-complex`, the stages `m < N`): there are numbers `K_⋄ ≥ 1`, `C_gm ≥ 1` and
`c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the
label, the component and the fields, with the following property.  Let the data at the real centre
`Z` be regular with the constant `2a` at every stage, and its coordinates at most `c₀`.  Let the
data `W` of the last stage be a move of those of the centre by at most `y > 0`, and the coordinates
`A` in `𝔤^c` and within `y` of those of the centre.  If `K_⋄^N y ≤ c_⋄`, the objects of
`def:label-data` are defined at `W` and `A`, and for every `m ≤ N` the stage `m` is a move of the
stage `m` of the centre with the bound `K_⋄^{N-m} y`. -/
theorem HasSupportMovedMinimiser.exists_isMovedStage (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ Kc Cgm c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cgm ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
        {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c₀) →
      ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c →
      ∀ {W : ComplexData N C.toScales} {A : Label.StageForms N C n P},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      (∀ m hm μ x, A m hm μ x ∈ G.lieC) → (∀ m hm, ‖A m hm - Z.coord.toForms m hm‖ ≤ y) →
        hX.IsLabelDataDefined hL 𝔫 Z W A ∧
        ∀ m ≤ P.depth, hX.IsMovedStage hL 𝔫 Z W A Kd.B₆ Cgm m (Kc ^ (P.depth - m) * y) := by
  obtain ⟨c₂, Cgm, hc₂, hCgm, hconf⟩ := hS.exists_isMovedConfig_pairMinimiser
  obtain ⟨Kc, c₃, hKc, hc₃, hstep⟩ := hS.exists_isMoveOn_pairLabelData_of_lt
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hB₆ : 0 < Kd.B₆ + 1 := by linarith [Kd.B₆_nonneg]
  refine ⟨Kc, Cgm, min c₃ (min (K.a₁v / Kd.Cd') (c₂ / K.B₃)),
    hKc, hCgm, by have := K.a₁v_pos; positivity, fun eMc hMc a ha ha₀ ↦ ?_⟩
  replace hconf := @hconf eMc hMc
  replace hstep := @hstep eMc hMc
  refine ⟨min (Kd.Cd * (2 * a)) (min c₃ (min c₂ (c₂ / (Kd.B₆ + 1)))), by positivity, ?_⟩
  intro C hL 𝔫 hset n ℓ P X hX Z hZ hZc y hy hyc W A hW hA hAZ
  simp only [le_min_iff] at ha₀ hyc
  obtain ⟨ha₃, haK, haB⟩ := ha₀
  rw [le_div_iff₀ hCd', mul_comm] at haK
  rw [le_div_iff₀ hB₃, mul_comm] at haB
  obtain ⟨hbr, hb₃, hb₂, hb₆⟩ := hyc
  rw [le_div_iff₀ hB₆] at hb₆
  have ha2 : 0 ≤ 2 * a := by positivity
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  -- the bounds of the stages
  have hpos (m : ℕ) : 0 < Kc ^ (P.depth - m) * y := by positivity
  have hle (m : ℕ) : Kc ^ (P.depth - m) * y ≤ Kc ^ P.depth * y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) hy.le
  have hyb (m : ℕ) : y ≤ Kc ^ (P.depth - m) * y :=
    le_mul_of_one_le_left hy.le (one_le_pow₀ hKc)
  have hZc' (m) (hm) : ‖Z.coord.toForms m hm‖ ≤ c₃ := (hZc m hm).trans (min_le_left _ _)
  -- the data of the stages, by a downward induction
  have hdata : ∀ m ≤ P.depth, ∀ i (hi : i ≤ C.k),
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) (Kc ^ (P.depth - m) * y)
        (hX.pairLabelData hL 𝔫 Z W A m i) := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      intro i hi
      rw [hX.realLabelData_of_not_lt hL 𝔫 (by omega), hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega),
        Nat.sub_self, pow_zero, one_mul]
      exact hW i hi
    | of_succ m hm ih =>
      intro i hi
      have hm' : P.oldOrder n + m < n := by omega
      refine ((hstep hset ha2 ha₃ hZ hZc' hm' (hpos _) ((hle _).trans hbr) ((hle _).trans hb₃) ih
        (hA m hm') ((hAZ m hm').trans (hyb _))).2 i hi).mono subset_rfl (le_of_eq ?_)
      rw [← mul_assoc, show P.depth - m = P.depth - (m + 1) + 1 by omega, pow_succ']
  have hconf' (m : ℕ) (hm : P.oldOrder n + m ≤ n) := hconf hset ha2 haK haB hZ hm (hpos m).le
    ((hle m).trans hbr) ((hle m).trans hb₂)
    ((mul_le_mul_of_nonneg_left (hle m) Kd.B₆_nonneg).trans (by nlinarith [hpos 0, hle 0]))
    (hdata m (by omega))
  refine ⟨⟨fun m hm ↦ (hconf' m hm).1, fun m hm ↦ ?_⟩, fun m hm ↦
    ⟨hdata m hm, (hconf' m (by omega)).2⟩⟩
  exact (hstep hset ha2 ha₃ hZ hZc' hm (hpos _) ((hle _).trans hbr) ((hle _).trans hb₃)
    (hdata (m + 1) (by omega)) (hA m hm) ((hAZ m hm).trans (hyb _))).1

/-- **The data of the label at a complex pair** (Core, `lem:label-data-complex`): there are numbers
`K_⋄ ≥ 1`, `C_gm ≥ 1` and `c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, chosen
before the lattice, the label, the component, `ε`, `r_⋄` and the fields, with the following
property.  Let `V` have plaquettes of at most `ε` in `X`, `r_⋄ ≤ ε`, with the smallness of
`prop:box-pair`, and let the data at the real centre `Z`, formed with `V`, `B'_r`, `F` and
`(g_jB_{j,r})_j`, be regular with the constant `2a` at every stage (`IsRegularCentre`; `a = a_⋆` in
the Core, by `lem:label-data-real`(i)).  Put `b_m = K_⋄^{N+1-m}(1 + C₂₄M⁷)r_⋄` and suppose
`b_0 ≤ c_⋄`.  Then at every point of `𝒫` (`IsNearRealFields`) the objects of `def:label-data` are
defined, and for every `m ≤ N` the stage `m` is a move of the stage `m` of the centre with the bound
`b_m`.  They are holomorphic on `𝒫` by `Label.IsSmallOld.IsLabelDataDefined.analyticAt`. -/
theorem HasSupportMovedMinimiser.exists_labelData_complex (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc Cgm c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cgm ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ → ∀ t : RetainedGauge.TransportRule,
      𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X) (ε rc : ℝ), 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₀ → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (F : ComplexData N C.toScales)
        (Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ),
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, Br i b ∈ G.lie ∧ ‖Br i b‖ ≤ c₀) →
      ∀ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
      Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br F →
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c₀) →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
      ∀ Vn B A, hX.IsNearRealFields hL V Br Z.coord rc Vn B A →
        hX.IsLabelDataDefined hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B F) A ∧
        ∀ m ≤ P.depth, hX.IsMovedStage hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B F) A
          Kd.B₆ Cgm m (Kc ^ (P.depth + 1 - m) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)) := by
  obtain ⟨c₁, hc₁, hlast⟩ := hbox.exists_isMoveOn_lastStageData hC₂₄
  obtain ⟨Kc, Cgm, c₂, hKc, hCgm, hc₂, hrec⟩ := hS.exists_isMovedStage
  replace hrec := @hrec eMc hMc
  refine ⟨max 32 Kc, Cgm, min (min c₁ c₁₄) c₂, hKc.trans (le_max_right _ _), hCgm,
    by positivity, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, hrec⟩ := hrec a ha (ha₀.trans (min_le_right _ _))
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 hsm V hV R F Br hBr Z hZdata hZ hZc hb₀
    Vn B A hnear
  simp only [le_min_iff] at hsm
  have hset : 𝔫.MinimiserSetting K hr hG eMc := by
    refine ⟨h𝔫, hK, ?_, hM₂⟩
    rw [h𝔫.L_eq]
    refine le_trans ?_ hMc
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (h𝔫.L_eq ▸ C.L_pos)
  set K₁ := max 32 Kc
  set x := (1 + C₂₄ * (C.M : ℝ) ^ 7) * rc with hx
  have hrx : rc ≤ x := le_mul_of_one_le_left hrc.le (le_add_of_nonneg_right (by positivity))
  have hx₀ : 0 < x := hrc.trans_le hrx
  have h32 : 32 ≤ K₁ := le_max_left _ _
  have hK₁ : 0 < K₁ := by linarith
  have hKK : Kc ≤ K₁ := le_max_right _ _
  have hKc₀ : 0 ≤ Kc := by linarith
  have hy : 0 < K₁ * x := by positivity
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hlastW : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
      (Z.data.toComplex i) (K₁ * x)
        (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B F i) := by
    intro i hi
    rw [hZdata]
    refine (hlast C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 hsm.1.2 hsm.1.1 V hV R Vn
      hnear.isMoveOn B Br F (fun i hi b hb ↦ ⟨G.lie_subset_lieC (hBr i hi b hb).1,
        (hBr i hi b hb).2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩) hnear.box i hi).mono
          subset_rfl ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h32 hx₀.le
  obtain ⟨hdef, hmove⟩ := hrec hset hZ (fun m hm ↦ (hZc m hm).trans (min_le_right _ _)) hy
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hKc₀ hKK _) hy.le).trans
      (by rwa [← mul_assoc, ← pow_succ]))
    hlastW hnear.coord_mem fun m hm ↦ (hnear.norm_coord_sub_le m hm).trans
      (hrx.trans (le_mul_of_one_le_left hx₀.le (by linarith)))
  refine ⟨hdef, fun m hm ↦ (hmove m hm).mono Kd.B₆_nonneg (by linarith) ?_⟩
  rw [show P.depth + 1 - m = P.depth - m + 1 by omega, pow_succ, mul_assoc (K₁ ^ _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hKc₀ hKK _) hy.le

end Statement

end CoreLean.WilsonLoop
