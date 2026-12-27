module

public import CoreLean.WilsonLoop.Core.BoxPairReferenceMove

/-!
# The data of the label at a complex pair, at the last stage

The case `m = N` of `lem:label-data-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): at `M^n(𝐔) = e^{i𝔠}V` and `B'` near a real field
`B'_r`, the data `𝖵^{(N)}_X[𝐔]` are a move `e^{iB̂_N}𝖵^{(N)}_{X,r}` of the data at the centre.
`B̂_N` is a value of `𝔠` or zero on the bonds off the box, by `lem:chain-transport`(iii); it is zero
on the bonds with an end in `W_h^{∼1}`, where the data are `F`; and on `𝐁_0` it is the logarithm of
`e^{iB'}V_0[𝐔](e^{iB'_r}V_0[U])⁻¹`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageDataAt`: the data `𝖵^{(N)}_X[𝐔]` at averages near a
  real outer field, with the reference field of the box at the pair.

## Main statements

* `CoreLean.GaugeGroup.exists_isMoveOn_expU_mul`: `e^{iB'}W` is a move of `e^{iB}V` if `W` is one
  of `V` and `B'` is near `B`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isMoveOn_lastStageData`: the data of the last stage move
  with the parts they are made of.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxPairConstants.exists_isMoveOn_lastStageData`: the
  case `m = N`, with the bound `32(1 + C₂₄M⁷)r_⋄`.

## References

* Core, `lem:label-data-complex` (its proof, the case `m = N`), `def:label-data`(i),
  `prop:box-pair`(iv), `lem:chain-transport`(iii), `lem:logarithm`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The move of a product `e^{iB}V`** (Core, `lem:product`, `lem:logarithm`): there is `c > 0`,
depending on `G` only, such that for `W = e^{iY}V` with `‖Y‖ ≤ ε`, for `‖B‖ ≤ c`, `‖B' - B‖ ≤ δ`,
with `Y`, `B` and `B'` in `𝔤^c`, and `ε + δ ≤ c`, the field `e^{iB'}W` is a move of `e^{iB}V` by at
most `16(ε + δ)`. -/
theorem _root_.CoreLean.GaugeGroup.exists_isMoveOn_expU_mul (G : GaugeGroup N)
    [CompactSpace G.carrier] :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} {T : Finset (Fin 4 × Site m)} {V W : Config N m}
      {B B' : Fin 4 × Site m → Mat} {ε δ : ℝ}, 0 ≤ ε → 0 ≤ δ → ε + δ ≤ c →
      (∀ b ∈ T, B b ∈ G.lieC ∧ ‖B b‖ ≤ c) → (∀ b ∈ T, B' b ∈ G.lieC ∧ ‖B' b - B b‖ ≤ δ) →
      G.IsMoveOn T V ε W →
      G.IsMoveOn T (fun μ x ↦ expU (Complex.I • B (μ, x)) * V μ x) (16 * (ε + δ))
        fun μ x ↦ expU (Complex.I • B' (μ, x)) * W μ x := by
  obtain ⟨r₀, hr₀, -, H⟩ := G.exists_isMoveOn_of_mem_sup
  refine ⟨min (1 / 4) (r₀ / 8), by positivity, ?_⟩
  intro m T V W B B' ε δ hε hδ hεδ hB hB' hW
  obtain ⟨hc₁, hc₂⟩ := le_min_iff.1 hεδ
  have h1 : ‖(1 : Mat)‖ ≤ 1 := norm_one_mat_le
  have hexp {A : Mat} (hA : ‖A‖ ≤ 1 / 2) : ‖NormedSpace.exp (Complex.I • A)‖ ≤ 2 := by
    have h := norm_expU_I_smul_sub_one_le_two_mul (hA.trans (by norm_num))
    rw [expU_val] at h
    calc ‖NormedSpace.exp (Complex.I • A)‖ ≤ ‖NormedSpace.exp (Complex.I • A) - 1‖ + ‖(1 : Mat)‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ 2 := by linarith
  -- the quotient is `e^{iB'}e^{iY}e^{-iB}`
  have key (b) (hb : b ∈ T) : ∃ Y ∈ G.lieC, ‖Y‖ ≤ ε ∧
      expU (Complex.I • B' b) * W b.1 b.2 * (expU (Complex.I • B b) * V b.1 b.2)⁻¹ =
        expU (Complex.I • B' b) * expU (Complex.I • Y) * expU (Complex.I • -B b) := by
    obtain ⟨Y, hY, hYε, hYW⟩ := hW b hb
    refine ⟨Y, hY, hYε, ?_⟩
    rw [hYW, smul_neg, ← expU_inv]
    group
  have hmem {A : Mat} (hA : A ∈ G.lieC) : expU (Complex.I • A) ∈ G.complexified :=
    Subgroup.subset_closure ⟨A, hA, rfl⟩
  have := H (T := T) (V := fun μ x ↦ expU (Complex.I • B (μ, x)) * V μ x)
    (W := fun μ x ↦ expU (Complex.I • B' (μ, x)) * W μ x) (ϑ := 8 * (ε + δ)) (by positivity)
    (by linarith) (fun b hb ↦ ?_) fun b hb ↦ ?_
  · exact this.mono subset_rfl (by linarith)
  · obtain ⟨Y, hY, -, e⟩ := key b hb
    exact e ▸ Subgroup.mem_sup_left (mul_mem (mul_mem (hmem (hB' b hb).1) (hmem hY))
      (hmem (AverageHolo.lieC_neg (hB b hb).1)))
  · obtain ⟨Y, -, hYε, e⟩ := key b hb
    obtain ⟨-, hBc⟩ := hB b hb
    obtain ⟨-, hBδ⟩ := hB' b hb
    replace hBc : ‖B b‖ ≤ 1 / 4 := hBc.trans (min_le_left _ _)
    have hB'c : ‖B' b‖ ≤ 1 / 2 := by
      have := norm_le_norm_sub_add (B' b) (B b)
      linarith
    have hY1 := norm_expU_I_smul_sub_one_le_two_mul (hYε.trans (by linarith : ε ≤ 1))
    have hI (A : Mat) : ‖Complex.I • A‖ = ‖A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have hdiff := norm_exp_sub_exp_le h1 (a := Complex.I • B' b) (b := Complex.I • B b)
      (ρ := 1 / 2) ((hI _).trans_le hB'c) ((hI _).trans_le (hBc.trans (by norm_num)))
    rw [← smul_sub, hI] at hdiff
    have he : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hn₁ := hexp hB'c
    have hn₂ := hexp (A := -B b) (by rw [norm_neg]; linarith)
    have hinv : NormedSpace.exp (Complex.I • B b) * NormedSpace.exp (Complex.I • -B b) = 1 := by
      rw [← expU_val, ← expU_val, ← Units.val_mul, smul_neg, ← expU_inv, mul_inv_cancel,
        Units.val_one]
    refine (congrArg (fun u : GLN ↦ ‖(u : Mat) - 1‖) e).trans_le ?_
    rw [expU_val] at hY1
    simp only [Units.val_mul, expU_val]
    have split : NormedSpace.exp (Complex.I • B' b) * NormedSpace.exp (Complex.I • Y) *
        NormedSpace.exp (Complex.I • -B b) - 1 =
        NormedSpace.exp (Complex.I • B' b) * (NormedSpace.exp (Complex.I • Y) - 1) *
          NormedSpace.exp (Complex.I • -B b) +
        (NormedSpace.exp (Complex.I • B' b) - NormedSpace.exp (Complex.I • B b)) *
          NormedSpace.exp (Complex.I • -B b) := by
      rw [sub_mul (NormedSpace.exp (Complex.I • B' b)), hinv]
      noncomm_ring
    rw [split]
    have h₁ : ‖NormedSpace.exp (Complex.I • B' b) * (NormedSpace.exp (Complex.I • Y) - 1) *
        NormedSpace.exp (Complex.I • -B b)‖ ≤ 2 * (2 * ε) * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hn₁
        (hY1.trans (by linarith)) (norm_nonneg _) zero_le_two)) hn₂ (norm_nonneg _)
          (by positivity))
    have h₂ : ‖(NormedSpace.exp (Complex.I • B' b) - NormedSpace.exp (Complex.I • B b)) *
        NormedSpace.exp (Complex.I • -B b)‖ ≤ 2 * δ * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul (hdiff.trans (mul_le_mul he hBδ (norm_nonneg _)
        zero_le_two)) hn₂ (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans (by linarith)

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **What the data of the last stage read at a bond** (Core, `def:label-data`(i)): a datum which
does not depend on `M^n(𝐔)`, `V_0[𝐔]` and `B'`; on `𝐁_0` the value of `e^{iB'}V_0[𝐔]`; or the
value of `M^n(𝐔)` at one bond of `T^{(n)}` in `X` with no end in `Λ_X`. -/
theorem Label.IsSmallOld.lastStageData_apply_cases {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (F : ComplexData N C.toScales) {i : ℕ} (hi : i ≤ C.k)
    (b : Fin 4 × Site (C.cellNum i)) :
    (∃ v : GLN, ∀ Vn V₀ B, hX.lastStageData hL 𝔫 Vn V₀ B F i b.1 b.2 = v) ∨
      (b ∈ hX.boxBonds hL i hi ∧ ∀ Vn V₀ B, hX.lastStageData hL 𝔫 Vn V₀ B F i b.1 b.2 =
        expU (Complex.I • B i b) * V₀ i b.1 b.2) ∨
      ∃ b' ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
        ∀ Vn V₀ B, hX.lastStageData hL 𝔫 Vn V₀ B F i b.1 b.2 = Vn b'.1 b'.2 := by
  unfold lastStageData
  by_cases hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi
  swap
  · exact .inl ⟨_, fun Vn V₀ B ↦ ComplexData.piecewise_apply_of_notMem hi hb⟩
  simp only [ComplexData.piecewise_apply_of_mem hi hb]
  by_cases hB₀ : b ∈ hX.boxBonds hL i hi
  · exact .inr (.inl ⟨hB₀, fun Vn V₀ B ↦ ComplexData.piecewise_apply_of_mem hi hB₀⟩)
  simp only [ComplexData.piecewise_apply_of_notMem hi hB₀]
  by_cases hW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · exact .inl ⟨_, fun Vn V₀ B ↦ ComplexData.piecewise_apply_of_mem hi hW⟩
  obtain h | ⟨b', hb', h⟩ := hX.complexStraightData_eq_one_or_of_mem_stageDataBonds hL 𝔫 hb hB₀ hW
  · exact .inl ⟨1, fun Vn V₀ B ↦ (ComplexData.piecewise_apply_of_notMem hi hW).trans (h Vn)⟩
  · exact .inr (.inr ⟨b', hb', fun Vn V₀ B ↦
      (ComplexData.piecewise_apply_of_notMem hi hW).trans (h Vn)⟩)

/-- **The data of the last stage move with their parts** (Core, `def:label-data`(i), the proof of
`lem:label-data-complex`): if `M^n(𝐔)` is a move of `V_n` by at most `η` on the bonds of `T^{(n)}`
in `X` with no end in `Λ_X`, and `e^{iB'}V_0'` one of `e^{iB}V_0` on `𝐁_0`, then `𝖵^{(N)}_X` formed
with `M^n(𝐔)`, `V_0'` and `B'` is a move by at most `η` of that formed with `V_n`, `V_0` and `B`, on
the bonds of the layers of `𝒮^X_N`. -/
theorem Label.IsSmallOld.isMoveOn_lastStageData {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (hG : G.LieInput) {Vn Vn' : Config N (C.cellNum n)}
    {V₀ V₀' : ComplexData N C.toScales} {B B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    (F : ComplexData N C.toScales) {η : ℝ} (hη : 0 ≤ η)
    (hVn : G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X)) Vn η Vn')
    (hB : ∀ i (hi : i ≤ C.k), G.IsMoveOn (hX.boxBonds hL i hi)
      (fun μ y ↦ expU (Complex.I • B i (μ, y)) * V₀ i μ y) η
        fun μ y ↦ expU (Complex.I • B' i (μ, y)) * V₀' i μ y) (i : ℕ) (hi : i ≤ C.k) :
    G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
      (hX.lastStageData hL 𝔫 Vn V₀ B F i) η (hX.lastStageData hL 𝔫 Vn' V₀' B' F i) := by
  intro b _
  have hself {u v : GLN} (h : v = u) :
      ∃ A ∈ G.lieC, ‖A‖ ≤ η ∧ v = expU (Complex.I • A) * u :=
    ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hη, by simp [h]⟩
  obtain ⟨v, h⟩ | ⟨hb, h⟩ | ⟨b', hb', h⟩ := hX.lastStageData_apply_cases hL 𝔫 F hi b
  · exact hself ((h _ _ _).trans (h _ _ _).symm)
  · rw [h, h]
    exact hB i hi b hb
  · rw [h, h]
    exact hVn b' hb'

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
  {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

/-- **The data `𝖵^{(N)}_X[𝐔]` of the last stage at the averages `Vn = M^n(𝐔)` near a real outer
field `V`** (Core, `def:label-data`(i) with `prop:box-pair`): those of
`Label.IsSmallOld.lastStageData` with the reference field `V_0[𝐔]` of the box at the pair. The
centre of the box is taken at `V` and `ε` (`Label.boxPairCentreAt`), for the numbers `c₉`, `B₈` of
`prop:free-data` and the radius and the bound given by `K` and `Kd`. At the real centre `Vn = V`. -/
def Label.IsSmallOld.lastStageDataAt {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    (c₉ B₈ ε : ℝ) (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n))
    (Vn : Config N (C.cellNum n)) (B : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
    (F : ComplexData N C.toScales) : ComplexData N C.toScales :=
  hX.lastStageData hL 𝔫 Vn (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
    (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) Vn) B F

/-- The data of the last stage near `V` in terms of `Label.IsSmallOld.lastStageData`
(Core, `def:label-data`(i)). -/
theorem Label.IsSmallOld.lastStageDataAt_eq {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (c₉ B₈ ε : ℝ) (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n))
    (Vn : Config N (C.cellNum n)) (B : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
    (F : ComplexData N C.toScales) :
    hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B F =
      hX.lastStageData hL 𝔫 Vn (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) Vn) B F :=
  rfl

/-- **The case `m = N` of `lem:label-data-complex`** (Core): there is `c > 0`, depending on `G` and
`L` only, with the following property.  In the setting of `prop:box-pair` at `ε`, with
`C₂₄M⁷ε ≤ c`, let `M^n(𝐔) = e^{i𝔠}V` with `‖𝔠‖_∞ ≤ r_⋄ ≤ ε`, and let `B'` and `B'_r` have values in
`𝔤^c` on `𝐁_0`, with `‖B'_r‖_∞ ≤ c` and `‖B' - B'_r‖_∞ ≤ r_⋄`.  Then `𝖵^{(N)}_X[𝐔]` formed with `B'`
and `F` is a move of `𝖵^{(N)}_X[U]` formed with `B'_r` and `F` by at most `32(1 + C₂₄M⁷)r_⋄`, on
the bonds of the layers of `𝒮^X_N`. -/
theorem MinimiserConstants.IsBoxPairConstants.exists_isMoveOn_lastStageData
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) (hC₂₄ : 1 ≤ C₂₄) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ → ∀ t : RetainedGauge.TransportRule,
      𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X) (ε rc : ℝ), 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (W : Config N (C.cellNum n)),
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc W →
      ∀ (B Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (F : ComplexData N C.toScales),
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, Br i b ∈ G.lieC ∧ ‖Br i b‖ ≤ c) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B i b ∈ G.lieC ∧ ‖B i b - Br i b‖ ≤ rc) →
      ∀ (i : ℕ) (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br F i)
        (32 * (1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)
        (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V W B F i) := by
  obtain ⟨c₁, hc₁, H₁⟩ := hbox.exists_isMoveOn_boxPairReferenceAt (zero_le_one.trans hC₂₄)
  obtain ⟨c₂, hc₂, H₂⟩ := G.exists_isMoveOn_expU_mul
  refine ⟨min c₁ (c₂ / 3), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 h₁₄ hsm V hV R W hW B Br F hBr hB
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.1 hsm
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'))
  have hx : 1 ≤ C₂₄ * (C.M : ℝ) ^ 7 := one_le_mul_of_one_le_of_one_le hC₂₄ hM
  have hxrc : C₂₄ * (C.M : ℝ) ^ 7 * rc ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε :=
    mul_le_mul_of_nonneg_left hrcε (by linarith)
  have hrcx : rc ≤ C₂₄ * (C.M : ℝ) ^ 7 * rc := le_mul_of_one_le_left hrc.le hx
  have hsum : 32 * (1 + C₂₄ * (C.M : ℝ) ^ 7) * rc = 32 * rc + 32 * (C₂₄ * (C.M : ℝ) ^ 7 * rc) := by
    ring
  refine hX.isMoveOn_lastStageData hL 𝔫 hG F (by positivity)
    (hW.mono subset_rfl (by rw [hsum]; linarith)) fun i hi ↦ ?_
  exact (H₂ (by positivity) hrc.le (by linarith)
    (fun b hb ↦ ⟨(hBr i hi b hb).1, (hBr i hi b hb).2.trans ((min_le_right _ _).trans
      (by linarith))⟩) (hB i hi) (H₁ C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 h₁₄ hs₁ V
        hV R W hW i hi)).mono subset_rfl (by rw [hsum]; linarith)

end CoreLean.WilsonLoop
