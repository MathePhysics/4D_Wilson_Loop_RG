module

public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.ComplexMove
public import CoreLean.WilsonLoop.Lattice.ForestGaugeMoveGauge

/-!
# The background `V^r_Λ[𝐔]` of the box at a pair is near `V^r_Λ` — `prop:box-pair`(i)

For a configuration `𝐔` near a gauge field `U`, with `M^n(𝐔) = e^{iB'} V` on the bonds of `T^{(n)}`
in `X` with no end in `Λ_X`, `V = M^n(U)` and `‖B'‖_∞ ≤ ε`, `prop:box-pair`(i) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the background `V^r_Λ[𝐔]` of `def:box-pair`(i)
is within `C₂₄ M⁷ ε` of `V^r_Λ`, and of `1` on the bonds in `Λ_X`.

The proof is the Core's: before the gauge transformation the two fields differ by the factors
`e^{iB(B')} e^{-iB(0)}` of `prop:free-data`(iii), of the size `M⁶ ε`, and the transformations into
the gauge of the tree `G_r` are products along paths of at most `400 M` bonds.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxPairBackgroundAt`: `V^r_Λ[𝐔]` for a component of a label.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.isMoveOn_boxPairBackground`: on the bonds in `X` the
  background at the pair is `e^{iB_r} V^r_Λ`, with `B_r` small and with values in `𝔤^c`.
* `MinimiserConstants.IsBoxGeneralConstants.exists_isMoveOn_boxPairBackgroundAt`: the same
  for a component of a label, with `B_r` of the size `M⁷ ε`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxGeneralConstants.exists_boxPairBackground_near`:
  **`prop:box-pair`(i)**.

## References

* Core, `prop:box-pair`(i), `def:box-pair`(i), `prop:free-data`(iii), `def:box-background`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ}
  {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)}
  {z : BoxPairCentre C n G}

/-- **`V^r_Λ[𝐔]` is a small move of `V^r_Λ`** (Core, the proof of `prop:box-pair`(i)): let `W =
e^{iB'}V` on the bonds of `T^{(n)}` in `Z` with no end in `Λ`, with values of `B'` in `𝔤^c`, and let
`a` be at least `‖B'‖_∞` and `4β`, for the bound `β` of the function `B(B')` of
`prop:free-data`(iii), with `512 (800 M + 1) a ≤ 1`. Then the background at `W` is `e^{iB_r}V^r_Λ`
on the bonds in `Z`, with values of `B_r` in `𝔤^c` and `‖B_r‖ ≤ 2 (800 M + 1) a`. -/
theorem isMoveOn_boxPairBackground (hR : C.IsFreeDataRegion n hn Z Λ)
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound Bf)
    (hO : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s z.outer) {W : Config N (C.cellNum n)} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hεr : ε ≤ z.outerRadius)
    (hW : G.IsMoveOn (C.outerBonds n hn Z Λ) z.outer.toConfig ε W)
    {a : ℝ} (hεa : ε ≤ a) (ha₂ : 4 * z.outerBound ≤ a)
    (ha : 512 * (2 * ((400 * C.M : ℕ) : ℝ) + 1) * a ≤ 1) :
    G.IsMoveOn (C.bondsWithin n hn Z) (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig
      (2 * (2 * ((400 * C.M : ℕ) : ℝ) + 1) * a) (P.boxPairBackground 𝔱 n hn Z Λ s h z W) := by
  obtain ⟨B', hB'ε, hW⟩ := hW.exists_form P.hG hε₀
  have hB' := hB'ε.trans hεr
  have ha₁ := hB'ε.trans hεa
  have hε : 0 ≤ z.outerRadius := hε₀.trans hεr
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans ha₁
  have ha₅ : 512 * a ≤ 1 := by
    have : 0 ≤ ((400 * C.M : ℕ) : ℝ) * a := by positivity
    linarith
  have hfam := isFreeDataFamily_freeDataFamily hf
  set Bf := P.freeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound with hBf
  obtain ⟨x₀, ℓv, hℓ, hℓ100, hbox⟩ := hR.exists_pointsIn_eq_box_le
  set F := gaugeTreeForestOfEqBox h hℓ hbox
  have hD : ∀ x ∈ ((C.cells n hn).pointsIn Λ : Set (C.cells n hn).Idx), F.height x < 400 * C.M :=
    fun x hx ↦ (gaugeTreeForestOfEqBox_height_lt h hℓ hbox hℓ100 hx).trans_eq (by ring)
  -- the field at the centre before the gauge transformation
  have hv : GField.vary (C.outerBonds n hn Z Λ) (fun _ ↦ (⟨0, G.zero_mem_lie⟩ : G.lie)) 1 z.outer =
      z.outer := vary_const_zero _ _
  obtain ⟨B₀, hB₀, -, hY⟩ := exists_boxPairField_eq (z := z) hf
    (B' := fun _ ↦ (⟨0, G.zero_mem_lie⟩ : G.lie)) (fun _ ↦ by simpa using hε)
      (boxPairRows_vary fun _ ↦ by simpa using Real.log_pos one_lt_two)
  rw [hv] at hY
  set Y := GField.vary _ B₀ 1 z.outer with hYdef
  have hbg : (F.transform Y • Y).toConfig = (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig := by
    rw [← boxPairBackground_outer hR hf hε hO, boxPairBackground, hY, GField.toConfig_smul]
    exact (congrArg (· • Y.toConfig) ((forestGauge_eq F Y.toConfig).trans
      (F.transform_map G.carrier.subtype Y))).symm
  -- the quotient of the two fields on the bonds with an end in `Λ`
  have hBn (B : C.outerBonds n hn Z Λ → lieCSubmodule P.hG) (hB : ‖B‖ ≤ z.outerRadius) (c) :
      ‖(Bf B c : Mat)‖ ≤ z.outerBound := (norm_le_pi_norm (Bf B) c).trans (hfam.norm_le B hB)
  have hB₀n (c) : ‖(B₀ c : Mat)‖ ≤ z.outerBound := by
    rw [hB₀ c]
    exact hBn _ ((pi_norm_le_iff_of_nonneg hε).2 fun _ ↦ by simpa using hε) c
  have hq (c : C.bondsMeeting n hn Λ) : ∃ X ∈ G.lieC, ‖X‖ ≤ a ∧ expU (Complex.I • X) =
      expU (Complex.I • (Bf B' c : Mat)) * (expU (Complex.I • (B₀ c : Mat)))⁻¹ := by
    have hβ : 0 ≤ z.outerBound := (norm_nonneg _).trans (hB₀n c)
    obtain ⟨X, hX, hXe, hXn⟩ := exists_exp_prod_lieC P.hG [(Bf B' c : Mat), -(B₀ c : Mat)] hβ
      (by simpa using ⟨hBn B' hB' c, hB₀n c⟩)
      (by simpa using ⟨(Bf B' c).2, (G.lieCSubmodule P.hG).neg_mem (lie_subset_lieC (B₀ c).2)⟩)
      (by norm_num; linarith)
    refine ⟨X, hX, hXn.trans (by norm_num; linarith), hXe.trans ?_⟩
    simp [expU_inv]
  choose Xq hXq hXqn hXqe using hq
  -- the form of the quotient
  set X : Form1 N (C.cellNum n) := fun μ x ↦
    if hb : (μ, x) ∈ C.bondsMeeting n hn Λ then Xq ⟨(μ, x), hb⟩
    else if hb' : (μ, x) ∈ C.outerBonds n hn Z Λ then (B' ⟨(μ, x), hb'⟩ : Mat) else 0 with hXdef
  have hXC : ∀ μ x, X μ x ∈ G.lieC := fun μ x ↦ by
    rw [hXdef]
    dsimp only
    split_ifs with h₁ h₂
    exacts [hXq _, (B' _).2, (G.lieCSubmodule P.hG).zero_mem]
  have hXn : ∀ μ x, ‖X μ x‖ ≤ a := fun μ x ↦ by
    rw [hXdef]
    dsimp only
    split_ifs with h₁ h₂
    exacts [hXqn _, (norm_le_pi_norm B' _).trans ha₁, norm_zero.trans_le ha₀]
  have hrows : P.boxPairRows n hn Z Λ z W = B' := boxPairRows_of_eq_expU (fun c ↦
    ((norm_le_pi_norm B' c).trans ha₁).trans_lt (by linarith [Real.log_two_gt_d9])) hW
  have hfield : ∀ b ∈ C.bondsWithin n hn Z,
      P.boxPairField 𝔱 n hn Z Λ s z W b.1 b.2 = moveC Y.toConfig X b.1 b.2 := by
    rintro ⟨μ, x⟩ hb
    rw [moveC, hXdef]
    dsimp only
    by_cases h₁ : (μ, x) ∈ C.bondsMeeting n hn Λ
    · have hYb : Y.toConfig μ x = expU (Complex.I • (B₀ ⟨(μ, x), h₁⟩ : Mat)) * z.outer μ x := by
        rw [GField.toConfig, hYdef, GField.vary_of_mem _ _ _ h₁]
        refine Units.ext ?_
        simp
      rw [boxPairField, dite_eq_left h₁, dite_eq_left h₁, hrows, hXqe, hYb, mul_assoc,
        inv_mul_cancel_left]
    · have h₂ : (μ, x) ∈ C.outerBonds n hn Z Λ := mem_sdiff.2 ⟨hb, h₁⟩
      rw [boxPairField, dite_eq_right h₁, dite_eq_right h₁, dite_eq_left h₂, hW ⟨(μ, x), h₂⟩,
        GField.toConfig_apply, GField.toConfig_apply, hYdef, GField.vary_of_notMem _ _ _ h₁]
  obtain ⟨Br, hBrC, hBrn, -, hBr⟩ := F.exists_moveC_eq_transform_smul_moveC P.hG Y hD hXC hXn ha
  refine fun b hb ↦ ⟨Br b.1 b.2, hBrC _ _, hBrn _ _, ?_⟩
  have htr : F.transform (P.boxPairField 𝔱 n hn Z Λ s z W) = F.transform (moveC Y.toConfig X) :=
    F.transform_congr fun b hb ↦ hfield b (hR.bondsMeeting_subset_bondsWithin
      (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb))
  have e : P.boxPairBackground 𝔱 n hn Z Λ s h z W b.1 b.2 =
      (F.transform (moveC Y.toConfig X) • moveC Y.toConfig X) b.1 b.2 :=
    (congrArg (fun u ↦ (u • P.boxPairField 𝔱 n hn Z Λ s z W) b.1 b.2)
      ((forestGauge_eq F _).trans htr)).trans <| by
        rw [GaugeTransform.smul_apply, GaugeTransform.smul_apply, hfield b hb]
  rw [e, hBr, hbg]
  rfl

end CubeTestParams

/-- **The background `V^r_Λ[𝐔]` of the box at a pair for a component `X`** (Core,
`def:box-pair`(i)): `CubeTestParams.boxPairBackground` for the regions `X ⊃ Λ_X` and the signed
permutation `R`. -/
abbrev Label.boxPairBackgroundAt {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (z : BoxPairCentre C n G) (W : Config N (C.cellNum n)) : Config N (C.cellNum n) :=
  𝔫.cubeTest.boxPairBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput}

/-- **`V^r_Λ[𝐔]` is a small move of `V^r_Λ`, for a component of a label** (Core, the proof of
`prop:box-pair`(i)): let `c₉`, `B₈` be numbers of `prop:free-data` and `c₁₀`, `C₁₄` numbers of
`prop:box-general`(i).  There are `0 < c₁₀' ≤ c₁₀` and `D ≥ 1` such that for a small and old
component `X` of a label, `ε > 0` with `eq:box-general-smallness` at `c₁₀'` and `512 D M⁷ ε ≤ 1`, a
gauge field `V` whose plaquettes in `X` are at most `ε`, and a configuration `W` which is `e^{iB'}V`
on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, with values of `B'` in `𝔤^c` and
`‖B'‖_∞ ≤ ε`, the background at `V` is `V^r_Λ`, and at `W` it is `e^{iB_r}V^r_Λ` on the bonds in
`X`, with values of `B_r` in `𝔤^c` and `‖B_r‖ ≤ D M⁷ ε`.

The number `c₁₀'` is `min(c₁₀, c₉/(10 B₈))`: the box takes the rows `B(B')` of `prop:free-data` on
the polydisc of radius `2ε`, so that the smallness conditions of `prop:free-data`, which bound
`M^{16} ε` and `M⁵ R_n ε`, are needed at `2ε`. -/
theorem MinimiserConstants.IsBoxGeneralConstants.exists_isMoveOn_boxPairBackgroundAt {eMc : ℕ}
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c₁₀' D : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 1 ≤ D ∧
      ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
      eMc ≤ C.eM₂ → ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      512 * (D * (C.M : ℝ) ^ 7 * ε) ≤ 1 → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (ρ B₆ : ℝ)
        (W : Config N (C.cellNum n)), G.IsMoveOn (C.outerBonds n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W →
      ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) V.toConfig =
        (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (LatticeSymm.ofSignedPerm R) V).toConfig ∧
      G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (LatticeSymm.ofSignedPerm R) V).toConfig (D * (C.M : ℝ) ^ 7 * ε)
        (ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) W) := by
  have hB₈ := hc.one_le
  have hc₉ := hc.pos
  have hc₁₀ := hb.pos
  refine ⟨min c₁₀ (c₉ / (10 * B₈)), 12816 * B₈, by positivity, min_le_left _ _, by linarith, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 hsm V hV R ρ B₆ W hW
  have h₁ : min c₁₀ (c₉ / (10 * B₈)) ≤ c₁₀ := min_le_left _ _
  have h₂ : min c₁₀ (c₉ / (10 * B₈)) * (10 * B₈) ≤ c₉ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hprop := hb.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hV
  have hfree := (hc.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _
    hX.isFreeDataRegion V V (2 * ε) (GField.self_mem_extensions _ V) (hV.mono (by linarith))
    (by nlinarith) (by nlinarith)).holomorphic
  rw [← h𝔫.cubeTest_eq] at hprop hfree
  -- the numbers
  set a := 4 * (B₈ * (C.M : ℝ) ^ 6 * (2 * ε)) with ha
  have h6 : 1 ≤ B₈ * (C.M : ℝ) ^ 6 := one_le_mul_of_one_le_of_one_le hB₈ (one_le_pow₀ hM)
  have hεa : ε ≤ a := by nlinarith
  have ha₇ : 2 * (2 * ((400 * C.M : ℕ) : ℝ) + 1) * a ≤ 12816 * B₈ * (C.M : ℝ) ^ 7 * ε := by
    have e : 12816 * B₈ * (C.M : ℝ) ^ 7 * ε = 1602 * C.M * a := by rw [ha]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (hε.le.trans hεa)
    push_cast
    linarith
  have key := CubeTestParams.isMoveOn_boxPairBackground
    (z := ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) (h := LatticeSymm.ofSignedPerm R)
    hX.isFreeDataRegion hfree hprop.orbit hε.le (by change ε ≤ 2 * ε; linarith) hW hεa le_rfl
    (by linarith)
  exact ⟨CubeTestParams.boxPairBackground_outer hX.isFreeDataRegion hfree
    (by change 0 ≤ 2 * ε; linarith) hprop.orbit, key.mono subset_rfl ha₇⟩

/-- **`prop:box-pair`(i)** (Core): let `c₉`, `B₈` be numbers of `prop:free-data` and `c₁₀`, `C₁₄`
numbers of `prop:box-general`(i). There are `0 < c₁₀' ≤ c₁₀`, `c₁₄ > 0` and `C₂₄ ≥ 1` such that for
a small and old component `X` of a label, `ε > 0` with `eq:box-general-smallness` at `c₁₀'` and `C₂₄
M⁷ ε ≤ c₁₄`, a gauge field `V` whose plaquettes in `X` are at most `ε`, and a configuration `W` (the
Core's `M^n(𝐔)`) which is `e^{iB'}V` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, with
values of `B'` in `𝔤^c` and `‖B'‖_∞ ≤ ε` (`GaugeGroup.IsMoveOn`), the background `V^r_Λ[𝐔]`
satisfies

  `‖V^r_Λ[𝐔](b) V^r_Λ[U](b)⁻¹ - 1‖ ≤ C₂₄ M⁷ ε` on the bonds in `X`, and
  `‖V^r_Λ[𝐔](b) - 1‖ ≤ C₂₄ M⁷ ε` on those in `Λ_X`.

The radii and the bound of the background fields, which `Label.boxPairCentreAt` has as arguments,
play no part in `V^r_Λ[𝐔]`. The Core asks `eq:box-general-smallness` with `c₁₀`; the smaller `c₁₀' =
min(c₁₀, c₉/(10 B₈))` is needed since the smallness conditions of `prop:free-data` are used at `2ε`,
the radius of the polydisc of the rows `B(B')`, and `c₁₄` bounds `M⁷ ε` only. It depends on `L` and
`G` only. -/
theorem MinimiserConstants.IsBoxGeneralConstants.exists_boxPairBackground_near {eMc : ℕ}
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧
      ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
      eMc ≤ C.eM₂ → ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (ρ B₆ : ℝ)
        (W : Config N (C.cellNum n)), G.IsMoveOn (C.outerBonds n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W →
      (∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
        ‖((ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
              (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) W b.1 b.2 *
            (ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
              (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) V.toConfig b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤
          C₂₄ * (C.M : ℝ) ^ 7 * ε) ∧
      ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X),
        ‖(ℓ.boxPairBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) W b.1 b.2 : Mat) - 1‖ ≤
          C₂₄ * (C.M : ℝ) ^ 7 * ε := by
  have hc₁₀ := hb.pos
  obtain ⟨c, D, hc₀, hcle, hD, H⟩ := hb.exists_isMoveOn_boxPairBackgroundAt hc
  set C₀ := max C₁₄ 0 with hC₀
  have hC₀' : 0 ≤ C₀ := le_max_right _ _
  refine ⟨c, 1 / 512, 2 * D + C₀, hc₀, hcle, by norm_num, by linarith, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 hsm V hV R ρ B₆ W hW
  have h7 : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have h₂₄ : 2 * (D * (C.M : ℝ) ^ 7 * ε) + C₀ * ((C.M : ℝ) ^ 7 * ε) =
    (2 * D + C₀) * (C.M : ℝ) ^ 7 * ε := by ring
  have h₀ : 0 ≤ C₀ * ((C.M : ℝ) ^ 7 * ε) := mul_nonneg hC₀' h7
  have hD7 : 0 ≤ D * (C.M : ℝ) ^ 7 * ε := by positivity
  have hsm' : 512 * (D * (C.M : ℝ) ^ 7 * ε) ≤ 1 := by linarith
  have hprop := hb.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hV
  rw [← h𝔫.cubeTest_eq] at hprop
  obtain ⟨hV₀, hBr⟩ := H C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 hsm' V hV R ρ B₆ W hW
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hV₀]
    exact (hBr.norm_mul_inv_sub_one_le (by linarith) hb).trans (by linarith)
  · refine (hBr.norm_sub_one_le (by linarith)
      (Scales.bondsWithin_mono hX.isFreeDataRegion.subset hb) (G.unitary _ (Subtype.prop _))).trans
      ((add_le_add_right (hprop.norm_sub_one_le R.perm (fun μ ↦ decide (R.sign μ = 1)) b hb)
        _).trans ?_)
    have : C₁₄ * ((C.M : ℝ) ^ 7 * ε) ≤ C₀ * ((C.M : ℝ) ^ 7 * ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h7
    linarith

end CoreLean.WilsonLoop
