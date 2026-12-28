module

public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.LinkSource
public import CoreLean.WilsonLoop.Core.SecondPairFrame

/-!
# The bound of the form of the pair of the second configuration in its frame

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`(ii), the last bound: the
form `𝔞''` with `W₂^ṽ = e^{ia₀𝔞''}U'` satisfies
`a(x)‖𝔞''(x)‖ + a(x)²‖(∇_{U'}𝔞'')(x)‖ ≤ C(τ₀ + ς + s₂)` at the sites `x` of `Y₂ ∖ 𝒲₂`, with the
unit `a(x)` of the old sequence.

**The zones.**  On all the bonds `U^ṽ = e^{ia₀θ_♭A}U'`, and `𝔞''` is the form of the product
`e^{ia₀Ad_ṽ𝔶₂}e^{ia₀Ad_ṽ𝐒₀}e^{ia₀θ_♭A}`, so that one argument covers the three zones of the Core:

* where `θ_♭A` vanishes next to `x`, `U' = U^ṽ` and `𝔞''` is the form of the product of the first
  two exponentials;
* in the zone between `9M_c a_h` and `10M_c a_h` from `𝒲₂` the form `θ_♭A` is bounded with its first
  differences by `9 t_Λ a_h/a_n` in the unit `a_h`, and the differences at `U^ṽ` and at `U'` are
  comparable, since `a_h‖θ_♭A‖` is small;
* within `9M_c a_h`, where `θ_♭ = 1` and `U' = 1`, the same bound holds.  The Core refers to (i)
  there, whose bound `C(s_h + ς a_h/a_n)` does not contain `τ₀`; for (ii) this is not necessary.

**What is used of the second link**: that `𝔶₂` is the field of `lem:collar-flow` in the setting of
the second link, and of this the first bound of `eq:flow` only, with the sum `S₂` of the sources
(`LocalisedSetting.IsCollarFlow.unitNorm_le_linkSource`).

## Main statements

* `unitNorm_frameForm_le_of_gauge_eq_expMul`: the norm of the form of a product of three
  exponentials, with a gauge field `V` as the background, if `U^v = e^{ia₀c}V`.
* `IsBoxFrame.unitNorm_scaleForm_le`: the norm of `θA` in a box, with the background
  `U' = e^{ia₀(1 - θ)A}`.
* `Label.AreSmallOld.unitNorm_secondFrameForm_le`: the bound of `𝔞''` by those of `𝔶₂`, `𝐒₀` and
  `A`.
* `Label.AreSmallOld.unitNorm_secondFrameForm_le_of_isCollarFlow`: the bound of the Core.

## References

* Core, `lem:second-pair-frame`(ii) and the part (ii) of its proof, `lem:product`, `eq:flow`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks

variable {N : ℕ}

/-! ### The form of a product with a gauge field as the background -/

section Box

variable [NeZero N] {S : Scales} {G : GaugeGroup N} {U V : Config N S.size}
  {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {y B c A : Form1 N S.size} {a : ℝ}
  {x : Site S.size}

/-- **The norm of the form `𝔞` with `e^{ia₀𝔞} = e^{ia₀Ad_v y}e^{ia₀Ad_v B}e^{ia₀c}`** (Core, the
proof of `lem:second-pair-frame`(ii), by `lem:product`), with the gauge field `V` as the background,
where `U^v = e^{ia₀c}V`: it is at most `6 (N_U(y; x) + N_U(B; x) + N_V(c; x))`, if this sum is
small. -/
theorem unitNorm_frameForm_le_of_gauge_eq_expMul (hV : IsGField G V) (hv : v x ∈ G.carrier)
    (hUV : U.gauge v = expMul (S.spacing 0 : ℂ) c V) (ha : S.spacing 0 ≤ a)
    (hm : unitNorm U y a x + unitNorm U B a x + unitNorm V c a x ≤ 1 / 2048) :
    unitNorm V (frameForm S v y B c) a x ≤
      6 * (unitNorm U y a x + unitNorm U B a x + unitNorm V c a x) := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have ny : 0 ≤ unitNorm U y a x := unitNorm_nonneg ha'.le
  have nB : 0 ≤ unitNorm U B a x := unitNorm_nonneg ha'.le
  have nc : 0 ≤ unitNorm V c a x := unitNorm_nonneg ha'.le
  -- the change of the background from `U^v` to `V`
  have key (d : Form1 N S.size) : unitNorm V (AdF1 v d) a x ≤ 3 / 2 * unitNorm U d a x := by
    have h := unitNorm_le_expMul (c := AdF1 v d) (A := c) (x := x) hV ha le_rfl fun μ ↦
      (mul_norm_le_unitNorm (U := V) ha'.le μ).trans (by linarith)
    rw [← hUV, unitNorm_gauge a (G.unitary _ hv)] at h
    exact h.trans_eq (by ring)
  have ky := key y
  have kB := key B
  have k₁ := unitNorm_movedForm_le hV ha (A := AdF1 v B) (A' := c) (x := x) (by linarith)
    (by linarith)
  have k₂ := unitNorm_movedForm_le hV ha (A := AdF1 v y)
    (A' := movedForm (S.spacing 0) (AdF1 v B) c) (x := x) (by linarith) (by linarith)
  exact k₂.trans (by linarith)

/-- **The norm of `θA` in a box** (Core, the proof of `lem:second-pair-frame`(ii)), for a cut-off
function `θ` of the unit `a_h`, with the background `V`, where `U^v = e^{ia₀θA}V`: it is at most
`9 t a/a_n` in every unit `a₀ ≤ a ≤ a_h ≤ a_n`. -/
theorem IsBoxFrame.unitNorm_scaleForm_le {n h r₀ r₁ : ℕ} {β t : ℝ} {Λ W : Finset (Site S.size)}
    {θ : Site S.size → ℝ} (hF : IsBoxFrame S G n β t Λ U v A) (H : IsSiteCutoff S h r₀ r₁ W θ)
    (hV : IsGField G V)
    (hUV : U.gauge v = expMul (S.spacing 0 : ℂ) (scaleForm (fun z ↦ (θ z : ℂ)) A) V)
    (hh : h ≤ n) (ha₀ : S.spacing 0 ≤ a) (ha : a ≤ S.spacing h) (ht : t ≤ 1 / 32)
    (hx : IsInnerSite Λ x) :
    unitNorm V (scaleForm (fun z ↦ (θ z : ℂ)) A) a x ≤ 9 * t * (a / S.spacing n) := by
  have ha' := (S.spacing_pos 0).trans_le ha₀
  have hn := S.spacing_pos n
  have han : a ≤ S.spacing n := ha.trans (S.spacing_monotone hh)
  have hθ (z : Site S.size) : |θ z| ≤ 1 :=
    abs_le.2 ⟨by linarith [(H.mem_Icc z).1], (H.mem_Icc z).2⟩
  have hs (μ : Fin 4) : a * ‖scaleForm (fun z ↦ (θ z : ℂ)) A μ x‖ ≤ 1 / 32 := by
    rw [scaleForm_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ S.spacing n * (1 * ‖A μ x‖) := by gcongr; exact hθ x
      _ ≤ _ := by rw [one_mul]; exact (hF.norm_le _ (hx μ).1).trans ht
  -- the form `A` with the background `U^v = e^{ia₀A}`, in the unit `a_n` and in the unit `a`
  have h₁ : unitNorm (U.gauge v) A (S.spacing n) x ≤ 2 * t :=
    unitNorm_le_of_eq_expU G (ha₀.trans han) (fun μ ↦ hF.gauge_eq _ (hx μ).1)
      (hF.unitNorm_le x hx) ht
  have h₂ : unitNorm (U.gauge v) A a x ≤ a / S.spacing n * (2 * t) :=
    (unitNorm_le_div_mul ha'.le hn han).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₃ := unitNorm_scaleForm_le_mul (U := U.gauge v) (c := A) (x := x) ha'.le hθ
    fun μ ↦ H.mul_abs_inv_mul_sub_le ha x μ
  have h₄ := unitNorm_le_expMul (c := scaleForm (fun z ↦ (θ z : ℂ)) A) (x := x) hV ha₀ le_rfl hs
  rw [← hUV] at h₄
  linarith

end Box

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size} {θ : Site C.size → ℝ}

/-- `U^ṽ = e^{ia₀θ_♭A}U'` on all the bonds (Core, `lem:second-pair-frame`). -/
theorem gauge_eq_expMul_secondFrameField (U : Config N C.size) :
    U.gauge (ℓ.secondFrameGauge P 𝒳 Y v) = expMul (C.spacing 0 : ℂ)
      (scaleForm (fun z ↦ (θ z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y A))
        (ℓ.secondFrameField P 𝒳 Y θ v A U) :=
  funext₂ fun μ x ↦ (expU_mul_trivialisedField θ _ _ μ x).symm

namespace AreSmallOld

variable [NeZero N] {G : GaugeGroup N} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔟 : BoundaryParams C G} {β tΛ : ℝ} {r₀ r₁ : ℕ} {V : GField G C.size}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {y S₀ : Form1 N C.size} {x : Site C.size}

/-- The setting of the second link. -/
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) V

/-- **The bound of `𝔞''` by its three factors** (Core, `lem:second-pair-frame`(ii)): at every site
`x` of `Y₂ ∖ 𝒲₂`, in the unit `a(x)` of the old sequence and with the background `U'`,
`N(𝔞''; x) ≤ 6 (N(𝔶; x) + N(𝐒₀; x) + 9 t_Λ)`, if the sum is small.  The norms of `𝔶` and `𝐒₀` have
the reference field as the background. -/
theorem unitNorm_secondFrameForm_le (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ V.toConfig h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc) (htΛ₀ : 0 ≤ tΛ)
    (hx : x ∈ (𝔖₂).Y)
    (hm : unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x +
      unitNorm ((U₂).extend 1).toConfig S₀ ((𝔖₂).D.spacingAt x) x + 9 * tΛ ≤ 1 / 2048) :
    unitNorm (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig) (ℓ.secondFrameForm P 𝒳 Y θ v y S₀ A)
        ((𝔖₂).D.spacingAt x) x ≤
      6 * (unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x +
        unitNorm ((U₂).extend 1).toConfig S₀ ((𝔖₂).D.spacingAt x) x + 9 * tΛ) := by
  have ha' := (𝔖₂).D.spacingAt_pos x
  have ha₀ : C.spacing 0 ≤ (𝔖₂).D.spacingAt x := C.spacing_monotone (Nat.zero_le _)
  have hU (d : Form1 N C.size) : unitNorm ((U₂).extend 1).toConfig d ((𝔖₂).D.spacingAt x) x =
      unitNorm V.toConfig d ((𝔖₂).D.spacingAt x) x :=
    unitNorm_congr (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X V 1)
      ((𝔖₂).Y_subset_X hx) ((𝔖₂).add_unit_mem_X hx)
  rw [hU, hU] at hm ⊢
  have ny : 0 ≤ unitNorm V.toConfig y ((𝔖₂).D.spacingAt x) x := unitNorm_nonneg ha'.le
  have nS : 0 ≤ unitNorm V.toConfig S₀ ((𝔖₂).D.spacingAt x) x := unitNorm_nonneg ha'.le
  have hV := hv.isGField_secondFrameField V.isGField_toConfig θ
  have hUV := gauge_eq_expMul_secondFrameField (ℓ := ℓ) (P := P) (𝒳 := 𝒳) (Y := Y) (v := v)
    (A := A) (θ := θ) V.toConfig
  -- the third factor
  have hA : unitNorm (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig)
      (scaleForm (fun z ↦ (θ z : ℂ)) (ℓ.secondBoxForm P 𝒳 Y A)) ((𝔖₂).D.spacingAt x) x ≤
        9 * tΛ := by
    rcases scaleForm_secondBoxForm_eq_zero_or_isInnerSite (A := A) hθ hr₁ heMc hx with
      hfar | ⟨hsc, X, hX, hXY, hin⟩
    · rw [unitNorm_congr_form (c' := 0) hfar, unitNorm_zero]
      positivity
    · have hn := (h𝒳 X hX).oldOrder_lt.le
      have hah : (𝔖₂).D.spacingAt x = C.spacing (P.oldOrder n) := congrArg C.spacing hsc
      refine ((hv.isBoxFrame_secondFrameGauge hX hXY).unitNorm_scaleForm_le hθ hV hUV hn ha₀
        hah.le (by linarith) (hin x (by simp))).trans (mul_le_of_le_one_right (by positivity) ?_)
      exact div_le_one_of_le₀ (hah.le.trans (C.spacing_monotone hn)) (C.spacing_pos n).le
  exact (unitNorm_frameForm_le_of_gauge_eq_expMul hV (secondFrameGauge_mem hv.gauge_mem x) hUV ha₀
    (by linarith)).trans (by linarith)

/-- **The bound of `𝔞''`** (Core, `lem:second-pair-frame`(ii)): at every site `x` of `Y₂ ∖ 𝒲₂`, in
the unit `a(x)` of the old sequence,
`a(x)‖𝔞''(x)‖ + a(x)²‖(∇_{U'}𝔞'')(x)‖ ≤ 54 max(1, C_fl) (τ₀ + t_Λ + s)`, for the field `𝔶 = 𝔶₂` of
`lem:collar-flow` in the setting of the second link and a bound `s` of the sum `S₂(x)` of the
sources of this link.  The number `s₂` of the Core is such a bound at all the sites, and
`t_Λ ≤ ς`. -/
theorem unitNorm_secondFrameForm_le_of_isCollarFlow {hG : G.LieInput}
    {ν : FlowNumbers} {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {Z : MinimiserCentre G C.toScales}
    {t τ₀ β' s : ℝ} {I : FlowArgument N C.toScales}
    {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U₂ Z t τ₀ I y g)
    (hB : IsBaseRep 𝔖₂ hG ν.βd τ₀ ((U₂).extend 1).toConfig I.form I.config)
    (hδ : 0 ≤ ν.rate) (hv : ℓ.IsSecondBoxes P 𝒳 Y β tΛ V.toConfig h₀ v A)
    (hθ : IsSiteCutoff C.toScales (P.oldOrder n) r₀ r₁ (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hr₁ : r₁ ≤ 10 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) (heMc : 1 ≤ 𝔟.eMc) (htΛ₀ : 0 ≤ tΛ)
    (hx : x ∈ (𝔖₂).Y)
    (hs : (𝔖₂).linkSource ν.rate β' ((U₂).extend 1).toConfig I.move I.exponent x ≤ s)
    (hm : max 1 Cfl * (τ₀ + tΛ + s) ≤ 1 / 18432) :
    unitNorm (ℓ.secondFrameField P 𝒳 Y θ v A V.toConfig)
        (ℓ.secondFrameForm P 𝒳 Y θ v y I.form A) ((𝔖₂).D.spacingAt x) x ≤
      54 * max 1 Cfl * (τ₀ + tΛ + s) := by
  have ha' := (𝔖₂).D.spacingAt_pos x
  have hS := LocalisedSetting.linkSource_nonneg.trans hs
  have hτ := (unitNorm_nonneg ha'.le).trans (hB.unitNorm_le x hx)
  have k₁ : unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x ≤ max 1 Cfl * s :=
    (hfl.isFormBoundAt x hx).1.trans (mul_le_mul (le_max_right _ _)
      ((LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource hδ).trans hs)
      (add_nonneg LocalisedSetting.weightedUnitNorm_nonneg LocalisedSetting.dataNorm_nonneg)
      (by positivity))
  have k₂ := (hB.unitNorm_le x hx).trans (le_mul_of_one_le_left hτ (le_max_left 1 Cfl))
  have k₃ := le_mul_of_one_le_left htΛ₀ (le_max_left 1 Cfl)
  have n₁ : 0 ≤ max 1 Cfl * s := by positivity
  have n₂ : 0 ≤ max 1 Cfl * τ₀ := by positivity
  have hsum : unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x +
      unitNorm ((U₂).extend 1).toConfig I.form ((𝔖₂).D.spacingAt x) x + 9 * tΛ ≤
        9 * (max 1 Cfl * (τ₀ + tΛ + s)) := by
    rw [mul_add, mul_add]
    linarith
  exact (unitNorm_secondFrameForm_le hv hθ hr₁ heMc htΛ₀ hx (hsum.trans (by linarith))).trans
    ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring))

end AreSmallOld

end Label

end CoreLean.WilsonLoop

end
