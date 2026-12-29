module

public import CoreLean.WilsonLoop.Core.BoxBackgroundFamily
public import CoreLean.WilsonLoop.Core.BoxExponentBounds
public import CoreLean.WilsonLoop.Core.ChartTranslation
public import CoreLean.WilsonLoop.Lattice.ChartExtension

/-!
# The exponent of the box as a holomorphic function of the outer field

Core `prop:box-denominator`, "The exponent", expands the action with the weight `ζ_X` about the
background `V^r_Λ` as `F = Φ - Φ_{1-ζ}`.  "The extension" continues `F` in the outer field: with the
continuation `B_r` of the background (`CubeTestParams.IsBoxBackgroundFamily`), the field

  `e^{iB} V^r_Λ(e^{iB'} V) = e^{iB} e^{iB_r(B')} e^{iB'} V^r_Λ(V)`

is `e^{iX} V^r_Λ(V)` with `X = X(B, B')` holomorphic in both variables, so that the functions of
`prop:free-data` and `Φ_{1-ζ}` at the one real field `V^r_Λ(V)` give the exponent for complex `B'`.
This file proves that for every `B'` with `‖B'‖_∞ < ε₁` the exponent has the splitting with small
gradients of the real case, with the same constants up to a factor, and that at real `B'` it is the
exponent at the outer field `e^{iB'} V`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.boxBackgroundExponent`: the exponent of
  `e^{iB_r(B')} e^{iB'}`, on all bonds.
* `CoreLean.WilsonLoop.Label.IsBoxExponentFamily`: `Φ` and `Ψ` continue the least action and
  `Φ_{1-ζ}` in the chart of the box to complex outer fields.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxBackgroundFamily.boxBackground_vary`: at a real `B'` the
  background is `e^{iE(B')} V^r_Λ(V)`, `E` the exponent.
* `CoreLean.WilsonLoop.Label.fderiv_chartIncrement_boxBackgroundExponent`: the derivative of the
  least action vanishes at the background for all complex `B'`.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxBackgroundFamily.isBoxExponentFamily`: the family from
  the functions of `prop:free-data` and `CubeTestParams.IsFreeWeightedAction` at `V^r_Λ(V)`.

## Implementation notes

* The derivative of `Φ(·, B')` at `0` vanishes for real `B'`, where `V^r_Λ(e^{iB'} V)` is critical
  (`prop:box-background`(iii)), hence for all `B'`, as it is holomorphic in `B'`.
* The direction of one free bond stays on this bond under `B ↦ X(B, B')`.  Hence the gradient of
  `Φ_{1-ζ}`, which is small for the free bonds only, stays small.

## References

* Core, `prop:box-denominator` ("The exponent", "The extension"), `prop:free-data`(iii),
  `prop:box-background`(iii), `lem:real-points`(i).
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The exponent of the background -/

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ}
  {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)}
  {V : GField G (C.cellNum n)} {ε₁ β : ℝ}

variable (hn Z Λ) in
/-- **The exponent of `e^{iB_r(B')} e^{iB'}`** on the bonds of `T^{(n)}`: `B_r(B')` on the bonds
with an end in `Λ`, `B'` on the outer bonds, and zero elsewhere (Core `prop:box-denominator`, "The
extension"). -/
def boxBackgroundExponent (hG : G.LieInput) (Br : (C.outerBonds n hn Z Λ → lieCSubmodule hG) →
      C.bondsMeeting n hn Λ → lieCSubmodule hG) (B' : C.outerBonds n hn Z Λ → lieCSubmodule hG)
    (b : Fin 4 × Site (C.cellNum n)) : Matrix (Fin N) (Fin N) ℂ :=
  pairForm hG (C.bondsMeeting n hn Λ) (C.outerBonds n hn Z Λ) (Br B', B') b.1 b.2

namespace IsBoxBackgroundFamily

variable {Br : (C.outerBonds n hn Z Λ → lieCSubmodule P.hG) →
    C.bondsMeeting n hn Λ → lieCSubmodule P.hG}
  (H : P.IsBoxBackgroundFamily 𝔱 n hn Z Λ s h V ε₁ β Br)
include H

/-- The exponent has values in `𝔤^c` and is at most `β`. -/
theorem boxBackgroundExponent_mem (hεβ : ε₁ ≤ β)
    {B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG} (hB' : ‖B'‖ ≤ ε₁) :
    boxBackgroundExponent hn Z Λ P.hG Br B' ∈ rowPolydiscC G _ β := by
  have hβ := ((norm_nonneg B').trans hB').trans hεβ
  exact ⟨fun b ↦ pairForm_mem_lieC _ _ _ _, (pi_norm_le_iff_of_nonneg hβ).2 fun b ↦
    norm_pairForm_apply_le (Scales.disjoint_outerBonds_bondsMeeting Z Λ) hβ
      (fun c ↦ (norm_le_pi_norm (Br B') c).trans (H.norm_le B' hB'))
      (fun c ↦ ((norm_le_pi_norm B' c).trans hB').trans hεβ) _ _⟩

theorem differentiableOn_boxBackgroundExponent :
    DifferentiableOn ℂ (boxBackgroundExponent hn Z Λ P.hG Br) (closedBall 0 ε₁) :=
  differentiableOn_pi.2 fun b ↦ differentiableOn_pi.1 (differentiableOn_pi.1
    ((pairForm P.hG _ _).differentiable.comp_differentiableOn
      (H.differentiableOn.prodMk differentiableOn_id)) b.1) b.2

theorem differentiableAt_boxBackgroundExponent
    {B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG} (hB' : B' ∈ ball 0 ε₁) :
    DifferentiableAt ℂ (boxBackgroundExponent hn Z Λ P.hG Br) B' :=
  H.differentiableOn_boxBackgroundExponent.differentiableAt (closedBall_mem_nhds_of_mem hB')

/-- **The background at a real outer field**: `V^r_Λ(e^{iB'} V) = e^{iE} V^r_Λ(V)` with the exponent
`E` with values in `𝔤`. -/
theorem boxBackground_vary (hεβ : ε₁ ≤ β) {B' : C.outerBonds n hn Z Λ → G.lie}
    (hB' : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁) (hε₁ : 0 ≤ ε₁) :
    boxBackgroundExponent hn Z Λ P.hG Br (fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) ∈
        rowPolydisc G _ β ∧
      ∀ b, (P.boxBackground 𝔱 n hn Z Λ s h (GField.vary _ B' 1 V) b.1 b.2 :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        expU (Complex.I • boxBackgroundExponent hn Z Λ P.hG Br
          (fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) b) *
            P.boxBackground 𝔱 n hn Z Λ s h V b.1 b.2 := by
  have hn' : ‖(fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩ :
      C.outerBonds n hn Z Λ → lieCSubmodule P.hG)‖ ≤ ε₁ :=
    (pi_norm_le_iff_of_nonneg hε₁).2 hB'
  obtain ⟨B, hB, hE⟩ := H.boxBackground_eq B' hB'
  refine ⟨⟨fun b ↦ pairForm_mem_lie (fun c ↦ hB c ▸ (B c).2) (fun c ↦ (B' c).2) _ _,
    (H.boxBackgroundExponent_mem hεβ hn').2⟩, fun b ↦ ?_⟩
  have h₁ := congrFun (congrFun (toConfig_vary_vary (hG := P.hG)
    (Scales.disjoint_outerBonds_bondsMeeting Z Λ) B B' (P.boxBackground 𝔱 n hn Z Λ s h V)) b.1) b.2
  rw [← hE, show (fun c ↦ ⟨B c, lie_subset_lieC (B c).2⟩ :
    C.bondsMeeting n hn Λ → lieCSubmodule P.hG) = Br fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩ from
      funext fun c ↦ Subtype.ext (hB c)] at h₁
  exact h₁

end IsBoxBackgroundFamily

end CubeTestParams

/-! ### The family of the exponents -/

variable {n : ℕ} {C : CubeSystem}

/-- **The exponent of the box for complex outer fields** (Core `prop:box-denominator`, "The
extension"): `Φ(B', B)` and `Ψ(B', B)` are functions of the outer fields `B'` with `‖B'‖_∞ < ε₁` and
of the fields `B` on the free bonds with `‖B‖_∞ < r`, with values in `𝔤^c`, and holomorphic in both.
For every `B'` they have the splitting with small gradients.  At a real `B'` the background of the
outer field `e^{iB'} V` is defined, and for real `B`

  `A(ζ_X, U_{n,X}(e^{iB} V^r_Λ(e^{iB'} V))) - A(ζ_X, U_{n,X}(V^r_Λ(e^{iB'} V))) = Φ - Ψ`. -/
structure Label.IsBoxExponentFamily (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (hG : G.LieInput) (V : GField G (C.cellNum n)) (ε₁ r α C_G C₀ κ : ℝ)
    (Φ Ψ : (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule hG) →
        (↥(ℓ.boxFreeBonds P X R) → lieCSubmodule hG) → ℂ) : Prop where
  differentiableOn_left :
    DifferentiableOn ℂ (Function.uncurry Φ) (ball 0 ε₁ ×ˢ ball 0 r)
  differentiableOn_right :
    DifferentiableOn ℂ (Function.uncurry Ψ) (ball 0 ε₁ ×ˢ ball 0 r)
  isExponentSplitting : ∀ B', ‖B'‖ < ε₁ → IsExponentSplitting (Φ B') (Ψ B') r α C_G C₀ κ
  /-- The background is defined at the real outer fields near `V`. -/
  hasBoxBackground : ∀ B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → G.lie,
    (∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁) →
      𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R)
          (GField.vary _ B' 1 V)
  /-- The exponent at real fields. -/
  ofReal_boxWeightAction_sub : ∀ B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → G.lie,
    (∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁) →
    ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
      ((ℓ.boxWeightAction X 𝔫 (ℓ.boxChartField P X 𝔫 R s hG (GField.vary _ B' 1 V) B) -
          ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s (GField.vary _ B' 1 V)) : ℝ) : ℂ) =
        Φ (fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) (fun b ↦ LieSpace.toLieC hG (B b)) -
          Ψ (fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) fun b ↦ LieSpace.toLieC hG (B b)

/-! ### The construction -/

variable [NeZero N] {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)}
  {ε₁ β r ρ α Cg C₀ δ₂ : ℝ}
  {Br : (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule 𝔫.cubeTest.hG) →
    C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule 𝔫.cubeTest.hG}
  {Φ Ψ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}
  (H : 𝔫.cubeTest.IsBoxBackgroundFamily 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V ε₁ β Br)
include H

omit [NeZero N] in
/-- **The increment at real fields in the chart of the box**: let `Φ(Y) = f(e^{iY} W) - f(W)` at the
real `Y`, `W = V^r_Λ(V)`.  At a real outer field `B'` the increment of `Φ` about the exponent of the
background is that of `f` in the chart of the box at `e^{iB'} V`. -/
theorem Label.chartIncrement_boxBackgroundExponent {f : GField G (C.cellNum n) → ℂ}
    (hΦ : ∀ Y ∈ rowPolydisc G _ r, ∀ V' : GField G (C.cellNum n),
      (∀ b, (V' b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        expU (Complex.I • Y b) * ℓ.boxBackgroundAt P X 𝔫 R s V b.1 b.2) →
          Φ Y = f V' - f (ℓ.boxBackgroundAt P X 𝔫 R s V))
    (hε₁ : 0 ≤ ε₁) (hεβ : ε₁ ≤ β) (hβ : β ≤ 1 / 32) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 32)
    (hr : 9 * ρ + β ≤ r)
    {B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → G.lie}
    (hB' : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁)
    {B : ↥(ℓ.boxFreeBonds P X R) → LieSpace 𝔫.cubeTest.hG}
    (hB : ∀ b, ‖LieSpace.val (B b)‖ ≤ ρ) :
    chartIncrement 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) Φ
        (CubeTestParams.boxBackgroundExponent ℓ.ord_le _ _ 𝔫.cubeTest.hG Br
          fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩)
        (fun b ↦ LieSpace.toLieC 𝔫.cubeTest.hG (B b)) =
      f (ℓ.boxChartField P X 𝔫 R s 𝔫.cubeTest.hG (GField.vary _ B' 1 V) B) -
        f (ℓ.boxBackgroundAt P X 𝔫 R s (GField.vary _ B' 1 V)) := by
  obtain ⟨h₁, h₂⟩ := H.boxBackground_vary hεβ hB' hε₁
  rw [chartIncrement_toLieC G.isClosed_mats hΦ h₁ h₂ hβ hρ₀ hρ hr hB,
    Label.boxChartField_eq_expField (H.hasBoxBackground B' hB')]

/-- **The derivative of the least action vanishes at the background for all complex outer fields**
(Core `prop:box-denominator`, "The extension"): for real `B'` the background of `e^{iB'} V` is
critical (`prop:box-background`(iii)), and the derivative is holomorphic in `B'`. -/
theorem Label.fderiv_chartIncrement_boxBackgroundExponent {m R₁ : ℕ}
    (hΦ : 𝔫.cubeTest.IsFreeDataAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) m R₁ (ℓ.boxBackgroundAt P X 𝔫 R s V) α r Cg Φ)
    (hεβ : ε₁ ≤ β) (hβ : β ≤ 1 / 32) (hρ₀ : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hr : 9 * ρ + β ≤ r)
    {B' : C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) → lieCSubmodule 𝔫.cubeTest.hG} (hB' : ‖B'‖ < ε₁) :
    fderiv ℂ (chartIncrement 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) Φ
      (CubeTestParams.boxBackgroundExponent ℓ.ord_le _ _ 𝔫.cubeTest.hG Br B')) 0 = 0 := by
  refine eq_zero_of_forall_mem_lie G.isClosed_mats (r := ε₁)
    (F := fun B' ↦ fderiv ℂ (chartIncrement 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) Φ
      (CubeTestParams.boxBackgroundExponent ℓ.ord_le _ _ 𝔫.cubeTest.hG Br B')) 0)
    (fun B' hB' ↦ ?_) (fun B' hB' hl ↦ ?_) hB'
  · exact ((analyticAt_fderiv_chartIncrement_zero hΦ.analytic
      (H.boxBackgroundExponent_mem hεβ (mem_ball_zero_iff.1 hB').le) hβ
        (by linarith)).differentiableAt.comp B'
      (H.differentiableAt_boxBackgroundExponent hB')).differentiableWithinAt
  · have hc : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁ := fun c ↦
      (norm_le_pi_norm B' c).trans hB'.le
    refine Label.fderiv_eq_zero_of_eq_freeAction
      (H.hasBoxBackground (fun c ↦ ⟨B' c, hl c⟩) hc) hρ₀
      (analyticAt_chartIncrement_right hΦ.analytic (H.boxBackgroundExponent_mem hεβ hB'.le) hβ hρ
        hr (norm_zero.trans_le hρ₀.le)).differentiableAt fun B hB ↦ ?_
    exact (Label.chartIncrement_boxBackgroundExponent H (B' := fun c ↦ ⟨B' c, hl c⟩)
      (f := fun V' ↦ (𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) V' : ℂ))
      (fun Y hY V' hV' ↦ (hΦ.real Y hY V' hV').2.trans (Complex.ofReal_sub _ _))
      ((norm_nonneg B').trans hB'.le) hεβ hβ hρ₀.le hρ hr hc hB).trans
        (Complex.ofReal_sub _ _).symm

/-- **The exponent of the box is holomorphic in the outer field** (Core `prop:box-denominator`, "The
extension"): let `B_r` continue the background `V^r_Λ` around `V` to the outer fields with
`‖B'‖_∞ ≤ ε₁`, with `‖B_r‖_∞ ≤ β` and `ε₁ ≤ β ≤ 1/32`, and let `Φ` and `Ψ` be the functions of
`prop:free-data` and of the weight `1 - ζ_X` at `V^r_Λ(V)`, on the polydiscs of radius `r` and `r'`.
For `9ρ + β ≤ r`, `9ρ + β ≤ r'`, `ρ < 1/32`, their increments about the exponent of
`e^{iB_r(B')} e^{iB'}` form the exponent of the box on the polydisc of radius `ρ`, with the size
`max α α' + β`. -/
theorem CubeTestParams.IsBoxBackgroundFamily.isBoxExponentFamily {m R₁ : ℕ} {r' α' : ℝ}
    (hΦ : 𝔫.cubeTest.IsFreeDataAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) m R₁ (ℓ.boxBackgroundAt P X 𝔫 R s V) α r Cg Φ)
    (hΨ : 𝔫.cubeTest.IsFreeWeightedAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (1 - ℓ.boxActionWeight X) (ℓ.boxBackgroundAt P X 𝔫 R s V) α' r' C₀ δ₂ Ψ)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hMc : 𝔫.cubeTest.eMc ≤ C.eM₂)
    (hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc) (hε₁ : 0 ≤ ε₁) (hεβ : ε₁ ≤ β) (hβ : β ≤ 1 / 32)
    (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 32) (hr : 9 * ρ + β ≤ r) (hr' : 9 * ρ + β ≤ r')
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hCg : 0 ≤ Cg) (hC₀ : 0 ≤ C₀)
    (hδ₂ : 0 ≤ δ₂) :
    ℓ.IsBoxExponentFamily P X 𝔫 R s 𝔫.cubeTest.hG V ε₁ ρ (max α α' + β) (81 * Cg)
      (81 * C₀) (Real.exp (-(3 * δ₂ * (C.M * C.R n))))
      (fun B' ↦ chartIncrement 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) Φ
        (CubeTestParams.boxBackgroundExponent ℓ.ord_le _ _ 𝔫.cubeTest.hG Br B'))
      (fun B' ↦ chartIncrement 𝔫.cubeTest.hG (ℓ.boxFreeBonds P X R) Ψ
        (CubeTestParams.boxBackgroundExponent ℓ.ord_le _ _ 𝔫.cubeTest.hG Br B')) where
  differentiableOn_left := differentiableOn_chartIncrement_comp hΦ.analytic
    (fun _ hB' ↦ H.differentiableAt_boxBackgroundExponent hB')
    (fun _ hB' ↦ H.boxBackgroundExponent_mem hεβ (mem_ball_zero_iff.1 hB').le) hβ hρ.le hr
  differentiableOn_right := differentiableOn_chartIncrement_comp hΨ.analytic
    (fun _ hB' ↦ H.differentiableAt_boxBackgroundExponent hB')
    (fun _ hB' ↦ H.boxBackgroundExponent_mem hεβ (mem_ball_zero_iff.1 hB').le) hβ hρ.le hr'
  isExponentSplitting B' hB' := isExponentSplitting_chartIncrement hΦ.analytic hΨ.analytic
    (H.boxBackgroundExponent_mem hεβ hB'.le) hβ hρ₀ hρ hr hr' hα hCg hC₀ (Real.exp_pos _).le
    (fun Y hY b hb ↦ hΦ.gradient Y hY b (sdiff_subset hb))
    (fun _ hY _ hb _ ↦ hΨ.norm_fderiv_le_of_mem_boxFreeBonds hX hMc hM₁ hα' hC₀ hδ₂ hY hb)
    (Label.fderiv_chartIncrement_boxBackgroundExponent H hΦ hεβ hβ hρ₀ hρ.le hr hB')
  hasBoxBackground := H.hasBoxBackground
  ofReal_boxWeightAction_sub B' hB' B hB := by
    rw [Label.ofReal_boxWeightAction_sub, Complex.ofReal_sub]
    exact congrArg₂ (· - ·)
      (Label.chartIncrement_boxBackgroundExponent H (f := fun V' ↦ (𝔫.cubeTest.freeAction 𝔫.𝔱 n
          ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V' : ℂ))
        (fun Y hY V' hV' ↦ (hΦ.real Y hY V' hV').2.trans (Complex.ofReal_sub _ _))
        hε₁ hεβ hβ hρ₀.le hρ.le hr hB' hB).symm
      (Label.chartIncrement_boxBackgroundExponent H (f := fun V' ↦
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (1 - ℓ.boxActionWeight X)
            ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le
              ((C.pi n ℓ.ord_le).unionSites X) V').extend 1).toConfig)
        (fun Y hY V' hV' ↦ (hΨ.real Y hY V' hV').2) hε₁ hεβ hβ hρ₀.le hρ.le hr' hB' hB).symm

end CoreLean.WilsonLoop
