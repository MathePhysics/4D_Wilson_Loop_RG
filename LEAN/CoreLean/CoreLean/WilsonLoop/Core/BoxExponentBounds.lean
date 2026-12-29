module

public import CoreLean.WilsonLoop.Core.BoxChartCritical
public import CoreLean.WilsonLoop.Core.BoxChartData
public import CoreLean.WilsonLoop.Core.BoxWeightDistance
public import CoreLean.WilsonLoop.Core.BoxWeightSplitting
public import CoreLean.WilsonLoop.Core.ExponentSplitting
public import CoreLean.WilsonLoop.Core.FreeDataActionOnBonds
public import CoreLean.WilsonLoop.Core.FreeWeightedAction
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# The boundary action of the box and the splitting of the exponent

Core `prop:box-denominator`, "The exponent": in the chart of the box the exponent is
`F = Φ - Φ_{1-ζ}`, where `Φ` is the increment of the least action on `X` and `Φ_{1-ζ}` that of the
action with the weight `1 - ζ_X`, which lives far from the free bonds.  This file obtains
`Φ_{1-ζ}` and its bounds from the action with a weight as a function of the field on all bonds
(`Core/FreeWeightedAction.lean`), and shows that with any holomorphic continuation `Φ` of the least
action it forms an `IsExponentSplitting`, whose estimates are the bounds of `F`, of its linear term,
of `D²Φ_{1-ζ}(0)` and of the cubic remainder.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBoxBoundaryAction`: `Ψ` is the function `Φ_{1-ζ}` in the chart.

## Main statements

* `CoreLean.WilsonLoop.Label.fderiv_eq_zero_of_eq_freeAction`: `DΦ(0) = 0` on `𝔤^c`.
* `CoreLean.WilsonLoop.Label.IsBoxBoundaryAction.isExponentSplitting`: the splitting, for a function
  `Φ` with the values and the gradient of `lem:data-action`.
* `CoreLean.WilsonLoop.CubeTestParams.IsFreeWeightedAction.isBoxBoundaryAction`: `Φ_{1-ζ}` is the
  function of the weight `1 - ζ_X`, restricted to the free bonds.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isBoxBoundaryAction`: the function
  `Φ_{1-ζ}` exists, with numbers chosen before the torus.

## Implementation notes

* The integral over the box uses `F` at real fields only.  So `Φ` and `Φ_{1-ζ}` may come from
  different holomorphic families of the minimisers: at real fields their difference is the increment
  of the weighted action.
* The Core's `10 B₃ B₈ M⁶ ε_n` is `α = B₃ ε`, with `ε` the bound of the plaquettes of the background
  `V^r_Λ`, which `prop:box-background`(i) gives as `5 B₈ M⁶ ε_n`.

## References

* Core, `prop:box-denominator` ("The exponent"), `prop:box-background`(iii), `lem:data-action`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

variable [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}

/-- **`DΦ(0) = 0` on `𝔤^c`** (Core `prop:box-denominator`, "The exponent"), for a function `f` which
continues the least action in the chart of the box to complex fields: at real `B` it is
`A_X(U_{n,X}(e^{iB} V^r_Λ)) - A_X(U^r_0)`, whose derivatives at `0` vanish by
`prop:box-background`(iii), and the derivative of `f` is complex linear. -/
theorem Label.fderiv_eq_zero_of_eq_freeAction {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}
    {V : GField G (C.cellNum n)}
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    {f : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℂ f 0)
    (hreal : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
      f (fun b ↦ LieSpace.toLieC hG (B b)) =
        ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxChartField P X 𝔫 R s hG V B) -
          𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ)) :
    fderiv ℂ f 0 = 0 := by
  refine LieSpace.eq_zero_of_forall_toLieC fun B ↦ ?_
  let v (b : ↥(ℓ.boxFreeBonds P X R)) : G.lieCSubmodule hG := LieSpace.toLieC hG (B b)
  let γ (t : ℝ) : ↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG := t • v
  have hγ : HasDerivAt γ v 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
  have hγ₀ : γ 0 = 0 := zero_smul ℝ v
  have h₁ : HasDerivAt (f ∘ γ) (fderiv ℂ f 0 v) 0 := by
    rw [← hγ₀]
    exact ((hγ₀ ▸ hf).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hγ
  have h₂ := ((Label.hasDerivAt_freeAction_boxChartField hV B).sub_const
    (𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.boxBackgroundAt P X 𝔫 R s V))).ofReal_comp
  refine h₁.unique ((h₂.congr_deriv Complex.ofReal_zero).congr_of_eventuallyEq ?_)
  have hc : ∀ᶠ t : ℝ in nhds 0, ∀ b, ‖t • LieSpace.val (B b)‖ < r := by
    refine Filter.eventually_all.2 fun b ↦ ?_
    have : Filter.Tendsto (fun t : ℝ ↦ ‖t • LieSpace.val (B b)‖) (nhds 0) (nhds 0) := by
      have : Continuous fun t : ℝ ↦ ‖t • LieSpace.val (B b)‖ := by fun_prop
      simpa using this.tendsto 0
    exact this.eventually_lt_const hr
  filter_upwards [hc] with t ht
  refine (congrArg f (funext fun b ↦ ?_)).trans (hreal (t • B) fun b ↦ ?_)
  · exact (map_smul _ t (B b)).symm
  · rw [Pi.smul_apply, map_smul]
    exact (ht b).le

/-- **The boundary action `Φ_{1-ζ}` in the chart of the box** (Core `prop:box-denominator`, "The
exponent"), as a function `Ψ` of the fields with values in `𝔤^c` on the free bonds.  It is
holomorphic on the closed polydisc of radius `r`, zero at `0`, and its derivative in the direction
of one bond is at most `C (α + ‖B‖_∞) κ`.  At a real `B` in the polydisc the minimiser of
`e^{iB} V^r_Λ` is defined, and the increment of the action with the weight `ζ_X` is that of the
least action less `Ψ(B)`. -/
structure Label.IsBoxBoundaryAction (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : GField G (C.cellNum n)) (r α C₀ κ : ℝ)
    (Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ Ψ (Metric.closedBall 0 r)
  apply_zero : Ψ 0 = 0
  norm_fderiv_le : ∀ B, ‖B‖ ≤ r → ∀ b w,
    ‖fderiv ℂ Ψ B (Pi.single b w)‖ ≤ C₀ * (α + ‖B‖) * κ * ‖w‖
  isFreeDefined : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
    𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.boxChartField P X 𝔫 R s hG V B)
  /-- `A(ζ_X, U_{n,X}(e^{iB} V^r_Λ)) - A(ζ_X, U^r_0)`, the exponent, at real `B`. -/
  ofReal_boxWeightAction_sub : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG,
    (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
    ((ℓ.boxWeightAction X 𝔫 (ℓ.boxChartField P X 𝔫 R s hG V B) -
        ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ) =
      ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxChartField P X 𝔫 R s hG V B) -
        𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ) - Ψ fun b ↦ LieSpace.toLieC hG (B b)

namespace Label.IsBoxBoundaryAction

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)}
  {r α C₀ κ : ℝ} {Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ}

/-- The properties of `Φ_{1-ζ}` on a smaller polydisc and with a larger size of the base. -/
theorem mono (h : ℓ.IsBoxBoundaryAction P X 𝔫 R s V r α C₀ κ Ψ) {r' α' : ℝ} (hr : r' ≤ r)
    (hα : α ≤ α') (hC : 0 ≤ C₀) (hκ : 0 ≤ κ) :
    ℓ.IsBoxBoundaryAction P X 𝔫 R s V r' α' C₀ κ Ψ where
  analytic := h.analytic.mono (Metric.closedBall_subset_closedBall hr)
  apply_zero := h.apply_zero
  norm_fderiv_le B hB b w := (h.norm_fderiv_le B (hB.trans hr) b w).trans (by gcongr)
  isFreeDefined B hB := h.isFreeDefined B fun b ↦ (hB b).trans hr
  ofReal_boxWeightAction_sub B hB := h.ofReal_boxWeightAction_sub B fun b ↦ (hB b).trans hr

/-- **The splitting `F = Φ - Φ_{1-ζ}`** (Core `prop:box-denominator`, "The exponent"): let `Φ` be
holomorphic on the polydisc, with the gradient of `lem:data-action`(ii), and at real `B` the
increment of the least action.  Then `Φ` and `Φ_{1-ζ}` satisfy the hypotheses of the expansion. -/
theorem isExponentSplitting (h : ℓ.IsBoxBoundaryAction P X 𝔫 R s V r α C₀ κ Ψ)
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (hr : 0 < r) (hα : 0 ≤ α) (hC : 0 ≤ C₀) (hκ : 0 ≤ κ) {C_G : ℝ} (hG₀ : 0 ≤ C_G)
    {Φ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ}
    (ha : AnalyticOnNhd ℂ Φ (Metric.closedBall 0 r)) (h₀ : Φ 0 = 0)
    (hd : ∀ B, ‖B‖ ≤ r → ∀ b w, ‖fderiv ℂ Φ B (Pi.single b w)‖ ≤ C_G * (α + ‖B‖) * ‖w‖)
    (hreal : ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ r) →
      Φ (fun b ↦ LieSpace.toLieC hG (B b)) =
        ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxChartField P X 𝔫 R s hG V B) -
          𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ)) :
    IsExponentSplitting Φ Ψ r α C_G C₀ κ where
  radius_pos := hr
  size_nonneg := hα
  left_nonneg := hG₀
  right_nonneg := hC
  factor_nonneg := hκ
  analytic_left := ha
  analytic_right := h.analytic
  apply_zero_left := h₀
  apply_zero_right := h.apply_zero
  norm_fderiv_left_le := hd
  norm_fderiv_right_le := h.norm_fderiv_le
  fderiv_left_zero := Label.fderiv_eq_zero_of_eq_freeAction hV hr
    (ha 0 (Metric.mem_closedBall_self hr.le)).differentiableAt hreal

end Label.IsBoxBoundaryAction

/-- **The gradient of the action with the weight `1 - ζ_X` in the direction of a free bond** (Core
`prop:box-denominator`, "The exponent"): the weight lives at a distance of `7 M R_n` units `a_n`
from the free bonds, and half of the decay gives the factor `e^{-3δ₂ M R_n}`, as
`(7 M R_n - 1)/2 ≥ 3 M R_n`. -/
theorem CubeTestParams.IsFreeWeightedAction.norm_fderiv_le_of_mem_boxFreeBonds {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {W : GField G (C.cellNum n)} {r α C₀ δ₂ : ℝ}
    {Ψ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (h : 𝔫.cubeTest.IsFreeWeightedAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (1 - ℓ.boxActionWeight X) W α r C₀ δ₂ Ψ)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hMc : 𝔫.cubeTest.eMc ≤ C.eM₂)
    (hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc) (hα : 0 ≤ α) (hC : 0 ≤ C₀) (hδ₂ : 0 ≤ δ₂)
    {A : Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ rowPolydiscC G _ r)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.boxFreeBonds P X R)
    {Y : Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ} (hY : ∀ b', Y b' ∈ G.lieC)
    (hYb : ∀ b' ≠ b, Y b' = 0) :
    ‖fderiv ℂ Ψ A Y‖ ≤
      C₀ * (α + ‖A‖) * Real.exp (-(3 * δ₂ * (C.M * C.R n))) * ‖Y b‖ := by
  refine (h.gradient _ hA b (hX.mem_layerBonds_of_mem_boxFreeBonds 𝔫.cubeTest hMc hM₁ hb)
    (7 * (C.M * C.R n)) (fun p hp hp0 ↦ ?_) Y hY hYb).trans ?_
  · have hp1 : ℓ.boxActionWeight X p ≠ 1 := fun h1 ↦ hp0 (by simp [h1])
    have := hX.le_dinf_of_mem_boxFreeBonds hb (y := b.2) (by simp [bondEnds])
      (mem_plaquettesIn.1 hp).1.ne hp1 (mem_plaqCorners_self p.1 p.2.1 p.2.2)
    rw [mul_assoc]
    exact_mod_cast this
  · have hMR : (1 : ℝ) ≤ C.M * C.R n := by
      have h := C.one_le_M_mul_R_mul_pow n
      exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
    gcongr
    nlinarith

/-- **`Φ_{1-ζ}` in the chart of the box** (Core `prop:box-denominator`, "The exponent"): the
function `Ψ` of the action with the weight `1 - ζ_X` near `V^r_Λ`, for the fields on all bonds of
`T^{(n)}`, gives by restriction to the free bonds the boundary action. -/
theorem CubeTestParams.IsFreeWeightedAction.isBoxBoundaryAction {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
    {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)} {r α C₀ δ₂ : ℝ}
    {Ψ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (h : 𝔫.cubeTest.IsFreeWeightedAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (1 - ℓ.boxActionWeight X) (ℓ.boxBackgroundAt P X 𝔫 R s V) α r C₀ δ₂ Ψ)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hMc : 𝔫.cubeTest.eMc ≤ C.eM₂)
    (hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc)
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hC : 0 ≤ C₀) (hδ₂ : 0 ≤ δ₂) :
    ℓ.IsBoxBoundaryAction P X 𝔫 R s V r α C₀ (Real.exp (-(3 * δ₂ * (C.M * C.R n))))
      fun A ↦ Ψ (extendLieC hG (ℓ.boxFreeBonds P X R) A) where
  analytic := analyticOnNhd_comp_extendLieC h.analytic
  apply_zero := by rw [map_zero, h.zero]
  norm_fderiv_le A hA b w := by
    have hA' := extendLieC_mem_rowPolydiscC (s := ℓ.boxFreeBonds P X R) hA
    refine norm_fderiv_comp_extendLieC_single_le_of_forall (h.analytic _ hA').differentiableAt b
      (fun Y hY hYb ↦ (h.norm_fderiv_le_of_mem_boxFreeBonds hX hMc hM₁ hα hC hδ₂ hA' b.2 hY
        hYb).trans ?_) w
    gcongr
    exact norm_extendLieC_le A
  isFreeDefined B hB := by
    rw [Label.boxChartField_eq_expField hV]
    exact (h.real _ (extendLieC_toLieC_mem_rowPolydisc hr hB) _ (coe_expField_extend _ B)).1
  ofReal_boxWeightAction_sub B hB := by
    rw [Label.boxChartField_eq_expField hV,
      (h.real _ (extendLieC_toLieC_mem_rowPolydisc hr hB) _ (coe_expField_extend _ B)).2,
      Label.ofReal_boxWeightAction_sub]

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The boundary action of the box** (Core `prop:box-denominator`, "The exponent").  There are
numbers, chosen before the torus, such that at a background `V^r_Λ` with plaquettes at most
`ε ≤ ε_s` on `X` the function `Φ_{1-ζ}` exists on the polydisc of radius `r_s`, with the size
`α = B₃ ε` of the base and the factor `κ = e^{-3δ₂ M R_n}` of the gradient. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isBoxBoundaryAction [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ} (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hmK : m ≤ K.eM₁) (hR₂ : 4 * L ≤ R₂) (hR : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) (ha₁ : 0 < a₁)
    (hB₃ : 0 < B₃) :
    ∃ εs rs δ₂ Cb ϱ : ℝ, 0 < εs ∧ 0 < rs ∧ 0 < δ₂ ∧ 0 ≤ Cb ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ (C : CubeSystem) (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
      (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
      (V : GField G (C.cellNum n)),
      𝔫.toHistoryTests.MinimiserSetting K hr hG eMc → ℓ.IsSmallOld P.toOperationParams X →
      𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εs →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
        (ℓ.boxBackgroundAt P X 𝔫 R s V) →
    ∃ Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ,
      ℓ.IsBoxBoundaryAction P X 𝔫 R s V rs (K.B₃ * ε) Cb
        (Real.exp (-(3 * δ₂ * (C.M * C.R n)))) Ψ := by
  obtain ⟨εs, rs, δ₂, Cb, ϱ, hεs, hrs, hδ₂, hCb, H⟩ :=
    hk.exists_isFreeWeightedAction hL hbg hmK hR₂ hR ha ha₁ hB₃
  refine ⟨εs, rs, δ₂, Cb, ϱ, hεs, hrs, hδ₂, hCb, ?_⟩
  intro eMc hMc hϱ C n ℓ P X 𝔫 R s V hS hX hV ε hε hεs' hp
  obtain ⟨Ψ, hΨ⟩ := H eMc hMc hϱ C hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _
    (CubeGrid.isUnion_unionSites X) _ ε hε hεs' hp (1 - ℓ.boxActionWeight X) fun p ↦ by
      have := Label.boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p
      rw [Pi.sub_apply, Pi.one_apply, abs_le]
      constructor <;> linarith [this.1, this.2]
  rw [← hS.cubeTest_eq] at hΨ
  refine ⟨_, hΨ.isBoxBoundaryAction hX ?_ hS.M₁_le hV hrs.le
    (mul_nonneg K.B₃_pos.le hε) hCb hδ₂.le⟩
  rw [hS.cubeTest_eq]
  exact hS.eMc_le_eM₂

end CoreLean.WilsonLoop
