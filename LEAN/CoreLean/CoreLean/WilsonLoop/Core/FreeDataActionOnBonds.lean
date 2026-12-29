module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.FreeDataAction
public import CoreLean.WilsonLoop.Core.LieCForm
public import CoreLean.WilsonLoop.Core.PolarisationDictionary

/-!
# The least action near a field, for the variations on a set of bonds

Core `prop:box-denominator`, "The exponent", uses the function `Φ` of `prop:free-data`
(`CubeTestParams.IsFreeDataAction`) for the variations `B` on the free bonds of the box, continued
by zero.  This file composes `Φ` with the extension by zero from a set `s` of bonds which meet the
box (`GaugeGroup.extendLieC`), and restates its properties for the fields `s → 𝔤^c`.

## Main statements

In the namespace `CoreLean.WilsonLoop.CubeTestParams.IsFreeDataAction`, for `Φ ∘ extendLieC`:

* `analyticOnNhd_comp_extendLieC`, `comp_extendLieC_zero`: it is holomorphic, and zero at `0`.
* `norm_fderiv_comp_extendLieC_single_le`: the derivative in the direction of one bond.
* `comp_extendLieC_toLieC`: at a real `B` it is the increment of the least action.
* `fderiv_fderiv_comp_extendLieC_toLieC`: its second derivative at `0` is the bracket `𝖰` of
  `lem:free-hessian`.

## References

* Core, `prop:free-data` ("The function"), `prop:box-denominator` ("The exponent"),
  `lem:data-action`, `lem:free-hessian`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace GaugeGroup

section Extend

variable {ι : Type*} {hG : G.LieInput} {s : Finset ι}

theorem extendLieC_mem_rowPolydiscC [Fintype ι] {A : ↥s → G.lieCSubmodule hG} {r : ℝ}
    (hA : ‖A‖ ≤ r) : extendLieC hG s A ∈ RetainedVariational.rowPolydiscC G ι r :=
  ⟨extendLieC_mem_lieC A, (norm_extendLieC_le A).trans hA⟩

/-- A field on `s` with values in `𝔤` lies in the real polydisc. -/
theorem extendLieC_toLieC_mem_rowPolydisc [Fintype ι] {B : ↥s → LieSpace hG} {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ b, ‖LieSpace.val (B b)‖ ≤ r) :
    extendLieC hG s (fun b ↦ LieSpace.toLieC hG (B b)) ∈
      RetainedVariational.rowPolydisc G ι r :=
  ⟨fun b ↦ by
    rw [extendLieC_toLieC]
    exact LieSpace.val_mem _, (norm_extendLieC_le _).trans ((pi_norm_le_iff_of_nonneg hr).2 hB)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Φ : (ι → Matrix (Fin N) (Fin N) ℂ) → E}

/-- A function which is holomorphic on the closed polydisc of the fields with values in `𝔤^c` is so
in the fields on `s`. -/
theorem analyticOnNhd_comp_extendLieC [Fintype ι] {r : ℝ}
    (h : AnalyticOnNhd ℂ Φ (RetainedVariational.rowPolydiscC G ι r)) :
    AnalyticOnNhd ℂ (fun A ↦ Φ (extendLieC hG s A)) (Metric.closedBall 0 r) := fun A hA ↦
  (h _ (extendLieC_mem_rowPolydiscC (mem_closedBall_zero_iff.1 hA))).comp
    ((extendLieC hG s).analyticAt A)

/-- A bound of the derivative in the direction of the fields on one bond of `s` is one in the
coordinate of the bond. -/
theorem norm_fderiv_comp_extendLieC_single_le_of_forall [Finite ι] [DecidableEq ι]
    {A : ↥s → G.lieCSubmodule hG}
    (hd : DifferentiableAt ℂ Φ (extendLieC hG s A)) (b : ↥s) {c : ℝ}
    (h : ∀ X : ι → Matrix (Fin N) (Fin N) ℂ, (∀ b', X b' ∈ G.lieC) → (∀ b' ≠ b.1, X b' = 0) →
      ‖fderiv ℂ Φ (extendLieC hG s A) X‖ ≤ c * ‖X b‖) (w : G.lieCSubmodule hG) :
    ‖fderiv ℂ (fun A ↦ Φ (extendLieC hG s A)) A (Pi.single b w)‖ ≤ c * ‖w‖ := by
  have := Fintype.ofFinite ι
  have hd := hd.hasFDerivAt.comp A (extendLieC hG s).hasFDerivAt
  rw [show fderiv ℂ (fun A ↦ Φ (extendLieC hG s A)) A = _ from hd.fderiv,
    ContinuousLinearMap.comp_apply]
  refine (h _ (extendLieC_mem_lieC _) fun b' hb' ↦ ?_).trans_eq ?_
  · by_cases hb : b' ∈ s
    · rw [extendLieC_apply_of_mem _ hb, Pi.single_eq_of_ne fun h ↦ hb' (congrArg Subtype.val h)]
      rfl
    · exact extendLieC_apply_of_notMem _ hb
  · rw [extendLieC_apply_of_mem _ b.2, Pi.single_eq_same]
    rfl

end Extend

end GaugeGroup

namespace WilsonLoop

open GaugeGroup

/-- The field of the chart, `e^{iB} V` with `B` on `s` extended by zero, bond by bond. -/
theorem coe_expField_extend {hG : G.LieInput} {m : ℕ} [NeZero m] {s : Finset (Fin 4 × Site m)}
    (V : GField G m) (B : ↥s → LieSpace hG) (b : Fin 4 × Site m) :
    (expField hG V (Function.extend Subtype.val B 0) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      expU (Complex.I • extendLieC hG s (fun b ↦ LieSpace.toLieC hG (B b)) b) * V b.1 b.2 := by
  rw [extendLieC_toLieC, expField_apply, Subgroup.coe_mul, LieSpace.coe_expChart]

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {m R₁ : ℕ}
  {V : GField G (C.cellNum n)} {α r Cg : ℝ}
  {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}

namespace CubeTestParams.IsFreeDataAction

variable (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ)
  {s : Finset (Fin 4 × Site (C.cellNum n))}
include h

theorem comp_extendLieC_zero : Φ (extendLieC P.hG s 0) = 0 := by
  rw [map_zero, h.zero]

/-- `Φ` is holomorphic on the closed polydisc of the fields on `s`. -/
theorem analyticOnNhd_comp_extendLieC :
    AnalyticOnNhd ℂ (fun A ↦ Φ (extendLieC P.hG s A)) (Metric.closedBall 0 r) :=
  GaugeGroup.analyticOnNhd_comp_extendLieC h.analytic

/-- **The derivative of `Φ` in the direction of one bond of `s`** (Core `lem:data-action`(ii)). -/
theorem norm_fderiv_comp_extendLieC_single_le (hs : s ⊆ C.bondsMeeting n hn Λ) (hC : 0 ≤ Cg)
    {A : ↥s → G.lieCSubmodule P.hG} (hA : ‖A‖ ≤ r) (b : ↥s) (w : G.lieCSubmodule P.hG) :
    ‖fderiv ℂ (fun A ↦ Φ (extendLieC P.hG s A)) A (Pi.single b w)‖ ≤
      Cg * (α + ‖A‖) * ‖w‖ := by
  have hA' := extendLieC_mem_rowPolydiscC (s := s) hA
  exact norm_fderiv_comp_extendLieC_single_le_of_forall (h.analytic _ hA').differentiableAt b
    (fun X hX hXb ↦ (h.gradient _ hA' b (hs b.2) X hX hXb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (norm_extendLieC_le A) α) hC) (norm_nonneg _))) w

/-- **At a real `B` on `s` the function `Φ` is the increment of the least action** (Core
`prop:free-data`, "The function"). -/
theorem comp_extendLieC_toLieC {B : ↥s → LieSpace P.hG} (hr : 0 ≤ r)
    (hB : ∀ b, ‖LieSpace.val (B b)‖ ≤ r) :
    Φ (extendLieC P.hG s fun b ↦ LieSpace.toLieC P.hG (B b)) =
      ((P.freeAction 𝔱 n hn Z (expField P.hG V (Function.extend Subtype.val B 0)) -
        P.freeAction 𝔱 n hn Z V : ℝ) : ℂ) :=
  (h.real _ (extendLieC_toLieC_mem_rowPolydisc hr hB) _ (coe_expField_extend V B)).2

/-- **The second derivative of `Φ` at `0` on the real fields on `s`** is the bracket `𝖰` of
`lem:free-hessian` at the extension by zero (Core `eq:data-expansion`). -/
theorem fderiv_fderiv_comp_extendLieC_toLieC (hr : 0 ≤ r) (hs : s ⊆ C.bondsMeeting n hn Λ)
    (δ : ↥s → LieSpace P.hG) :
    fderiv ℂ (fderiv ℂ fun A ↦ Φ (extendLieC P.hG s A)) 0
        (fun b ↦ LieSpace.toLieC P.hG (δ b)) (fun b ↦ LieSpace.toLieC P.hG (δ b)) =
      P.freeHessian 𝔱 n hn Z m R₁ V (Function.extend Subtype.val δ 0) := by
  have h₀ : AnalyticAt ℂ Φ (extendLieC P.hG s 0) :=
    h.analytic _ (extendLieC_mem_rowPolydiscC (norm_zero.trans_le hr))
  rw [ContinuousLinearMap.fderiv_fderiv_comp_right_apply _ h₀.contDiffAt, map_zero,
    funext (extendLieC_toLieC δ)]
  exact h.hessian (Function.extend Subtype.val δ 0) fun b hb ↦
    Function.extend_val_apply' fun h' ↦ hb (hs h')

end CubeTestParams.IsFreeDataAction

end WilsonLoop

end CoreLean
