module

public import CoreLean.WilsonLoop.Core.BoxExpansion
public import CoreLean.WilsonLoop.Core.BoxExponentBounds
public import CoreLean.WilsonLoop.Core.FreeDataActionOnBonds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.ExtendByZero

/-!
# The second order of the exponent of the box

Core `prop:box-denominator`, "The exponent": in the chart of the box the exponent is
`F = Φ - Φ_{1-ζ}`, with the function `Φ` of `prop:free-data` at the background `V^r_Λ`, on the free
bonds, and the boundary action `Φ_{1-ζ}`.  Its form of the second order is `H₂ = 𝖰 - D²Φ_{1-ζ}(0)`,
with the bracket `𝖰` of `lem:free-hessian`, and the bounds of `𝖰` give those of `H₂`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.sum_norm_toLieC_sq_le`: the operator norms against the norm of `𝔤`.
* `CoreLean.WilsonLoop.Label.IsBoxBoundaryAction.isBoxExpansion`: the expansion at the box
  (`Label.IsBoxExpansion`), from the least action (`CubeTestParams.IsFreeDataAction`), the boundary
  action and the bounds of `𝖰`.

## References

* Core, `prop:box-denominator` ("The exponent"), `prop:free-data`, `lem:free-hessian`,
  `lem:data-action`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- The sum of the squares of the operator norms of a field with values in `𝔤` is at most `N` times
that of the squares of the norm of `𝔤` (Core `def:norms`(v), `|A| = (tr A²)^{1/2}`). -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.sum_norm_toLieC_sq_le {ι : Type*} [Fintype ι]
    (δ : ι → LieSpace hG) :
    ∑ b, ‖LieSpace.toLieC hG (δ b)‖ ^ 2 ≤ N * ∑ b, ‖δ b‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  calc ‖LieSpace.toLieC hG (δ b)‖ ^ 2 ≤ (Real.sqrt N * ‖δ b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (LieSpace.norm_val_le _) 2
    _ = N * ‖δ b‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {C : CubeSystem} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)}
  {rΨ αΨ C₀ κ : ℝ} {Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ}

/-- **The expansion of the exponent at the box** (Core `prop:box-denominator`, "The exponent"): let
`Φ` be the least action near the background `V^r_Λ` (`prop:free-data`, "The function"),
`Ψ = Φ_{1-ζ}` the boundary action, and `𝖰` the bracket of `lem:free-hessian` at `V^r_Λ`, with
`|𝖰(δ)| ≤ C_Q ‖δ‖₂²`, and `Re 𝖰(δ) ≥ (κ₂ + e) ‖δ‖₂²` for `δ` on the free bonds.  If `e` bounds the
second derivative of `Ψ`, then `Φ - Ψ` satisfies the hypotheses of the expansion, and its form of
the second order lies between `κ₂ ‖δ‖₂²` and `C_H ‖δ‖₂²`, `C_H ≥ C_Q + e`. -/
theorem Label.IsBoxBoundaryAction.isBoxExpansion
    (h : ℓ.IsBoxBoundaryAction P X 𝔫 R s V rΨ αΨ C₀ κ Ψ)
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    {m R₁ : ℕ} {αΦ rΦ Cg : ℝ} {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hΦ : 𝔫.cubeTest.IsFreeDataAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) m R₁ (ℓ.boxBackgroundAt P X 𝔫 R s V) αΦ rΦ Cg Φ)
    {r α C_G κ₂ C_Q C_H e : ℝ} (hr : 0 < r) (hrΨ : r ≤ rΨ) (hrΦ : r ≤ rΦ) (hα : 0 ≤ α)
    (hαΨ : αΨ ≤ α) (hαΦ : αΦ ≤ α) (hC : 0 ≤ C₀) (hκ : 0 ≤ κ) (hCg : 0 ≤ Cg) (hCG : Cg ≤ C_G)
    (hup : ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace hG,
      ‖𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) m R₁
        (ℓ.boxBackgroundAt P X 𝔫 R s V) δ‖ ≤ C_Q * ∑ b, ‖δ b‖ ^ 2)
    (hlow : ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace hG,
      (∀ b, δ b ≠ 0 → b ∈ ℓ.boxFreeBonds P X R) → (κ₂ + e) * ∑ b, ‖δ b‖ ^ 2 ≤
        (𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) m R₁
          (ℓ.boxBackgroundAt P X 𝔫 R s V) δ).re)
    (he : C₀ * (α + r) * κ * #(ℓ.boxFreeBonds P X R) / r * N ≤ e) (hH : C_Q + e ≤ C_H) :
    ℓ.IsBoxExpansion P X 𝔫 R s V r α C_G C₀ κ κ₂ C_H
      (fun A ↦ Φ (extendLieC hG (ℓ.boxFreeBonds P X R) A)) Ψ := by
  have hs : ℓ.boxFreeBonds P X R ⊆
      C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) := sdiff_subset
  have hΨ := h.mono hrΨ hαΨ hC hκ
  have hreal (B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG) (hB : ∀ b, ‖LieSpace.val (B b)‖ ≤ r) :
      Φ (extendLieC hG (ℓ.boxFreeBonds P X R) fun b ↦ LieSpace.toLieC hG (B b)) =
        ((𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxChartField P X 𝔫 R s hG V B) -
          𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ) := by
    rw [Label.boxChartField_eq_expField hV]
    exact hΦ.comp_extendLieC_toLieC (hr.le.trans hrΦ) fun b ↦ (hB b).trans hrΦ
  have hsplit := hΨ.isExponentSplitting hV hr hα hC hκ (hCg.trans hCG)
    (hΦ.analyticOnNhd_comp_extendLieC.mono (Metric.closedBall_subset_closedBall hrΦ))
    hΦ.comp_extendLieC_zero
    (fun B hB b w ↦ (hΦ.norm_fderiv_comp_extendLieC_single_le hs hCg (hB.trans hrΦ) b w).trans
      (by grw [hαΦ, hCG])) hreal
  -- `H₂(δ) = Re 𝖰(δ) - Re D²Ψ(0)[δ, δ]`, and the second term is at most `e ‖δ‖₂²`.
  have hform (δ : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG) :
      secondOrderForm (fun B ↦ Φ (extendLieC hG (ℓ.boxFreeBonds P X R) B) - Ψ B)
          (LieSpace.toLieC hG) δ =
        (𝔫.cubeTest.freeHessian 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) m R₁
          (ℓ.boxBackgroundAt P X 𝔫 R s V) (Function.extend Subtype.val δ 0)).re -
        (fderiv ℂ (fderiv ℂ Ψ) 0 (fun b ↦ LieSpace.toLieC hG (δ b))
          fun b ↦ LieSpace.toLieC hG (δ b)).re := by
    rw [secondOrderForm_apply, hsplit.fderiv_fderiv_sub_zero, sub_apply, sub_apply, Complex.sub_re]
    exact congrArg (fun z : ℂ ↦ z.re - _)
      (hΦ.fderiv_fderiv_comp_extendLieC_toLieC (hr.le.trans hrΦ) hs δ)
  have hbd (δ : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG) :
      |(fderiv ℂ (fderiv ℂ Ψ) 0 (fun b ↦ LieSpace.toLieC hG (δ b))
        fun b ↦ LieSpace.toLieC hG (δ b)).re| ≤ e * ∑ b, ‖δ b‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((hsplit.norm_fderiv_fderiv_right_le _).trans ?_)
    rw [Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_left (LieSpace.sum_norm_toLieC_sq_le δ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  refine ⟨hsplit, fun B hB ↦ ?_, fun δ ↦ ?_, fun δ ↦ ?_⟩
  · rw [hreal B hB]
    exact hΨ.ofReal_boxWeightAction_sub B hB
  · have h₁ := hlow (Function.extend Subtype.val δ 0) fun b hb ↦
      by_contra fun h' ↦ hb (Function.extend_val_apply' h')
    rw [Subtype.val_injective.sum_norm_pow_extend_zero _ two_ne_zero] at h₁
    rw [hform]
    linarith [(abs_le.1 (hbd δ)).2]
  · have h₁ := (Complex.re_le_norm _).trans (hup (Function.extend Subtype.val δ 0))
    rw [Subtype.val_injective.sum_norm_pow_extend_zero _ two_ne_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ ∑ b, ‖δ b‖ ^ 2)
    rw [hform]
    linarith [(abs_le.1 (hbd δ)).1]

end CoreLean.WilsonLoop
