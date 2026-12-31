module

public import CoreLean.AverageHolo
public import CoreLean.Differences
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The derivative of a moved and transformed configuration

For a curve of moves `e^{iaA_t}U` with `A₀ = 0` and a curve of gauge transformations `g_t` with
`g₀ = 1` and the derivative `iκ`, the derivative of `(e^{iaA_t}U)^{g_t}` at `t = 0`, multiplied by
`U⁻¹`, is `ia(A' - D_Uκ)` (Core, `eq:flow-derivative`: "the derivative of the transforms
`W^{e^{iσκ}}`, multiplied by `W⁻¹`, is `-ia₀D_Wκ`").

## Main statements

* `CoreLean.WilsonLoop.hasDerivAt_gauge_moveC`.

## References

* Core `eq:flow-derivative`, `lem:collar-flow`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The derivative of the inverse of a curve of invertible matrices which starts at `1`. -/
private theorem hasDerivAt_inv_of_eq_one {g : ℂ → Matˣ} {g' : Mat} (h₀ : g 0 = 1)
    (hg : HasDerivAt (fun t ↦ (g t : Mat)) g' 0) :
    HasDerivAt (fun t ↦ ((g t)⁻¹ : Matˣ).val) (-g') 0 := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : Matˣ)).comp_hasDerivAt_of_eq (0 : ℂ) hg
    (by rw [h₀])
  have he : (fun t ↦ ((g t)⁻¹ : Matˣ).val) = Ring.inverse ∘ fun t ↦ (g t : Mat) :=
    funext fun t ↦ (Ring.inverse_unit (g t)).symm
  rw [he]
  convert h using 1
  simp

/-- **The derivative of a moved and transformed configuration** (Core, `eq:flow-derivative`): for
moves `A_t` with `A₀ = 0` and the derivative `A'`, and transformations `g_t` with `g₀ = 1` and the
derivative `iκ`, the derivative of `(e^{iaA_t}U)^{g_t}` at `0` is `ia(A' - D_Uκ)U`. -/
theorem hasDerivAt_gauge_moveC {a : ℂ} (ha : a ≠ 0) (U : Config N n) {A : ℂ → Form1 N n}
    {A' : Form1 N n} {g : ℂ → Site n → Matˣ} {κ : Site n → Mat} (hA₀ : A 0 = 0)
    (hg₀ : g 0 = 1) {μ : Fin 4} {x : Site n} (hA : HasDerivAt (fun t ↦ A t μ x) (A' μ x) 0)
    (hg : ∀ y, y = x ∨ y = x + unit n μ →
      HasDerivAt (fun t ↦ (g t y : Mat)) (Complex.I • κ y) 0) :
    HasDerivAt (fun t ↦ (((AverageHolo.moveC U (a • A t)).gauge (g t)) μ x : Mat))
      ((Complex.I * a) • (A' μ x - D0 a U κ μ x) * (U μ x : Mat)) 0 := by
  have h₁ := hg x (.inl rfl)
  have h₂ := hasDerivAt_inv_of_eq_one (g := fun t ↦ g t (x + unit n μ)) (by rw [hg₀]; rfl)
    (hg _ (.inr rfl))
  have h₃ : HasDerivAt (fun t ↦ (expU (Complex.I • a • A t μ x) : Mat))
      (Complex.I • a • A' μ x) 0 := by
    simp only [expU_val]
    have h := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Mat)).comp_hasDerivAt_of_eq (0 : ℂ)
      ((hA.const_smul a).const_smul Complex.I) (by simp [hA₀])
    exact h
  have h := (h₁.mul (h₃.mul_const (U μ x : Mat))).mul h₂
  have he : (fun t ↦ (((AverageHolo.moveC U (a • A t)).gauge (g t)) μ x : Mat)) =
      fun t ↦ (g t x : Mat) * ((expU (Complex.I • a • A t μ x) : Mat) * (U μ x : Mat)) *
        ((g t (x + unit n μ))⁻¹ : Matˣ).val := by
    funext t
    simp only [Config.gauge, AverageHolo.moveC, Units.val_mul, Pi.smul_apply]
  rw [he]
  refine h.congr_deriv ?_
  have e₀ : (expU (Complex.I • a • A 0 μ x) : Mat) = 1 := by simp [hA₀]
  have e₁ : (g 0 x : Mat) = 1 := by rw [hg₀]; rfl
  have e₂ : ((g 0 (x + unit n μ))⁻¹ : Matˣ).val = 1 := by rw [hg₀]; simp
  have e₃ : ((U μ x)⁻¹ : Matˣ).val * (U μ x : Mat) = 1 := by rw [← Units.val_mul]; simp
  simp only [Pi.mul_apply]
  rw [e₀, e₁, e₂]
  have e₄ : (Complex.I * a) • (D0 a U κ μ x * (U μ x : Mat)) =
      Complex.I • ((U μ x : Mat) * κ (x + unit n μ)) - Complex.I • (κ x * (U μ x : Mat)) := by
    rw [D0, Dfw, Ad, smul_mul_assoc, smul_smul, mul_inv_cancel_right₀ ha, sub_mul, mul_assoc,
      e₃, mul_one, smul_sub]
  have e₅ : (Complex.I * a) • (A' μ x - D0 a U κ μ x) * (U μ x : Mat) =
      (Complex.I * a) • (A' μ x * (U μ x : Mat)) -
        (Complex.I * a) • (D0 a U κ μ x * (U μ x : Mat)) := by
    rw [smul_mul_assoc, sub_mul, smul_sub]
  rw [e₅, e₄]
  simp only [one_mul, mul_one, smul_mul_assoc, smul_smul, mul_neg, mul_smul_comm]
  abel

end CoreLean.WilsonLoop
