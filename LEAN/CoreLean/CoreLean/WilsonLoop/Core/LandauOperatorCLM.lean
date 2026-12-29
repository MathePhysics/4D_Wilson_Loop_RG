module

public import CoreLean.WilsonLoop.Core.LandauOperatorRealForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PhaseTwist
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell

/-!
# The Landau operators as continuous linear maps

The operators `Δ'_𝖺`, `R` and `Δ_𝖺` (Core `def:operators`(ii)–(iv)) of finite-dimensional inner
product spaces as continuous linear maps, with their norms. They commute with the two changes of
coordinates of the fibres: the passage from the functions on a cell to the Hilbert space
`ℓ²(cell, 𝔤^c)` (`RealForm.cellL`), and the change of the phases (`phaseTwist`).

## Main definitions

* `constraintLaplacianL`, `averageInverseSqL`, `landauProjectionL`, `landauOperatorL`.
* `averageCovarianceL`, `minimiserL`: `Q Δ⁻¹ Q^*` and `Δ⁻¹ Q^* (Q Δ⁻¹ Q^*)⁻¹`.

## Main statements

* `constraintLaplacianL_smul_smul`, `averageInverseSqL_smul_smul`, `landauProjectionL_smul_smul`,
  `landauOperatorL_smul_smul`, `averageCovarianceL_smul`, `minimiserL_smul`: the operators in other
  units. A change of the units brings the coefficients `a` and `b` to `1`.
* `RealForm.cellL_constraintLaplacian`, `RealForm.cellL_averageInverseSq`,
  `RealForm.cellL_landauOperator`, `RealForm.cellL_averageCovariance`.
* `phaseTwist_constraintLaplacianL`, `phaseTwist_averageInverseSqL`, `phaseTwist_landauOperatorL`,
  `phaseTwist_averageCovarianceL`, `phaseTwist_minimiserL`.

## References

* Core `def:operators`(ii)–(iv); Supplement `S-sec:symbols`.
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

section RCLike

variable {𝕜 X Y Yb Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Yb] [InnerProductSpace 𝕜 Yb] [FiniteDimensional 𝕜 Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] [CompleteSpace Z]

/-- **`Δ'_𝖺 = D^*D + a P^*P`** (`constraintLaplacian`) as a continuous linear map. -/
def constraintLaplacianL (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) (a : ℝ) : Y →L[𝕜] Y :=
  adjoint D ∘L D + (a : 𝕜) • (adjoint P ∘L P)

/-- **`P G'² P^*`** (`LinearMap.averageInverseSq` of `Δ'_𝖺`) as a continuous linear map. -/
def averageInverseSqL (T : Y →L[𝕜] Y) (P : Y →L[𝕜] Yb) : Yb →L[𝕜] Yb :=
  P ∘L Ring.inverse T ∘L Ring.inverse T ∘L adjoint P

/-- **`R = 1 - G' P^* (P G'² P^*)⁻¹ P G'`** (`landauProjection`) as a continuous linear map. -/
def landauProjectionL (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) (a : ℝ) : Y →L[𝕜] Y :=
  .id 𝕜 Y - Ring.inverse (constraintLaplacianL D P a) ∘L adjoint P ∘L
    Ring.inverse (averageInverseSqL (constraintLaplacianL D P a) P) ∘L P ∘L
      Ring.inverse (constraintLaplacianL D P a)

/-- **`Δ_𝖺 = h + D R D^* + b Q^*Q`** (`landauOperator`) as a continuous linear map. -/
def landauOperatorL (h : X →L[𝕜] X) (D : Y →L[𝕜] X) (Q : X →L[𝕜] Z) (P : Y →L[𝕜] Yb) (a b : ℝ) :
    X →L[𝕜] X :=
  h + D ∘L landauProjectionL D P a ∘L adjoint D + (b : 𝕜) • (adjoint Q ∘L Q)

/-- **`Q Δ⁻¹ Q^*`** (`LinearMap.averageCovariance`) as a continuous linear map. -/
def averageCovarianceL (T : X →L[𝕜] X) (Q : X →L[𝕜] Z) : Z →L[𝕜] Z :=
  Q ∘L Ring.inverse T ∘L adjoint Q

/-- **The minimiser `Δ⁻¹ Q^* (Q Δ⁻¹ Q^*)⁻¹`** of `⟪x, Δ x⟫` under `Q x = z` as a continuous linear
map. -/
def minimiserL (T : X →L[𝕜] X) (Q : X →L[𝕜] Z) : Z →L[𝕜] X :=
  Ring.inverse T ∘L adjoint Q ∘L Ring.inverse (averageCovarianceL T Q)

theorem coe_constraintLaplacianL (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) (a : ℝ) :
    (constraintLaplacianL D P a : Y →ₗ[𝕜] Y) =
      constraintLaplacian (D : Y →ₗ[𝕜] X) (P : Y →ₗ[𝕜] Yb) a := by
  rw [constraintLaplacian, adjoint_toLinearMap, adjoint_toLinearMap]
  rfl

theorem coe_averageInverseSqL (T : Y →L[𝕜] Y) (P : Y →L[𝕜] Yb) :
    (averageInverseSqL T P : Yb →ₗ[𝕜] Yb) =
      LinearMap.averageInverseSq (T : Y →ₗ[𝕜] Y) (P : Y →ₗ[𝕜] Yb) := by
  rw [LinearMap.averageInverseSq, adjoint_toLinearMap, ← coe_ringInverse]
  rfl

theorem coe_landauProjectionL (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) (a : ℝ) :
    (landauProjectionL D P a : Y →ₗ[𝕜] Y) =
      landauProjection (D : Y →ₗ[𝕜] X) (P : Y →ₗ[𝕜] Yb) a := by
  rw [landauProjection, ← coe_constraintLaplacianL, ← coe_averageInverseSqL, ← coe_ringInverse,
    ← coe_ringInverse, adjoint_toLinearMap]
  rfl

theorem coe_landauOperatorL (h : X →L[𝕜] X) (D : Y →L[𝕜] X) (Q : X →L[𝕜] Z) (P : Y →L[𝕜] Yb)
    (a b : ℝ) :
    (landauOperatorL h D Q P a b : X →ₗ[𝕜] X) =
      landauOperator (h : X →ₗ[𝕜] X) (D : Y →ₗ[𝕜] X) (Q : X →ₗ[𝕜] Z) (P : Y →ₗ[𝕜] Yb) a b := by
  rw [landauOperator, ← coe_landauProjectionL, adjoint_toLinearMap, adjoint_toLinearMap]
  rfl

/-! ### The units -/

section Units

variable (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb) {r c a : ℝ}

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Z] in
theorem adjoint_ofReal_smul_comp_ofReal_smul (r : ℝ) (A : X →L[𝕜] Z) :
    adjoint ((r : 𝕜) • A) ∘L ((r : 𝕜) • A) = ((r ^ 2 : ℝ) : 𝕜) • (adjoint A ∘L A) := by
  rw [map_smulₛₗ, RCLike.conj_ofReal, smul_comp, comp_smul, smul_smul, ← RCLike.ofReal_mul, sq]

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb] in
/-- **`Δ'_𝖺` in other units**: with `D` and `P` multiplied by `r` and `c`, `c² = r² a`, it is
`r² Δ'_𝖺`, with the coefficient `1`. -/
theorem constraintLaplacianL_smul_smul (hc : c ^ 2 = r ^ 2 * a) :
    constraintLaplacianL ((r : 𝕜) • D) ((c : 𝕜) • P) 1 =
      ((r ^ 2 : ℝ) : 𝕜) • constraintLaplacianL D P a := by
  rw [constraintLaplacianL, constraintLaplacianL, adjoint_ofReal_smul_comp_ofReal_smul,
    adjoint_ofReal_smul_comp_ofReal_smul, hc, RCLike.ofReal_one, one_smul, smul_add, smul_smul,
    RCLike.ofReal_mul]

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb] in
/-- `P G'² P^*` in other units. -/
theorem averageInverseSqL_smul_smul (T : Y →L[𝕜] Y) {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    averageInverseSqL ((t : 𝕜) • T) ((c : 𝕜) • P) =
      ((c ^ 2 * (t ^ 2)⁻¹ : ℝ) : 𝕜) • averageInverseSqL T P := by
  have ht' : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 ht
  rw [averageInverseSqL, averageInverseSqL, map_smulₛₗ, RCLike.conj_ofReal, Ring.inverse_smul ht']
  simp only [smul_comp, comp_smul, smul_smul]
  congr 1
  push_cast
  field_simp

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Z] in
/-- `Q Δ⁻¹ Q^*` in other units. -/
theorem averageCovarianceL_smul (T : X →L[𝕜] X) (Q : X →L[𝕜] Z) {t : ℝ} (ht : t ≠ 0) :
    averageCovarianceL ((t : 𝕜) • T) Q = ((t⁻¹ : ℝ) : 𝕜) • averageCovarianceL T Q := by
  rw [averageCovarianceL, averageCovarianceL, Ring.inverse_smul (RCLike.ofReal_ne_zero.2 ht)]
  simp only [smul_comp, comp_smul, RCLike.ofReal_inv]

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Z] in
/-- **The minimiser does not depend on the units.** -/
theorem minimiserL_smul (T : X →L[𝕜] X) (Q : X →L[𝕜] Z) {t : ℝ} (ht : t ≠ 0) :
    minimiserL ((t : 𝕜) • T) Q = minimiserL T Q := by
  have ht' : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 ht
  rw [minimiserL, minimiserL, averageCovarianceL_smul T Q ht, Ring.inverse_smul ht',
    Ring.inverse_smul (RCLike.ofReal_ne_zero.2 (inv_ne_zero ht)), RCLike.ofReal_inv, inv_inv]
  simp only [smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ ht', one_smul]

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb] in
/-- **`R` does not depend on the units.** -/
theorem landauProjectionL_smul_smul (hr : r ≠ 0) (hc0 : c ≠ 0) (hc : c ^ 2 = r ^ 2 * a) :
    landauProjectionL ((r : 𝕜) • D) ((c : 𝕜) • P) 1 = landauProjectionL D P a := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hr' : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hr
  have hc' : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hc0
  rw [landauProjectionL, landauProjectionL, constraintLaplacianL_smul_smul D P hc,
    averageInverseSqL_smul_smul P _ hr2, map_smulₛₗ, RCLike.conj_ofReal,
    Ring.inverse_smul (RCLike.ofReal_ne_zero.2 hr2),
    Ring.inverse_smul (RCLike.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hc0)
      (inv_ne_zero (pow_ne_zero 2 hr2))))]
  simp only [smul_comp, comp_smul, smul_smul]
  congr 1
  convert one_smul 𝕜 _ using 2
  push_cast
  field_simp

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb]
  [FiniteDimensional 𝕜 Z] in
/-- **`Δ_𝖺` in other units**: `r² Δ_𝖺` for `b = r⁻²` is the operator of `r² h`, `r D`, `Q` and
`c P`, `c² = r² a`, with both coefficients `1`. -/
theorem landauOperatorL_smul_smul (h : X →L[𝕜] X) (Q : X →L[𝕜] Z) (hr : r ≠ 0) (hc0 : c ≠ 0)
    (hc : c ^ 2 = r ^ 2 * a) :
    landauOperatorL (((r ^ 2 : ℝ) : 𝕜) • h) ((r : 𝕜) • D) Q ((c : 𝕜) • P) 1 1 =
      ((r ^ 2 : ℝ) : 𝕜) • landauOperatorL h D Q P a (r ^ 2)⁻¹ := by
  have hr2 : ((r ^ 2 : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (pow_ne_zero 2 hr)
  rw [landauOperatorL, landauOperatorL, landauProjectionL_smul_smul D P hr hc0 hc, smul_add,
    smul_add, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr), map_smulₛₗ,
    RCLike.conj_ofReal]
  simp only [smul_comp, comp_smul, smul_smul, sq, RCLike.ofReal_mul]

end Units

end RCLike

/-! ### The functions on a cell -/

section Cell

variable {E V D₁ D₂ D₃ D₄ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V] (e : RealForm E V)
  [Fintype D₁] [Fintype D₂] [Fintype D₃] [Fintype D₄]

local notation "cell " D:max => RealForm.piLp (fun _ : D ↦ e) 2

theorem _root_.RealForm.cellL_constraintLaplacian (D : (D₁ → V) →ₗ[ℂ] (D₂ → V))
    (P : (D₁ → V) →ₗ[ℂ] (D₃ → V)) (a : ℝ) :
    e.cellL e ((cell D₁).constraintLaplacian (cell D₂) (cell D₃) D P a) =
      constraintLaplacianL (e.cellL e D) (e.cellL e P) a := by
  rw [RealForm.constraintLaplacian, constraintLaplacianL, map_add, map_smul, e.adjoint_cellL,
    e.adjoint_cellL, ← e.cellL_comp, ← e.cellL_comp]
  rfl

theorem _root_.RealForm.cellL_averageInverseSq (T : Module.End ℂ (D₁ → V))
    (P : (D₁ → V) →ₗ[ℂ] (D₃ → V)) :
    e.cellL e ((cell D₁).averageInverseSq (cell D₃) T P) =
      averageInverseSqL (e.cellL e T) (e.cellL e P) := by
  rw [RealForm.averageInverseSq, averageInverseSqL, e.adjoint_cellL, ← e.cellL_ringInverse,
    ← e.cellL_comp, ← e.cellL_comp, ← e.cellL_comp]

theorem _root_.RealForm.cellL_averageCovariance (T : Module.End ℂ (D₂ → V))
    (Q : (D₂ → V) →ₗ[ℂ] (D₄ → V)) :
    e.cellL e ((cell D₂).averageCovariance (cell D₄) T Q) =
      averageCovarianceL (e.cellL e T) (e.cellL e Q) := by
  rw [RealForm.averageCovariance, averageCovarianceL, e.adjoint_cellL, ← e.cellL_ringInverse,
    ← e.cellL_comp, ← e.cellL_comp]

theorem _root_.RealForm.cellL_landauProjection (D : (D₁ → V) →ₗ[ℂ] (D₂ → V))
    (P : (D₁ → V) →ₗ[ℂ] (D₃ → V)) (a : ℝ) :
    e.cellL e ((cell D₁).landauProjection (cell D₂) (cell D₃) D P a) =
      landauProjectionL (e.cellL e D) (e.cellL e P) a := by
  rw [RealForm.landauProjection, landauProjectionL, ← e.cellL_constraintLaplacian,
    ← e.cellL_averageInverseSq, ← e.cellL_ringInverse, ← e.cellL_ringInverse, e.adjoint_cellL,
    ← e.cellL_id]
  simp only [← e.cellL_comp, ← map_sub]

theorem _root_.RealForm.cellL_landauOperator (h : Module.End ℂ (D₂ → V))
    (D : (D₁ → V) →ₗ[ℂ] (D₂ → V)) (Q : (D₂ → V) →ₗ[ℂ] (D₄ → V)) (P : (D₁ → V) →ₗ[ℂ] (D₃ → V))
    (a b : ℝ) :
    e.cellL e ((cell D₂).landauOperator (cell D₁) (cell D₃) (cell D₄) h D Q P a b) =
      landauOperatorL (e.cellL e h) (e.cellL e D) (e.cellL e Q) (e.cellL e P) a b := by
  rw [RealForm.landauOperator, landauOperatorL, ← e.cellL_landauProjection, e.adjoint_cellL,
    e.adjoint_cellL]
  simp only [← e.cellL_comp, ← map_smul, ← map_add]
  rfl

end Cell

/-! ### The change of the phases -/

section Twist

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V] {D₁ D₂ D₃ D₄ : Type*} [Fintype D₁] [Fintype D₂]
  [Fintype D₃] [Fintype D₄] {φ₁ : D₁ → StrongDual ℝ P} {φ₂ : D₂ → StrongDual ℝ P}
  {φ₃ : D₃ → StrongDual ℝ P} {φ₄ : D₄ → StrongDual ℝ P}

variable {D : P → PiLp 2 (fun _ : D₁ ↦ V) →L[ℂ] PiLp 2 fun _ : D₂ ↦ V}
  {h : P → PiLp 2 (fun _ : D₂ ↦ V) →L[ℂ] PiLp 2 fun _ : D₂ ↦ V}
  {Q : P → PiLp 2 (fun _ : D₂ ↦ V) →L[ℂ] PiLp 2 fun _ : D₄ ↦ V}
  {B : P → PiLp 2 (fun _ : D₁ ↦ V) →L[ℂ] PiLp 2 fun _ : D₃ ↦ V}

/-- **The change of the phases respects `Δ'_𝖺`.** -/
theorem phaseTwist_constraintLaplacianL (a : ℝ) :
    phaseTwist φ₁ φ₁ (fun p ↦ constraintLaplacianL (D p) (B p) a) =
      fun p ↦ constraintLaplacianL (phaseTwist φ₂ φ₁ D p) (phaseTwist φ₃ φ₁ B p) a := by
  simp only [constraintLaplacianL]
  rw [phaseTwist_add, phaseTwist_const_smul, phaseTwist_comp (φ' := φ₂), phaseTwist_adjoint,
    phaseTwist_comp (φ' := φ₃), phaseTwist_adjoint]

/-- **The change of the phases respects `P G'² P^*`.** -/
theorem phaseTwist_averageInverseSqL
    (T : P → PiLp 2 (fun _ : D₁ ↦ V) →L[ℂ] PiLp 2 fun _ : D₁ ↦ V) :
    phaseTwist φ₃ φ₃ (fun p ↦ averageInverseSqL (T p) (B p)) =
      fun p ↦ averageInverseSqL (phaseTwist φ₁ φ₁ T p) (phaseTwist φ₃ φ₁ B p) := by
  simp only [averageInverseSqL]
  rw [phaseTwist_comp (φ' := φ₁), phaseTwist_comp (φ' := φ₁), phaseTwist_comp (φ' := φ₁),
    phaseTwist_adjoint, phaseTwist_ringInverse]

/-- **The change of the phases respects `Q Δ⁻¹ Q^*`.** -/
theorem phaseTwist_averageCovarianceL :
    phaseTwist φ₄ φ₄ (fun p ↦ averageCovarianceL (h p) (Q p)) =
      fun p ↦ averageCovarianceL (phaseTwist φ₂ φ₂ h p) (phaseTwist φ₄ φ₂ Q p) := by
  simp only [averageCovarianceL]
  rw [phaseTwist_comp (φ' := φ₂), phaseTwist_comp (φ' := φ₂), phaseTwist_adjoint,
    phaseTwist_ringInverse]

/-- **The change of the phases respects the minimiser.** -/
theorem phaseTwist_minimiserL :
    phaseTwist φ₂ φ₄ (fun p ↦ minimiserL (h p) (Q p)) =
      fun p ↦ minimiserL (phaseTwist φ₂ φ₂ h p) (phaseTwist φ₄ φ₂ Q p) := by
  simp only [minimiserL]
  rw [phaseTwist_comp (φ' := φ₂), phaseTwist_comp (φ' := φ₄), phaseTwist_adjoint,
    phaseTwist_ringInverse, phaseTwist_ringInverse, phaseTwist_averageCovarianceL (φ₂ := φ₂)]

/-- **The change of the phases respects `R`.** -/
theorem phaseTwist_landauProjectionL (a : ℝ) :
    phaseTwist φ₁ φ₁ (fun p ↦ landauProjectionL (D p) (B p) a) =
      fun p ↦ landauProjectionL (phaseTwist φ₂ φ₁ D p) (phaseTwist φ₃ φ₁ B p) a := by
  simp only [landauProjectionL]
  rw [phaseTwist_sub, phaseTwist_id, phaseTwist_comp (φ' := φ₁), phaseTwist_comp (φ' := φ₃),
    phaseTwist_comp (φ' := φ₃), phaseTwist_comp (φ' := φ₁), phaseTwist_adjoint,
    phaseTwist_ringInverse, phaseTwist_ringInverse, phaseTwist_averageInverseSqL (φ₁ := φ₁),
    phaseTwist_constraintLaplacianL (φ₂ := φ₂) (φ₃ := φ₃)]

/-- **The change of the phases respects `Δ_𝖺`.** -/
theorem phaseTwist_landauOperatorL (a b : ℝ) :
    phaseTwist φ₂ φ₂ (fun p ↦ landauOperatorL (h p) (D p) (Q p) (B p) a b) =
      fun p ↦ landauOperatorL (phaseTwist φ₂ φ₂ h p) (phaseTwist φ₂ φ₁ D p)
        (phaseTwist φ₄ φ₂ Q p) (phaseTwist φ₃ φ₁ B p) a b := by
  simp only [landauOperatorL]
  rw [phaseTwist_add, phaseTwist_add, phaseTwist_const_smul, phaseTwist_comp (φ' := φ₄),
    phaseTwist_adjoint, phaseTwist_comp (φ' := φ₁), phaseTwist_comp (φ' := φ₁),
    phaseTwist_adjoint, phaseTwist_landauProjectionL (φ₂ := φ₂) (φ₃ := φ₃)]

end Twist

end CoreLean.WilsonLoop
