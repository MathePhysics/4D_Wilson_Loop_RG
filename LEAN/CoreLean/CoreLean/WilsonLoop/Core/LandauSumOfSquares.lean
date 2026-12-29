module

public import CoreLean.WilsonLoop.Core.LandauOperatorCLM
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The Landau operator as the square of one map, and its derivative

For `h = C^* C` and the coefficients `1` the operator `Δ_𝖺 = h + D R D^* + Q^* Q` of Core
`def:operators`(iv) is `T^* T` for the map `T x = (C x, R D^* x, Q x)`, since `R` is an orthogonal
projection. So `Δ_𝖺⁻¹ = T⁺ (T⁺)^*`, and the bounds of pseudo-inverses give those of `Δ_𝖺⁻¹`, of
`Q Δ_𝖺⁻¹ Q^*` and of the minimiser from the lower bounds of these operators.

The derivative of `T` along a family of data is bounded by those of `C`, `D`, `Q`, `P` and by the
lower bounds of `Δ'_𝖺` and `P G'² P^*`, without a bound of the norms of `C` and `D`
(`HasFDerivBound.landauMap`): `R D^* = D^* - (S⁺)^* P (G' D^*)` with `S = G' P^*`, where `G' D^*` is
bounded by the lower bound of `Δ'_𝖺`. In the units of a level `j` the norms of the curvature and of
the gradient are of the order `L^j`, and their derivatives are bounded uniformly.

## Main definitions

* `gaugeConstraint D P = G' P^*`, `landauDivergence D P = R D^*`, `landauMap C D Q P`.

## Main statements

* `landauProjectionL_square`: `D R D^* = (R D^*)^* R D^*`.
* `landauOperatorL_eq_adjoint_comp_self`: `Δ_𝖺 = T^* T`.
* `averageCovarianceL_adjoint_comp_self`, `minimiserL_adjoint_comp_self`: `Q Δ⁻¹ Q^*` and the
  minimiser of a square in terms of pseudo-inverses.
* `HasFDerivBound.gaugeConstraint`, `HasFDerivBound.landauDivergence`, `HasFDerivBound.landauMap`.

## References

* Core `def:operators`(ii)–(iv); Supplement `S-prop:current-terms` (d).
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

variable {𝕜 X Y W Yb Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] [CompleteSpace W]
  [NormedAddCommGroup Yb] [InnerProductSpace 𝕜 Yb] [FiniteDimensional 𝕜 Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] [CompleteSpace Z]

section Algebra

variable (D : Y →L[𝕜] X) (P : Y →L[𝕜] Yb)

/-- **The dual constraint of the gauge parameters** (Core `def:operators`(iii)), `S = G' P^*`
with `G' = (D^* D + P^* P)⁻¹`, in terms of the pseudo-inverse of the pair `(D, P)`:
`S^* S = P G'² P^*`. -/
def gaugeConstraint : Yb →L[𝕜] Y :=
  ((D.prodL2 P).pinv ∘L adjoint (D.prodL2 P).pinv) ∘L adjoint P

/-- **The map `R D^*`** of the Landau gauge term `D R D^*` (Core `def:operators`(iii), (iv)),
`R = 1 - G' P^* (P G'² P^*)⁻¹ P G'`, in terms of pseudo-inverses:
`D^* - (S⁺)^* P (G' D^*)`, `S = G' P^*`. -/
def landauDivergence : X →L[𝕜] Y :=
  adjoint D - adjoint (gaugeConstraint D P).pinv ∘L P ∘L (D.prodL2 P).pinv ∘L inlL2 𝕜 X Yb

variable {D P} (hi : Function.Injective (D.prodL2 P))
include hi

omit hi in
omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb] in
/-- `D^* D + P^* P` is the square of the pair. -/
theorem constraintLaplacianL_one :
    constraintLaplacianL D P 1 = adjoint (D.prodL2 P) ∘L D.prodL2 P := by
  rw [adjoint_prodL2_comp_prodL2, constraintLaplacianL, RCLike.ofReal_one, one_smul]

/-- `(D^* D + P^* P)⁻¹` in terms of the pseudo-inverse of the pair. -/
theorem ringInverse_constraintLaplacianL_one :
    Ring.inverse (constraintLaplacianL D P 1) =
      (D.prodL2 P).pinv ∘L adjoint (D.prodL2 P).pinv := by
  rw [constraintLaplacianL_one, ringInverse_adjoint_comp_self hi]

/-- `P G'² P^* = S^* S` for the dual constraint `S = G' P^*` of the gauge parameters. -/
theorem averageInverseSqL_constraintLaplacianL_one :
    averageInverseSqL (constraintLaplacianL D P 1) P =
      adjoint (gaugeConstraint D P) ∘L gaugeConstraint D P := by
  rw [averageInverseSqL, ringInverse_constraintLaplacianL_one hi, gaugeConstraint, adjoint_comp,
    adjoint_comp, adjoint_adjoint, adjoint_adjoint]
  simp only [comp_assoc]

omit hi in
/-- **The gauge-fixing term is a square**, `D R D^* = (R D^*)^* R D^*`, where `Δ'_𝖺` and `P G'² P^*`
are invertible: `R` is a symmetric projection. -/
theorem landauProjectionL_square {a : ℝ} (hu : IsUnit (constraintLaplacianL D P a))
    (hP : IsUnit (averageInverseSqL (constraintLaplacianL D P a) P)) :
    D ∘L landauProjectionL D P a ∘L adjoint D =
      adjoint (landauProjectionL D P a ∘L adjoint D) ∘L landauProjectionL D P a ∘L adjoint D := by
  have hs : Function.Surjective (P : Y →ₗ[𝕜] Yb) := fun z ↦
    ⟨_, congrFun (congrArg DFunLike.coe (Ring.mul_inverse_cancel _ hP)) z⟩
  have hR := isSymmetricProjection_landauProjection (D := (D : Y →ₗ[𝕜] X)) (a := a)
    (by rw [← coe_constraintLaplacianL]; exact hu.map (toLinearMapRingHom (R₁ := 𝕜) (M₁ := Y))) hs
  rw [← coe_landauProjectionL] at hR
  have hRR : landauProjectionL D P a ∘L landauProjectionL D P a = landauProjectionL D P a :=
    coe_injective hR.isIdempotentElem.eq
  have hRa : adjoint (landauProjectionL D P a) = landauProjectionL D P a :=
    ((eq_adjoint_iff _ _).2 fun x y ↦ hR.isSymmetric x y).symm
  rw [adjoint_comp, adjoint_adjoint, hRa, comp_assoc, ← comp_assoc (landauProjectionL D P a)
    (landauProjectionL D P a), hRR]

/-- **`R D^* = landauDivergence`.** -/
theorem landauProjectionL_comp_adjoint (hS : Function.Injective (gaugeConstraint D P)) :
    landauProjectionL D P 1 ∘L adjoint D = landauDivergence D P := by
  have h₁ : (D.prodL2 P).pinv ∘L adjoint (D.prodL2 P).pinv ∘L adjoint D =
      (D.prodL2 P).pinv ∘L inlL2 𝕜 X Yb := by
    conv_rhs => rw [pinv_eq_ringInverse_comp_adjoint hi, comp_assoc, adjoint_prodL2_comp_inlL2,
      ringInverse_adjoint_comp_self hi, comp_assoc]
  have h₂ : gaugeConstraint D P ∘L ((gaugeConstraint D P).pinv ∘L
      adjoint (gaugeConstraint D P).pinv) ∘L P ∘L ((D.prodL2 P).pinv ∘L
        adjoint (D.prodL2 P).pinv) ∘L adjoint D =
      adjoint (gaugeConstraint D P).pinv ∘L P ∘L (D.prodL2 P).pinv ∘L inlL2 𝕜 X Yb := by
    rw [comp_assoc _ _ (adjoint D), h₁, ← comp_assoc, comp_pinv_comp_adjoint_pinv]
  rw [landauProjectionL, averageInverseSqL_constraintLaplacianL_one hi,
    ringInverse_constraintLaplacianL_one hi, ringInverse_adjoint_comp_self hS, landauDivergence,
    ← h₂, sub_comp, id_comp]
  rfl

/-- **The map whose square is the Landau operator**: `x ↦ (C x, R D^* x, Q x)`. -/
def landauMap (C : X →L[𝕜] W) (D : Y →L[𝕜] X) (Q : X →L[𝕜] Z) (P : Y →L[𝕜] Yb) :
    X →L[𝕜] WithLp 2 (W × WithLp 2 (Y × Z)) :=
  C.prodL2 ((landauDivergence D P).prodL2 Q)

omit [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 Z] in
/-- **The Landau operator `C^* C + D R D^* + Q^* Q` is the square of `landauMap`.** -/
theorem landauOperatorL_eq_adjoint_comp_self (hS : Function.Injective (gaugeConstraint D P))
    (C : X →L[𝕜] W) (Q : X →L[𝕜] Z) :
    landauOperatorL (adjoint C ∘L C) D Q P 1 1 =
      adjoint (landauMap C D Q P) ∘L landauMap C D Q P := by
  have hu : IsUnit (constraintLaplacianL D P 1) := by
    rw [constraintLaplacianL_one]
    exact isUnit_adjoint_comp_self hi
  have hP : IsUnit (averageInverseSqL (constraintLaplacianL D P 1) P) := by
    rw [averageInverseSqL_constraintLaplacianL_one hi]
    exact isUnit_adjoint_comp_self hS
  rw [landauOperatorL, landauProjectionL_square hu hP, landauProjectionL_comp_adjoint hi hS,
    landauMap, adjoint_prodL2_comp_prodL2, adjoint_prodL2_comp_prodL2, RCLike.ofReal_one, one_smul,
    add_assoc]

omit hi [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb] [CompleteSpace Y] [CompleteSpace Yb]
  [FiniteDimensional 𝕜 Z] in
/-- `Q (T^* T)⁻¹ Q^* = S^* S` for the dual constraint `S` of `Q`. -/
theorem averageCovarianceL_adjoint_comp_self {T : X →L[𝕜] W} (hT : Function.Injective T)
    (Q : X →L[𝕜] Z) : averageCovarianceL (adjoint T ∘L T) Q =
      adjoint (T.dualConstraint Q) ∘L T.dualConstraint Q := by
  rw [averageCovarianceL, ringInverse_adjoint_comp_self hT, dualConstraint, adjoint_adjoint,
    adjoint_comp]
  rfl

omit hi [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Yb] [CompleteSpace Y] [CompleteSpace Yb] in
/-- The minimiser of `‖T x‖²` under `Q x = z` is `T⁺ (S⁺)^*`. -/
theorem minimiserL_adjoint_comp_self {T : X →L[𝕜] W} {Q : X →L[𝕜] Z} (hT : Function.Injective T)
    (hS : Function.Injective (T.dualConstraint Q)) :
    minimiserL (adjoint T ∘L T) Q = T.pinv ∘L adjoint (T.dualConstraint Q).pinv := by
  rw [minimiserL, averageCovarianceL_adjoint_comp_self hT, ringInverse_adjoint_comp_self hS,
    ringInverse_adjoint_comp_self hT, comp_assoc, ← comp_assoc _ (adjoint Q), ← adjoint_comp]
  exact congrArg (T.pinv ∘L ·) (comp_pinv_comp_adjoint_pinv _)

end Algebra

section Derivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [NormedSpace ℝ W]
  [IsScalarTower ℝ 𝕜 W] [NormedSpace ℝ Yb] [IsScalarTower ℝ 𝕜 Yb] [NormedSpace ℝ Z]
  [IsScalarTower ℝ 𝕜 Z] {C : V → X →L[𝕜] W} {D : V → Y →L[𝕜] X} {P : V → Y →L[𝕜] Yb}
  {Q : V → X →L[𝕜] Z} {x : V} {KC KD KP KQ p c κ : ℝ}

/-- The bound of the derivative of the dual constraint `G' P^*` of the gauge parameters, for
`‖P‖ ≤ p`, `‖D'‖ ≤ K₁`, `‖P'‖ ≤ K₂` and `c ‖y‖ ≤ ‖(D y, P y)‖`. -/
def gaugeConstraintConst (c p K₁ K₂ : ℝ) : ℝ :=
  c⁻¹ ^ 2 * K₂ + 4 * c⁻¹ ^ 3 * (K₁ + K₂) * p

/-- The bound of the derivative of `R D^*`, for `‖P‖ ≤ p`, `‖D'‖ ≤ K₁`, `‖P'‖ ≤ K₂`,
`c ‖y‖ ≤ ‖(D y, P y)‖` and `κ ‖z‖ ≤ ‖G' P^* z‖`. -/
def landauDivergenceConst (c κ p K₁ K₂ : ℝ) : ℝ :=
  K₁ + (κ⁻¹ * (p * (2 * c⁻¹ ^ 2 * (K₁ + K₂)) + K₂ * c⁻¹) +
    2 * κ⁻¹ ^ 2 * gaugeConstraintConst c p K₁ K₂ * (p * c⁻¹))

variable (hD : HasFDerivBound D KD x) (hP : HasFDerivBound P KP x) (hp : ‖P x‖ ≤ p) (hc : 0 < c)
  (hDP : ∀ y, c * ‖y‖ ≤ ‖(D x).prodL2 (P x) y‖)
include hD hP hp hc hDP

theorem _root_.HasFDerivBound.gaugeConstraint :
    HasFDerivBound (fun t ↦ WilsonLoop.gaugeConstraint (D t) (P t))
      (gaugeConstraintConst c p KD KP) x := by
  have hT := (hD.prodL2 hP).pinv hc hDP
  have h := hT.clm_comp hT.adjoint (norm_pinv_le hc hDP) (norm_adjoint_pinv_le hc hDP)
  have hn : ‖((D x).prodL2 (P x)).pinv ∘L adjoint ((D x).prodL2 (P x)).pinv‖ ≤ c⁻¹ ^ 2 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (norm_pinv_le hc hDP) (norm_adjoint_pinv_le hc hDP)
      (norm_nonneg _) (inv_nonneg.2 hc.le)).trans_eq (sq _).symm)
  refine (h.clm_comp hP.adjoint hn (b := p) (by rwa [LinearIsometryEquiv.norm_map])).mono
    (le_of_eq ?_)
  rw [gaugeConstraintConst]
  ring

variable (hκ : 0 < κ) (hS : ∀ z, κ * ‖z‖ ≤ ‖WilsonLoop.gaugeConstraint (D x) (P x) z‖)
include hκ hS

/-- **The derivative of `R D^*` is bounded by those of `D` and `P`**, although `D` itself is not
bounded uniformly in the units of a level.  The bounds of a one-loop integrand for `R D^*` along the
background are in `IsOneLoopGaugeData.landauProjection_comp_adjoint_sub_jet`. -/
theorem _root_.HasFDerivBound.landauDivergence :
    HasFDerivBound (fun t ↦ WilsonLoop.landauDivergence (D t) (P t))
      (landauDivergenceConst c κ p KD KP) x := by
  have hp0 := (norm_nonneg _).trans hp
  have hT := (hD.prodL2 hP).pinv hc hDP
  have hTi : HasFDerivBound (fun t ↦ ((D t).prodL2 (P t)).pinv ∘L inlL2 𝕜 X Yb)
      (c⁻¹ * 0 + 2 * c⁻¹ ^ 2 * (KD + KP) * 1) x :=
    hT.clm_comp (.const _ x) (norm_pinv_le hc hDP) norm_inlL2_le
  have hTn : ‖((D x).prodL2 (P x)).pinv ∘L inlL2 𝕜 X Yb‖ ≤ c⁻¹ :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (norm_pinv_le hc hDP) norm_inlL2_le
      (norm_nonneg _) (inv_nonneg.2 hc.le)).trans_eq (mul_one _))
  have hA := hP.clm_comp hTi hp hTn
  have hAn : ‖P x ∘L ((D x).prodL2 (P x)).pinv ∘L inlL2 𝕜 X Yb‖ ≤ p * c⁻¹ :=
    (opNorm_comp_le _ _).trans (mul_le_mul hp hTn (norm_nonneg _) hp0)
  have hS' := ((hD.gaugeConstraint hP hp hc hDP).pinv hκ hS).adjoint
  refine (hD.adjoint.sub (hS'.clm_comp hA (norm_adjoint_pinv_le hκ hS) hAn)).mono (le_of_eq ?_)
  rw [landauDivergenceConst]
  ring

omit [FiniteDimensional 𝕜 W] [CompleteSpace W] [FiniteDimensional 𝕜 Z] [CompleteSpace Z] in
/-- **The derivative of `x ↦ (C x, R D^* x, Q x)`**. -/
theorem _root_.HasFDerivBound.landauMap (hC : HasFDerivBound C KC x) (hQ : HasFDerivBound Q KQ x) :
    HasFDerivBound (fun t ↦ WilsonLoop.landauMap (C t) (D t) (Q t) (P t))
      (KC + (landauDivergenceConst c κ p KD KP + KQ)) x :=
  hC.prodL2 ((hD.landauDivergence hP hp hc hDP hκ hS).prodL2 hQ)

end Derivative

end CoreLean.WilsonLoop
