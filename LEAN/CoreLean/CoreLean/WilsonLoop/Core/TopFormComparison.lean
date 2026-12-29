module

public import CoreLean.WilsonLoop.Core.LandauLift
public import CoreLean.WilsonLoop.Core.LandauSystemOne
public import CoreLean.WilsonLoop.Core.HessianCurvaturePairing
public import CoreLean.WilsonLoop.Core.LevelTopSplit

/-!
# Curvature comparison for the top transverse form

## Main statements

* `eventually_isLeast_curvatureEnergy_fderiv_landauLift` identifies the trivial Landau
  lift as a curvature minimiser, including for nontransverse data.
* `eventually_mul_inner_levelHessian_le_inner_cosetLevelTransverseForm` compares the
  transverse form with the coarse curvature, in the counting norms of the tower.

## Implementation notes

The scalar comparison is that of the form of the minimal symbol (`Core/FineMinimiser.lean`). The
lower half of the minimum theorem suffices, so we need no choice of a representative modulo
gradients.
The regularising terms in the two minima are nonnegative even on the excluded coset.

## References

Core `prop:momentum-space` (iv), `eq:minimal-form`. Supplement `S-lem:alias-summability`
(i)–(ii), `S-eq:coarse-action-bounds`, `S-prop:top-level` (b)–(c).
-/

@[expose] public section

open Filter Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "𝔤" => LieSpace lie
local notation "scale" n:max => ((L : ℝ) ^ (n + 1))
local notation:max "avg" P:max n:max m:max =>
  Scales.levelAverage (ZeroCouplingSetting.chainScales P n m) 𝔤 (n + 1)
    (Nat.le_trans (ZeroCouplingSetting.le_chainScales_k P m le_rfl) (Nat.le_add_left _ _))

/-- **`S-lem:alias-summability` (i), the minimality**: the derivative of the Landau lift, the
`H_k B` of the source, minimises `⟨∂A, ∂A⟩` under `Q_k A = B`. Both the derivative and the
constraint use the fine logarithmic coordinates of `S-lem:level-lift` (ii). -/
theorem eventually_isLeast_curvatureEnergy_fderiv_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → 𝔤,
        IsLeast (curvatureEnergy '' {A | scale n • avg P n m A = B})
          (curvatureEnergy (fderiv ℝ (P.landauLift n m) 0 B)) := by
  filter_upwards [eventually_smul_levelAverage_fderiv_landauLift,
    curvaturePairing_fderiv_landauLift_eq_zero] with P hQ hcrit n m B
  have hB := hQ n m B
  rw [P.chainScales_L, Nat.cast_pow] at hB
  refine ⟨⟨_, hB, rfl⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have hmin := (isMinOn_curvatureEnergy_iff (avg P n m) _).2 (hcrit n m B)
  exact hmin (show avg P n m A = _ from smul_right_injective _
    (pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne')) (hA.trans hB.symm))

/-- On the tower the constraint has a factor `a²`, so its Hessian comparison has
coefficient `γ'₀/a²` (`S-eq:coarse-action-bounds`). First minimise at fixed average,
then apply the scalar comparison to the components of that lift. -/
theorem eventually_mul_inner_levelHessian_chainAverageOne_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ X : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)),
      minimalFormLowerConst * (scale n)⁻¹ ^ 2 *
          ⟪P.chainAverageOne n m X, levelHessian lie 1 (P.chainAverageOne n m X)⟫ ≤
        ⟪X, levelHessian lie 1 X⟫ := by
  filter_upwards [eventually_isLeast_curvatureEnergy_fderiv_landauLift] with P hmin n m X
  obtain ⟨A, hX⟩ := (formCast 𝔤 (P.chainScales n m).size_eq_nn).surjective X.ofLp
  have hX' : WithLp.toLp 2 (formCast 𝔤 (P.chainScales n m).size_eq_nn A) = X :=
    congrArg (WithLp.toLp 2) hX
  have ha : 0 < scale n := pow_pos (Nat.cast_pos.mpr P.odd_L.pos) _
  let Q := avg P n m
  have hm := hmin n m (scale n • Q A)
  obtain ⟨Y, hY, he⟩ := hm.1
  have hQ : Q Y = Q A := smul_right_injective _ ha.ne' hY
  rw [← hX', chainAverageOne_toLp_formCast, P.chainScales_L, Nat.cast_pow, pow_mul',
    inner_smul_left, map_smul, inner_smul_right, inner_levelHessian_one_eq_curvaturePairing,
    inner_levelHessian_one_eq_curvaturePairing, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    curvaturePairing_formCast, curvaturePairing_formCast, curvaturePairing_self,
    curvaturePairing_self, conj_trivial]
  refine le_trans ?_ (hm.2 ⟨A, rfl, rfl⟩)
  rw [← he, ← hQ]
  suffices h : minimalFormLowerConst * curvatureEnergy (Q Y) ≤
      ((scale n) ^ 2)⁻¹ * curvatureEnergy Y by
    convert mul_le_mul_of_nonneg_left h (sq_nonneg (scale n)) using 1 <;> field_simp
  let b := stdOrthonormalBasis ℝ 𝔤
  rw [← curvaturePairing_self, ← curvaturePairing_self, curvaturePairing_eq_sum_inner b,
    curvaturePairing_eq_sum_inner b Y, mul_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [curvaturePairing_self, curvaturePairing_self]
  refine (minimalFormLowerConst_mul_curvatureEnergy_le_re_symbolForm
    (Blocks.half L (n + 1)) _).trans ?_
  let f := Complex.ofRealCLM.toLinearMap ∘ₗ (innerₗ 𝔤 (b i))
  have h := (P.chainScales n m).re_symbolForm_minimalSymbol_levelAverage_le
    ((P.le_chainScales_k m (n := n) le_rfl).trans (Nat.le_add_left _ _)) (f ∘ Y)
  rw [← Scales.comp_levelAverage, P.chainScales_L n m] at h
  simpa only [f, Q, Function.comp_def, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Complex.ofRealCLM_apply, innerₗ_apply_apply, curvatureEnergy, bondCurvature_apply,
    ← Complex.ofReal_sub, Complex.norm_real] using h

/-- The shifts in the two Schur complements leave the trivial Hessian form
unchanged (`S-lem:top-representation`). -/
theorem inner_levelHessian_sub_chainLevelGaugeAction (P : ZeroCouplingSetting G L)
    {n m j : ℕ} (hj : j ≤ n + 1)
    (z : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)))
    (w : LieSpace.L2 lie (Site (P.levelSize n m j))) :
    ⟪z - P.chainLevelGaugeAction n m 1 j w,
      levelHessian lie 1 (z - P.chainLevelGaugeAction n m 1 j w)⟫ = ⟪z, levelHessian lie 1 z⟫ := by
  have h : levelHessian lie 1 (P.chainLevelGaugeAction n m 1 j w) = 0 := by
    rw [P.chainLevelGaugeAction_one hj]
    exact LinearMap.congr_fun (levelHessian_one_comp_covariantDerivative_one lie _) w
  rw [map_sub, h, sub_zero, inner_sub_left,
    ← isSymmetric_levelHessian lie 1 (P.chainLevelGaugeAction n m 1 j w) z, h,
    inner_zero_left, sub_zero]

/-- The real transverse form dominates the coarse curvature on the entire torus
(`S-prop:top-level` (c)). A shift of the data by a coarse gradient does not affect
the curvature. The two regularising projections can only increase the minimum. -/
theorem eventually_mul_inner_levelHessian_le_inner_cosetLevelTransverseForm
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
      ∀ z : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
        minimalFormLowerConst * (scale n)⁻¹ ^ 2 * ⟪z, levelHessian lie 1 z⟫ ≤
          ⟪z, P.cosetLevelTransverseForm n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1) z⟫ := by
  filter_upwards [eventually_mul_inner_levelHessian_chainAverageOne_le] with P hQ n m q z
  let θ := AddMonoidHom.id (Site ((P.chainScales n m).cellNum (n + 1)))
  let ψ := planeWave q
  have hM := (isPositive_cosetLevelCovariance_one P θ ψ (n + 1) (m := m) (n := n)).ringInverse
  have hΓ := isUnit_cosetLevelGhostOperator_one (P := P) (n := n) (m := m) θ ψ le_rfl
  rw [cosetLevelTransverseForm, LinearMap.inner_regularisedSchurComplement_apply_self
    hM.isSymmetric (show IsUnit (_ + _) from hΓ)]
  refine le_add_of_le_of_nonneg ?_ (((P.isUnitary_levelSiteRep n m θ (n + 1)
    ).isPositive_realBlochProj _).inner_nonneg_right _)
  let F := P.chainCosetFeynmanOperator n m θ ψ 1
  have hF : F.IsPositive := by
    unfold F chainCosetFeynmanOperator towerConfig
    rw [Config.cast_one]
    exact isPositive_cosetFeynmanOperator_one _ _ _
  suffices h : ∀ w, minimalFormLowerConst * (scale n)⁻¹ ^ 2 * ⟪z, levelHessian lie 1 z⟫ ≤
      ⟪z - P.chainLevelGaugeAction n m 1 (n + 1) w, F.blockFormInverse (P.chainAverageOne n m)
        (z - P.chainLevelGaugeAction n m 1 (n + 1) w)⟫ from h _
  intro w
  obtain ⟨X, hX, he⟩ := (hF.isLeast_inner_blockFormInverse
    (P.isUnit_chainCosetFeynmanOperator_one θ ψ)
    (P.surjective_seqComp_chainLevelStep_one m le_rfl) (z - P.chainLevelGaugeAction n m 1 _ w)).1
  rw [← he]
  have hx := hQ n m X
  change P.chainAverageOne n m X = _ at hX
  rw [hX, inner_levelHessian_sub_chainLevelGaugeAction P le_rfl] at hx
  refine hx.trans ?_
  beta_reduce
  unfold F chainCosetFeynmanOperator towerConfig
  rw [Config.cast_one, cosetFeynmanOperator_one, cosetFeynmanGaugeOperator, LinearMap.add_apply,
    LinearMap.add_apply, inner_add_right, inner_add_right]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    ((LinearMap.isPositive_self_comp_adjoint _).inner_nonneg_right X))
    ((isUnitary_bondTranslationRep.isPositive_realBlochProj _).inner_nonneg_right X)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
