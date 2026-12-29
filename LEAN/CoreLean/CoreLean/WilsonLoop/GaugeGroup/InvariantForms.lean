module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import CoreLean.WilsonLoop.GaugeGroup.Killing

/-!
# `Ad(G)`-invariant bilinear forms on `𝔤`

[WL] `lem:invariant-forms` states that every real bilinear form on `Lie G` which is invariant
under `Ad(G)` is a real multiple of the inner product, and every such form on `𝔤 = i Lie G` a real
multiple of `tr XY`.  This file proves the second clause, on `𝔤 = i Lie G` (the Hermitian
matrices of `G.lie`, `GaugeGroup.LieSpace`), where `tr XY = ⟨X, Y⟩` is the scalar product of
`def:group`(ii); the first clause is the same statement read through `X ↦ iX`.  The Lie-algebra
form, for forms invariant under `ad` (`B ⁅x, y⁆ z = -B y ⁅x, z⁆`), is
`LieAlgebra.IsInvariantInner.exists_eq_mul_of_lieInvariant`; here a form invariant under `Ad_w`,
`w ∈ G`, is shown to be invariant under `ad`, by differentiating
`t ↦ Φ(Ad_{e^{itZ}} X, Ad_{e^{itZ}} Y)` at `t = 0`.  The rest of the lemma, the Killing form
`K = κ tr` and `κ > 0` (`eq:killing-constant`), is in `GaugeGroup/Killing.lean`
(`GaugeGroup.IsSimple.killingForm_eq_neg_killingConstant_mul_inner`,
`GaugeGroup.IsSimple.killingConstant_pos`).

## Main statements

* `CoreLean.GaugeGroup.hasDerivAt_Ad_expU_smul`,
  `CoreLean.GaugeGroup.LieSpace.hasDerivAt_adHom_expChart`: the derivative of
  `t ↦ Ad_{e^{itZ}} X` at `0` is the bracket `⁅Z, X⁆ = i[Z, X]` of `𝔤`.
* `CoreLean.GaugeGroup.LieSpace.lieInvariant_of_adInvariant`: an `Ad(G)`-invariant bilinear form
  on `𝔤` is `ad`-invariant.
* `CoreLean.GaugeGroup.IsSimple.exists_eq_mul_inner_of_adInvariant`: **[WL]
  `lem:invariant-forms`** for real forms: for a simple group, an `Ad(G)`-invariant real bilinear
  form on `𝔤` is `c ⟨X, Y⟩`.
* `CoreLean.GaugeGroup.IsSimple.eq_inner_smul_of_adInvariant`: the same for an `Ad(G)`-invariant
  real bilinear map with values in any real normed space `W` (for instance `ℂ`, for the complex
  coefficients of Core `def:polarisation`(ii)): `Φ(X, Y) = ⟨X, Y⟩ c`, with `c` the normalised
  trace `(dim 𝔤)⁻¹ Σ_a Φ(T_a, T_a)` over an orthonormal basis.

## Implementation notes

The derivative of `t ↦ e^{itZ} X e^{-itZ}` is computed in `M_N(ℂ)`, with the operator norm of
`Matrix.Norms.L2Operator`, and read on `𝔤` through the projection `LieSpace.projL`.  The
`W`-valued statement follows from the real one applied to `ℓ ∘ Φ` for the continuous linear forms
`ℓ` of `W`, which separate the points of `W` (Hahn–Banach, `SeparatingDual`).

## References

* [WL] `lem:invariant-forms`.
* Core, `lem:lie-algebra` (the derivative of `Ad_{e^{itA}}`), `def:polarisation`(ii) and the
  remark after it (the coefficients `Π(b, b')`).
-/

@[expose] public section

open Complex NormedSpace

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup

open scoped Matrix.Norms.L2Operator in
/-- **The derivative of `t ↦ Ad_{e^{itA}} B = e^{itA} B e^{-itA}` at `0`** is `i[A, B]` (Core,
proof of `lem:lie-algebra`; [WL] `lem:invariant-forms`, the step from `Ad(G)` to `ad`).  The same
computation is made inside the proof of upstream's `GaugeGroup.bracket_mem_lie`
(`LieAlgebra.lean`), from the derivative of `t ↦ e^{tv}` of the kind of upstream's
`RelativeAverage.hasDerivAt_expU_smul` (`RelativeAverageGauge.lean`); that proof could use this
lemma once it moves upstream. -/
theorem hasDerivAt_Ad_expU_smul (A B : Mat) :
    HasDerivAt (fun t : ℝ ↦ Ad (expU ((I * t) • A)) B) (I • (A * B - B * A)) 0 := by
  set x : Mat := I • A
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) x 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-x) 0
  have h3 : HasDerivAt (fun z : ℂ ↦ exp (z • x) * B * exp (z • -x)) (x * B - B * x)
      ((0 : ℝ) : ℂ) := by
    convert (h1.mul (hasDerivAt_const (0 : ℂ) B)).mul h2 using 1
    simp [sub_eq_add_neg]
  have hre : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  convert h3.scomp (0 : ℝ) hre using 1
  · funext t
    have e1 : ((t : ℂ) • x) = (I * t) • A := by simp only [x, smul_smul]; ring_nf
    simp only [Ad, GaugeGroup.expU_val, expU_inv_val, Function.comp_apply, smul_neg, e1]
  · simp only [x, one_smul, smul_mul_assoc, mul_smul_comm, smul_sub]

namespace LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- `e^{itZ} ∈ G` as the element `expChart (t • Z)` of `G`; its matrix. -/
theorem coe_expChart_smul (t : ℝ) (Z : LieSpace hG) :
    ((expChart (t • Z) : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU ((I * t) • val Z) := by
  rw [coe_expChart, val_real_smul, smul_smul]

open scoped Matrix.Norms.L2Operator in
/-- **The derivative of `t ↦ Ad_{e^{itZ}} X` at `0`** is the bracket `⁅Z, X⁆ = i[Z, X]` of `𝔤`. -/
theorem hasDerivAt_adHom_expChart (Z X : LieSpace hG) :
    HasDerivAt (fun t : ℝ ↦ adHom hG (expChart (t • Z)) X) ⁅Z, X⁆ 0 := by
  have h := (projL hG).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_Ad_expU_smul (val Z) (val X))
  convert h using 1
  · funext t
    simp only [Function.comp_apply, coe_projL, adHom_apply]
    rw [← coe_expChart_smul, ← val_adIsometry, proj_val]
  · rw [coe_projL, ← val_lie, proj_val]

/-- **An `Ad(G)`-invariant bilinear form on `𝔤` is `ad`-invariant**:
`Φ(Ad_w X, Ad_w Y) = Φ(X, Y)` for `w ∈ G` gives `Φ(⁅Z, X⁆, Y) = -Φ(X, ⁅Z, Y⁆)`. -/
theorem lieInvariant_of_adInvariant (Φ : LinearMap.BilinForm ℝ (LieSpace hG))
    (hΦ : ∀ (w : G.carrier) (X Y : LieSpace hG), Φ (adHom hG w X) (adHom hG w Y) = Φ X Y) :
    Φ.lieInvariant (LieSpace hG) := by
  intro Z X Y
  let Φc : LieSpace hG →L[ℝ] LieSpace hG →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Φ).toContinuousLinearMap
  have hΦc (X Y : LieSpace hG) : Φc X Y = Φ X Y := rfl
  have hd := Φc.hasDerivAt_of_bilinear (fun _ ↦ hasDerivAt_adHom_expChart Z X)
    (fun _ ↦ hasDerivAt_adHom_expChart Z Y)
  have hconst : (fun t : ℝ ↦ Φc (adHom hG (expChart (t • Z)) X) (adHom hG (expChart (t • Z)) Y)) =
      fun _ ↦ Φ X Y := by
    funext t
    rw [hΦc, hΦ]
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (Φ X Y))
  simp only [zero_smul, expChart_zero, map_one, LinearIsometryEquiv.coe_one, id_eq, hΦc] at h0
  change Φ ⁅Z, X⁆ Y = -Φ X ⁅Z, Y⁆
  linarith

end LieSpace

/-- **[WL] `lem:invariant-forms`, the form invariant under `Ad(G)`**: for a simple group every
real bilinear form on `𝔤` which is invariant under `Ad_w`, `w ∈ G`, is a real multiple of the
scalar product `⟨X, Y⟩ = Re tr X^* Y` (on `𝔤`, `tr XY`). -/
theorem IsSimple.exists_eq_mul_inner_of_adInvariant {G : GaugeGroup N} {hG : G.LieInput}
    (hsimple : G.IsSimple) (Φ : LinearMap.BilinForm ℝ (LieSpace hG))
    (hΦ : ∀ (w : G.carrier) (X Y : LieSpace hG), Φ (LieSpace.adHom hG w X)
      (LieSpace.adHom hG w Y) = Φ X Y) :
    ∃ c : ℝ, ∀ X Y : LieSpace hG, Φ X Y = c * inner ℝ X Y :=
  have := hsimple.lieAlgebra_isSimple hG
  LieSpace.isInvariantInner.exists_eq_mul_of_lieInvariant Φ
    (LieSpace.lieInvariant_of_adInvariant Φ hΦ)

open Module in
/-- **[WL] `lem:invariant-forms` with values in a real normed space `W`**: for a simple group,
every real bilinear map `Φ : 𝔤 × 𝔤 → W` invariant under `Ad_w`, `w ∈ G`, is
`Φ(X, Y) = ⟨X, Y⟩ c` with the normalised trace `c = (dim 𝔤)⁻¹ Σ_a Φ(T_a, T_a)` over an orthonormal
basis `T_a`.  For `W = ℂ` these are the complex invariant forms (the real and the imaginary part of
the source's argument). -/
theorem IsSimple.eq_inner_smul_of_adInvariant {G : GaugeGroup N} {hG : G.LieInput}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (hsimple : G.IsSimple)
    (Φ : LieSpace hG →ₗ[ℝ] LieSpace hG →ₗ[ℝ] W)
    (hΦ : ∀ (w : G.carrier) (X Y : LieSpace hG), Φ (LieSpace.adHom hG w X)
      (LieSpace.adHom hG w Y) = Φ X Y) (X Y : LieSpace hG) :
    Φ X Y = inner ℝ X Y • ((finrank ℝ (LieSpace hG) : ℝ)⁻¹ •
      ∑ i, Φ (stdOrthonormalBasis ℝ (LieSpace hG) i) (stdOrthonormalBasis ℝ (LieSpace hG) i)) := by
  have := (hsimple.lieAlgebra_isSimple hG).nontrivial
  have hpos : (finrank ℝ (LieSpace hG) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_)
  rw [map_sub, sub_eq_zero]
  obtain ⟨c, hc⟩ := hsimple.exists_eq_mul_inner_of_adInvariant
    (Φ.compr₂ (ℓ : W →ₗ[ℝ] ℝ)) fun w X Y ↦ by
      simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, hΦ]
  simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe] at hc
  simp only [map_smul, map_sum, hc, real_inner_self_eq_norm_sq,
    (stdOrthonormalBasis ℝ (LieSpace hG)).orthonormal.1, one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hpos]
  ring

end GaugeGroup

end CoreLean
