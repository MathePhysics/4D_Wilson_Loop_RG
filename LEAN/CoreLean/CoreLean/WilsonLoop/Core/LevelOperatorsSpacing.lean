module

public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RestrictScalars

/-!
# The operators of the `𝔤`-valued forms at a spacing

The operators of the Core on a lattice of spacing `a` are homogeneous in `a`
(`Lattice/SpacingHomogeneity.lean`): `D_U` and `D^*_U` are of degree `-1`, `Δ(U)` of degree `-2`.
On the `𝔤`-valued `ℓ²` forms the operators of the levels are taken at the spacing `1`
(`Core/LevelOperators.lean`, "Units and normalisation"), so the compressions at a real spacing `a`
are `a⁻¹ D`, `a⁻¹ Dᵀ` and `a⁻² 𝐇`, with `D = D_U` the covariant derivative and `𝐇 = Δ(U)` the
Hessian of the Wilson action at the spacing `1` (`covariantDerivative`, `levelHessian`); the
covariant Laplacian `D^*_U D_U` at the spacing `a` is `a⁻² DᵀD` on the `𝔤`-valued `0`-forms, at a
configuration with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.covariantDerivative_ofReal_eq_inv_smul`: `D_U` at the spacing `a` is
  `a⁻¹ D_U`; `levelGaugeAction_eq_smul`: `D̄_j(U) = L^{-j} D_{M^j(U)}(1)`.
* `CoreLean.WilsonLoop.covariantDivergence_ofReal_eq_inv_smul`: `D^*_U` at the spacing `a` is
  `a⁻¹ D_Uᵀ`.
* `CoreLean.WilsonLoop.compressForm1L2_hessLin_ofReal`: `Δ(U)` at the spacing `a` is `a⁻² 𝐇`.
* `CoreLean.WilsonLoop.compressL2_Ds1L_comp_D0L`: `D^*_U D_U` at the spacing `a` is `a⁻² DᵀD`.

## References

* Core `def:differences`, `def:hessian`, `eq:pairing`; Supplement `S-sec:symbols` ("The
  operators"), `S-eq:linear-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SequenceOperators MultiscaleAverages

variable {N n : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The covariant derivative scales as the inverse of the spacing** (Core `def:differences`:
`(D_U λ)_μ(x) = a⁻¹(Ad(U_μ(x)) λ(x + e_μ) - λ(x))`): at a real spacing `a`, `D_U` is `a⁻¹` times
the covariant derivative at the spacing `1` (`D0L_mul_spacing`, the factor being real). -/
theorem covariantDerivative_ofReal_eq_inv_smul (a : ℝ) (U : Config N n) :
    covariantDerivative hG (a : ℂ) U = a⁻¹ • covariantDerivative hG 1 U := by
  rw [covariantDerivative, covariantDerivative, ← mul_one (a : ℂ), D0L_mul_spacing,
    ← Complex.ofReal_inv, LinearMap.restrictScalars_ofReal_smul, LieSpace.compressForm01L2,
    LieSpace.compressForm01L2, LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The coarse gauge action of the level `j` is `L^{-j}` times the covariant derivative at the
spacing `1`** (Supplement `S-eq:linear-setting`, `S-sec:symbols`;
`covariantDerivative_ofReal_eq_inv_smul`): `D̄_j(U) = a_j⁻¹ D_{M^j(U)}(1)`, `a_j = L^j`,
`L = 2h + 1`. -/
theorem levelGaugeAction_eq_smul [NeZero N] (h m k : ℕ)
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))
    (j : ℕ) :
    levelGaugeAction hG h m k inN log U j =
      (((2 * h + 1 : ℕ) : ℝ) ^ j)⁻¹ • covariantDerivative hG 1 (Mpow h m k inN log U j) := by
  rw [levelGaugeAction, ← covariantDerivative_ofReal_eq_inv_smul]
  push_cast
  rfl

variable [NeZero n]

/-- **The covariant divergence scales as the inverse of the spacing** (Core `def:differences`):
at a real spacing `a`, `D^*_U` on the `𝔤`-valued forms is `a⁻¹` times the transpose of the
covariant derivative at the spacing `1` (`Ds1L_mul_spacing`, `adjoint_covariantDerivative`). -/
theorem covariantDivergence_ofReal_eq_inv_smul (a : ℝ) (U : Config N n) :
    covariantDivergence hG U (a : ℂ) = a⁻¹ • (covariantDerivative hG 1 U).adjoint := by
  rw [adjoint_covariantDerivative, covariantDivergence, covariantDivergence, ← mul_one (a : ℂ),
    Ds1L_mul_spacing, ← Complex.ofReal_inv, LinearMap.restrictScalars_ofReal_smul,
    LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The Hessian scales as the inverse square of the spacing** (Core `def:hessian`;
`hessLin_mul_spacing`): at a real spacing `a ≠ 0`, the compression of `Δ(U)` to the `𝔤`-valued
`1`-forms is `a⁻² 𝐇`, with `𝐇 = Δ(U)` at the spacing `1` (`levelHessian`). -/
theorem compressForm1L2_hessLin_ofReal [NeZero N] {a : ℝ} (ha : (a : ℂ) ≠ 0) (U : Config N n) :
    LieSpace.compressForm1L2 hG ((hessLin (a : ℂ) hG ha U).restrictScalars ℝ) =
      (a ^ 2)⁻¹ • levelHessian hG U := by
  have e := hessLin_mul_spacing (a : ℂ) 1 hG U (by rwa [mul_one]) one_ne_zero
  simp only [mul_one] at e
  rw [e, ← Complex.ofReal_pow, ← Complex.ofReal_inv, LinearMap.restrictScalars_ofReal_smul,
    levelHessian, LieSpace.compressForm1L2, LieSpace.compressForm1L2, LinearMap.smul_comp,
    LinearMap.comp_smul]

/-- **The covariant Laplacian at the spacing `a` is `a⁻² DᵀD`** on the `𝔤`-valued `0`-forms
(Core `def:differences`(iv), `Δ_U = D^*_U D_U`), at a configuration with values in `G` and a real
spacing: `D_U` keeps the `𝔤`-valued forms (`MultiscaleAverages.D0L_mem_lie`), so the compression of
the composite is the composite `D^*_U D_U` of the compressions, and both are of degree `-1`
(`covariantDivergence_ofReal_eq_inv_smul`, `covariantDerivative_ofReal_eq_inv_smul`). -/
theorem compressL2_Ds1L_comp_D0L {U : Config N n} (hU : LatticeKappa.IsGField G U) (a : ℝ) :
    LieSpace.compressL2 hG ((Ds1L (a : ℂ) U ∘ₗ D0L (a : ℂ) U).restrictScalars ℝ) =
      (a ^ 2)⁻¹ • ((covariantDerivative hG 1 U).adjoint ∘ₗ covariantDerivative hG 1 U) := by
  have h : LieSpace.compressL2 hG ((Ds1L (a : ℂ) U ∘ₗ D0L (a : ℂ) U).restrictScalars ℝ) =
      covariantDivergence hG U (a : ℂ) ∘ₗ covariantDerivative hG (a : ℂ) U :=
    LinearMap.ext fun l ↦ by
      simp only [LinearMap.comp_apply, LieSpace.compressL2_apply, LinearMap.restrictScalars_apply,
        covariantDivergence, ← valForm1L2_covariantDerivative hG hU]
  rw [h, covariantDivergence_ofReal_eq_inv_smul, covariantDerivative_ofReal_eq_inv_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← mul_inv, ← sq]

end CoreLean.WilsonLoop
