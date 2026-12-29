module

public import CoreLean.WilsonLoop.Core.BlockLineAverage
public import CoreLean.WilsonLoop.Core.MomentumMinimalAPI
public import CoreLean.WilsonLoop.Core.PolarisationFourier
public import CoreLean.WilsonLoop.Core.SymbolForm

/-!
# The divergence of the fields on the bonds of the torus

The transpose `∂^*` of the gradient `bondGradient` of the torus `(ℤ/n)^d`, for the fields on the
positive bonds with values in any real vector space.

## Main definitions

* `bondDivergence`: `(∂^*A)(x) = Σ_μ (A(μ, x - e_μ) - A(μ, x))`.

## Main statements

* `sum_inner_bondGradient`: it is the transpose of the gradient.
* `sum_bondDivergence_eq_zero`: its values have the mean zero.
* `bondDivergence_comp`, `bondDivergence_formCast`: the additive maps of the values, and the
  transports along an equality of sizes.
* `hat_bondDivergence`, `bondDivergence_planeWaveField`: it multiplies the transform by the
  conjugate gradient symbol.

Upstream's `D^*_U` at `U = 1` and the divergence of the `𝔤`-valued forms are read through it in
`Core/BondDivergenceBridge.lean`.

## References

* Core `def:differences`(i), `lem:covariance`(i), `prop:momentum-space`.
-/

@[expose] public section

open Finset CoreLean.MomentumMinimal CoreLean.MomentumSymbols
open scoped ComplexConjugate

noncomputable section

namespace CoreLean.WilsonLoop

variable {d n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

variable (M) in
/-- **The divergence** `(∂^*A)(x) = Σ_μ (A(μ, x - e_μ) - A(μ, x))` of a field on the bonds of the
torus, the transpose of `bondGradient` (Core `def:differences`(i) at `U = 1`, on the unit
lattice). -/
def bondDivergence : (Fin d × (Fin d → ZMod n) → M) →ₗ[ℝ] ((Fin d → ZMod n) → M) where
  toFun A x := ∑ μ, (A (μ, x - Pi.single μ 1) - A (μ, x))
  map_add' A B := by
    funext x
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by abel
  map_smul' c A := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, ← smul_sub, smul_sum]

/-- The value of the divergence at a site, `bondGradient_apply` for the transpose. -/
theorem bondDivergence_apply (A : Fin d × (Fin d → ZMod n) → M) (x : Fin d → ZMod n) :
    bondDivergence M A x = ∑ μ, (A (μ, x - Pi.single μ 1) - A (μ, x)) :=
  rfl

/-- **The divergence commutes with the additive maps of the values.** -/
theorem bondDivergence_comp {N F : Type*} [AddCommGroup N] [Module ℝ N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (A : Fin d × (Fin d → ZMod n) → M) (x : Fin d → ZMod n) :
    bondDivergence N (fun b ↦ f (A b)) x = f (bondDivergence M A x) := by
  simp only [bondDivergence_apply, map_sum, map_sub]

/-- The divergence of a transported field is the transported divergence. -/
theorem bondDivergence_formCast {n' : ℕ} (h : n = n') (A : Fin 4 × Site n → M) (x : Site n') :
    bondDivergence M (formCast M h A) x = bondDivergence M A (x.cast h.symm) := by
  subst h
  rfl

/-- **The divergence is the transpose of the gradient.** -/
theorem sum_inner_bondGradient [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (l : (Fin d → ZMod n) → E) (A : Fin d × (Fin d → ZMod n) → E) :
    ∑ b, inner ℝ (bondGradient E l b) (A b) = ∑ x, inner ℝ (l x) (bondDivergence E A x) := by
  simp only [Fintype.sum_prod_type, bondGradient_apply, bondDivergence_apply, inner_sum,
    inner_sub_left, inner_sub_right]
  rw [sum_comm (γ := Fin d → ZMod n)]
  refine sum_congr rfl fun μ _ ↦ ?_
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : Fin d → ZMod n))
    fun x ↦ inner ℝ (l x) (A (μ, x - Pi.single μ 1))
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
  rw [sum_sub_distrib, sum_sub_distrib, h]

/-- **The divergences have the mean zero**: `Σ_x (∂^*A)(x) = 0` on the torus, the form of
`sum_Ds1_one` for the values in any real vector space. -/
theorem sum_bondDivergence_eq_zero [NeZero n] (A : Fin d × (Fin d → ZMod n) → M) :
    ∑ x, bondDivergence M A x = 0 := by
  simp only [bondDivergence_apply]
  rw [sum_comm]
  refine sum_eq_zero fun μ _ ↦ ?_
  rw [sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.subRight (Pi.single μ 1 : Fin d → ZMod n)) fun x ↦ A (μ, x)

/-! ### The divergence in momentum space -/

variable {K : ℕ} [NeZero K]

/-- **The divergence in momentum space**: multiplication by the conjugate gradient symbol. -/
theorem hat_bondDivergence (A : Fin 4 × Site K → ℂ) (θ : Site K) :
    TorusFourier.hat (bondDivergence ℂ A) θ =
      ip (d1sym (momentum θ)) (bondTransform A θ) := by
  have h (μ : Fin 4) : TorusFourier.hat (fun x ↦ A (μ, x + -Pi.single μ 1) - A (μ, x)) θ =
      conj (d1sym (momentum θ) μ) * bondTransform A θ μ := by
    simp only [TorusFourier.hat_sub]
    rw [TorusFourier.hat_shift fun x ↦ A (μ, x),
      ← gradientSymbol_planeWave_eq_d1sym, gradientSymbol, planeWave_apply_eq_ch, map_sub,
      TorusFourier.conj_ch, TorusFourier.ch_neg_left, map_one, sub_mul, one_mul]
    rfl
  rw [ip, ← sum_congr rfl fun μ _ ↦ h μ]
  simp only [TorusFourier.hat, bondDivergence_apply, sub_eq_add_neg, mul_sum]
  exact sum_comm

/-- The divergence of a plane wave. -/
theorem bondDivergence_planeWaveField (θ : Site K) (c : Fin 4 → ℂ) (x : Site K) :
    bondDivergence ℂ (planeWaveField θ c) x = ip (d1sym (momentum θ)) c * planeWave θ x := by
  simp only [bondDivergence_apply, planeWaveField, ip, sum_mul, ← gradientSymbol_planeWave_eq_d1sym,
    gradientSymbol, sub_eq_add_neg, AddChar.map_add_eq_mul, planeWave_apply_eq_ch, map_add, map_neg,
    map_one, TorusFourier.conj_ch, TorusFourier.ch_neg_left]
  exact sum_congr rfl fun μ _ ↦ by ring

end CoreLean.WilsonLoop
