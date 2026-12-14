import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.StencilFibre

/-!
# The symbols of stencils on the tori

Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol".  For a stencil with integer
shifts `v_r ∈ ℤ^d` and coefficients `A(r)` which do not depend on the torus, the Bloch fibre at
the plane wave of a label `q` of the torus `(ℤ/N)^d` (`blochFibre_stencilOp`) is
`Σ_r e^{ip·v_r} A(r)` at the momentum `p = 2πq̃/N` of `q` (`blochFibre_stencilOp_planeWave`): the
**symbol** of the stencil (`stencilSymbol`), a trigonometric polynomial in `p`, continuous and
`2π`-periodic (`continuous_stencilSymbol`, `stencilSymbol_add_of_mem_cubicLattice`), the same on
all the tori and for every label.  This needs no torus to be large: the phases `e^{ip·v_r}` of the
plane wave are those of any integer representative of the shift
(`planeWave_intCast_eq_exp_torusMomentum`).

## Main definitions

* `stencilSymbol v A p`: the symbol `Σ_r e^{ip·v_r} A(r)` of the stencil, on the cells `ι × Unit`.

## Main statements

* `planeWave_intCast_eq_exp_torusMomentum`: `ψ_q(v) = e^{ip_q·v}` for every `v ∈ ℤ^d`.
* `blochFibre_stencilOp_planeWave`: the fibre of a stencil at the plane wave of `q` is its symbol
  at the momentum of `q`.
* `continuous_stencilSymbol`, `stencilSymbol_add_of_mem_cubicLattice`: the symbol is continuous
  and periodic modulo `2π ℤ^d`.

## References

* Supplement `S-sec:symbols` ("Symbols").
-/

open AddAction Representation
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

variable {d N : ℕ}

/-- **The plane wave at an integer vector**: `ψ_q(v) = e^{ip·v}` with the momentum `p = 2πq̃/N` of
`q` (`torusMomentum`), for every integer representative `v ∈ ℤ^d` of the site. -/
theorem planeWave_intCast_eq_exp_torusMomentum [NeZero N] (q : Fin d → ZMod N) (v : Fin d → ℤ) :
    planeWave q (fun i ↦ (v i : ZMod N)) =
      Complex.exp (Complex.I * ∑ i, (torusMomentum q i * v i : ℝ)) := by
  have hdot : q ⬝ᵥ (fun i ↦ (v i : ZMod N)) = ((∑ i, (q i).valMinAbs * v i : ℤ) : ZMod N) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
  rw [planeWave_apply, hdot, ZMod.stdAddChar_coe]
  congr 1
  simp only [torusMomentum_apply, Int.cast_sum, Int.cast_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

variable {P ι ι' V W : Type*} [Fintype P] [Fintype ι] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- **The symbol of a stencil with integer shifts** `v_r ∈ ℤ^d` (Supplement `S-sec:symbols`,
"Symbols"): `p ↦ Σ_r e^{ip·v_r} A(r)`, an operator on the functions on the cells `ι × Unit` of the
chart of a torus acting on itself.  It is the fibre of the stencil at the plane wave of every
label, at the momentum of the label (`blochFibre_stencilOp_planeWave`). -/
def stencilSymbol (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W)
    (p : EuclideanSpace ℝ (Fin d)) : (ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W) :=
  cellOperator fun b a ↦ ∑ r, Complex.exp (Complex.I * ∑ i, (p i * v r i : ℝ)) • A r b.1 a.1

/-- **The fibre of a stencil at a plane wave is its symbol** at the momentum of the label
(`blochFibre_stencilOp`, `planeWave_intCast_eq_exp_torusMomentum`), on every torus. -/
theorem blochFibre_stencilOp_planeWave [NeZero N] (q : Fin d → ZMod N) (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) :
    blochFibre ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι)
        ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι') (planeWave q)
        (stencilOp (fun r i ↦ (v r i : ZMod N)) A) =
      stencilSymbol v A (torusMomentum q) := by
  rw [blochFibre_stencilOp, stencilSymbol]
  simp only [planeWave_intCast_eq_exp_torusMomentum]

/-- **The symbol of a stencil is continuous**, for every topology on the operators on the cells
for which the addition and the scalar multiplication are continuous. -/
theorem continuous_stencilSymbol [TopologicalSpace ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))]
    [ContinuousAdd ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))]
    [ContinuousSMul ℂ ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))] (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) :
    Continuous (stencilSymbol v A) := by
  have h (p : EuclideanSpace ℝ (Fin d)) : stencilSymbol v A p =
      ∑ r, Complex.exp (Complex.I * ∑ i, (p i * v r i : ℝ)) •
        cellOperator fun b a ↦ A r b.1 a.1 :=
    LinearMap.ext fun w ↦ funext fun b ↦ by
      simp only [stencilSymbol, Finset.sum_apply, Pi.smul_apply, cellOperator_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
      exact Finset.sum_comm
  rw [show stencilSymbol v A = _ from funext h]
  fun_prop

/-- **The symbol of a stencil is periodic** modulo `2π ℤ^d`: the shifts are integers. -/
theorem stencilSymbol_add_of_mem_cubicLattice (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W)
    (p : EuclideanSpace ℝ (Fin d)) {ℓ : EuclideanSpace ℝ (Fin d)}
    (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin d) π) :
    stencilSymbol v A (p + ℓ) = stencilSymbol v A p := by
  have h (r : P) : Complex.exp (Complex.I * ∑ i, ((p + ℓ) i * v r i : ℝ)) =
      Complex.exp (Complex.I * ∑ i, (p i * v r i : ℝ)) := by
    choose n hn using EuclideanSpace.mem_cubicLattice.1 hℓ
    have : Complex.I * ∑ i, ((p + ℓ) i * v r i : ℝ) =
        Complex.I * ∑ i, (p i * v r i : ℝ) + (∑ i, n i * v r i : ℤ) * (2 * π * Complex.I) := by
      simp only [PiLp.add_apply, ← hn, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_intCast, Complex.ofReal_ofNat, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [stencilSymbol, h]

end CoreLean.WilsonLoop
