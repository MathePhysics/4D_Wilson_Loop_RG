module

public import CoreLean.WilsonLoop.Core.FibreSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.StencilFibre

@[expose] public section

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
(`planeWave_intCast_eq_exp_torusMomentum`); along any family of tori it is a fibre symbol in the
sense of `HasFibreSymbol` (`hasFibreSymbol_stencilOp`).

The stencil also has a limit kernel, `stencilKernel` (`hasLimitKernel_stencilOp`), and its symbol
`kernelSymbol` is the same trigonometric polynomial, written as a sum over the translations rather
than over the terms of the stencil (`kernelSymbol_stencilKernel`).

## Main definitions

* `stencilSymbol v A p`: the symbol `Σ_r e^{ip·v_r} A(r)` of the stencil, on the cells `ι × Unit`.

## Main statements

* `planeWave_intCast_eq_exp_torusMomentum`: `ψ_q(v) = e^{ip_q·v}` for every `v ∈ ℤ^d`.
* `blochFibre_stencilOp_eq_stencilSymbol`, `blochFibre_stencilOp_planeWave`: the fibre of a
  stencil at a character of momentum `p`, for instance the plane wave of `q`, is its symbol at `p`.
* `blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave`: the fibre of `T' M_{ψ_q} T`
  at the plane wave of `q'` is `T'^(p_{q'} + p_q) T^(p_{q'})`.
* `hasFibreSymbol_stencilOp`: so the stencil has the fibre symbol `stencilSymbol`.
* `kernelSymbol_stencilKernel`: `stencilSymbol` is the symbol of the limit kernel of the stencil.
* `continuous_stencilSymbol`, `stencilSymbol_add_of_mem_cubicLattice`: the symbol is continuous
  and periodic modulo `2π ℤ^d` (the latter through `kernelSymbol_add_of_mem_cubicLattice`).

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
"Symbols"): `p ↦ Σ_r e^{ip·v_r} A(r)`, `A(r)` the operator on the functions on the cells `ι × Unit`
of the chart of a torus acting on itself with the kernel `A r` (`cellOperator`).  It is the fibre
of the stencil at the plane wave of every label, at the momentum of the label
(`blochFibre_stencilOp_planeWave`, `hasFibreSymbol_stencilOp`).  The same trigonometric polynomial
is the symbol `kernelSymbol` of the limit kernel `stencilKernel` of the stencil
(`kernelSymbol_stencilKernel`), summed over the translations instead of the terms of the stencil. -/
def stencilSymbol (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W)
    (p : EuclideanSpace ℝ (Fin d)) : (ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W) :=
  ∑ r, Complex.exp (Complex.I * ∑ i, (p i * v r i : ℝ)) • cellOperator fun b a ↦ A r b.1 a.1

/-- **The fibre of a stencil at a character of momentum `p` is its symbol at `p`**: if
`χ(v) = e^{ip·v}` on the integer vectors, the fibre of the stencil at `χ` is `stencilSymbol v A p`
(`blochFibre_stencilOp`). -/
theorem blochFibre_stencilOp_eq_stencilSymbol [NeZero N] {χ : AddChar (Fin d → ZMod N) ℂ}
    {p : EuclideanSpace ℝ (Fin d)}
    (hχ : ∀ u : Fin d → ℤ,
      χ (fun i ↦ (u i : ZMod N)) = Complex.exp (Complex.I * ∑ i, (p i * u i : ℝ)))
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W) :
    blochFibre ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι)
        ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι') χ
        (stencilOp (fun r i ↦ (v r i : ZMod N)) A) =
      stencilSymbol v A p := by
  rw [blochFibre_stencilOp, stencilSymbol]
  simp only [hχ, ← cellOperator_smul, ← cellOperator_sum]
  congr 1
  ext b a : 2
  simp only [Finset.sum_apply, Pi.smul_apply]

/-- **The fibre of a stencil at a plane wave is its symbol** at the momentum of the label
(`planeWave_intCast_eq_exp_torusMomentum`), on every torus. -/
theorem blochFibre_stencilOp_planeWave [NeZero N] (q : Fin d → ZMod N) (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) :
    blochFibre ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι)
        ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι') (planeWave q)
        (stencilOp (fun r i ↦ (v r i : ZMod N)) A) =
      stencilSymbol v A (torusMomentum q) :=
  blochFibre_stencilOp_eq_stencilSymbol (planeWave_intCast_eq_exp_torusMomentum q) v A

/-- **A vertex between two stencils, with a plane wave inserted, is a product of symbols at the
shifted momenta** (Supplement `S-sec:symbols`, "Symbols": the internal lines of the one-loop
integrand are at the quasi-momenta `p'` and `p' + p`).  The modulation by the plane wave `ψ_q`
between the stencils `T = stencilOp v A` and `T' = stencilOp v' A'`, the form of the first order
terms of the operators along the plane wave `ψ_q`, shifts the quasi-momenta by `ψ_q`
(`IsTwistedIntertwiningMap.blochFibre_comp`), so the fibre of `T' M_{ψ_q} T` at the plane wave of
`q'` is `T'^(p_{q'} + p_q) T^(p_{q'})`. -/
theorem blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave [NeZero N]
    {ι'' U : Type*} [Fintype ι'] [AddCommGroup U] [Module ℂ U] (q q' : Fin d → ZMod N)
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W) {P' : Type*} [Fintype P']
    (v' : P' → Fin d → ℤ) (A' : P' → ι'' → ι' → W →ₗ[ℂ] U) :
    blochFibre ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι)
        ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι'') (planeWave q')
        (stencilOp (fun r i ↦ (v' r i : ZMod N)) A' ∘ₗ modulationOp ι' W (planeWave q) ∘ₗ
          stencilOp (fun r i ↦ (v r i : ZMod N)) A) =
      stencilSymbol v' A' (torusMomentum q' + torusMomentum q) ∘ₗ
        stencilSymbol v A (torusMomentum q') := by
  have hT := (isTwistedIntertwiningMap_modulationOp (ι := ι') (V := W) (planeWave q)).comp
    (isIntertwiningMap_stencilOp (fun r i ↦ (v r i : ZMod N)) A).isTwistedIntertwiningMap
  rw [hT.blochFibre_comp (c' := (FundamentalChart.self _).prodSnd ι'), blochFibre_modulationOp_comp,
    blochFibre_stencilOp_planeWave, add_zero, blochFibre_stencilOp_eq_stencilSymbol]
  intro u
  rw [AddChar.add_apply, planeWave_intCast_eq_exp_torusMomentum,
    planeWave_intCast_eq_exp_torusMomentum, ← Complex.exp_add, ← mul_add]
  rw [add_comm]
  simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, Complex.ofReal_add]

/-- **A stencil has its symbol as fibre symbol** along every family of tori `(ℤ/K_m)^d` acting on
themselves, from the first torus on: no torus needs to be larger than the range of the stencil
(`blochFibre_stencilOp_planeWave`). -/
theorem hasFibreSymbol_stencilOp {α : Type*} (l : Filter α) {K : α → ℕ} [∀ m, NeZero (K m)]
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W) :
    HasFibreSymbol l (fun m ↦ (FundamentalChart.self (Fin d → ZMod (K m))).prodSnd ι)
      (fun m ↦ (FundamentalChart.self (Fin d → ZMod (K m))).prodSnd ι')
      (fun m ↦ stencilOp (fun r i ↦ (v r i : ZMod (K m))) A) (stencilSymbol v A) :=
  Filter.Eventually.of_forall fun _ q ↦ blochFibre_stencilOp_planeWave q v A

/-- **The two forms of the symbol of a stencil agree**: the symbol `kernelSymbol S κ` of its limit
kernel `κ = stencilKernel` in the charts of the tori acting on themselves
(`hasLimitKernel_stencilOp`), summed over a set `S` of translations containing the shifts, is its
symbol `stencilSymbol`, summed over the terms of the stencil. -/
theorem kernelSymbol_stencilKernel (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W)
    {S : Finset (Fin d → ℤ)} (hS : ∀ r, v r ∈ S) (p : EuclideanSpace ℝ (Fin d)) :
    kernelSymbol S (stencilKernel 1 (fun _ : Unit ↦ 0) Prod.fst (fun _ : ι' × Unit ↦ 0) v A) p =
      stencilSymbol v A p := by
  classical
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  simp only [kernelSymbol, stencilSymbol, stencilKernel, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, cellOperator_apply, Finset.smul_sum]
  simp only [Pi.zero_apply, zero_add, add_zero, Nat.cast_one, one_mul, ← funext_iff]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := P))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single (v r) (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun h ↦ absurd (hS r) h)]
  simp

/-- **The symbol of a stencil is continuous**, for every topology on the operators on the cells
for which the addition and the scalar multiplication are continuous. -/
theorem continuous_stencilSymbol [TopologicalSpace ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))]
    [ContinuousAdd ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))]
    [ContinuousSMul ℂ ((ι × Unit → V) →ₗ[ℂ] (ι' × Unit → W))] (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) :
    Continuous (stencilSymbol v A) := by
  unfold stencilSymbol
  fun_prop

/-- **The symbol of a stencil is periodic** modulo `2π ℤ^d`: it is the symbol of its limit kernel
(`kernelSymbol_stencilKernel`), periodic since the translations are integers
(`kernelSymbol_add_of_mem_cubicLattice`). -/
theorem stencilSymbol_add_of_mem_cubicLattice (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W)
    (p : EuclideanSpace ℝ (Fin d)) {ℓ : EuclideanSpace ℝ (Fin d)}
    (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin d) π) :
    stencilSymbol v A (p + ℓ) = stencilSymbol v A p := by
  classical
  have hS (r : P) : v r ∈ Finset.univ.image v := Finset.mem_image_of_mem v (Finset.mem_univ r)
  rw [← kernelSymbol_stencilKernel v A hS, ← kernelSymbol_stencilKernel v A hS,
    kernelSymbol_add_of_mem_cubicLattice _ _ _ hℓ]

end CoreLean.WilsonLoop
