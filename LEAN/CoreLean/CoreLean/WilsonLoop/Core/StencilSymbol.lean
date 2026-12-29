module

public import CoreLean.WilsonLoop.Core.FibreSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.StencilFibre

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
* `scalarStencilSymbol v c p`: the matrix `Σ_r e^{ip·v_r} c(r)` of the symbol of a stencil with
  real scalar coefficients.

## Main statements

* `planeWave_intCast_eq_exp_torusMomentum`: `ψ_q(v) = e^{ip_q·v}` for every `v ∈ ℤ^d`.
* `blochFibre_stencilOp_eq_stencilSymbol`, `blochFibre_stencilOp_planeWave`: the fibre of a
  stencil at a character of momentum `p`, for instance the plane wave of `q`, is its symbol at `p`.
* `hasFibreSymbol_stencilOp`: so the stencil has the fibre symbol `stencilSymbol`.
* `kernelSymbol_stencilKernel`: `stencilSymbol` is the symbol of the limit kernel of the stencil.
* `continuous_stencilSymbol`, `stencilSymbol_add_of_mem_cubicLattice`: the symbol is continuous
  and periodic modulo `2π ℤ^d` (the latter through `kernelSymbol_add_of_mem_cubicLattice`).
* `stencilSymbol_smul`, `stencilSymbol_smul_smul_id`: the symbol is linear in the coefficients.
* `cellOperator_smul_id_comp`: matrices acting on the values at the components of the cells
  compose as matrices.
* `stencilSymbol_smul_id`: the symbol of a stencil with real scalar coefficients is its matrix,
  `s • id` if its matrix is `s • 1` (`stencilSymbol_smul_id_eq_smul_id`,
  `stencilSymbol_smul_id_add_eq_smul_id`);
  `scalarStencilSymbol_comp`, `scalarStencilSymbol_neg_transpose`: the matrix of a composite is the
  product of the matrices, that of the transposed stencil the conjugate transpose.

## References

* Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open AddAction Representation
open scoped Matrix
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
  simp only [kernelSymbol, intPhase, stencilSymbol, stencilKernel, LinearMap.sum_apply,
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

/-- **The symbol of a stencil is linear in the coefficients**: the coefficients `c • A` give `c`
times the symbol of the coefficients `A`. -/
theorem stencilSymbol_smul (v : P → Fin d → ℤ) (c : ℂ) (A : P → ι' → ι → V →ₗ[ℂ] W)
    (p : EuclideanSpace ℝ (Fin d)) :
    stencilSymbol v (c • A) p = c • stencilSymbol v A p := by
  simp only [stencilSymbol, Finset.smul_sum, smul_comm c]
  congr 1
  funext r
  congr 1
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  simp [cellOperator_apply, Finset.smul_sum]

/-! ### Stencils with real scalar coefficients -/

section Scalar

/-- **Scalar stencils with integer shifts compose**, the shifts read in an additive group with
one such as `ZMod N`: the composite is the stencil of the sums `w_q + v_r ∈ ℤ^d` of the integer
shifts, read there (`scalarStencilOp_comp`). -/
theorem scalarStencilOp_intCast_comp {R S M Q U ι'' : Type*} [Semiring R] [Semiring S]
    [AddGroupWithOne M] [Fintype Q] [Fintype ι'] [AddCommMonoid U] [Module R U] [Module S U]
    [SMulCommClass R S U] (v : P → Fin d → ℤ) (c : P → ι' → ι → S) (w : Q → Fin d → ℤ)
    (c' : Q → ι'' → ι' → S) :
    (scalarStencilOp R (fun q i ↦ (w q i : M)) c' : (ι' × (Fin d → M) → U) →ₗ[R] _) ∘ₗ
        scalarStencilOp R (fun r i ↦ (v r i : M)) c =
      scalarStencilOp R (fun q : Q × P ↦ fun i ↦ ((w q.1 + v q.2) i : M)) fun q i'' i ↦
        ∑ i', c' q.1 i'' i' * c q.2 i' i := by
  rw [scalarStencilOp_comp]
  congr
  funext q i
  simp only [Pi.add_apply, Int.cast_add]

omit [Fintype ι] in
/-- **The matrix of the symbol of a stencil with real scalar coefficients** `c(r, i', i)` and
integer shifts `v_r ∈ ℤ^d` (Supplement `S-sec:symbols`, "Symbols"):
`M(p)_{i'i} = Σ_r e^{ip·v_r} c(r, i', i)`.  The symbol of the stencil
`scalarStencilOp ℂ v c` is `M(p)` acting on the values at the components of the cell
(`stencilSymbol_smul_id`), so the symbols of the composites, transposes and sums of such stencils
are the products, conjugate transposes and sums of their matrices (`scalarStencilSymbol_comp`,
`scalarStencilSymbol_neg_transpose`). -/
def scalarStencilSymbol (v : P → Fin d → ℤ) (c : P → ι' → ι → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : Matrix ι' ι ℂ :=
  Matrix.of fun i' i ↦ ∑ r, Complex.exp (Complex.I * ∑ j, (p j * v r j : ℝ)) * c r i' i

omit [Fintype ι] in
@[simp]
theorem scalarStencilSymbol_apply (v : P → Fin d → ℤ) (c : P → ι' → ι → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (i' : ι') (i : ι) :
    scalarStencilSymbol v c p i' i =
      ∑ r, Complex.exp (Complex.I * ∑ j, (p j * v r j : ℝ)) * c r i' i :=
  rfl

/-- **The symbol of a stencil with real scalar coefficients is its matrix** `M(p)`
(`scalarStencilSymbol`), acting on the values at the components of the cell. -/
theorem stencilSymbol_smul_id (v : P → Fin d → ℤ) (c : P → ι' → ι → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    stencilSymbol v (fun r i' i ↦ c r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p =
      cellOperator fun b a ↦ scalarStencilSymbol v c p b.1 a.1 • LinearMap.id := by
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  simp only [stencilSymbol, ← cellOperator_smul, ← cellOperator_sum, cellOperator_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Finset.sum_apply, Finset.sum_smul, mul_smul, Complex.coe_smul]

/-- **The coefficients `b • c` of a stencil with real scalar coefficients give `b` times the
symbol of the coefficients `c`** (`stencilSymbol_smul`).  At the spacing `a` the differences have
the coefficients `a⁻¹ • d0Coeff`, `a⁻¹ • ds1Coeff`. -/
theorem stencilSymbol_smul_smul_id (v : P → Fin d → ℤ) (b : ℝ) (c : P → ι' → ι → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    stencilSymbol v (fun r i' i ↦ (b • c) r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p =
      (b : ℂ) • stencilSymbol v (fun r i' i ↦ c r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p := by
  rw [← stencilSymbol_smul]
  congr 1
  funext r i' i
  simp [mul_smul, Complex.coe_smul]

/-- **Matrices acting on the values at the components of the cells compose as matrices**:
`M` and `M'` acting on the cells `ι'' × Unit` and `ι' × Unit` compose to `M M'`
(`cellOperator_comp`). -/
theorem cellOperator_smul_id_comp {ι'' : Type*} [Fintype ι'] (M : Matrix ι'' ι' ℂ)
    (M' : Matrix ι' ι ℂ) :
    (cellOperator fun (b : ι'' × Unit) (a : ι' × Unit) ↦
        M b.1 a.1 • (LinearMap.id : V →ₗ[ℂ] V)) ∘ₗ
        (cellOperator fun (b : ι' × Unit) (a : ι × Unit) ↦
          M' b.1 a.1 • (LinearMap.id : V →ₗ[ℂ] V)) =
      cellOperator fun (b : ι'' × Unit) (a : ι × Unit) ↦ (M * M') b.1 a.1 • LinearMap.id := by
  rw [cellOperator_comp]
  congr 1
  funext b a
  simp [Matrix.mul_apply, Finset.sum_smul, Fintype.sum_prod_type, LinearMap.comp_smul, smul_smul,
    mul_comm]

/-- **The matrix `s • 1` acts on the cells `ι × Unit` as `s • id`.** -/
theorem cellOperator_smul_one_smul_id [DecidableEq ι] (s : ℂ) :
    (cellOperator fun b a : ι × Unit ↦ (s • (1 : Matrix ι ι ℂ)) b.1 a.1 • LinearMap.id :
      (ι × Unit → V) →ₗ[ℂ] (ι × Unit → V)) = s • LinearMap.id := by
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  simp only [cellOperator_apply, LinearMap.smul_apply, LinearMap.id_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_smul, zero_smul, Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.smul_apply]

/-- **A stencil with real scalar coefficients whose matrix is `s • 1` has the symbol `s • id`**
(`stencilSymbol_smul_id`). -/
theorem stencilSymbol_smul_id_eq_smul_id [DecidableEq ι] {v : P → Fin d → ℤ}
    {c : P → ι → ι → ℝ} {p : EuclideanSpace ℝ (Fin d)} {s : ℂ}
    (h : scalarStencilSymbol v c p = s • 1) :
    stencilSymbol v (fun r i' i ↦ c r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p =
      s • LinearMap.id := by
  rw [stencilSymbol_smul_id, h, cellOperator_smul_one_smul_id]

/-- **Two stencils with real scalar coefficients whose matrices add up to `s • 1` have symbols
adding up to `s • id`** (`stencilSymbol_smul_id`). -/
theorem stencilSymbol_smul_id_add_eq_smul_id [DecidableEq ι] {Q : Type*} [Fintype Q]
    {v : P → Fin d → ℤ} {c : P → ι → ι → ℝ} {w : Q → Fin d → ℤ} {c' : Q → ι → ι → ℝ}
    {p : EuclideanSpace ℝ (Fin d)} {s : ℂ}
    (h : scalarStencilSymbol v c p + scalarStencilSymbol w c' p = s • 1) :
    stencilSymbol v (fun r i' i ↦ c r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p +
        stencilSymbol w (fun r i' i ↦ c' r i' i • LinearMap.id) p = s • LinearMap.id := by
  rw [stencilSymbol_smul_id, stencilSymbol_smul_id, ← cellOperator_add, ←
    cellOperator_smul_one_smul_id, ← h]
  congr 1
  funext b a
  simp [add_smul]

omit [Fintype ι] in
/-- **The symbol of a composite of stencils is the product of the matrices**: the composite of
the stencils `(v, c)` and `(w, c')` is the stencil of the sums of the shifts and the products of
the coefficients (`scalarStencilOp_comp`), whose matrix is `M_{w,c'}(p) M_{v,c}(p)`. -/
theorem scalarStencilSymbol_comp {Q ι'' : Type*} [Fintype Q] [Fintype ι'] (v : P → Fin d → ℤ)
    (c : P → ι' → ι → ℝ) (w : Q → Fin d → ℤ) (c' : Q → ι'' → ι' → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    scalarStencilSymbol (fun q : Q × P ↦ w q.1 + v q.2)
        (fun q i'' i ↦ ∑ i', c' q.1 i'' i' * c q.2 i' i) p =
      scalarStencilSymbol w c' p * scalarStencilSymbol v c p := by
  ext i'' i
  simp only [scalarStencilSymbol_apply, Matrix.mul_apply, Fintype.sum_prod_type, Pi.add_apply,
    Int.cast_add, mul_add, Finset.sum_add_distrib, Complex.ofReal_add, mul_add, Complex.exp_add,
    Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun t ↦ (t.2.2, t.2.1, t.1), fun t ↦ (t.2.2, t.2.1, t.1),
    fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ by simp only [Equiv.coe_fn_mk]; ring

omit [Fintype ι] in
/-- **The symbol of the transposed stencil is the conjugate transpose**: the stencil of the
opposite shifts `-v` and the transposed real coefficients `c(r, i', i)`, the adjoint of the
stencil `(v, c)` on the `ℓ²` fields (`sum_inner_scalarStencilOp_apply`), has the matrix
`M_{v,c}(p)^*`: the phases `e^{-ip·v_r}` are the conjugates of `e^{ip·v_r}`. -/
theorem scalarStencilSymbol_neg_transpose (v : P → Fin d → ℤ) (c : P → ι' → ι → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    scalarStencilSymbol (-v) (fun r i i' ↦ c r i' i) p = (scalarStencilSymbol v c p)ᴴ := by
  ext i i'
  simp only [scalarStencilSymbol_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg, neg_mul]

end Scalar

end CoreLean.WilsonLoop
