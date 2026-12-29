module

public import Mathlib.Data.Matrix.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm

/-!
# Signed permutations acting on families in a module

A signed permutation `R = (σ, ε)` of `ι` (`SignedPerm`) acts on the families `x : ι → M` of
elements of any module, `(R x)_{σ i} = ε_i • x_i`.  This is the action of the symmetries of the
lattice `ℤ^ι` on the labels `ι → ZMod K` of the momenta of a torus, on the integer vectors
`ι → ℤ`, and, through `WithLp.ofLp`, the action `SignedPerm.linearIsometryEquiv` on
`PiLp p (fun _ : ι ↦ W)` (`SignedPerm.ofLp_linearIsometryEquiv`).

## Main definitions

* `SignedPerm.piLinearEquiv S M R`: the action `x ↦ R x` on `ι → M`, as an `S`-linear
  equivalence.

## Main statements

* `SignedPerm.piLinearEquiv_apply`, `SignedPerm.piLinearEquiv_apply_perm`:
  `(R x)_j = ε_{σ⁻¹ j} • x_{σ⁻¹ j}` and `(R x)_{σ i} = ε_i • x_i`.
* `SignedPerm.piLinearEquiv_mul`, `SignedPerm.piLinearEquiv_one`,
  `SignedPerm.piLinearEquiv_symm`: the action is a homomorphism.
* `SignedPerm.dotProduct_piLinearEquiv`: `(R x) ⬝ᵥ (R y) = x ⬝ᵥ y` over a commutative ring.
* `SignedPerm.ofLp_linearIsometryEquiv`: the action on `PiLp` is this action on the families.
-/

@[expose] public section

namespace SignedPerm

variable {ι : Type*} (S M : Type*) [Semiring S] [AddCommGroup M] [Module S M]

/-- **The action of a signed permutation on the families in a module**, `(R x)_{σ i} = ε_i • x_i`,
as an `S`-linear equivalence of `ι → M`. -/
def piLinearEquiv (R : SignedPerm ι) : (ι → M) ≃ₗ[S] (ι → M) where
  toFun x j := (R.sign (R.perm.symm j) : ℤ) • x (R.perm.symm j)
  invFun y i := (R.sign i : ℤ) • y (R.perm i)
  map_add' x y := funext fun j ↦ by simp [smul_add]
  map_smul' c x := funext fun j ↦ by simp [smul_comm c]
  left_inv x := funext fun i ↦ by simp [smul_smul, ← Units.val_mul]
  right_inv y := funext fun j ↦ by simp [smul_smul, ← Units.val_mul]

variable {S M}

/-- `(R x)_j = ε_{σ⁻¹ j} • x_{σ⁻¹ j}`. -/
theorem piLinearEquiv_apply (R : SignedPerm ι) (x : ι → M) (j : ι) :
    R.piLinearEquiv S M x j = (R.sign (R.perm.symm j) : ℤ) • x (R.perm.symm j) :=
  rfl

/-- `(R x)_{σ i} = ε_i • x_i`. -/
@[simp]
theorem piLinearEquiv_apply_perm (R : SignedPerm ι) (x : ι → M) (i : ι) :
    R.piLinearEquiv S M x (R.perm i) = (R.sign i : ℤ) • x i := by
  simp [piLinearEquiv_apply]

/-- `(R⁻¹ y)_i = ε_i • y_{σ i}`. -/
theorem piLinearEquiv_symm_apply (R : SignedPerm ι) (y : ι → M) (i : ι) :
    (R.piLinearEquiv S M).symm y i = (R.sign i : ℤ) • y (R.perm i) :=
  rfl

/-- The action of a product is the composition of the actions. -/
theorem piLinearEquiv_mul (R R' : SignedPerm ι) :
    (R * R').piLinearEquiv S M = (R'.piLinearEquiv S M).trans (R.piLinearEquiv S M) := by
  ext x j
  simp [piLinearEquiv_apply, smul_smul, Equiv.Perm.mul_def]

@[simp]
theorem piLinearEquiv_one : (1 : SignedPerm ι).piLinearEquiv S M = LinearEquiv.refl S _ := by
  ext x j
  simp [piLinearEquiv_apply, Equiv.Perm.one_def]

/-- The inverse of the action of `R` is the action of `R⁻¹`. -/
theorem piLinearEquiv_symm (R : SignedPerm ι) :
    (R.piLinearEquiv S M).symm = R⁻¹.piLinearEquiv S M := by
  ext y i
  simp [piLinearEquiv_symm_apply, piLinearEquiv_apply]
  rfl

/-- **The signed permutations preserve the dot product**: `(R x) ⬝ᵥ (R y) = x ⬝ᵥ y`, as
`ε_i² = 1`. -/
@[simp]
theorem dotProduct_piLinearEquiv [Fintype ι] {S : Type*} [CommRing S] (R : SignedPerm ι)
    (x y : ι → S) : R.piLinearEquiv S S x ⬝ᵥ R.piLinearEquiv S S y = x ⬝ᵥ y := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp R.perm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piLinearEquiv_apply_perm, piLinearEquiv_apply_perm, smul_mul_smul_comm, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul]

/-- **The action on `PiLp` is the action on the families**: `(R x).ofLp = R x.ofLp`. -/
@[simp]
theorem ofLp_linearIsometryEquiv [Fintype ι] (p : ENNReal) [Fact (1 ≤ p)] (𝕜 : Type*)
    [NormedRing 𝕜] {W : Type*} [SeminormedAddCommGroup W] [Module 𝕜 W] (R : SignedPerm ι)
    (x : PiLp p fun _ : ι ↦ W) :
    (R.linearIsometryEquiv p 𝕜 W x).ofLp = R.piLinearEquiv 𝕜 W x.ofLp := by
  ext j
  simp [linearIsometryEquiv_apply, piLinearEquiv_apply]

end SignedPerm
