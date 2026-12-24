module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The central second difference

For a function `f : M → G` from an additive group to an additive commutative group, the central
second difference of `f` at `x` with step `h` is
`δ²_h f(x) = f (x + h) + f (x - h) - 2 f(x)`.
It is the second forward difference `Δ_[h]^[2] f` of Mathlib (`Mathlib.Algebra.Group.ForwardDiff`)
taken at `x - h`, centred at `x`, and the sum `Δ_[h] f x + Δ_[-h] f x` of the forward differences
in the two directions; it is even in the step, and linear in `f`.  It satisfies a product rule, in
the style of Mathlib's `fwdDiff_smul`, and, in a field, a quotient rule for `f⁻¹`.

## Main definitions

* `secondCentralDiff h f x`: `f (x + h) + f (x - h) - 2 • f x`.

## Main statements

* `secondCentralDiff_eq_fwdDiff_iter`: `δ²_h f(x) = Δ_[h]^[2] f (x - h)`.
* `secondCentralDiff_eq_fwdDiff_add_fwdDiff`: `δ²_h f(x) = Δ_[h] f x + Δ_[-h] f x`.
* `secondCentralDiff_smul`, `secondCentralDiff_mul`: the product rule
  `δ²_h (f • g) = δ²_h f • g + f • δ²_h g + Δ_[h] f • Δ_[h] g + Δ_[-h] f • Δ_[-h] g`
  (`eq:product-difference`).
* `fwdDiff_inv_apply`, `secondCentralDiff_inv_apply`: the differences of `f⁻¹` in a field, where
  `f` does not vanish at `x` and `x ± h`.
* `secondCentralDiff_neg_step`: `δ²_{-h} f = δ²_h f`.
* the linearity of `f ↦ δ²_h f` (`secondCentralDiff_add`, `secondCentralDiff_const_smul`, ...).

## References

* Balaban supplement, proof of `lem:infrared`: the second difference
  `Δ²G(ℓ) = G(ℓ, ξ) + G(ℓ, -ξ) - 2 G(ℓ, 0)` in the step `ξ`, at the base point `0`;
  `eq:product-difference` and the identity for reciprocals in "A calculus of second differences".
-/

open fwdDiff

variable {M G : Type*}

section AddGroup

variable [AddGroup M] [AddCommGroup G]

/-- **The central second difference** `f (x + h) + f (x - h) - 2 • f x` of `f` at `x`, with
step `h`. -/
def secondCentralDiff (h : M) (f : M → G) (x : M) : G :=
  f (x + h) + f (x - h) - 2 • f x

theorem secondCentralDiff_apply (h : M) (f : M → G) (x : M) :
    secondCentralDiff h f x = f (x + h) + f (x - h) - 2 • f x :=
  rfl

@[simp]
theorem secondCentralDiff_zero_step (f : M → G) : secondCentralDiff 0 f = 0 := by
  ext x
  simp [secondCentralDiff, two_nsmul]

/-- The central second difference is even in the step. -/
@[simp]
theorem secondCentralDiff_neg_step (h : M) (f : M → G) :
    secondCentralDiff (-h) f = secondCentralDiff h f := by
  ext x
  rw [secondCentralDiff, secondCentralDiff, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (f (x - h))]

@[simp]
theorem secondCentralDiff_zero (h : M) : secondCentralDiff h (0 : M → G) = 0 := by
  ext x
  simp [secondCentralDiff]

@[simp]
theorem secondCentralDiff_const (h : M) (g : G) : secondCentralDiff h (fun _ : M ↦ g) = 0 := by
  ext x
  simp [secondCentralDiff, two_nsmul]

@[simp]
theorem secondCentralDiff_add (h : M) (f g : M → G) :
    secondCentralDiff h (f + g) = secondCentralDiff h f + secondCentralDiff h g := by
  ext x
  simp only [secondCentralDiff, Pi.add_apply, nsmul_add]
  abel

@[simp]
theorem secondCentralDiff_neg (h : M) (f : M → G) :
    secondCentralDiff h (-f) = -secondCentralDiff h f := by
  ext x
  simp only [secondCentralDiff, Pi.neg_apply, smul_neg]
  abel

@[simp]
theorem secondCentralDiff_sub (h : M) (f g : M → G) :
    secondCentralDiff h (f - g) = secondCentralDiff h f - secondCentralDiff h g := by
  rw [sub_eq_add_neg, secondCentralDiff_add, secondCentralDiff_neg, ← sub_eq_add_neg]

@[simp]
theorem secondCentralDiff_const_smul {R : Type*} [Monoid R] [DistribMulAction R G] (h : M) (r : R)
    (f : M → G) : secondCentralDiff h (r • f) = r • secondCentralDiff h f := by
  ext x
  simp only [secondCentralDiff, Pi.smul_apply, smul_sub, smul_add, smul_comm r (2 : ℕ)]

@[simp]
theorem secondCentralDiff_finsetSum {ι : Type*} (s : Finset ι) (h : M) (f : ι → M → G) :
    secondCentralDiff h (∑ i ∈ s, f i) = ∑ i ∈ s, secondCentralDiff h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, secondCentralDiff_add, ih]

end AddGroup

/-- **The central second difference is a second forward difference**:
`f (x + h) + f (x - h) - 2 f(x) = Δ_[h]^[2] f (x - h)`. -/
theorem secondCentralDiff_eq_fwdDiff_iter [AddCommGroup M] [AddCommGroup G] (h : M) (f : M → G)
    (x : M) : secondCentralDiff h f x = (Δ_[h]^[2] f) (x - h) := by
  simp [secondCentralDiff, fwdDiff, two_nsmul]
  abel

/-- **The central second difference is the sum of the forward differences in the two
directions**: `δ²_h f(x) = Δ_[h] f x + Δ_[-h] f x`. -/
theorem secondCentralDiff_eq_fwdDiff_add_fwdDiff [AddCommGroup M] [AddCommGroup G] (h : M)
    (f : M → G) (x : M) : secondCentralDiff h f x = Δ_[h] f x + Δ_[-h] f x := by
  rw [secondCentralDiff, fwdDiff, fwdDiff, ← sub_eq_add_neg, two_nsmul]
  abel

/-- **The product rule for the central second difference** (Balaban supplement,
`eq:product-difference`):
`δ²_h (f • g) = δ²_h f • g + f • δ²_h g + Δ_[h] f • Δ_[h] g + Δ_[-h] f • Δ_[-h] g`.
Compare Mathlib's `fwdDiff_smul`. -/
theorem secondCentralDiff_smul [AddCommGroup M] [AddCommGroup G] {R : Type*} [Ring R]
    [Module R G] (h : M) (f : M → R) (g : M → G) :
    secondCentralDiff h (f • g) = secondCentralDiff h f • g + f • secondCentralDiff h g +
      Δ_[h] f • Δ_[h] g + Δ_[-h] f • Δ_[-h] g := by
  ext x
  simp only [secondCentralDiff, fwdDiff, Pi.smul_apply', Pi.add_apply, ← sub_eq_add_neg,
    two_nsmul, smul_sub, sub_smul, smul_add, add_smul]
  abel

/-- **The product rule for the central second difference** in a ring (Balaban supplement,
`eq:product-difference`):
`δ²_h (f * g) = δ²_h f * g + f * δ²_h g + Δ_[h] f * Δ_[h] g + Δ_[-h] f * Δ_[-h] g`. -/
theorem secondCentralDiff_mul [AddCommGroup M] {R : Type*} [Ring R] (h : M) (f g : M → R) :
    secondCentralDiff h (f * g) = secondCentralDiff h f * g + f * secondCentralDiff h g +
      Δ_[h] f * Δ_[h] g + Δ_[-h] f * Δ_[-h] g :=
  secondCentralDiff_smul h f g

section Field

variable [AddCommGroup M] {K : Type*} [Field K]

/-- The forward difference of a reciprocal:
`Δ_[h] f⁻¹ x = -Δ_[h] f x / (f (x + h) * f x)` where `f (x + h) ≠ 0` and `f x ≠ 0`. -/
theorem fwdDiff_inv_apply {h x : M} {f : M → K} (hh : f (x + h) ≠ 0) (hx : f x ≠ 0) :
    Δ_[h] f⁻¹ x = -Δ_[h] f x / (f (x + h) * f x) := by
  simp only [fwdDiff, Pi.inv_apply]
  field_simp
  ring

/-- **The central second difference of a reciprocal** (Balaban supplement, proof of
`lem:infrared`, "A calculus of second differences"): with `x₀ = f x`, `x± = f (x ± h)`, all
nonzero, `1/x₊ + 1/x₋ - 2/x₀ = (-x₀ (x₊ + x₋ - 2x₀) - 2 (x₊ - x₀)(x₋ - x₀)) / (x₊ x₋ x₀)`, that is,
`δ²_h f⁻¹ x = (-(f x * δ²_h f x) - 2 * (Δ_[h] f x * Δ_[-h] f x)) / (f (x + h) * f (x - h) * f x)`.
-/
theorem secondCentralDiff_inv_apply {h x : M} {f : M → K} (hp : f (x + h) ≠ 0)
    (hm : f (x - h) ≠ 0) (hx : f x ≠ 0) :
    secondCentralDiff h f⁻¹ x = (-(f x * secondCentralDiff h f x) -
      2 * (Δ_[h] f x * Δ_[-h] f x)) / (f (x + h) * f (x - h) * f x) := by
  simp only [secondCentralDiff, fwdDiff, Pi.inv_apply, ← sub_eq_add_neg, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp
  ring

end Field
