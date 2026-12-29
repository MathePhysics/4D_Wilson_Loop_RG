module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Signed permutations of the coordinates — hyperoctahedral group, reflections, `L^p` isometries

A *signed permutation* of a type `ι` is a permutation `σ` of `ι` together with signs
`ε : ι → ℤˣ`.  It acts on the families `x : ι → W` of elements of an additive group by
`(R x)_{σ i} = ε_i • x_i`, and for `ι = Fin d` these are the signed permutation matrices, the
hyperoctahedral group of the symmetries of the cube `[-1, 1]^d`.  On `PiLp p (fun _ : ι ↦ W)`, for
`W` a normed space, the action is a linear isometry equivalence.

## Main definitions

* `SignedPerm ι`: the data `(σ, ε)`, with its group structure, the composition of the actions:
  `(σ₁, ε¹)(σ₂, ε²) = (σ₁ σ₂, i ↦ ε¹_{σ₂ i} ε²_i)`.
* `SignedPerm.mulEquivSemidirectProduct`: the signed permutations are the semidirect product
  `(ι → ℤˣ) ⋊[mulAutArrow] Equiv.Perm ι`, with `R ↦ (j ↦ ε_{σ⁻¹ j}, σ)`.
* `SignedPerm.reflection i`: the reflection `x_i ↦ -x_i` of the coordinate `i`.
* `SignedPerm.linearIsometryEquiv p 𝕜 W R`: the action `x ↦ R x` of `R` on
  `PiLp p (fun _ : ι ↦ W)`, as a `𝕜`-linear isometry equivalence, and
  `SignedPerm.linearIsometryEquivHom p 𝕜 W`, the same as a homomorphism of groups.

## Main statements

* `SignedPerm.linearIsometryEquiv_apply`, `SignedPerm.linearIsometryEquiv_apply_perm`:
  `(R x)_j = ε_{σ⁻¹ j} • x_{σ⁻¹ j}` and `(R x)_{σ i} = ε_i • x_i`.
* `SignedPerm.linearIsometryEquiv_mul`, `SignedPerm.linearIsometryEquiv_one`,
  `SignedPerm.linearIsometryEquiv_inv`, `SignedPerm.linearIsometryEquiv_symm`: the action is a
  homomorphism.
* `SignedPerm.card`: there are `2^d d!` signed permutations of `d` coordinates.
* `SignedPerm.linearIsometryEquiv_single`: `R` maps `w e_i` to `ε_i w e_{σ i}`.
* `SignedPerm.linearIsometryEquiv_reflection_apply`: `(R_i x)_j = -x_j` for `j = i` and `x_j`
  otherwise; `SignedPerm.linearIsometryEquiv_reflection_single`: `R_i e_j = ±e_j`, with the sign
  `-1` exactly when `j = i`; `SignedPerm.reflection_mul_self`: `R_i² = 1`.

## Implementation notes

The convention `(R x)_{σ i} = ε_i x_i`, with the signs indexed by the source coordinate, is that of
the lattice symmetries `CoreLean.WilsonLoop.LatticeSymm` and of upstream's
`CoreLean.RetainedSmallField.SignedPerm`, which take the signs in `Bool`;
`CoreLean.WilsonLoop.LatticeSymm.linearPart` is the signed permutation of a lattice symmetry, a
homomorphism.  In the semidirect product the signs are indexed by the target coordinate.  Mathlib
has no hyperoctahedral group (its `RegularWreathProduct` is a different group).

## References

* Balaban supplement, `lem:second-order-vanishing`: the covariance of the symbols under the
  signed permutations `R` of the momenta, with `ρ(R, 0)` the signed permutation matrix of `R`.
-/

@[expose] public section

noncomputable section

/-- A **signed permutation** of `ι`: a permutation `σ` of `ι` and signs `ε : ι → ℤˣ`, acting by
`(R x)_{σ i} = ε_i x_i`.  For `ι = Fin d` these are the `d × d` signed permutation matrices. -/
@[ext]
structure SignedPerm (ι : Type*) where
  /-- The permutation `σ` of the coordinates. -/
  perm : Equiv.Perm ι
  /-- The signs `ε_i = ±1`. -/
  sign : ι → ℤˣ

namespace SignedPerm

variable {ι : Type*}

/-! ### The group structure -/

instance : One (SignedPerm ι) := ⟨⟨1, 1⟩⟩

/-- The composition: `(σ₁, ε¹)(σ₂, ε²) = (σ₁ σ₂, i ↦ ε¹_{σ₂ i} ε²_i)`. -/
instance : Mul (SignedPerm ι) :=
  ⟨fun R S ↦ ⟨R.perm * S.perm, fun i ↦ R.sign (S.perm i) * S.sign i⟩⟩

/-- The inverse: `(σ, ε)⁻¹ = (σ⁻¹, j ↦ ε_{σ⁻¹ j}⁻¹)`. -/
instance : Inv (SignedPerm ι) :=
  ⟨fun R ↦ ⟨R.perm⁻¹, fun j ↦ (R.sign (R.perm⁻¹ j))⁻¹⟩⟩

@[simp] theorem one_perm : (1 : SignedPerm ι).perm = 1 := rfl

@[simp] theorem one_sign : (1 : SignedPerm ι).sign = 1 := rfl

@[simp] theorem mul_perm (R S : SignedPerm ι) : (R * S).perm = R.perm * S.perm := rfl

@[simp] theorem mul_sign (R S : SignedPerm ι) (i : ι) :
    (R * S).sign i = R.sign (S.perm i) * S.sign i := rfl

@[simp] theorem inv_perm (R : SignedPerm ι) : R⁻¹.perm = R.perm⁻¹ := rfl

@[simp] theorem inv_sign (R : SignedPerm ι) (j : ι) :
    R⁻¹.sign j = (R.sign (R.perm⁻¹ j))⁻¹ := rfl

instance : Group (SignedPerm ι) where
  mul_assoc R S T := by ext <;> simp [mul_assoc]
  one_mul R := by ext <;> simp
  mul_one R := by ext <;> simp
  inv_mul_cancel R := by ext <;> simp

/-- **The signed permutations are the semidirect product** `(ι → ℤˣ) ⋊ Perm ι`, the permutations
acting on the signs by `(σ • n)_j = n_{σ⁻¹ j}` (`mulAutArrow`): `(σ, ε) ↦ (j ↦ ε_{σ⁻¹ j}, σ)`, the
signs being indexed by the target coordinate in the semidirect product. -/
def mulEquivSemidirectProduct :
    SignedPerm ι ≃* (ι → ℤˣ) ⋊[mulAutArrow] Equiv.Perm ι where
  toFun R := ⟨fun j ↦ R.sign (R.perm⁻¹ j), R.perm⟩
  invFun x := ⟨x.right, fun i ↦ x.left (x.right i)⟩
  left_inv R := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' R S := by
    refine SemidirectProduct.ext (funext fun j ↦ ?_) rfl
    change _ = R.sign (R.perm⁻¹ j) * S.sign (S.perm⁻¹ (R.perm⁻¹ j))
    simp

@[simp] theorem mulEquivSemidirectProduct_apply_right (R : SignedPerm ι) :
    (mulEquivSemidirectProduct R).right = R.perm := rfl

@[simp] theorem mulEquivSemidirectProduct_apply_left (R : SignedPerm ι) (j : ι) :
    (mulEquivSemidirectProduct R).left j = R.sign (R.perm⁻¹ j) := rfl

/-- The signed permutations as pairs `(σ, ε)`. -/
def equivProd : SignedPerm ι ≃ Equiv.Perm ι × (ι → ℤˣ) where
  toFun R := (R.perm, R.sign)
  invFun x := ⟨x.1, x.2⟩

instance [Fintype ι] [DecidableEq ι] : Fintype (SignedPerm ι) := .ofEquiv _ equivProd.symm

/-- There are `2^d d!` signed permutations of `d` coordinates. -/
theorem card [Fintype ι] [DecidableEq ι] :
    Fintype.card (SignedPerm ι) = 2 ^ Fintype.card ι * (Fintype.card ι).factorial := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_units_int, mul_comm]

/-! ### Reflections -/

/-- The **reflection** `x_i ↦ -x_i` of the coordinate `i`. -/
def reflection [DecidableEq ι] (i : ι) : SignedPerm ι :=
  ⟨1, fun j ↦ if j = i then -1 else 1⟩

@[simp] theorem reflection_perm [DecidableEq ι] (i : ι) : (reflection i).perm = 1 := rfl

theorem reflection_sign [DecidableEq ι] (i j : ι) :
    (reflection i).sign j = if j = i then -1 else 1 := rfl

/-- The reflections are involutions. -/
@[simp]
theorem reflection_mul_self [DecidableEq ι] (i : ι) : reflection i * reflection i = 1 := by
  ext j
  · simp
  · by_cases h : j = i <;> simp [reflection_sign, h]

@[simp]
theorem reflection_inv [DecidableEq ι] (i : ι) : (reflection i)⁻¹ = reflection i :=
  inv_eq_of_mul_eq_one_left (reflection_mul_self i)

/-! ### The action on `PiLp` -/

section Isometry

variable (p : ENNReal) [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜]
  (W : Type*) [SeminormedAddCommGroup W] [Module 𝕜 W]

/-- Multiplication by a sign `±1` as a linear isometry equivalence. -/
def signIsometry (u : ℤˣ) : W ≃ₗᵢ[𝕜] W where
  toFun x := (u : ℤ) • x
  invFun x := (u : ℤ) • x
  map_add' := smul_add _
  map_smul' c x := (smul_comm c (u : ℤ) x).symm
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  norm_map' x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

variable [Fintype ι]

/-- **The action of a signed permutation** `R = (σ, ε)` on `PiLp p (fun _ : ι ↦ W)`,
`(R x)_{σ i} = ε_i • x_i`, as a `𝕜`-linear isometry equivalence.  The explicit arguments are in
the order of `LinearIsometryEquiv.piLpCongrLeft`. -/
def linearIsometryEquiv (R : SignedPerm ι) :
    PiLp p (fun _ : ι ↦ W) ≃ₗᵢ[𝕜] PiLp p (fun _ : ι ↦ W) :=
  (LinearIsometryEquiv.piLpCongrRight p fun i ↦ signIsometry 𝕜 W (R.sign i)).trans
    (LinearIsometryEquiv.piLpCongrLeft p 𝕜 W R.perm)

variable {p 𝕜 W}

/-- `(R x)_j = ε_{σ⁻¹ j} • x_{σ⁻¹ j}`. -/
theorem linearIsometryEquiv_apply (R : SignedPerm ι) (x : PiLp p (fun _ : ι ↦ W)) (j : ι) :
    R.linearIsometryEquiv p 𝕜 W x j = (R.sign (R.perm.symm j) : ℤ) • x (R.perm.symm j) := by
  simp [linearIsometryEquiv, signIsometry, Equiv.piCongrLeft'_apply]

/-- `(R x)_{σ i} = ε_i • x_i`. -/
@[simp]
theorem linearIsometryEquiv_apply_perm (R : SignedPerm ι) (x : PiLp p (fun _ : ι ↦ W)) (i : ι) :
    R.linearIsometryEquiv p 𝕜 W x (R.perm i) = (R.sign i : ℤ) • x i := by
  simp [linearIsometryEquiv_apply]

/-- The action of a product is the composition of the actions. -/
theorem linearIsometryEquiv_mul (R S : SignedPerm ι) :
    (R * S).linearIsometryEquiv p 𝕜 W =
      R.linearIsometryEquiv p 𝕜 W * S.linearIsometryEquiv p 𝕜 W := by
  ext x j
  simp [LinearIsometryEquiv.coe_mul, linearIsometryEquiv_apply, smul_smul, Equiv.Perm.mul_def]

@[simp]
theorem linearIsometryEquiv_one : (1 : SignedPerm ι).linearIsometryEquiv p 𝕜 W = 1 := by
  ext x j
  simp [linearIsometryEquiv_apply, Equiv.Perm.one_def]

variable (p 𝕜 W) in
/-- **The action of the signed permutations** on `PiLp p (fun _ : ι ↦ W)` as a homomorphism to
the group of the `𝕜`-linear isometry equivalences. -/
@[simps]
def linearIsometryEquivHom :
    SignedPerm ι →* (PiLp p (fun _ : ι ↦ W) ≃ₗᵢ[𝕜] PiLp p (fun _ : ι ↦ W)) where
  toFun R := R.linearIsometryEquiv p 𝕜 W
  map_one' := linearIsometryEquiv_one
  map_mul' := linearIsometryEquiv_mul

theorem linearIsometryEquiv_inv (R : SignedPerm ι) :
    R⁻¹.linearIsometryEquiv p 𝕜 W = (R.linearIsometryEquiv p 𝕜 W)⁻¹ :=
  map_inv (linearIsometryEquivHom p 𝕜 W) R

/-- The inverse of the action of `R` is the action of `R⁻¹`. -/
theorem linearIsometryEquiv_symm (R : SignedPerm ι) :
    (R.linearIsometryEquiv p 𝕜 W).symm = R⁻¹.linearIsometryEquiv p 𝕜 W :=
  (linearIsometryEquiv_inv R).symm

variable [DecidableEq ι]

/-- **`R` maps `w e_i` to `ε_i w e_{σ i}`**. -/
theorem linearIsometryEquiv_single (R : SignedPerm ι) (i : ι) (w : W) :
    R.linearIsometryEquiv p 𝕜 W (PiLp.single p i w) =
      PiLp.single p (R.perm i) ((R.sign i : ℤ) • w) := by
  ext j
  rw [linearIsometryEquiv_apply]
  by_cases h : j = R.perm i
  · subst h; simp
  · simp [h, Equiv.symm_apply_eq]

/-- The reflection of the coordinate `i` negates the coordinate `i` and fixes the others. -/
theorem linearIsometryEquiv_reflection_apply (i : ι) (x : PiLp p (fun _ : ι ↦ W)) (j : ι) :
    (reflection i).linearIsometryEquiv p 𝕜 W x j = if j = i then -x j else x j := by
  rw [linearIsometryEquiv_apply]
  split_ifs with h <;> simp [reflection, h, Equiv.Perm.one_def]

/-- `R_i e_j = -e_j` for `j = i` and `e_j` otherwise. -/
theorem linearIsometryEquiv_reflection_single (i j : ι) (w : W) :
    (reflection i).linearIsometryEquiv p 𝕜 W (PiLp.single p j w) =
      PiLp.single p j (if j = i then -w else w) := by
  rw [linearIsometryEquiv_single]
  split_ifs with h <;> simp [reflection, h]

/-- The reflections act by involutions. -/
@[simp]
theorem linearIsometryEquiv_reflection_reflection (i : ι) (x : PiLp p (fun _ : ι ↦ W)) :
    (reflection i).linearIsometryEquiv p 𝕜 W ((reflection i).linearIsometryEquiv p 𝕜 W x) = x := by
  ext j
  simp only [linearIsometryEquiv_reflection_apply]
  split_ifs <;> simp

end Isometry

end SignedPerm

end
