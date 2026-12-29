module

public import CoreLean.WilsonLoop.Core.MidpointPhase
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CubicLattice
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.SignedPerm

/-!
# The signed permutations in the base phases

A signed permutation `R = (σ, ε)` of the axes acts on the symbols in the midpoint phases, the
`1`-forms `e^{i⟨ξ, x + e_μ/2⟩}` of the source, by its matrix `P_R`; on the symbols in the base
phases `e^{i⟨ξ, x⟩}` of the Lean, at the momentum `ξ`, it acts by `ρ(R, ξ) = D(R ξ) P_R D(ξ)^*`
(`basePhaseSignedPerm`), `D(ξ) = diag(e^{iξ_μ/2})` the change to the midpoint phases
(`midpointPhase`).  Its entries are `ρ(R, ξ)_{σ i, i} = ε_i e^{i(ε_i - 1)ξ_i/2}`
(`basePhaseSignedPerm_apply`): `1` or `-e^{-iξ_i}`, so that `ρ(R, ξ)` is periodic modulo
`2π ℤ^ι` in `ξ` (`basePhaseSignedPerm_add_of_mem_cubicLattice`), although `D(ξ)` is not.  It is
unitary (`conjTranspose_basePhaseSignedPerm_mul`), and maps the pure gauge amplitude at `ξ` to
that at `R ξ` (`basePhaseSignedPerm_mulVec_cexp_sub_one`).

## Main definitions

* `basePhaseSignedPerm R ξ`: the signed permutation `R` in the base phases at `ξ`.

## References

* Supplement, proof of `S-lem:second-order-vanishing` (the representation `ρ(R, ξ)`), and the
  remark after `S-lem:angular-coefficient`.
-/

@[expose] public section

open Matrix
open scoped Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The signed permutations in the base phases -/

section BasePhase

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : SignedPerm ι)

/-- **A signed permutation in the base phases** (Supplement, proof of
`S-lem:second-order-vanishing`: the representation `ρ(R, ξ)`): `ρ(R, ξ) = D(R ξ) P_R D(ξ)^*`,
the signed permutation matrix `P_R`, which acts in the midpoint phases, conjugated to the base
phases by `D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`). -/
def basePhaseSignedPerm (ξ : EuclideanSpace ℝ ι) : Matrix ι ι ℂ :=
  midpointPhase (R.linearIsometryEquiv 2 ℝ ℝ ξ) * R.toMatrix * (midpointPhase ξ)ᴴ

/-- `ρ(R, 0) = P_R`. -/
@[simp]
theorem basePhaseSignedPerm_zero : basePhaseSignedPerm R 0 = R.toMatrix := by
  simp [basePhaseSignedPerm]

theorem continuous_basePhaseSignedPerm : Continuous (basePhaseSignedPerm R) :=
  (((contDiff_midpointPhase (n := 0)).continuous.comp
    (R.linearIsometryEquiv 2 ℝ ℝ).continuous).matrix_mul continuous_const).matrix_mul
      (contDiff_midpointPhase (n := 0)).continuous.matrix_conjTranspose

/-- `ρ(R, ξ)` is unitary: `ρ(R, ξ)^* ρ(R, ξ) = 1`. -/
@[simp]
theorem conjTranspose_basePhaseSignedPerm_mul (ξ : EuclideanSpace ℝ ι) :
    (basePhaseSignedPerm R ξ)ᴴ * basePhaseSignedPerm R ξ = 1 := by
  simp only [basePhaseSignedPerm, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  simp only [← mul_assoc (midpointPhase _)ᴴ, conjTranspose_midpointPhase_mul, one_mul,
    ← mul_assoc (R.toMatrix)ᴴ, SignedPerm.conjTranspose_toMatrix_mul_toMatrix,
    midpointPhase_mul_conjTranspose]

/-- **`ρ(R, ξ)` maps the pure gauge amplitude at `ξ` to that at `R ξ`**:
`ρ(R, ξ) v(ξ) = v(R ξ)`, `v(ξ)_μ = e^{iξ_μ} - 1`: for `ε_μ = -1`,
`-e^{-iξ_μ} (e^{iξ_μ} - 1) = e^{-iξ_μ} - 1`. -/
theorem basePhaseSignedPerm_mulVec_cexp_sub_one (ξ : EuclideanSpace ℝ ι) :
    basePhaseSignedPerm R ξ *ᵥ (fun μ ↦ Complex.exp (Complex.I * ξ μ) - 1) =
      fun μ ↦ Complex.exp (Complex.I * R.linearIsometryEquiv 2 ℝ ℝ ξ μ) - 1 := by
  ext j
  obtain ⟨i, rfl⟩ := R.perm.surjective j
  rw [basePhaseSignedPerm, ← mulVec_mulVec, ← mulVec_mulVec, conjTranspose_midpointPhase,
    midpointPhase, midpointPhase, mulVec_diagonal, SignedPerm.toMatrix_mulVec_apply_perm,
    mulVec_diagonal]
  simp only [SignedPerm.linearIsometryEquiv_apply_perm, PiLp.neg_apply]
  rcases Int.units_eq_one_or (R.sign i) with h | h
  · simp only [h, Units.val_one, Int.cast_one, one_mul, one_smul, ← Complex.exp_add,
      mul_sub, mul_one, ← Complex.exp_add]
    rw [show Complex.I * ↑(ξ i / 2) + (Complex.I * ↑(-ξ i / 2) + Complex.I * ↑(ξ i)) =
        Complex.I * ↑(ξ i) by push_cast; ring,
      show Complex.I * ↑(ξ i / 2) + Complex.I * ↑(-ξ i / 2) = 0 by push_cast; ring,
      Complex.exp_zero]
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
      neg_mul, one_mul, mul_sub, mul_one, ← Complex.exp_add]
    simp only [mul_neg, ← Complex.exp_add]
    rw [show Complex.I * ↑(-ξ i / 2) + (Complex.I * ↑(-ξ i / 2) + Complex.I * ↑(ξ i)) = 0 by
        push_cast; ring,
      show Complex.I * ↑(-ξ i / 2) + Complex.I * ↑(-ξ i / 2) = Complex.I * ↑(-ξ i) by
        push_cast; ring,
      Complex.exp_zero]
    ring

/-- `ρ(R, ξ)` is unitary: `ρ(R, ξ) ρ(R, ξ)^* = 1`. -/
@[simp]
theorem basePhaseSignedPerm_mul_conjTranspose (ξ : EuclideanSpace ℝ ι) :
    basePhaseSignedPerm R ξ * (basePhaseSignedPerm R ξ)ᴴ = 1 :=
  mul_eq_one_comm.1 (conjTranspose_basePhaseSignedPerm_mul R ξ)

/-- **The entries of `ρ(R, ξ)`**: `ρ(R, ξ)_{j i} = (P_R)_{j i} e^{i(ε_i - 1)ξ_i/2}`, that is
`ρ(R, ξ)_{σ i, i} = 1` if `ε_i = 1` and `-e^{-iξ_i}` if `ε_i = -1`. -/
theorem basePhaseSignedPerm_apply (ξ : EuclideanSpace ℝ ι) (j i : ι) :
    basePhaseSignedPerm R ξ j i =
      R.toMatrix j i * Complex.exp (Complex.I * ((((R.sign i : ℤ) : ℝ) - 1) * ξ i / 2 : ℝ)) := by
  rw [basePhaseSignedPerm, midpointPhase_mul_mul_conjTranspose_midpointPhase_apply,
    SignedPerm.toMatrix_apply]
  split_ifs with hj
  · subst hj
    rw [SignedPerm.linearIsometryEquiv_apply_perm, mul_comm (Complex.exp _), mul_assoc,
      ← Complex.exp_add]
    congr 2
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · simp

/-- **`ρ(R, ξ)` is periodic modulo `2π ℤ^ι`**: `ρ(R, ξ + ℓ) = ρ(R, ξ)` for `ℓ ∈ 2π ℤ^ι`, as
`(ε_i - 1) ℓ_i / 2 ∈ 2π ℤ`. -/
theorem basePhaseSignedPerm_add_of_mem_cubicLattice (ξ : EuclideanSpace ℝ ι)
    {ℓ : EuclideanSpace ℝ ι} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice ι π) :
    basePhaseSignedPerm R (ξ + ℓ) = basePhaseSignedPerm R ξ := by
  ext j i
  rw [basePhaseSignedPerm_apply, basePhaseSignedPerm_apply]
  obtain ⟨m, hm⟩ := EuclideanSpace.mem_cubicLattice.1 hℓ i
  rcases Int.units_eq_one_or (R.sign i) with h | h
  · simp [h]
  · congr 1
    rw [PiLp.add_apply, ← hm, h, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-m, by push_cast; ring⟩

end BasePhase

end CoreLean.WilsonLoop
