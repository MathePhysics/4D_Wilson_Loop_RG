module

public import CoreLean.WilsonLoop.Core.LieForm
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearPiSingle

/-!
# Real fields as complex fields — `𝔤 ⊂ 𝔤^c`, and the entries of a complex form at real values

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group`(i), `lem:remainder-local`) takes
the functions of the fluctuation with values in `𝔤^c = 𝔤 ⊕ i𝔤`, holomorphic in them, and
evaluates them at real fields.  This file gives the norms of the real inclusion `𝔤 → 𝔤^c`
(`LieSpace.toLieC`, into upstream's complex subspace `G.lieCSubmodule hG` of `M_N(ℂ)` with the
operator norm), and the entries at real values of a complex bilinear form on the `𝔤^c`-valued
functions on a finite set of bonds (`LieSpace.realEntry`).

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.realEntry B b b'`: for a complex bilinear form `B` of the
  `𝔤^c`-valued functions on `β`, the real bilinear map `(X, X') ↦ B (δ_b X) (δ_{b'} X')` of
  `𝔤 × 𝔤`, `δ_b X = Pi.single b X`: the entry `(b, b')` of `B` at real values;
  `LieSpace.symmEntry B b b'` its symmetrisation.

## Main statements

* `LieSpace.norm_toLieC`: `‖X‖_op` is kept; `WilsonLoop.norm_toLieC_comp_eq_norm_lieForm`: the
  supremum norm of the complex field of `A` is `‖lieForm A‖_∞`.
* `LieSpace.norm_realEntry_apply_le`: `|B(δ_b X, δ_{b'} X')| ≤ ‖B‖ ‖X‖_op ‖X'‖_op`.
* `LieSpace.sum_realEntry_apply`: `Σ_{b, b'} B(δ_b A(b), δ_{b'} A(b')) = B(A, A)` for a real field
  `A` read as a complex field.
* `LieSpace.symmEntry_apply_comm`, `LieSpace.norm_symmEntry_apply_le`,
  `LieSpace.sum_sum_symmEntry_apply`: the symmetrised entries `LieSpace.symmEntry B b b'` are
  symmetric, bounded by `‖B‖`, and have the double sums of the entries.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N}

namespace GaugeGroup.LieSpace

variable {hG : G.LieInput}

/-- The inclusion `𝔤 → 𝔤^c` keeps the operator norm. -/
@[simp]
theorem norm_toLieC (X : LieSpace hG) : ‖toLieC hG X‖ = ‖val X‖ :=
  rfl

variable {β : Type*} [DecidableEq β]

/-- **The entry `(b, b')` of a complex bilinear form at real values**: for a complex bilinear form
`B` of the `𝔤^c`-valued functions on `β`, the real bilinear map `(X, X') ↦ B (δ_b X) (δ_{b'} X')`
of `𝔤 × 𝔤`, `δ_b X = Pi.single b X` (Core, `lem:remainder-local`(iii): the entries `𝒬(b, b')` of
the operator `𝒬(Y; A)`, at real values). -/
def realEntry (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ)
    (b b' : β) : LinearMap.BilinMap ℝ (LieSpace hG) ℂ :=
  (((ContinuousLinearMap.toLinearMap₁₂ B).restrictScalars₁₂ ℝ ℝ).compl₁₂
    ((LinearMap.single ℝ (fun _ ↦ G.lieCSubmodule hG) b).comp (toLieC hG).toLinearMap)
    ((LinearMap.single ℝ (fun _ ↦ G.lieCSubmodule hG) b').comp (toLieC hG).toLinearMap))

@[simp]
theorem realEntry_apply (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ)
    (b b' : β) (X X' : LieSpace hG) :
    realEntry B b b' X X' = B (Pi.single b (toLieC hG X)) (Pi.single b' (toLieC hG X')) :=
  rfl

/-- `|B(δ_b X, δ_{b'} X')| ≤ ‖B‖ ‖X‖_op ‖X'‖_op`. -/
theorem norm_realEntry_apply_le [Fintype β]
    (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ) (b b' : β)
    (X X' : LieSpace hG) : ‖realEntry B b b' X X'‖ ≤ ‖B‖ * ‖val X‖ * ‖val X'‖ := by
  rw [realEntry_apply]
  refine (B.le_opNorm₂ _ _).trans_eq ?_
  rw [Pi.norm_single, Pi.norm_single, norm_toLieC, norm_toLieC]

/-- **A complex bilinear form at a real field is the double sum of its entries at real values**:
`B(A, A') = Σ_{b, b'} B(δ_b A(b), δ_{b'} A'(b'))`, for `A, A'` read as `𝔤^c`-valued. -/
theorem sum_realEntry_apply [Fintype β]
    (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ)
    (A A' : β → LieSpace hG) :
    ∑ b, ∑ b', realEntry B b b' (A b) (A' b') =
      B (fun b ↦ toLieC hG (A b)) (fun b ↦ toLieC hG (A' b)) :=
  (B.apply_apply_eq_sum_sum_single _ _).symm

/-- **The symmetrised entry `(b, b')` of a complex bilinear form at real values**:
`(X, X') ↦ ½ (B(δ_b X, δ_{b'} X') + B(δ_{b'} X', δ_b X))`, symmetric under the exchange of
`(b, X)` and `(b', X')` (`symmEntry_apply_comm`); its double sum at a real field is that of the
entries (`sum_sum_symmEntry_apply`).  Core, `lem:remainder-local`(iii): the entries of the
symmetric operator `𝒬(Y; A)`. -/
def symmEntry (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ)
    (b b' : β) : LinearMap.BilinMap ℝ (LieSpace hG) ℂ :=
  (2⁻¹ : ℝ) • (realEntry B b b' + (realEntry B b' b).flip)

theorem symmEntry_apply (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ)
    (b b' : β) (X X' : LieSpace hG) :
    symmEntry B b b' X X' = (2⁻¹ : ℝ) • (realEntry B b b' X X' + realEntry B b' b X' X) :=
  rfl

/-- The symmetrised entries are symmetric. -/
theorem symmEntry_apply_comm
    (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ) (b b' : β)
    (X X' : LieSpace hG) : symmEntry B b b' X X' = symmEntry B b' b X' X := by
  rw [symmEntry_apply, symmEntry_apply, add_comm]

/-- `|½ (B(δ_b X, δ_{b'} X') + B(δ_{b'} X', δ_b X))| ≤ ‖B‖ ‖X‖_op ‖X'‖_op`. -/
theorem norm_symmEntry_apply_le [Fintype β]
    (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ) (b b' : β)
    (X X' : LieSpace hG) : ‖symmEntry B b b' X X'‖ ≤ ‖B‖ * ‖val X‖ * ‖val X'‖ := by
  rw [symmEntry_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h := add_le_add (norm_realEntry_apply_le B b b' X X') (norm_realEntry_apply_le B b' b X' X)
  calc 2⁻¹ * ‖realEntry B b b' X X' + realEntry B b' b X' X‖
      ≤ 2⁻¹ * (‖B‖ * ‖val X‖ * ‖val X'‖ + ‖B‖ * ‖val X'‖ * ‖val X‖) := by
        gcongr
        exact (norm_add_le _ _).trans h
    _ = ‖B‖ * ‖val X‖ * ‖val X'‖ := by ring

/-- **The double sum of the symmetrised entries at a real field is that of the entries**:
`Σ_{b, b' ∈ s} symmEntry B b b' (A b) (A b') = Σ_{b, b' ∈ s} B(δ_b A(b), δ_{b'} A(b'))`. -/
theorem sum_sum_symmEntry_apply
    (B : (β → G.lieCSubmodule hG) →L[ℂ] (β → G.lieCSubmodule hG) →L[ℂ] ℂ) (s : Finset β)
    (A : β → LieSpace hG) :
    ∑ b ∈ s, ∑ b' ∈ s, symmEntry B b b' (A b) (A b') =
      ∑ b ∈ s, ∑ b' ∈ s, realEntry B b b' (A b) (A b') := by
  have h : ∑ b ∈ s, ∑ b' ∈ s, realEntry B b' b (A b') (A b) =
      ∑ b ∈ s, ∑ b' ∈ s, realEntry B b b' (A b) (A b') := Finset.sum_comm
  simp only [symmEntry_apply, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [h, ← add_smul]
  norm_num

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup

variable {hG : G.LieInput} {n : ℕ} [NeZero n] {T : Finset (Fin 4 × Site n)}

/-- **The complex field of a real field has the supremum norm `‖lieForm A‖_∞`**. -/
theorem norm_toLieC_comp_eq_norm_lieForm (A : T → LieSpace hG) :
    ‖fun b ↦ LieSpace.toLieC hG (A b)‖ = ‖lieForm hG T A‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦
      (LieSpace.norm_toLieC _).trans_le (norm_val_le_norm_lieForm A b))
    ((norm_lieForm_le_iff (norm_nonneg _)).2 fun b ↦
      (LieSpace.norm_toLieC (A b)).symm.trans_le
        (norm_le_pi_norm (fun b ↦ LieSpace.toLieC hG (A b)) b))

end WilsonLoop

end CoreLean
