module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.OrthonormalEigenbasisOn

/-!
# Resolvents and positive functions of operators on real subspaces

On the real part of the range of a projection, the trace pairing gives an inner product.
A positive definite symmetric operator has a positive spectrum there.
-/

@[expose] public section

namespace ContinuousLinearMap

open Function (fixedPoints)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (R : E →L[𝕜] E) (V W : Set E) (B : LinearMap.BilinForm 𝕜 E)

variable {R V}

namespace IsInverseOn

variable {A X X' : E →L[𝕜] E}

/-- **An inverse on `V` acts on the eigenvectors in `V` fixed by `R` by the inverse eigenvalue**:
`A μ = c • μ` with `c ≠ 0` gives `X μ = c⁻¹ • μ`.  For the resolvents `X(x)` of `A` (inverses of
`x R + A`), an eigenvector of `A` for `t` is one of `X(x)` for `(x + t)⁻¹`. -/
theorem apply_eq_inv_smul (h : IsInverseOn R V A X) {μ : E} (hμ : μ ∈ V ∩ fixedPoints R) {c : 𝕜}
    (hAμ : A μ = c • μ) (hc : c ≠ 0) : X μ = c⁻¹ • μ := by
  rw [eq_inv_smul_iff₀ hc, ← map_smul, ← hAμ, h.left_inv μ hμ.1, hμ.2]

/-- **A resolvent on an eigenvector**: if `X` is an inverse of `x R + A` on `V` and `μ ∈ V` is
fixed by `R` with `A μ = t • μ` for real `x, t` with `x + t ≠ 0`, then `X μ = (x + t)⁻¹ • μ`. -/
theorem apply_eq_inv_add_smul {x t : ℝ} (h : IsInverseOn R V ((x : 𝕜) • R + A) X) {μ : E}
    (hμ : μ ∈ V ∩ fixedPoints R) (hAμ : A μ = (t : 𝕜) • μ) (hxt : x + t ≠ 0) :
    X μ = (((x + t)⁻¹ : ℝ) : 𝕜) • μ := by
  rw [h.apply_eq_inv_smul hμ (c := ((x + t : ℝ) : 𝕜)) ?_ (RCLike.ofReal_ne_zero.2 hxt),
    RCLike.ofReal_inv]
  rw [add_apply, smul_apply, hμ.2, hAμ, ← add_smul, RCLike.ofReal_add]

end IsInverseOn

variable (R)

/-- **The real part of `B` is a scalar product on the real elements of the range of `R`** (Core,
`lem:square-root-walks`, `lem:logarithm-walks`: the pairing of the functions with values in `𝔤`):
`W` is closed under real linear combinations, and on `W ∩ fixedPoints R` the form `B` is symmetric
with a positive definite real part.  `W ∩ fixedPoints R` with `re B` is then a Euclidean space,
in which the functions of the symmetric operators (inverse square roots, logarithms) are unique
(`IsInvSqrtOn.eqOn`, `IsLogOn.eqOn`). -/
structure IsRealFormOn : Prop where
  /-- `W` is closed under real linear combinations. -/
  isRealSpanClosed : W.IsRealSpanClosed 𝕜
  /-- `B` is symmetric on `W ∩ fixedPoints R`. -/
  symm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ ν = B ν μ
  /-- The real part of `B` is positive definite on `W ∩ fixedPoints R`. -/
  re_pos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)

variable {R W B}

namespace IsSymmPosDefOn

variable {A : E →L[𝕜] E}

/-- **The spectral theorem for a positive definite operator on the real elements of the range of
`R`**: in finite dimension, if the real part of `B` is a scalar product on `W ∩ fixedPoints R`
(`IsRealFormOn`), an operator symmetric and positive definite there has an eigenbasis of
`W ∩ fixedPoints R` orthonormal for `re B`, with positive eigenvalues. -/
theorem exists_isOrthonormalEigenbasisOn [FiniteDimensional 𝕜 E] (hB : IsRealFormOn R W B)
    (hA : IsSymmPosDefOn R W B A) :
    ∃ (n : ℕ) (v : Fin n → E) (t : Fin n → ℝ),
      IsOrthonormalEigenbasisOn (W ∩ fixedPoints R) B A v t ∧ ∀ i, 0 < t i := by
  obtain ⟨n, v, t, hv⟩ := ContinuousLinearMap.exists_isOrthonormalEigenbasisOn
    (hB.isRealSpanClosed.inter_fixedPoints R)
    (fun μ hμ ν hν ↦ congrArg _ (hB.symm μ hμ ν hν)) hB.re_pos hA.mapsTo
    fun μ hμ ν hν ↦ congrArg _ (hA.symm μ hμ ν hν)
  exact ⟨n, v, t, hv, fun i ↦ hA.pos_of_apply_eq_smul hB.re_pos (hv.mem i) (hv.ne_zero i)
    (hv.apply_eq i)⟩

end IsSymmPosDefOn

/-- **A function of a symmetric operator which is positive on its eigenvalues is symmetric and
positive definite**: for a form `B` whose real part is a scalar product on `W ∩ fixedPoints R`
(`IsRealFormOn`), if `v` is an eigenbasis of `A` there orthonormal for `re B`, with `A` symmetric
for `B` there, an operator `T` with `T (v i) = f (t i) • v i` for a function `f` positive on the
eigenvalues is symmetric and positive definite there. -/
theorem IsOrthonormalEigenbasisOn.isSymmPosDefOn (hB : IsRealFormOn R W B) {A T : E →L[𝕜] E}
    {ι : Type*} [Fintype ι] {v : ι → E} {t : ι → ℝ}
    (hv : IsOrthonormalEigenbasisOn (W ∩ fixedPoints R) B A v t)
    (hA : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ (A ν) = B (A μ) ν) {f : ℝ → ℝ}
    (hT : ∀ i, T (v i) = (f (t i) : 𝕜) • v i) (hf : ∀ i, 0 < f (t i)) :
    IsSymmPosDefOn R W B T where
  mapsTo := hv.mapsTo_of_apply_eq_smul (hB.isRealSpanClosed.inter_fixedPoints R) hT
  symm := hv.apply_apply_eq_of_apply_eq_smul (f := fun s ↦ (f s : 𝕜)) hA hT
  pos _ hμ hμ0 := hv.re_apply_apply_pos_of_apply_eq_smul hT hf hμ hμ0

end ContinuousLinearMap
