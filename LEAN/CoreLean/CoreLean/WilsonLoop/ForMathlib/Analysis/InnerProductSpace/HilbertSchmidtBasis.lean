module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.OrthonormalBasis
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SingularValueBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert–Schmidt sums and finite orthonormal families

## Main statements

* `ContinuousLinearMap.tsum_eNorm_sq_eq_tsum_adjoint` and
  `ContinuousLinearMap.tsum_eNorm_sq_eq_of_hilbertBasis` give the adjoint identity and
  basis independence for sums of squared norms.
* `ContinuousLinearMap.sum_nnNorm_sq_le_sum_singularValues_sq` and
  `ContinuousLinearMap.sum_singularValues_sq_le_of_orthonormal` characterize the sum of
  the first `n` squared approximation numbers as the least bound for the sums of squared
  norms on orthonormal families of at most `n` vectors.

## Implementation notes

The finite variational inequalities use orthogonal projection in one direction and a change
of basis in a finite span in the other. Allowing fewer than `n` vectors covers spaces of
dimension less than `n`. Neither compactness nor attainment of the operator norm is needed.

## References

* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press, 1987, §2.11.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace InnerProduct

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

-- Newer Mathlib provides this theorem in Mathlib.Analysis.InnerProductSpace.l2Space.
/-- Parseval's identity with values in the extended nonnegative reals. -/
theorem HilbertBasis.tsum_eNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫_𝕜‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  apply ENNReal.tsum_coe_eq
  rw [← NNReal.hasSum_coe]
  simpa [HilbertBasis.repr_apply_apply] using lp.hasSum_norm (by simp) (b.repr x)

namespace ContinuousLinearMap

section HilbertBasis

variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (T : E →L[𝕜] F)

/-- The squared norms of the columns and rows have the same total, possibly infinite. -/
theorem tsum_eNorm_sq_eq_tsum_adjoint (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 = ∑' j, ‖(T†) (c j)‖ₑ ^ 2 := by
  conv_lhs => arg 1; ext i; rw [← c.tsum_eNorm_inner_sq]
  conv_rhs => arg 1; ext j; rw [← b.tsum_eNorm_inner_sq]
  rw [tsum_comm]
  refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
  rw [adjoint_inner_right]
  exact congrArg (· ^ 2) (eNorm_eq_iff_norm_eq.mpr (norm_inner_symm _ _))

/-- The sum of squared norms of the images of a Hilbert basis is basis independent. -/
theorem tsum_eNorm_sq_eq_of_hilbertBasis (b : HilbertBasis ι 𝕜 E) (b' : HilbertBasis κ 𝕜 E) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 = ∑' j, ‖T (b' j)‖ₑ ^ 2 := by
  obtain ⟨_, c, _⟩ := exists_hilbertBasis 𝕜 F
  exact (T.tsum_eNorm_sq_eq_tsum_adjoint b c).trans (T.tsum_eNorm_sq_eq_tsum_adjoint b' c).symm

/-- Every orthonormal family contributes at most the sum for a Hilbert basis. -/
theorem tsum_eNorm_sq_le_of_orthonormal (b : HilbertBasis ι 𝕜 E) {u : κ → E}
    (hu : Orthonormal 𝕜 u) : ∑' j, ‖T (u j)‖ₑ ^ 2 ≤ ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  obtain ⟨w, c, hw, hc⟩ := hu.toSubtypeRange.exists_hilbertBasis_extension
  let f : κ → w := fun j ↦ ⟨u j, hw (Set.mem_range_self j)⟩
  have hf : Function.Injective f := fun _ _ h ↦
    hu.linearIndependent.injective (congrArg Subtype.val h)
  rw [T.tsum_eNorm_sq_eq_of_hilbertBasis b c, hc]
  exact tsum_comp_le_tsum_of_injective hf fun x : w ↦ ‖T x‖ₑ ^ 2

end HilbertBasis

section Projection

variable [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)

/-- If all orthonormal families of at most `n` vectors have image square sum bounded by `c`,
the first `n` squared approximation numbers also sum to at most `c`. -/
theorem sum_singularValues_sq_le_of_orthonormal {n : ℕ} {c : ℝ≥0}
    (h : ∀ k ≤ n, ∀ u : Fin k → E, Orthonormal 𝕜 u → ∑ i, ‖T (u i)‖₊ ^ 2 ≤ c) :
    ∑ i ∈ Finset.range n, T.singularValues i ^ 2 ≤ c := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    -- Extending a family by one unit vector bounds the norm on its orthogonal complement.
    have step (k : ℕ) (hk : k ≤ n) (u : Fin k → E) (hu : Orthonormal 𝕜 u) :
        (∑ i, ‖T (u i)‖₊ ^ 2) + T.singularValues n ^ 2 ≤ c := by
      let V := Submodule.span 𝕜 (Set.range u)
      have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u)
      have hd : Module.rank 𝕜 V ≤ n := by
        rw [← Module.finrank_eq_rank, finrank_span_eq_card hu.linearIndependent,
          Fintype.card_fin, Nat.cast_le]
        exact hk
      rw [← le_tsub_iff_left (h k (Nat.le_succ_of_le hk) u hu), ← NNReal.le_sqrt_iff_sq_le]
      refine (T.singularValues_le_of_bound_orthogonal (c := ‖T.comp Vᗮ.subtypeL‖₊) hd
        (fun x hx ↦ (T.comp Vᗮ.subtypeL).le_opNorm ⟨x, hx⟩)).trans ?_
      apply opNNNorm_le_of_unit_nnNorm
      intro x hx
      have hx' : ‖(x : E)‖ = 1 := NNReal.coe_eq_one.mpr hx
      have ho : Orthonormal 𝕜 (Matrix.vecCons (x : E) u) :=
        orthonormal_vecCons_iff.mpr ⟨hx', fun i ↦
          Submodule.inner_left_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range_self i)) x.property, hu⟩
      rw [NNReal.le_sqrt_iff_sq_le, le_tsub_iff_left (h k (Nat.le_succ_of_le hk) u hu)]
      rw [add_comm]
      change ‖T (x : E)‖₊ ^ 2 + _ ≤ c
      simpa only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
        using h (k + 1) (Nat.succ_le_succ hk) _ ho
    have hs : T.singularValues n ^ 2 ≤ c := by
      simpa using step 0 (Nat.zero_le n) Fin.elim0 (Orthonormal.of_isEmpty _)
    rw [Finset.sum_range_succ, ← le_tsub_iff_right hs]
    exact ih fun k hk u hu ↦ (le_tsub_iff_right hs).2 (step k hk u hu)

end Projection

variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F)

/-- A finite orthonormal family's image square sum is at most the sum of the corresponding
initial segment of squared approximation numbers. -/
theorem sum_nnNorm_sq_le_sum_singularValues_sq {n : ℕ} {u : Fin n → E}
    (hu : Orthonormal 𝕜 u) :
    ∑ i, ‖T (u i)‖₊ ^ 2 ≤ ∑ i ∈ Finset.range n, T.singularValues i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← tsub_le_iff_left, ← NNReal.sqrt_le_iff_le_sq]
    apply T.le_singularValues
    intro A hA
    let V := Submodule.span 𝕜 (Set.range u)
    have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u)
    have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
    let b : OrthonormalBasis (Fin (n + 1)) 𝕜 V :=
      (Module.Basis.span hu.linearIndependent).toOrthonormalBasis (by
        convert! orthonormal_span hu
        simp)
    -- Choose the new basis so that the error of A bounds its first term.
    let R := (A : E →ₗ[𝕜] F).comp V.subtype
    have hr : R.rank < Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]
      refine ((LinearMap.rank_comp_le_left _ _).trans hA).trans_lt ?_
      exact_mod_cast Nat.lt_succ_self n
    obtain ⟨c, hc⟩ := R.exists_orthonormalBasis_apply_eq_zero 0
      (finrank_span_eq_card hu.linearIndependent) hr
    have he : ∑ i, ‖T (u i)‖₊ ^ 2 = ∑ i, ‖T (c i)‖₊ ^ 2 := by
      have h := (T.comp V.subtypeL).tsum_eNorm_sq_eq_of_hilbertBasis
        b.toHilbertBasis c.toHilbertBasis
      simpa [tsum_fintype, eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofNNReal_finsetSum,
        b, Module.Basis.coe_toOrthonormalBasis] using h
    have h0 : ‖T (c 0)‖₊ ≤ ‖T - A‖₊ := by
      change A (c 0) = 0 at hc
      have h1 : ‖(c 0 : E)‖₊ = 1 := c.orthonormal.nnNorm_eq_one _
      simpa only [sub_apply, hc, sub_zero, h1, mul_one] using (T - A).le_opNNNorm (c 0)
    rw [NNReal.sqrt_le_iff_le_sq, tsub_le_iff_left, he, Fin.sum_univ_succ, add_comm]
    exact add_le_add (ih ((c.orthonormal.comp Fin.succ (Fin.succ_injective n)).comp_linearIsometry
      V.subtypeₗᵢ)) (pow_le_pow_left₀ zero_le h0 2)

end ContinuousLinearMap
