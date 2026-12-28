module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Successive eigenvectors of a positive compact operator

## Main statements

* `ContinuousLinearMap.IsPositive.restrict`: a positive operator restricts to a positive operator
  on an invariant subspace.
* `ContinuousLinearMap.IsPositive.norm_mem_spectrum`: the norm of a positive operator is in its
  spectrum.
* `IsCompactOperator.exists_unit_eigenvector_norm` gives a unit eigenvector for the norm.
* `IsCompactOperator.exists_eigenvector_orthogonal` applies this to the orthogonal complement
  of an invariant subspace.
* `IsCompactOperator.exists_orthonormal_eigenvectors` iterates the construction, recording
  the norm bound on each successive complement.

## Implementation notes

Positivity removes the absolute value in the Rayleigh quotient formula for the norm.
The Fredholm alternative then supplies the eigenvector when the norm is nonzero.
The construction also works for zero restrictions, so it continues past finite rank.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.1, for the min-max principle.
* A. Pietsch, *Eigenvalues and s-Numbers*, §2.3, for approximation numbers.
-/

@[expose] public section

open Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {B : E →L[𝕜] E}

namespace ContinuousLinearMap.IsPositive

/-- A positive operator restricts to a positive operator on every invariant subspace. -/
theorem restrict (hpos : B.IsPositive) {K : Submodule 𝕜 E} (hK : ∀ x ∈ K, B x ∈ K) :
    (B.restrict hK).IsPositive :=
  ⟨hpos.isSymmetric.restrict_invariant hK, fun x ↦ hpos.2 x⟩

/-- The norm of a positive operator belongs to its spectrum over the scalar field. -/
theorem norm_mem_spectrum [Nontrivial E] (hpos : B.IsPositive) :
    (‖B‖ : 𝕜) ∈ spectrum 𝕜 B := by
  intro hn
  obtain ⟨ε, hε, hq⟩ := B.rayleighQuotient_le_of_norm_mem_resolventSet hn
  refine (sub_lt_self ‖B‖ hε).not_ge ?_
  calc
    ‖B‖ = _ := B.norm_eq_iSup_rayleighQuotient hpos.isSymmetric
    _ ≤ ‖B‖ - ε := ciSup_le fun x ↦ by
      have hx : 0 ≤ B.rayleighQuotient x := div_nonneg (hpos.2 x) (sq_nonneg _)
      rw [abs_of_nonneg hx]
      exact hq x

end ContinuousLinearMap.IsPositive

namespace IsCompactOperator

variable [CompleteSpace E]

/-- A positive compact operator on a nontrivial Hilbert space has a unit eigenvector for
its norm, even if the operator is zero. -/
theorem exists_unit_eigenvector_norm [Nontrivial E] (hB : IsCompactOperator B)
    (hpos : B.IsPositive) : ∃ x : E, ‖x‖ = 1 ∧ B x = (‖B‖ : 𝕜) • x := by
  obtain ⟨x, hx, hne⟩ : ∃ x : E, B x = (‖B‖ : 𝕜) • x ∧ x ≠ 0 := by
    by_cases h : B = 0
    · obtain ⟨x, hx⟩ := exists_ne (0 : E)
      exact ⟨x, by simp [h], hx⟩
    have h₀ : (‖B‖ : 𝕜) ≠ 0 := by simp [h]
    have he := (hB.hasEigenvalue_iff_mem_spectrum h₀).2 hpos.norm_mem_spectrum
    obtain ⟨x, hx, hx'⟩ := he.exists_hasEigenvector
    exact ⟨x, Module.End.mem_eigenspace_iff.mp hx, hx'⟩
  exact ⟨_, norm_smul_inv_norm (𝕜 := 𝕜) hne, by rw [map_smul, hx, smul_comm]⟩

/-- On the nontrivial orthogonal complement of an invariant subspace, a positive compact
operator attains its restricted norm at a unit eigenvector. -/
theorem exists_eigenvector_orthogonal (hB : IsCompactOperator B) (hpos : B.IsPositive)
    {K : Submodule 𝕜 E} [Nontrivial Kᗮ] (hK : K ∈ Module.End.invtSubmodule B.toLinearMap) :
    ∃ x ∈ Kᗮ, ‖x‖ = 1 ∧ B x = (‖B x‖ : 𝕜) • x ∧ ∀ y ∈ Kᗮ, ‖B y‖ ≤ ‖B x‖ * ‖y‖ := by
  have hi : ∀ x ∈ Kᗮ, B x ∈ Kᗮ :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (hpos.isSymmetric.orthogonalComplement_mem_invtSubmodule hK)
  let T : Kᗮ →L[𝕜] Kᗮ := B.restrict hi
  have hT : IsCompactOperator T := hB.restrict' hi
  obtain ⟨x, hx, he⟩ := hT.exists_unit_eigenvector_norm (hpos.restrict hi)
  have hnorm : ‖B (x : E)‖ = ‖T‖ := by
    change ‖T x‖ = _
    rw [he, norm_smul, hx, mul_one, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg T)]
  refine ⟨x, x.property, hx, ?_⟩
  rw [hnorm]
  exact ⟨congrArg Subtype.val he, fun y hy ↦ T.le_opNorm ⟨y, hy⟩⟩

/-- In infinite dimension, choose orthonormal eigenvectors successively so that each
eigenvalue bounds the norm on the orthogonal complement of the preceding vectors. -/
theorem exists_orthonormal_eigenvectors (hE : ¬ FiniteDimensional 𝕜 E)
    (hB : IsCompactOperator B) (hpos : B.IsPositive) :
    ∃ v : ℕ → E, Orthonormal 𝕜 v ∧ (∀ i, B (v i) = (‖B (v i)‖ : 𝕜) • v i) ∧
      (Antitone fun i ↦ ‖B (v i)‖) ∧
      ∀ i, ∀ y ∈ (span 𝕜 (v '' Set.Iio i))ᗮ, ‖B y‖ ≤ ‖B (v i)‖ * ‖y‖ := by
  let V := {x : E // B x = (‖B x‖ : 𝕜) • x}
  let K (s : Set V) := span 𝕜 (Subtype.val '' s)
  have step (s : Set V) (hs : s.Finite) :
      ∃ x : V, ‖x.val‖ = 1 ∧ x.val ∈ (K s)ᗮ ∧
        ∀ y ∈ (K s)ᗮ, ‖B y‖ ≤ ‖B x.val‖ * ‖y‖ := by
    have hfin : FiniteDimensional 𝕜 (K s) := Module.Finite.span_of_finite 𝕜 (hs.image _)
    have hne : Nontrivial (K s)ᗮ := by
      rw [Submodule.nontrivial_iff_ne_bot, Ne, Submodule.orthogonal_eq_bot_iff]
      exact fun heq ↦ hE ⟨heq ▸ (Submodule.FG.of_finite (N := K s))⟩
    have hi : K s ∈ Module.End.invtSubmodule B.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      change B x.val ∈ K s
      rw [x.property]
      exact (K s).smul_mem _ (subset_span ⟨x, hx, rfl⟩)
    obtain ⟨x, hx, hx₁, hBx, hmax⟩ := hB.exists_eigenvector_orthogonal hpos hi
    exact ⟨⟨x, hBx⟩, hx₁, hx, hmax⟩
  obtain ⟨u, hu⟩ := Set.seq_of_forall_finite_exists step
  let v : ℕ → E := fun i ↦ (u i).val
  have hv (i : ℕ) : ‖v i‖ = 1 ∧ v i ∈ (span 𝕜 (v '' Set.Iio i))ᗮ ∧
      ∀ y ∈ (span 𝕜 (v '' Set.Iio i))ᗮ, ‖B y‖ ≤ ‖B (v i)‖ * ‖y‖ := by
    simpa only [K, Set.image_image] using hu i
  have horth (i j : ℕ) (hij : i < j) : inner 𝕜 (v i) (v j) = 0 :=
    (hv j).2.1 _ (subset_span ⟨i, hij, rfl⟩)
  refine ⟨v, ⟨fun i ↦ (hv i).1, ?_⟩, fun i ↦ (u i).property, ?_, fun i ↦ (hv i).2.2⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact horth i j h
    · exact inner_eq_zero_symm.mp (horth j i h)
  · intro i j hij
    have hle := Submodule.span_mono (R := 𝕜)
      (Set.image_mono (f := v) (Set.Iio_subset_Iio hij))
    simpa only [(hv j).1, mul_one] using
      (hv i).2.2 (v j) (Submodule.orthogonal_le hle (hv j).2.1)

end IsCompactOperator
