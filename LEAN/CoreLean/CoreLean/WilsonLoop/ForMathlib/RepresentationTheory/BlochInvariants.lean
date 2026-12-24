module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlock

@[expose] public section

/-!
# The invariant vectors and the Bloch blocks

A vector fixed by every translation has the trivial character, so it lies in the Bloch block of
the coset `ℤψ₀` and is killed by the real Bloch projections of the other pairs `{𝒪, -𝒪}`
(`Representation.realBlochProj_apply_of_mem_invariants`).  For an orthogonal representation the
invariant vectors are therefore orthogonal to the blocks `X_𝒪`, `𝒪 ≠ ℤψ₀`
(`Representation.IsUnitary.isOrtho_invariants_blochBlock`): Supplement `S-sec:symbols`, "Cosets",
uses this when it observes that the constants, of momentum `0`, do not meet the nonzero fibres.

## Main statements

* `AddChar.lift_zero_realIdempotent`: the trivial character takes the real idempotent of a set
  `s` of characters to `1` if `0 ∈ s` and to `0` otherwise.
* `Representation.realIsotypicProj_apply_of_mem_invariants`,
  `Representation.realBlochProj_apply_of_mem_invariants`: the real projections on the
  invariant vectors.
* `Representation.IsUnitary.isOrtho_invariants_blochBlock`: the invariant vectors are orthogonal
  to the Bloch blocks of the pairs other than that of `ℤψ₀`.
-/

open Finset MonoidAlgebra
open scoped RealInnerProductSpace

namespace AddChar

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- **The trivial character on a real idempotent**: the sum of the coefficients of the real
idempotent of `s` is `1` if `0 ∈ s` and `0` otherwise (orthogonality of the characters,
`AddChar.lift_idempotent`). -/
theorem lift_zero_realIdempotent (s : Finset (AddChar H ℂ)) :
    lift ℝ ℝ (Multiplicative H) (0 : AddChar H ℝ).toMonoidHom (realIdempotent s) =
      if (0 : AddChar H ℂ) ∈ s then 1 else 0 := by
  have hre : ∀ b : MonoidAlgebra ℂ (Multiplicative H),
      lift ℝ ℝ (Multiplicative H) (0 : AddChar H ℝ).toMonoidHom (map Complex.reAddGroupHom b) =
        (lift ℂ ℂ (Multiplicative H) (0 : AddChar H ℂ).toMonoidHom b).re := fun b ↦ by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [MonoidAlgebra.map_add, map_add, hx, hy, map_add, Complex.add_re]
    | single g r => simp
  rw [realIdempotent, hre, map_sum]
  simp_rw [lift_idempotent, Finset.sum_ite_eq']
  split_ifs <;> simp

end AddChar

namespace Representation

variable {H V : Type*} [AddCommGroup H] [Fintype H]

section Module

variable [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ (Multiplicative H) V)
  {v : V}

variable {ρ} in
/-- **The real isotypic projection of `s` fixes the invariant vectors if `0 ∈ s` and kills them
otherwise.** -/
theorem realIsotypicProj_apply_of_mem_invariants (hv : v ∈ ρ.invariants)
    (s : Finset (AddChar H ℂ)) :
    ρ.realIsotypicProj s v = if (0 : AddChar H ℂ) ∈ s then v else 0 := by
  rw [← isotypic_zero] at hv
  rw [realIsotypicProj, ρ.asAlgebraHom_apply_of_mem_isotypic hv (AddChar.realIdempotent s),
    AddChar.lift_zero_realIdempotent]
  split_ifs <;> simp

variable {ρ} in
/-- **The real Bloch projection of `{𝒪, -𝒪}` fixes the invariant vectors if `𝒪 = ℤψ₀` and kills
them otherwise**: they have the trivial character. -/
theorem realBlochProj_apply_of_mem_invariants (hv : v ∈ ρ.invariants) (ψ₀ : AddChar H ℂ)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.realBlochProj ψ₀ j v = if ψ₀.blochPair 0 = j then v else 0 := by
  rw [realBlochProj, realIsotypicProj_apply_of_mem_invariants hv]
  simp

end Module

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : Representation ℝ (Multiplicative H) V}

/-- **The invariant vectors are orthogonal to the Bloch blocks `X_𝒪`, `𝒪 ≠ ℤψ₀`**, for an
orthogonal representation (Supplement `S-sec:symbols`, "Cosets": the constants have momentum `0`,
which does not lie in the nonzero fibres). -/
theorem IsUnitary.isOrtho_invariants_blochBlock (hρ : ρ.IsUnitary) (ψ₀ : AddChar H ℂ)
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hj : j ≠ ψ₀.blochPair 0) :
    ρ.invariants ⟂ ρ.blochBlock ψ₀ j := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro v hv _ ⟨w, rfl⟩
  rw [← hρ.isSymmetric_realBlochProj ψ₀ j, realBlochProj_apply_of_mem_invariants hv,
    ite_eq_right_iff.2 fun h ↦ absurd h.symm hj, inner_zero_left]

end Representation
