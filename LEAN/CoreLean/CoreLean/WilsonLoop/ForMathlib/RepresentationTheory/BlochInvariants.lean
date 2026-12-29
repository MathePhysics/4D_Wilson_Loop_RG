module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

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
* `Representation.sum_ker_apply_eq_zero_of_mem_blochBlock`: the sum over `T_p = ker ψ₀` of the
  translates of a vector of a block `X_𝒪`, `𝒪 ≠ ℤψ₀`, vanishes.
* `Representation.IsUnitary.isOrtho_invariants_blochBlock`: the invariant vectors are orthogonal
  to the Bloch blocks of the pairs other than that of `ℤψ₀`.
* `Representation.IsUnitary.isUnit_adjoint_comp_comp_add_realBlochProj`,
  `Representation.IsUnitary.isUnit_adjoint_comp_add_realBlochProj`: `Dᵀ M D + P₀` is invertible
  for `M` positive definite and `ker D` invariant, `P₀` the real Bloch projection of `ℤψ₀`.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.
-/

@[expose] public section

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

variable {ρ} in
/-- **The sum over `T_p = ker ψ₀` of the translates of a vector of a Bloch block `X_𝒪`,
`𝒪 ≠ ℤψ₀`, vanishes** (Supplement `S-sec:symbols`, "Cosets"): the sum is fixed by `T_p`, and the
real Bloch projection of `{𝒪, -𝒪}`, which fixes the block and commutes with `T_p`, is the real
isotypic projection of the restriction to `T_p` on characters other than the trivial one
(`realBlochProj_eq_comp`), which kills the vectors fixed by `T_p`. -/
theorem sum_ker_apply_eq_zero_of_mem_blochBlock {ψ₀ : AddChar H ℂ} [Fintype ψ₀.ker]
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hj : j ≠ ψ₀.blochPair 0)
    (hv : v ∈ ρ.blochBlock ψ₀ j) :
    ∑ y : ψ₀.ker, ρ (Multiplicative.ofAdd (y : H)) v = 0 := by
  set ρ' : Representation ℝ (Multiplicative ψ₀.ker) V := ρ.comp ψ₀.ker.subtype.toMultiplicative
  obtain ⟨w, rfl⟩ := hv
  set P := ρ.realBlochProj ψ₀ j
  set u := ∑ y : ψ₀.ker, ρ (Multiplicative.ofAdd (y : H)) (P w)
  have hu : u ∈ ρ'.invariants := fun g ↦ by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.addLeft g.toAdd) _ _ fun y ↦ ?_
    change ρ (Multiplicative.ofAdd ((Multiplicative.toAdd g : ψ₀.ker) : H)) _ = _
    rw [← mul_apply_eq_comp, ← map_mul]
    rfl
  have hP : P u = u := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hc := ρ.commute_realBlochProj ψ₀ (f := ρ (Multiplicative.ofAdd (y : H)))
      (fun z _ ↦ (Commute.all _ _).map ρ) j
    rw [← mul_apply_eq_comp P, ← hc.eq, mul_apply_eq_comp, ← mul_apply_eq_comp P P,
      ((ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).idem j).eq]
  rw [← hP, show P = _ from realBlochProj_eq_comp ρ ψ₀ j,
    realIsotypicProj_apply_of_mem_invariants hu, ite_eq_right_iff]
  intro h0
  exfalso
  simp only [mem_image, mem_filter, mem_univ, true_and] at h0
  obtain ⟨ψ, hψ, h0⟩ := h0
  refine hj (hψ ▸ AddChar.blochPair_eq_of_mk_eq ?_)
  rw [← AddChar.compAddMonoidHom_ker_subtype_eq_iff, h0]
  rfl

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

section Ghost

variable [FiniteDimensional ℝ V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {D : V →ₗ[ℝ] F}

/-- **`Dᵀ M D + P₀` is invertible** for an orthogonal representation, `M` positive definite and a
map `D` whose kernel consists of invariant vectors, `P₀` the real Bloch projection of the pair of
`ℤψ₀`: `P₀` fixes the invariant vectors, so the kernels of `D` and `P₀` meet only in `0`
(`LinearMap.IsPositive.isUnit_adjoint_comp_comp_add`).  This is the ghost operator of the cosets,
`D̄ᵀ S⁻¹ D̄ + P₀` at the levels and `Dᵀ D + P₀` at the bare level (Supplement `S-sec:symbols`,
"Cosets"). -/
theorem IsUnitary.isUnit_adjoint_comp_comp_add_realBlochProj (hρ : ρ.IsUnitary)
    (ψ₀ : AddChar H ℂ) {M : F →ₗ[ℝ] F} (hM : M.IsPositive) (hMu : IsUnit M)
    (hD : LinearMap.ker D ≤ ρ.invariants) :
    IsUnit (D.adjoint ∘ₗ M ∘ₗ D + ρ.realBlochProj ψ₀ (ψ₀.blochPair 0)) :=
  hM.isUnit_adjoint_comp_comp_add hMu (hρ.isPositive_realBlochProj _) fun _ hx hP ↦ by
    rwa [realBlochProj_apply_of_mem_invariants (hD hx), ite_eq_left rfl] at hP

/-- **`Dᵀ D + P₀` is invertible** for an orthogonal representation and a map `D` whose kernel
consists of invariant vectors (`IsUnitary.isUnit_adjoint_comp_comp_add_realBlochProj` with
`M = 1`). -/
theorem IsUnitary.isUnit_adjoint_comp_add_realBlochProj (hρ : ρ.IsUnitary) (ψ₀ : AddChar H ℂ)
    (hD : LinearMap.ker D ≤ ρ.invariants) :
    IsUnit (D.adjoint ∘ₗ D + ρ.realBlochProj ψ₀ (ψ₀.blochPair 0)) := by
  simpa [Module.End.one_eq_id] using
    hρ.isUnit_adjoint_comp_comp_add_realBlochProj ψ₀ LinearMap.isPositive_one isUnit_one hD

end Ghost

end Representation
