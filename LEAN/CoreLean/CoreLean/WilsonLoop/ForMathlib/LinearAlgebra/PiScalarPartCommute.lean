module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiScalarPart
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Linear maps of vector-valued functions which commute with the maps of the values

A linear map `D` of the functions `β → E` into the functions `β' → E`, `E` a finite-dimensional
vector space, which commutes with every linear map `φ` of `E` applied to the values,
`D (φ ∘ B) = φ ∘ D B`, acts on the components alike: it is the extension `A ⊗ id_E` of its scalar
part `A = piScalarPart D` (`LinearMap.eq_piExtend_piScalarPart_of_forall_comp`).  For fixed `v` and
`b'`, the map `X ↦ D(v X)(b')` of `E` lies in the centre of `End E`, which consists of the
multiples of the identity (`Module.End.mem_center_iff`); the multiple is the normalised trace, the
scalar part.

This is Schur's lemma for the whole algebra `End E`, with no group and no irreducibility: compare
`CoreLean.WilsonLoop.eq_piScalarPart_smul_of_commute_adField`, for the maps which commute only with
the adjoint action of a simple group.

## Main statements

* `LinearMap.eq_piScalarPart_smul_of_forall_comp`: `D(v X) = (A v) X` with `A = piScalarPart D`.
* `LinearMap.eq_piExtend_piScalarPart_of_forall_comp`: `D = piExtend E (piScalarPart D)`.

## Implementation notes

Goes with `LinearMap.piScalarPart` (`PiScalarPart.lean`).  The step from commuting with every
endomorphism to a scalar is Mathlib's `Module.End.mem_center_iff`
(`Mathlib/LinearAlgebra/FreeModule/Basic.lean`).
-/

@[expose] public section

open Module

namespace LinearMap

variable {𝕜 : Type*} [Field 𝕜] {β β' : Type*} {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- **A linear map of the functions which commutes with the maps of the values acts on the
components alike**: if `D (φ ∘ B) = φ ∘ D B` for every linear map `φ` of a finite-dimensional `E`
(characteristic `0`), then `D(v X) = (A v) X` with the scalar part `A` of `D`
(`LinearMap.piScalarPart`), for every scalar function `v` and every `X ∈ E`. -/
theorem eq_piScalarPart_smul_of_forall_comp [FiniteDimensional 𝕜 E] [CharZero 𝕜]
    {D : (β → E) →ₗ[𝕜] (β' → E)} (h : ∀ (φ : E →ₗ[𝕜] E) (B : β → E), D (φ ∘ B) = φ ∘ D B)
    (v : β → 𝕜) (X : E) :
    D (fun b ↦ v b • X) = fun b' ↦ piScalarPart D v b' • X := by
  funext b'
  -- the map `Y ↦ D(v Y)(b')` is central in `End E`
  set f : Module.End 𝕜 E := proj b' ∘ₗ D ∘ₗ piSmul 𝕜 β E v with hf
  have hc : f ∈ Set.center (Module.End 𝕜 E) := Semigroup.mem_center_iff.2 fun φ ↦
    LinearMap.ext fun Y ↦ by
      have e : (fun b ↦ v b • φ Y) = φ ∘ fun b ↦ v b • Y := funext fun b ↦ (map_smul φ _ _).symm
      simp only [mul_apply_eq_comp, hf, comp_apply, proj_apply]
      change φ (D (fun b ↦ v b • Y) b') = D (fun b ↦ v b • φ Y) b'
      rw [e, h]
      rfl
  obtain ⟨α, hαc, hα⟩ := Module.End.mem_center_iff.1 hc
  have hfα : f = α • LinearMap.id := hα.trans (Module.End.smulLeft_eq α hαc)
  have hX : D (fun b ↦ v b • X) b' = α • X := LinearMap.congr_fun hfα X
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  · have hd : (finrank 𝕜 E : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    rw [hX, piScalarPart_apply, ← hf, hfα, map_smul, trace_id, smul_eq_mul, mul_comm α,
      ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- **A linear map of the functions which commutes with the maps of the values is the extension
of its scalar part**: if `D (φ ∘ B) = φ ∘ D B` for every linear map `φ` of a finite-dimensional
`E` (characteristic `0`), then `D = A ⊗ id_E` with `A = piScalarPart D`
(`eq_piScalarPart_smul_of_forall_comp`, `eq_piExtend_of_forall_smul_const`). -/
theorem eq_piExtend_piScalarPart_of_forall_comp [Fintype β] [DecidableEq β] [FiniteDimensional 𝕜 E]
    [CharZero 𝕜] {D : (β → E) →ₗ[𝕜] (β' → E)}
    (h : ∀ (φ : E →ₗ[𝕜] E) (B : β → E), D (φ ∘ B) = φ ∘ D B) :
    D = piExtend E (piScalarPart D) :=
  eq_piExtend_of_forall_smul_const (eq_piScalarPart_smul_of_forall_comp h)

end LinearMap
