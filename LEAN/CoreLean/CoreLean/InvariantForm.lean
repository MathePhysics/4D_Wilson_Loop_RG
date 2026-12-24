module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # The invariant bilinear forms on `𝔤^c`

BALABAN_CORE.tex (`7b1bc7ee4571`), after `def:polarisation`: "the bilinear form `(X, Y) ↦ Π(X1_b, Y1_{b'})` on
`𝔤 × 𝔤`, with complex values, is invariant under the adjoint action …; an invariant bilinear form on a compact simple Lie
algebra is a multiple of the trace form, the adjoint representation being irreducible over `ℂ`."

For a complex subspace `V` of the matrices (here `𝔤^c`) which is closed under the commutator and under the conjugate
transpose, and on which the adjoint action is irreducible (`AdIrreducible`, the simplicity of `𝔤` in the form in which
the core uses it), every bilinear form `β` on `V` with `β([Z, X], Y) + β(X, [Z, Y]) = 0` is `c·tr(XY)`
(`invariant_form_eq_trace`). Proof: the trace form is nondegenerate on `V` (`tr(XX^*) = Σ|X_{ij}|² > 0` for `X ≠ 0`, and
`X^* ∈ V`), so `β(X, Y) = tr(Φ(X)Y)` with a linear `Φ` (`BilinForm.toDual`); the invariance of `β` and of the trace form
gives `Φ[Z, X] = [Z, ΦX]`; `Φ` has an eigenvalue `c` (`exists_eigenvalue`, `ℂ` algebraically closed), its eigenspace is
invariant under the adjoint action and not `0`, hence all of `V`, and `Φ = c`.
* `AdIrreducible`, `traceForm`, `traceForm_nondegenerate`, `invariant_form_eq_trace`. -/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace CoreLean
namespace InvariantForm

variable {N : ℕ}

/-- The commutator. -/
def com (X Y : (Matrix (Fin N) (Fin N) ℂ)) : (Matrix (Fin N) (Fin N) ℂ) := X * Y - Y * X

/-- **The adjoint action on `V` is irreducible**: every subspace of `V` invariant under `[X, ·]`, `X ∈ V`, is `0` or
`V`. -/
def AdIrreducible (V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  ∀ W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ), W ≤ V → (∀ X ∈ V, ∀ Y ∈ W, com X Y ∈ W) → W = ⊥ ∨ W = V

variable (V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ))

/-- The trace form on `V`. -/
def traceForm : LinearMap.BilinForm ℂ V :=
  LinearMap.mk₂ ℂ (fun X Y : V => trace ((X : (Matrix (Fin N) (Fin N) ℂ)) * (Y : (Matrix (Fin N) (Fin N) ℂ))))
    (fun X X' Y => by simp [add_mul])
    (fun c X Y => by simp)
    (fun X Y Y' => by simp [mul_add])
    (fun c X Y => by simp)

theorem traceForm_apply (X Y : V) : traceForm V X Y = trace ((X : (Matrix (Fin N) (Fin N) ℂ)) * (Y : (Matrix (Fin N) (Fin N) ℂ))) := rfl

/-- **The trace form is nondegenerate** on a subspace closed under the conjugate transpose. -/
theorem traceForm_nondegenerate (hstar : ∀ X ∈ V, Xᴴ ∈ V) : (traceForm V).Nondegenerate := by
  refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
  · have h := hX ⟨(X : (Matrix (Fin N) (Fin N) ℂ))ᴴ, hstar _ X.2⟩
    rw [traceForm_apply] at h
    exact Subtype.ext (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  · have h := hY ⟨(Y : (Matrix (Fin N) (Fin N) ℂ))ᴴ, hstar _ Y.2⟩
    rw [traceForm_apply] at h
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 h)

/-- **An invariant bilinear form on `V` is a multiple of the trace form** (see the module documentation). -/
theorem invariant_form_eq_trace (hcom : ∀ X ∈ V, ∀ Y ∈ V, com X Y ∈ V) (hstar : ∀ X ∈ V, Xᴴ ∈ V)
    (hirr : AdIrreducible V) (β : LinearMap.BilinForm ℂ V)
    (hβ : ∀ Z X Y : V, β ⟨com Z X, hcom _ Z.2 _ X.2⟩ Y + β X ⟨com Z Y, hcom _ Z.2 _ Y.2⟩ = 0) :
    ∃ c : ℂ, ∀ X Y : V, β X Y = c * trace ((X : (Matrix (Fin N) (Fin N) ℂ)) * (Y : (Matrix (Fin N) (Fin N) ℂ))) := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, fun X Y => ?_⟩
    rw [Subsingleton.elim X 0, map_zero, LinearMap.zero_apply, zero_mul]
  have hnd := traceForm_nondegenerate V hstar
  -- `β(X, Y) = tr(Φ(X)Y)`
  set Φ : Module.End ℂ V := ((traceForm V).toDual hnd).symm.toLinearMap ∘ₗ β with hΦ
  have hΦβ : ∀ X Y : V, traceForm V (Φ X) Y = β X Y := fun X Y => by
    simp only [hΦ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.BilinForm.apply_toDual_symm_apply]
  -- the invariance of the trace form
  have htr : ∀ Z A Y : V, traceForm V ⟨com Z A, hcom _ Z.2 _ A.2⟩ Y + traceForm V A ⟨com Z Y, hcom _ Z.2 _ Y.2⟩ = 0 :=
    fun Z A Y => by
      simp only [traceForm_apply, com, sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm (Z : (Matrix (Fin N) (Fin N) ℂ)) ((A : (Matrix (Fin N) (Fin N) ℂ)) * (Y : (Matrix (Fin N) (Fin N) ℂ))), Matrix.mul_assoc]
      abel
  -- `Φ` commutes with the adjoint action
  have hcomm : ∀ Z X : V, Φ ⟨com Z X, hcom _ Z.2 _ X.2⟩ = ⟨com Z (Φ X), hcom _ Z.2 _ (Φ X).2⟩ := fun Z X => by
    refine sub_eq_zero.1 (hnd.1 _ fun Y => ?_)
    rw [LinearMap.map_sub₂, hΦβ]
    have h1 := hβ Z X Y
    have h2 := htr Z (Φ X) Y
    rw [← hΦβ X ⟨com Z Y, _⟩] at h1
    linear_combination h1 - h2
  -- an eigenvalue and its eigenspace
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Φ
  set W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) := (Module.End.eigenspace Φ c).map V.subtype with hW
  have hWV : W ≤ V := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hWinv : ∀ X ∈ V, ∀ Y ∈ W, com X Y ∈ W := fun X hX Y hY => by
    obtain ⟨y, hy, rfl⟩ := hY
    refine ⟨⟨com X y, hcom _ hX _ y.2⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy ⊢
    rw [hcomm ⟨X, hX⟩ y, hy]
    ext
    simp [com, smul_sub]
  have hWne : W ≠ ⊥ := fun h => by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hvm : v ∈ Module.End.eigenspace Φ c := Module.End.mem_eigenspace_iff.2 hv.apply_eq_smul
    have : (v : (Matrix (Fin N) (Fin N) ℂ)) ∈ W := ⟨v, hvm, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hv.2 (Subtype.ext this)
  rcases hirr W hWV hWinv with h | h
  · exact absurd h hWne
  refine ⟨c, fun X Y => ?_⟩
  have hX : (X : (Matrix (Fin N) (Fin N) ℂ)) ∈ W := by rw [h]; exact X.2
  obtain ⟨y, hy, hyX⟩ := hX
  have hy' : y = X := Subtype.ext hyX
  subst hy'
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy
  rw [← hΦβ, hy, map_smul, LinearMap.smul_apply, traceForm_apply, smul_eq_mul]

end InvariantForm
end CoreLean

end
