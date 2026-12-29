module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Complex extensions of the restrictions and of the extensions by zero of functions

For a real form `E` of `V`, the functions `X → E` are a real form of the functions `X → V`
(`RealForm.pi`), and so are the `ℓᵖ` functions (`RealForm.piLp`).  The complex extension of a real
linear map of the `ℓᵖ` functions given by a map of the functions (`LinearMap.withLpMap`) is the
extension of that map (`RealForm.piLp_extendHom_withLpMap`).  The complex extension of the
composition with a map `f : X' → X`, `a ↦ a ∘ f` (`LinearMap.funLeft`), is the composition with
`f` (`RealForm.pi_extendHom_funLeft`), and the complex extension of the extension by zero along
`f : X → X'` (`Function.ExtendByZero.linearMap`) is the extension by zero
(`RealForm.pi_extendHom_extendByZero`); on the `ℓᵖ` functions, the complex extension of the
relabelling along an equivalence (`LinearIsometryEquiv.piLpCongrLeft`) is the relabelling
(`RealForm.piLp_extendHom_piLpCongrLeft`).  So the compression of an operator to the functions on a
subset, `a ↦ (T (ext a))|_{X'}` (`LinearMap.piCompress`), extends to the compression of its
extension (`RealForm.pi_extendHom_piCompress`).

## Main statements

* `RealForm.piLp_extendHom_withLpMap`: the extension of a map of the functions, on `ℓᵖ`.
* `RealForm.pi_extendHom_funLeft`: the extension of the restriction along `f` is the restriction.
* `RealForm.pi_extendHom_extendByZero`: the extension of the extension by zero is the extension by
  zero.
* `RealForm.pi_extendHom_piCompress`: the extension of a compression is the compression of the
  extension.
* `RealForm.piLp_extendHom_piLpCongrLeft`, `RealForm.piLp_extend_conj_piLpCongrLeft`: the
  extension of a relabelling of the `ℓᵖ` functions is the relabelling, and that of a relabelled
  operator is the relabelled extension.
-/

@[expose] public section

open scoped ENNReal

namespace RealForm

variable {X X' : Type*} {E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
  [Module ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V)
  (e' : RealForm E' V')

/-- **The extension of a map of the `ℓᵖ` functions given by a map of the functions** is the
extension of that map (`RealForm.piLp` is `RealForm.pi` through `WithLp`). -/
@[simp]
theorem piLp_extendHom_withLpMap (p : ℝ≥0∞) (T : (X → E) →ₗ[ℝ] X' → E') :
    (piLp (fun _ : X ↦ e) p).extendHom (piLp (fun _ : X' ↦ e') p) (T.withLpMap p) =
      (pi fun _ : X ↦ e).extendHom (pi fun _ : X' ↦ e') T :=
  (eq_extendHom_of_incl _ _ fun a ↦ extendHom_incl _ _ T a.ofLp).symm

/-- **The extension of the restriction along `f`** (`a ↦ a ∘ f`) is the restriction along `f`. -/
@[simp]
theorem pi_extendHom_funLeft (f : X' → X) :
    (pi fun _ : X ↦ e).extendHom (pi fun _ : X' ↦ e) (LinearMap.funLeft ℝ E f) =
      LinearMap.funLeft ℂ V f :=
  (eq_extendHom_of_incl _ _ fun _ ↦ rfl).symm

/-- **The extension of the extension by zero along `f`** is the extension by zero along `f`. -/
@[simp]
theorem pi_extendHom_extendByZero (f : X → X') :
    (pi fun _ : X ↦ e).extendHom (pi fun _ : X' ↦ e)
        (Function.ExtendByZero.linearMap ℝ E f) =
      Function.ExtendByZero.linearMap ℂ V f := by
  classical
  refine (eq_extendHom_of_incl _ _ fun a ↦ funext fun x' ↦ ?_).symm
  simp only [Function.ExtendByZero.linearMap_apply, pi_incl_apply, Function.extend_def]
  split_ifs
  · rfl
  · exact (map_zero (e.incl)).symm

/-- **The extension of a compression is the compression of the extension**: for the compression
`a ↦ (T (ext_f a)) ∘ g` (`LinearMap.piCompress`), `(T|_{f, g})~ = T̃|_{f, g}`. -/
@[simp]
theorem pi_extendHom_piCompress {Y Y' : Type*} (f : X' → X) (g : Y' → Y)
    (T : (X → E) →ₗ[ℝ] Y → E') :
    (pi fun _ : X' ↦ e).extendHom (pi fun _ : Y' ↦ e') (LinearMap.piCompress ℝ E E' f g T) =
      LinearMap.piCompress ℂ V V' f g ((pi fun _ : X ↦ e).extendHom (pi fun _ : Y ↦ e') T) := by
  rw [LinearMap.piCompress_apply, LinearMap.piCompress_apply,
    extendHom_comp _ (pi fun _ : Y ↦ e'), extendHom_comp _ (pi fun _ : X ↦ e),
    pi_extendHom_funLeft, pi_extendHom_extendByZero]

/-- **The extension of a relabelling of the `ℓᵖ` functions along an equivalence** `σ : X ≃ X'`
(`a ↦ a ∘ σ⁻¹`, `LinearIsometryEquiv.piLpCongrLeft`) is the relabelling `f ↦ f ∘ σ⁻¹`. -/
@[simp]
theorem piLp_extendHom_piLpCongrLeft {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (e : RealForm E V) [Fintype X] [Fintype X'] (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : X ≃ X') :
    (piLp (fun _ : X ↦ e) p).extendHom (piLp (fun _ : X' ↦ e) p)
        (LinearIsometryEquiv.piLpCongrLeft p ℝ E σ).toLinearEquiv.toLinearMap =
      LinearMap.funLeft ℂ V σ.symm :=
  (piLp_extendHom_withLpMap e e p (LinearMap.funLeft ℝ E σ.symm)).trans
    (pi_extendHom_funLeft e σ.symm)

/-- **The extension of an operator relabelled along an equivalence** `σ : X ≃ X'` of the `ℓᵖ`
functions (the conjugate by `LinearIsometryEquiv.piLpCongrLeft`) is the relabelled extension
`funLeft σ⁻¹ ∘ T̃ ∘ funLeft σ` (`piLp_extendHom_piLpCongrLeft`). -/
theorem piLp_extend_conj_piLpCongrLeft {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (e : RealForm E V) [Fintype X] [Fintype X'] (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : X ≃ X')
    (T : Module.End ℝ (PiLp p fun _ : X ↦ E)) :
    (piLp (fun _ : X' ↦ e) p).extend
        ((LinearIsometryEquiv.piLpCongrLeft p ℝ E σ).toLinearEquiv.conj T) =
      LinearMap.funLeft ℂ V σ.symm ∘ₗ (piLp (fun _ : X ↦ e) p).extend T ∘ₗ
        LinearMap.funLeft ℂ V σ := by
  rw [LinearEquiv.conj_apply, ← extendHom_self, extendHom_comp _ (piLp (fun _ : X ↦ e) p),
    extendHom_comp _ (piLp (fun _ : X ↦ e) p), extendHom_self, piLp_extendHom_piLpCongrLeft,
    ← LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.piLpCongrLeft_symm,
    piLp_extendHom_piLpCongrLeft, Equiv.symm_symm, LinearMap.comp_assoc]

end RealForm
