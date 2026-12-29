module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi

/-!
# Complex extensions of maps which act on the components alike

A map `f` of functions with values in `E`, such as a difference operator with real coefficients,
is often defined for the values in every real vector space.  If `T` is the same map for the values
in the complexification `V` of `E`, then `T` is the complex extension of `f`: it is enough that the
two commute with the real linear maps `E → V` of the values.

## Main statements

* `RealForm.piLp_extendHom_apply_of_comp`: the extension of `f` is `T`.
-/

@[expose] public section

open scoped ENNReal

namespace RealForm

variable {X X' E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]

/-- **The complex extension of a map acting on the components alike** is the same map on the
functions with values in the complexification: `T (g ∘ a) = g ∘ f a` for the real linear
`g : E → V`.  Here `T` is given as a real linear map, and the hypothesis for all `g` (those needed
are `incl` and `i • incl`) replaces its complex linearity; if `T` is known to be complex linear,
`RealForm.eq_extendHom_of_incl` needs `g = incl` only. -/
theorem piLp_extendHom_apply_of_comp (e : RealForm E V) (p : ℝ≥0∞)
    {f : WithLp p (X → E) →ₗ[ℝ] WithLp p (X' → E)} {T : (X → V) →ₗ[ℝ] (X' → V)}
    (h : ∀ (g : E →ₗ[ℝ] V) (a : WithLp p (X → E)),
      T (fun x ↦ g (a.ofLp x)) = fun x ↦ g ((f a).ofLp x)) (v : X → V) :
    (piLp (fun _ : X ↦ e) p).extendHom (piLp (fun _ : X' ↦ e) p) f v = T v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (piLp (fun _ : X ↦ e) p).equiv.surjective v
  rw [extendHom_equiv, equiv_apply, equiv_apply]
  have h₁ := h e.incl a
  have h₂ := h (Complex.I • e.incl) b
  rw [map_add, show (piLp (fun _ : X ↦ e) p).incl a = fun x ↦ e.incl (a.ofLp x) from
    funext fun x ↦ piLp_incl_apply _ p a x, h₁,
    show Complex.I • (piLp (fun _ : X ↦ e) p).incl b = fun x ↦ (Complex.I • e.incl) (b.ofLp x) from
      funext fun x ↦ by
        rw [Pi.smul_apply, piLp_incl_apply]
        rfl, h₂]
  rfl

end RealForm
