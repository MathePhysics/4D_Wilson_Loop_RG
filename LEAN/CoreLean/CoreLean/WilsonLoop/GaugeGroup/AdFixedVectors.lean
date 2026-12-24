module

public import CoreLean.WilsonLoop.GaugeGroup.AdSchur
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Ad
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Gradient.LinearIsometryEquiv

@[expose] public section

/-!
# The vectors fixed by the adjoint action of a simple group vanish

For a simple group `G`, a vector `X ∈ 𝔤` with `Ad_w X = X` for every `w ∈ G` is `0`: the linear
form `⟨X, ·⟩` is invariant, `Ad_w` being an isometry, hence `0`
(`IsSimple.eq_zero_of_adInvariant`).  The same holds for the `𝔤`-valued `ℓ²` functions fixed by the
constant gauge transformations, component by component, and so does the gradient at `0` of a
function on a space of such functions invariant under the constant gauge transformations.

This is the last step of Supplement `S-prop:current-terms`(c): "`Θ(1) = Ad(u)Θ(1)` for every
constant `u`, so each `Θ(1)(b)` is an invariant vector of the simple Lie algebra, hence zero".

## Main statements

* `CoreLean.GaugeGroup.IsSimple.eq_zero_of_forall_adHom_apply_eq`: a vector of `𝔤` fixed by every
  `Ad_w` vanishes.
* `CoreLean.GaugeGroup.IsSimple.eq_zero_of_forall_adL2_const_apply_eq`: an `ℓ²` function fixed by
  the constant gauge transformations vanishes.
* `CoreLean.GaugeGroup.IsSimple.gradient_eq_zero_of_adL2_const_invariant`: the gradient at `0` of a
  function invariant under the constant gauge transformations vanishes.

## References

* Supplement `S-prop:current-terms`(c), the proof of `S-prop:gaussian-total`.
-/

open scoped Gradient

namespace CoreLean.GaugeGroup

open LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **A vector of the Lie algebra of a simple group fixed by the adjoint action vanishes**: the
linear form `⟨X, ·⟩` is invariant (`IsSimple.eq_zero_of_adInvariant`). -/
theorem IsSimple.eq_zero_of_forall_adHom_apply_eq (hsimple : G.IsSimple) {X : LieSpace hG}
    (hX : ∀ w : G.carrier, adHom hG w X = X) : X = 0 := by
  have h := hsimple.eq_zero_of_adInvariant (innerₗ (LieSpace hG) X) fun w Y ↦ by
    conv_lhs => rw [← hX w]
    simp only [innerₗ_apply_apply, LinearIsometryEquiv.inner_map_map]
  simpa using LinearMap.congr_fun h X

/-- **An `ℓ²` function fixed by the constant gauge transformations vanishes**, for a simple group:
each of its values is fixed by the adjoint action (`IsSimple.eq_zero_of_forall_adHom_apply_eq`). -/
theorem IsSimple.eq_zero_of_forall_adL2_const_apply_eq (hsimple : G.IsSimple) {ι : Type*}
    [Fintype ι] {f : L2 hG ι} (hf : ∀ w : G.carrier, adL2 hG (fun _ ↦ w) f = f) : f = 0 :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ hsimple.eq_zero_of_forall_adHom_apply_eq fun w ↦
    congrFun (congrArg WithLp.ofLp (hf w)) i

/-- **The gradient at `0` of a function invariant under the constant gauge transformations
vanishes**, for a simple group: if a subspace `C` of the `𝔤`-valued `ℓ²` functions is preserved by
the constant `Ad_w`, `w ∈ G`, and `f : C → ℝ` is invariant under them, then `∇ f 0 = 0`.  The
gradient is fixed by the isometries `Ad_w` of `C` (`LinearIsometryEquiv.map_gradient_of_comp_eq`),
hence vanishes (`IsSimple.eq_zero_of_forall_adL2_const_apply_eq`). -/
theorem IsSimple.gradient_eq_zero_of_adL2_const_invariant (hsimple : G.IsSimple) {ι : Type*}
    [Fintype ι] {C : Submodule ℝ (L2 hG ι)}
    (hC : ∀ w : G.carrier, ∀ c ∈ C, adL2 hG (fun _ ↦ w) c ∈ C) {f : C → ℝ}
    (hf : ∀ (w : G.carrier) (c : C), f ⟨adL2 hG (fun _ ↦ w) c, hC w c c.2⟩ = f c) :
    ∇ f 0 = 0 := by
  refine Subtype.ext (hsimple.eq_zero_of_forall_adL2_const_apply_eq fun w ↦ ?_)
  set e := adL2 hG (ι := ι) fun _ ↦ w
  have hmap : C.map (e : L2 hG ι →ₗ[ℝ] L2 hG ι) = C :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun c hc ↦ hC w c hc)
      (LinearEquiv.finrank_map_eq e.toLinearEquiv C)
  set A : C ≃ₗᵢ[ℝ] C := (e.submoduleMap C).trans (LinearIsometryEquiv.ofEq _ _ hmap)
  exact congrArg Subtype.val (A.map_gradient_of_comp_eq (funext (hf w)) A.map_zero)

end CoreLean.GaugeGroup
