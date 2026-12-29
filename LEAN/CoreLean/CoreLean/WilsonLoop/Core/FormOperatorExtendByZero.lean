module

public import CoreLean.WilsonLoop.Core.FluctuationGaussian
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress

/-!
# The operator of the restriction of a form to the functions on a subset

For a quadratic form `Q` on the functions `T → F` and a linear map `E` of the functions on `T'`
to the functions on `T` with an adjoint `R` for the pairings (`fluctPairing`), the operator of
`Q ∘ E` is `R ∘ A_Q ∘ E`, with the operator `A_Q` of `Q` (`formOperator_comp`).  For an injective
map `f : T' → T`, the extension by zero along `f` (`Function.ExtendByZero.linearMap`) has the
restriction along `f` as its adjoint (`isAdjointPair_funLeft_extendByZero`), so the restriction
of `Q` to the functions on `T'` has the operator `B ↦ (A_Q (ext B)) ∘ f`, the compression of `A_Q`
(`formOperator_comp_extendByZero`, `LinearMap.piCompress`).

For the forms of the unit lattice (Core `def:unit-form`(iii)) this reads the operator `Γ` on the
star bonds on the operator on all the bonds, whose symbols are those of local operators.

## Main statements

* `CoreLean.WilsonLoop.formOperator_comp`: the operator of `Q ∘ E` is `R ∘ A_Q ∘ E`.
* `CoreLean.WilsonLoop.fluctPairing_extendByZero`, `isAdjointPair_funLeft_extendByZero`:
  `⟨B, ext x⟩_T = ⟨B ∘ f, x⟩_{T'}`.
* `CoreLean.WilsonLoop.formOperator_comp_extendByZero`: the operator of the restriction is the
  compression of the operator.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-form`(iii), `def:unit-walks`(iii): the forms and the
  operators `Γ` on the sets of bonds.
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"): the operators on all the
  bonds whose symbols are read.
-/

@[expose] public section

open Function

noncomputable section

namespace CoreLean.WilsonLoop

variable {T T' F : Type*} [Fintype T] [Fintype T'] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {f : T' → T}

/-- **The pairing with a function extended by zero**:
`⟨B, ext x⟩_T = ⟨B ∘ f, x⟩_{T'}` for an injective `f`. -/
theorem fluctPairing_extendByZero (hf : Injective f) (B : T → F) (x : T' → F) :
    fluctPairing T F B (ExtendByZero.linearMap ℝ F f x) = fluctPairing T' F (B ∘ f) x := by
  rw [fluctPairing_apply, fluctPairing_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun b hb ↦ ?_) fun b ↦ ?_).symm
  · rw [ExtendByZero.linearMap_apply, extend_apply' _ _ _ hb, Pi.zero_apply, inner_zero_right]
  · rw [ExtendByZero.linearMap_apply, hf.extend_apply, comp_apply]

/-- **The restriction along an injective `f` is the adjoint of the extension by zero** for the
pairings (`fluctPairing_extendByZero`). -/
theorem isAdjointPair_funLeft_extendByZero (hf : Injective f) :
    LinearMap.IsAdjointPair (fluctPairing T F) (fluctPairing T' F) (LinearMap.funLeft ℝ F f)
      (ExtendByZero.linearMap ℝ F f) := fun B x ↦
  (fluctPairing_extendByZero hf B x).symm

variable [FiniteDimensional ℝ F]

/-- **The operator of a form along a map with an adjoint**: if `R` is the adjoint of `E` for the
pairings, `⟨R B, x⟩_{T'} = ⟨B, E x⟩_T`, the operator of `Q ∘ E` is `R ∘ A_Q ∘ E`. -/
theorem formOperator_comp (Q : QuadraticForm ℝ (T → F)) {E : (T' → F) →ₗ[ℝ] T → F}
    {R : (T → F) →ₗ[ℝ] T' → F}
    (h : LinearMap.IsAdjointPair (fluctPairing T F) (fluctPairing T' F) R E) :
    formOperator (Q.comp E) = R ∘ₗ formOperator Q ∘ₗ E := by
  refine LinearMap.ext fun B ↦ sub_eq_zero.1 <| fluctPairing_nondegenerate.1 _ fun B' ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, fluctPairing_formOperator,
    QuadraticMap.associated_comp, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, h, fluctPairing_formOperator]

/-- **The operator of the restriction of a form to the functions on a subset**: for an injective
`f : T' → T`, the operator of `Q ∘ ext` is the compression `B ↦ (A_Q (ext B)) ∘ f` of the operator
of `Q` (`formOperator_comp`, `isAdjointPair_funLeft_extendByZero`). -/
theorem formOperator_comp_extendByZero (hf : Injective f) (Q : QuadraticForm ℝ (T → F)) :
    formOperator (Q.comp (ExtendByZero.linearMap ℝ F f)) =
      LinearMap.piCompress ℝ F F f f (formOperator Q) :=
  formOperator_comp Q (isAdjointPair_funLeft_extendByZero hf)

end CoreLean.WilsonLoop
