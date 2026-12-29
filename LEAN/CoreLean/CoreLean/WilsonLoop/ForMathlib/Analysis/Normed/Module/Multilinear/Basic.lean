module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.Comp
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.DomDomCongr

/-!
# Norms of compositions, relabellings and curried values of continuous multilinear maps

* For a continuous multilinear map `g` of the variables `i : ι` and continuous multilinear maps
  `f i` of the variables `j : β i`, the composition `g ∘ (f i)ᵢ`
  (`ContinuousMultilinearMap.compContinuousMultilinearMap`), a map of the variables
  `⟨i, j⟩ : Σ i, β i`, has norm at most `‖g‖ Π_i ‖f i‖`.
* Relabelling the variables along a bijection (`ContinuousMultilinearMap.domDomCongr'`) preserves
  the norm: the dependent version of Mathlib's `ContinuousMultilinearMap.norm_domDomCongr`.
* Fixing the first variable: `‖f.curryLeft x‖ ≤ ‖f‖ ‖x‖`.

Mathlib candidates: the first next to `ContinuousLinearMap.norm_compContinuousMultilinearMap_le`
in `Mathlib/Analysis/Normed/Module/Multilinear/Basic.lean`, the others in
`Mathlib/Analysis/Normed/Module/Multilinear/Curry.lean`.

## Main statements

* `ContinuousMultilinearMap.norm_compContinuousMultilinearMap_le`:
  `‖g ∘ (f i)ᵢ‖ ≤ ‖g‖ Π_i ‖f i‖`.
* `ContinuousMultilinearMap.norm_domDomCongr'`: `‖f.domDomCongr' e‖ = ‖f‖`.
* `ContinuousMultilinearMap.norm_curryLeft_apply_le`: `‖f.curryLeft x‖ ≤ ‖f‖ ‖x‖`.
-/

@[expose] public section

open Finset

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Comp

variable {ι : Type*} [Fintype ι] {β : ι → Type*}
  [∀ i, Fintype (β i)] {M₁ : (i : ι) → β i → Type*} {M₂ : ι → Type*} {M₃ : Type*}
  [∀ i b, SeminormedAddCommGroup (M₁ i b)] [∀ i b, NormedSpace 𝕜 (M₁ i b)]
  [∀ i, SeminormedAddCommGroup (M₂ i)] [∀ i, NormedSpace 𝕜 (M₂ i)] [SeminormedAddCommGroup M₃]
  [NormedSpace 𝕜 M₃]

/-- **The norm of a composition of continuous multilinear maps**:
`‖g ∘ (f i)ᵢ‖ ≤ ‖g‖ Π_i ‖f i‖`. -/
theorem norm_compContinuousMultilinearMap_le (g : ContinuousMultilinearMap 𝕜 M₂ M₃)
    (f : ∀ i, ContinuousMultilinearMap 𝕜 (M₁ i) (M₂ i)) :
    ‖g.compContinuousMultilinearMap f‖ ≤ ‖g‖ * ∏ i, ‖f i‖ :=
  opNorm_le_bound (by positivity) fun m ↦ by
    rw [compContinuousMultilinearMap_apply, Fintype.prod_sigma, mul_assoc, ← prod_mul_distrib]
    exact (g.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (f i).le_opNorm _) (norm_nonneg g)

end Comp

section DomDomCongr

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {G : Type*}
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Relabelling the variables preserves the norm**: `‖f.domDomCongr' e‖ = ‖f‖`, the dependent
version of `ContinuousMultilinearMap.norm_domDomCongr`. -/
@[simp]
theorem norm_domDomCongr' (e : ι ≃ ι') (f : ContinuousMultilinearMap 𝕜 E G) :
    ‖f.domDomCongr' e‖ = ‖f‖ := by
  refine le_antisymm (opNorm_le_bound (norm_nonneg f) fun y ↦ ?_)
    (opNorm_le_bound (norm_nonneg _) fun x ↦ ?_)
  · obtain ⟨x, rfl⟩ := (Equiv.piCongrLeft' E e).surjective y
    rw [show Equiv.piCongrLeft' E e x = fun i' ↦ x (e.symm i') from rfl,
      domDomCongr'_apply_comp_symm]
    exact (f.le_opNorm x).trans_eq (congrArg (‖f‖ * ·) (e.symm.prod_comp fun i ↦ ‖x i‖).symm)
  · rw [← domDomCongr'_apply_comp_symm e f x]
    exact ((f.domDomCongr' e).le_opNorm _).trans_eq
      (congrArg (_ * ·) (e.symm.prod_comp fun i ↦ ‖x i‖))

end DomDomCongr

section Curry

variable {n : ℕ} {E : Fin (n + 1) → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace 𝕜 (E i)] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Fixing the first variable**: `‖f.curryLeft x‖ ≤ ‖f‖ ‖x‖`. -/
theorem norm_curryLeft_apply_le (f : ContinuousMultilinearMap 𝕜 E G) (x : E 0) :
    ‖f.curryLeft x‖ ≤ ‖f‖ * ‖x‖ :=
  (f.curryLeft.le_opNorm x).trans_eq (by rw [curryLeft_norm])

end Curry

end ContinuousMultilinearMap
