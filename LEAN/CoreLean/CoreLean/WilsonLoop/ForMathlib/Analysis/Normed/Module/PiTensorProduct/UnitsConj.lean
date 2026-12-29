module

public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.Analysis.Normed.Operator.Mul
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiTensorProduct.ReindexOver

/-!
# Factorwise conjugation of a projective tensor product of normed algebras by units

For normed algebras `A i` and units `l i`, `r i` of them, `PiTensorProduct.unitsConjL 𝕜 l r` is
the continuous linear map of `⨂[𝕜] i, A i` which multiplies each factor by `l i` on the left and by
`(r i)⁻¹` on the right, `⨂ₜ a_i ↦ ⨂ₜ l_i a_i r_i⁻¹` (`PiTensorProduct.mapL` of
`ContinuousLinearMap.mulLeftRight`).  These conjugations are an action of the pairs of families of
units (`unitsConjL_one`, `unitsConjL_mul`, the monoid hom `unitsConjLMonoidHom`), each of them is
a continuous linear equivalence (`unitsConjLEquiv`), and the projective norm of the conjugate is at
most `Π_i ‖l_i‖ ‖r_i⁻¹‖` times the norm (`norm_unitsConjL_apply_le`); conjugations by units which,
with their inverses, have norm at most one (unitary operators) are isometric
(`norm_unitsConjL_apply`).

In lattice gauge theory, a gauge transformation acts on a tensor of operators on the intervals of
loops by conjugating the factor of each interval by its values at the endpoints of the interval.

## Main definitions

* `PiTensorProduct.unitsConjL`: the factorwise conjugation `⨂ₜ a_i ↦ ⨂ₜ l_i a_i r_i⁻¹`.
* `PiTensorProduct.unitsConjLMonoidHom`: the action, as a monoid hom.
* `PiTensorProduct.unitsConjLEquiv`: a conjugation as a continuous linear equivalence.

## Main statements

* `PiTensorProduct.unitsConjL_tprod`, `PiTensorProduct.unitsConjL_one`,
  `PiTensorProduct.unitsConjL_mul`, `PiTensorProduct.unitsConjL_inv_apply`,
  `PiTensorProduct.unitsConjL_apply_inv`.
* `PiTensorProduct.norm_unitsConjL_apply_le`:
  `‖unitsConjL l r Y‖ ≤ (Π_i ‖l_i‖ ‖r_i⁻¹‖) ‖Y‖`, with no hypothesis on the units;
  `PiTensorProduct.norm_unitsConjL_apply_le_of_norm_le_one`,
  `PiTensorProduct.norm_unitsConjL_apply`: the cases of norms at most one, and of unitary units.
* `PiTensorProduct.reindexOver_unitsConjL`: reindexing over a base commutes with the conjugations
  by units given over the base.
-/

@[expose] public section

open scoped TensorProduct

namespace PiTensorProduct

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] {A : ι → Type*}
  [∀ i, SeminormedRing (A i)] [∀ i, NormedAlgebra 𝕜 (A i)]

/-- **The factorwise conjugation by units**: `⨂ₜ a_i ↦ ⨂ₜ l_i a_i r_i⁻¹`, a continuous linear map
of the projective tensor product. -/
noncomputable def unitsConjL (l r : ∀ i, (A i)ˣ) : (⨂[𝕜] i, A i) →L[𝕜] ⨂[𝕜] i, A i :=
  mapL fun i ↦ ContinuousLinearMap.mulLeftRight 𝕜 (A i) (l i) ↑(r i)⁻¹

variable {𝕜}

/-- The factorwise conjugation of an elementary tensor conjugates each factor. -/
@[simp]
theorem unitsConjL_tprod (l r : ∀ i, (A i)ˣ) (a : ∀ i, A i) :
    unitsConjL 𝕜 l r (⨂ₜ[𝕜] i, a i) = ⨂ₜ[𝕜] i, (l i : A i) * a i * ↑(r i)⁻¹ := by
  simp [unitsConjL]

/-- The factorwise conjugation is the tensor map of the conjugations of the factors. -/
theorem unitsConjL_apply (l r : ∀ i, (A i)ˣ) (Y : ⨂[𝕜] i, A i) :
    unitsConjL 𝕜 l r Y =
      map (fun i ↦ LinearMap.mulLeftRight 𝕜 ((l i : A i), (↑(r i)⁻¹ : A i))) Y :=
  mapL_apply _ Y

/-- The conjugation by the units `1` is the identity. -/
@[simp]
theorem unitsConjL_one : unitsConjL 𝕜 (1 : ∀ i, (A i)ˣ) 1 = 1 := by
  refine (congrArg mapL (funext fun i ↦ ?_)).trans mapL_one
  ext a
  simp

/-- **The conjugations are an action**: conjugating by `(l l', r r')` is conjugating by
`(l', r')`, then by `(l, r)`. -/
theorem unitsConjL_mul (l r l' r' : ∀ i, (A i)ˣ) :
    unitsConjL 𝕜 (l * l') (r * r') = unitsConjL 𝕜 l r * unitsConjL 𝕜 l' r' := by
  refine (congrArg mapL (funext fun i ↦ ?_)).trans (mapL_mul _ _)
  ext a
  simp [mul_assoc]

variable (𝕜 A) in
/-- **The action of the pairs of families of units** on the projective tensor product by
factorwise conjugation. -/
@[simps]
noncomputable def unitsConjLMonoidHom :
    (∀ i, (A i)ˣ) × (∀ i, (A i)ˣ) →* ((⨂[𝕜] i, A i) →L[𝕜] ⨂[𝕜] i, A i) where
  toFun lr := unitsConjL 𝕜 lr.1 lr.2
  map_one' := unitsConjL_one
  map_mul' lr lr' := unitsConjL_mul lr.1 lr.2 lr'.1 lr'.2

/-- The conjugation by the inverse units undoes the conjugation. -/
@[simp]
theorem unitsConjL_inv_apply (l r : ∀ i, (A i)ˣ) (Y : ⨂[𝕜] i, A i) :
    unitsConjL 𝕜 l⁻¹ r⁻¹ (unitsConjL 𝕜 l r Y) = Y := by
  rw [← mul_apply_eq_comp, ← unitsConjL_mul, inv_mul_cancel, inv_mul_cancel,
    unitsConjL_one, one_apply_eq_self]

/-- The conjugation by the units undoes the conjugation by their inverses. -/
@[simp]
theorem unitsConjL_apply_inv (l r : ∀ i, (A i)ˣ) (Y : ⨂[𝕜] i, A i) :
    unitsConjL 𝕜 l r (unitsConjL 𝕜 l⁻¹ r⁻¹ Y) = Y := by
  simpa using unitsConjL_inv_apply l⁻¹ r⁻¹ Y

variable (𝕜) in
/-- **The factorwise conjugation by units as a continuous linear equivalence**, with inverse the
conjugation by the inverse units. -/
noncomputable def unitsConjLEquiv (l r : ∀ i, (A i)ˣ) : (⨂[𝕜] i, A i) ≃L[𝕜] ⨂[𝕜] i, A i :=
  .equivOfInverse (unitsConjL 𝕜 l r) (unitsConjL 𝕜 l⁻¹ r⁻¹) (unitsConjL_inv_apply l r)
    (unitsConjL_apply_inv l r)

@[simp]
theorem coe_unitsConjLEquiv (l r : ∀ i, (A i)ˣ) :
    ⇑(unitsConjLEquiv 𝕜 l r) = unitsConjL 𝕜 l r :=
  rfl

@[simp]
theorem unitsConjLEquiv_symm (l r : ∀ i, (A i)ˣ) :
    (unitsConjLEquiv 𝕜 l r).symm = unitsConjLEquiv 𝕜 l⁻¹ r⁻¹ :=
  rfl

/-- **The norm of a factorwise conjugation**:
`‖unitsConjL l r Y‖ ≤ (Π_i ‖l_i‖ ‖r_i⁻¹‖) ‖Y‖` for the projective norm. -/
theorem norm_unitsConjL_apply_le (l r : ∀ i, (A i)ˣ) (Y : ⨂[𝕜] i, A i) :
    ‖unitsConjL 𝕜 l r Y‖ ≤ (∏ i, ‖(l i : A i)‖ * ‖(↑(r i)⁻¹ : A i)‖) * ‖Y‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
    ((opNorm_mapL _).trans <| Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
      ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le 𝕜 _ _ _) (norm_nonneg Y)

/-- **A factorwise conjugation by units of norm at most one** does not increase the projective
norm. -/
theorem norm_unitsConjL_apply_le_of_norm_le_one {l r : ∀ i, (A i)ˣ} (hl : ∀ i, ‖(l i : A i)‖ ≤ 1)
    (hr : ∀ i, ‖(↑(r i)⁻¹ : A i)‖ ≤ 1) (Y : ⨂[𝕜] i, A i) : ‖unitsConjL 𝕜 l r Y‖ ≤ ‖Y‖ :=
  (norm_unitsConjL_apply_le l r Y).trans <| mul_le_of_le_one_left (norm_nonneg Y) <|
    Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦
      (mul_le_of_le_one_left (norm_nonneg _) (hl i)).trans (hr i)

/-- **A factorwise conjugation by unitary units is isometric**: if the units and their inverses
have norm at most one, `‖unitsConjL l r Y‖ = ‖Y‖`. -/
theorem norm_unitsConjL_apply {l r : ∀ i, (A i)ˣ} (hl : ∀ i, ‖(l i : A i)‖ ≤ 1)
    (hl' : ∀ i, ‖(↑(l i)⁻¹ : A i)‖ ≤ 1) (hr : ∀ i, ‖(r i : A i)‖ ≤ 1)
    (hr' : ∀ i, ‖(↑(r i)⁻¹ : A i)‖ ≤ 1) (Y : ⨂[𝕜] i, A i) : ‖unitsConjL 𝕜 l r Y‖ = ‖Y‖ := by
  refine (norm_unitsConjL_apply_le_of_norm_le_one hl hr' Y).antisymm ?_
  conv_lhs => rw [← unitsConjL_inv_apply l r Y]
  exact norm_unitsConjL_apply_le_of_norm_le_one (l := l⁻¹) (r := r⁻¹) hl' (by simpa using hr) _

section ReindexOver

variable {ι₂ κ : Type*} [Fintype ι₂] {s : κ → Type*} [∀ k, SeminormedRing (s k)]
  [∀ k, NormedAlgebra 𝕜 (s k)] {f : ι → κ} {g : ι₂ → κ}

/-- **Reindexing over a base commutes with the conjugations by units over the base**: for units
`l k`, `r k` of the algebras of the base, reindexing the conjugate of `x` by `l ∘ f`, `r ∘ f` is
conjugating the reindexed `x` by `l ∘ g`, `r ∘ g`. -/
theorem reindexOver_unitsConjL (l r : ∀ k, (s k)ˣ) (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i)
    (x : ⨂[𝕜] i, s (f i)) :
    reindexOver 𝕜 s e he (unitsConjL 𝕜 (fun i ↦ l (f i)) (fun i ↦ r (f i)) x) =
      unitsConjL 𝕜 (fun j ↦ l (g j)) (fun j ↦ r (g j)) (reindexOver 𝕜 s e he x) := by
  rw [unitsConjL_apply, unitsConjL_apply]
  exact reindexOver_map (fun k ↦ LinearMap.mulLeftRight 𝕜 ((l k : s k), (↑(r k)⁻¹ : s k))) e he x

end ReindexOver

end PiTensorProduct
