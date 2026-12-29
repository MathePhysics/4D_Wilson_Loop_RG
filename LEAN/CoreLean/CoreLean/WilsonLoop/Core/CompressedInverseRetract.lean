module

public import CoreLean.CompressedInverse

/-!
# The compressed inverse through a model of the range of the projection

Upstream's compressed inverse (`CoreLean.CompressedInverse.cinv`, `CompressedInverse.lean`)
inverts an operator `T` of a space `V` on the range of an idempotent `Π`:
`cinv Π T = Π (ΠTΠ + 1 - Π)⁻¹`, with `Ring.inverse`, so that it is `0` when `ΠTΠ + 1 - Π` is not
invertible.  Upstream also inverts operators by modelling the range of `Π` by another space `W`:
a map `r : V → W` reading the range of `Π` and a map `i : W → V` putting it back, after which
`T` becomes `r T i : W → W` and is inverted there (`Ring.inverse`).  The retained layer inverse
of the Dirichlet operators (`WalkLocal.retainedLayerInverseL`, `PairDirichletMinimiser.lean`) is
of this kind, with `W` a Hilbert space of functions with values in `𝔤^c` and rescalings on both
sides.

This file proves that the two inverses agree, invertibility included, whenever `i` and `r`
present `W` as the range of `Π`: `r i = 1` and `i r = Π`, up to an invertible operator `u` of `W`
(`r i u = 1`, `i u r = Π`), which absorbs the rescalings.  No finite dimension is needed.

## Main statements

* `CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp`: `ΠTΠ + 1 - Π` is invertible if and
  only if `r T i` is.
* `CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp`: `cinv Π T = i (r T i)⁻¹ r`, for
  every `T` (both sides are `0` when the inverses do not exist).
* `CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp_of_eq`,
  `cinv_eq_comp_ringInverse_comp_of_eq`: the same for an exact model (`r i = 1`, `i r = Π`).

## Implementation notes

The general statements take `u : (Module.End ℂ W)ˣ`; the `_of_eq` versions are those of an exact
model of the range (`r i = 1`, `i r = Π`), from which the general ones follow.  The idempotence of
`Π` is not a hypothesis: it follows from `i u r = Π` and `r i u = 1`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace CompressedInverse

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : Module.End ℂ V} {r : V →ₗ[ℂ] W} {i : W →ₗ[ℂ] V}

section Exact

variable (hri : r ∘ₗ i = LinearMap.id) (hir : i ∘ₗ r = P)
include hri hir

private theorem P_apply_of_exact (w : W) : P (i w) = i w := by
  rw [← LinearMap.congr_fun hir, LinearMap.comp_apply, ← LinearMap.comp_apply r, hri,
    LinearMap.id_apply]

private theorem apply_P_of_exact (v : V) : r (P v) = r v := by
  rw [← LinearMap.congr_fun hir, LinearMap.comp_apply, ← LinearMap.comp_apply r, hri,
    LinearMap.id_apply]

private theorem P_P_of_exact (v : V) : P (P v) = P v := by
  rw [← LinearMap.congr_fun hir v, LinearMap.comp_apply, P_apply_of_exact hri hir]

/-- Under `r i = 1`, `i r = Π`, and if `r T i` is invertible, `i (r T i)⁻¹ r + 1 - Π` is a right
inverse of `ΠTΠ + 1 - Π`. -/
private theorem ckern_mul_eq_one_of_exact {T : Module.End ℂ V} (hx : IsUnit (r ∘ₗ T ∘ₗ i)) :
    ckern P T * (i ∘ₗ Ring.inverse (r ∘ₗ T ∘ₗ i) ∘ₗ r + (1 - P)) = 1 := by
  have hi (v : V) : i (r v) = P v := LinearMap.congr_fun hir v
  have hPi := P_apply_of_exact hri hir
  have hP := P_P_of_exact hri hir
  have h1 (w : W) : r (T (i (Ring.inverse (r ∘ₗ T ∘ₗ i) w))) = w :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel _ hx) w
  refine LinearMap.ext fun v ↦ ?_
  change ckern P T (i (Ring.inverse (r ∘ₗ T ∘ₗ i) (r v)) + (v - P v)) = v
  have e1 : P (i (Ring.inverse (r ∘ₗ T ∘ₗ i) (r v)) + (v - P v)) =
      i (Ring.inverse (r ∘ₗ T ∘ₗ i) (r v)) := by
    rw [map_add, map_sub, hP, sub_self, add_zero, hPi]
  have e2 : P (T (i (Ring.inverse (r ∘ₗ T ∘ₗ i) (r v)))) = P v := by rw [← hi (T _), h1, hi]
  rw [ckern_apply, e1, e2]
  abel

/-- Under `r i = 1`, `i r = Π`, and if `r T i` is invertible, `i (r T i)⁻¹ r + 1 - Π` is a left
inverse of `ΠTΠ + 1 - Π`. -/
private theorem mul_ckern_eq_one_of_exact {T : Module.End ℂ V} (hx : IsUnit (r ∘ₗ T ∘ₗ i)) :
    (i ∘ₗ Ring.inverse (r ∘ₗ T ∘ₗ i) ∘ₗ r + (1 - P)) * ckern P T = 1 := by
  have hi (v : V) : i (r v) = P v := LinearMap.congr_fun hir v
  have hrP := apply_P_of_exact hri hir
  have hP := P_P_of_exact hri hir
  have h2 (w : W) : Ring.inverse (r ∘ₗ T ∘ₗ i) (r (T (i w))) = w :=
    LinearMap.congr_fun (Ring.inverse_mul_cancel _ hx) w
  refine LinearMap.ext fun v ↦ ?_
  change i (Ring.inverse (r ∘ₗ T ∘ₗ i) (r (ckern P T v))) +
    (ckern P T v - P (ckern P T v)) = v
  have hrK : r (ckern P T v) = r (T (i (r v))) := by
    rw [ckern_apply, map_add, map_sub, hrP, hrP, sub_self, add_zero, hi]
  rw [hrK, h2, ckern_apply, map_add, map_sub, hP, hP]
  simp only [hi]
  abel

/-- **`ΠTΠ + 1 - Π` is invertible if and only if `r T i` is**, when `i` and `r` present `W` exactly
as the range of `Π`: `r i = 1`, `i r = Π`. -/
theorem isUnit_ckern_iff_isUnit_comp_of_eq (T : Module.End ℂ V) :
    IsUnit (ckern P T) ↔ IsUnit (r ∘ₗ T ∘ₗ i) := by
  have hr (w : W) : r (i w) = w := LinearMap.congr_fun hri w
  have hi (v : V) : i (r v) = P v := LinearMap.congr_fun hir v
  have hPi := P_apply_of_exact hri hir
  have hrP := apply_P_of_exact hri hir
  refine ⟨fun hK ↦ ?_, fun hx ↦ ⟨⟨_, _, ckern_mul_eq_one_of_exact hri hir hx,
    mul_ckern_eq_one_of_exact hri hir hx⟩, rfl⟩⟩
  -- the inverse of `r T i` is `r (ΠTΠ + 1 - Π)⁻¹ i`
  set Ki := Ring.inverse (ckern P T)
  have h1 (v : V) : ckern P T (Ki v) = v := LinearMap.congr_fun (Ring.mul_inverse_cancel _ hK) v
  have h2 (v : V) : Ki (ckern P T v) = v := LinearMap.congr_fun (Ring.inverse_mul_cancel _ hK) v
  have hrK (v : V) : r (ckern P T v) = r (T (P v)) := by
    rw [ckern_apply, map_add, map_sub, hrP, hrP, sub_self, add_zero]
  have hKi (w : W) : ckern P T (i w) = P (T (i w)) := by
    rw [ckern_apply, hPi, sub_self, add_zero]
  refine ⟨⟨r ∘ₗ T ∘ₗ i, r ∘ₗ Ki ∘ₗ i, ?_, ?_⟩, rfl⟩
  · refine LinearMap.ext fun w ↦ ?_
    change r (T (i (r (Ki (i w))))) = w
    rw [hi, ← hrK, h1, hr]
  · refine LinearMap.ext fun w ↦ ?_
    change r (Ki (i (r (T (i w))))) = w
    rw [hi, ← hKi, h2, hr]

/-- **The compressed inverse through an exact model of the range of `Π`**: when `r i = 1` and
`i r = Π`, `cinv Π T = i (r T i)⁻¹ r` for every operator `T` (both sides vanish when `r T i` is not
invertible, `isUnit_ckern_iff_isUnit_comp_of_eq`). -/
theorem cinv_eq_comp_ringInverse_comp_of_eq (T : Module.End ℂ V) :
    cinv P T = i ∘ₗ Ring.inverse (r ∘ₗ T ∘ₗ i) ∘ₗ r := by
  have hPi := P_apply_of_exact hri hir
  have hP := P_P_of_exact hri hir
  by_cases hx : IsUnit (r ∘ₗ T ∘ₗ i)
  · have hK := (isUnit_ckern_iff_isUnit_comp_of_eq hri hir T).2 hx
    have hinv : Ring.inverse (ckern P T) = i ∘ₗ Ring.inverse (r ∘ₗ T ∘ₗ i) ∘ₗ r + (1 - P) := by
      calc Ring.inverse (ckern P T)
          = Ring.inverse (ckern P T) *
              (ckern P T * (i ∘ₗ Ring.inverse (r ∘ₗ T ∘ₗ i) ∘ₗ r + (1 - P))) := by
            rw [ckern_mul_eq_one_of_exact hri hir hx, mul_one]
        _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hK, one_mul]
    refine LinearMap.ext fun v ↦ ?_
    rw [cinv_apply, hinv]
    change P (i (Ring.inverse (r ∘ₗ T ∘ₗ i) (r v)) + (v - P v)) = _
    rw [map_add, map_sub, hPi, hP, sub_self, add_zero]
    rfl
  · have hK : ¬ IsUnit (ckern P T) := fun h ↦
      hx ((isUnit_ckern_iff_isUnit_comp_of_eq hri hir T).1 h)
    rw [cinv, Ring.inverse_non_unit _ hK, Ring.inverse_non_unit _ hx, mul_zero,
      LinearMap.zero_comp, LinearMap.comp_zero]

end Exact

/-! ### A model of the range of `Π` up to an invertible operator -/

variable (u : (Module.End ℂ W)ˣ) (hri : r ∘ₗ i ∘ₗ (u : Module.End ℂ W) = LinearMap.id)
  (hir : i ∘ₗ (u : Module.End ℂ W) ∘ₗ r = P)
include hri hir

/-- **`ΠTΠ + 1 - Π` is invertible if and only if `r T i` is**, when `i` and `r` present `W` as
the range of `Π` up to an invertible operator `u` of `W`: `r i u = 1`, `i u r = Π`. -/
theorem isUnit_ckern_iff_isUnit_comp (T : Module.End ℂ V) :
    IsUnit (ckern P T) ↔ IsUnit (r ∘ₗ T ∘ₗ i) := by
  rw [isUnit_ckern_iff_isUnit_comp_of_eq (i := i ∘ₗ (u : Module.End ℂ W)) hri hir T,
    show r ∘ₗ T ∘ₗ i ∘ₗ (u : Module.End ℂ W) = (r ∘ₗ T ∘ₗ i) * u from rfl, Units.isUnit_mul_units]

/-- **The compressed inverse through a model of the range of `Π`**: when `i` and `r` present `W` as
the range of `Π` up to an invertible operator `u` of `W` (`r i u = 1`, `i u r = Π`),
`cinv Π T = i (r T i)⁻¹ r` for every operator `T`, the inverses being `Ring.inverse` (both sides
vanish when `r T i` is not invertible, `isUnit_ckern_iff_isUnit_comp`). -/
theorem cinv_eq_comp_ringInverse_comp (T : Module.End ℂ V) :
    cinv P T = i ∘ₗ Ring.inverse (r ∘ₗ T ∘ₗ i) ∘ₗ r := by
  rw [cinv_eq_comp_ringInverse_comp_of_eq (i := i ∘ₗ (u : Module.End ℂ W)) hri hir T,
    show r ∘ₗ T ∘ₗ i ∘ₗ (u : Module.End ℂ W) = (r ∘ₗ T ∘ₗ i) * u from rfl,
    Ring.inverse_mul (Or.inr u.isUnit), Ring.inverse_unit]
  change i ∘ₗ (((u : Module.End ℂ W) * ((↑u⁻¹ : Module.End ℂ W) *
    Ring.inverse (r ∘ₗ T ∘ₗ i))) ∘ₗ r) = _
  rw [← mul_assoc, Units.mul_inv, one_mul]

end CompressedInverse

end CoreLean
