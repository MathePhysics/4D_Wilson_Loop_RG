module

public import CoreLean.CompressedInverse

@[expose] public section

/-!
# The compressed inverse of a perturbed operator

The identity of the proof of `lem:second-operator-walks`(i) (BALABAN_CORE.tex, l. 10439): if `G = cinv Π A` is the
compressed inverse of `A` (with `ΠAΠ + 1 - Π` invertible) and `Inv` is a two-sided inverse of `1 - GB`, then
`ΠA'Π + 1 - Π` is invertible for `A' = A - B`, and `cinv Π (A - B) = Inv·G`; this is `G_c = (I - GΔ^{(2)})^{-1}G` for
`G_c = (Δ_𝖺 - Δ^{(2)})^{-1}` and `G = Δ_𝖺^{-1}`, the inverses on the forms with values in `𝔤^c` in the Dirichlet
domain.

The inverse of `Π(A - B)Π + 1 - Π` is `X = Inv·G + (1 - Π)`: with `ΠAG = Π`, `GAΠ = Π`, `GΠ = G`, `ΠG = G`, and
`Inv = 1 + GB·Inv` (so that `Inv` maps the range of `Π` into itself), `(Π(A - B)Π + 1 - Π)X = Π(A - B)·Inv·G + 1 - Π =
Π + 1 - Π` and `X(Π(A - B)Π + 1 - Π) = Inv·G(A - B)Π + 1 - Π = Inv(1 - GB)Π + 1 - Π = 1`.
-/

noncomputable section

namespace CoreLean
namespace CompressedInverse

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The compressed inverse of a perturbed operator**: `cinv Π (A - B) = Inv·cinv Π A` for a two-sided inverse `Inv`
of `1 - (cinv Π A)B`, and `Π(A - B)Π + 1 - Π` is invertible. -/
theorem cinv_sub_eq {P A : Module.End ℂ V} (hP : ∀ x, P (P x) = P x) (hK : IsUnit (ckern P A))
    (B Inv : Module.End ℂ V) (h1 : (1 - cinv P A * B) * Inv = 1) (h2 : Inv * (1 - cinv P A * B) = 1) :
    IsUnit (ckern P (A - B)) ∧ cinv P (A - B) = Inv * cinv P A := by
  set G := cinv P A
  -- the identities of `G`
  have hPAG : ∀ x, P (A (G x)) = P x := P_T_cinv hP hK
  have hGAP : ∀ x, G (A (P x)) = P x := cinv_T_P hP hK
  have hGP : ∀ x, G (P x) = G x := cinv_P hP
  have hPG : ∀ x, P (G x) = G x := P_cinv hP
  -- `Inv = 1 + GB·Inv`, so `Inv` maps the range of `G` into the range of `Π`
  have hInv : ∀ x, Inv x = x + G (B (Inv x)) := fun x => by
    have := LinearMap.congr_fun h1 x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self] at this
    exact eq_add_of_sub_eq this
  have hInv2 : ∀ x, Inv (x - G (B x)) = x := fun x => by
    have := LinearMap.congr_fun h2 x
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self] using this
  have hPInvG : ∀ x, P (Inv (G x)) = Inv (G x) := fun x => by
    rw [hInv (G x), map_add, hPG, hPG]
  set X : Module.End ℂ V := Inv * G + (1 - P)
  have hXx : ∀ x, X x = Inv (G x) + (x - P x) := fun _ => rfl
  have hPX : ∀ x, P (X x) = Inv (G x) := fun x => by
    rw [hXx, map_add, map_sub, hP, sub_self, add_zero, hPInvG]
  have hR : ckern P (A - B) * X = 1 := by
    refine LinearMap.ext fun x => ?_
    have hA : P (A (Inv (G x))) = P x + P (B (Inv (G x))) := by
      conv_lhs => rw [hInv (G x)]
      rw [map_add, map_add, hPAG, hPAG]
    show ckern P (A - B) (X x) = x
    rw [ckern_apply, hPX, LinearMap.sub_apply, map_sub, hA, hXx]
    abel
  have hL : X * ckern P (A - B) = 1 := by
    refine LinearMap.ext fun x => ?_
    have hGy : G (ckern P (A - B) x) = P x - G (B (P x)) := by
      rw [ckern_apply, map_add, map_sub, hGP, hGP, sub_self, add_zero, LinearMap.sub_apply, map_sub, hGAP]
    have hPy : ckern P (A - B) x - P (ckern P (A - B) x) = x - P x := by
      rw [ckern_apply, map_add, map_sub, hP, hP, sub_self, add_zero]; abel
    show X (ckern P (A - B) x) = x
    rw [hXx, hGy, hInv2, hPy]
    abel
  have hU : IsUnit (ckern P (A - B)) := ⟨⟨_, X, hR, hL⟩, rfl⟩
  refine ⟨hU, ?_⟩
  have hinv : Ring.inverse (ckern P (A - B)) = X := by
    rw [← hU.unit_spec, Ring.inverse_unit]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hU.unit_spec]; exact hR)
  refine LinearMap.ext fun x => ?_
  rw [cinv_apply, hinv, hPX]
  rfl

end CompressedInverse
end CoreLean
