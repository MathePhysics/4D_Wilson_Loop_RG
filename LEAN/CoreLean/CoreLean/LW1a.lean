module

public import CoreLean.GD14
public import CoreLean.VW4d1

@[expose] public section

/-! # `lem:landau-walks`(iii): the compressed inverse of a perturbation

BALABAN_CORE.tex, proof of `lem:landau-walks`(iii) (l. 10235), in the compressed form: `Π` a projection,
`K₀ = ΠΔΠ + 1 - Π` invertible, `G = ΠK₀⁻¹` (`cinv Π Δ`), `T = GΔ'`, and `Inv` an inverse of `1 - T`. Then `ΠT = T`,
`ΠΔΠ - ΠΔ'Π + 1 - Π = K₀(1 - TΠ)`, `1 - TΠ` is invertible with the inverse `1 + T·Inv·Π` (as `1 - ΠT = 1 - T` is),
and `cinv Π (Δ - Δ') = Π(1 + T·Inv·Π)K₀⁻¹ = G + T·Inv·G = Inv·G`.
* `cinv_perturb`; `cinv_perturb_on` (an operator equal to `GΔ'` on the range of `Π` only). -/

namespace CoreLean
namespace CompressedInverse

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The compressed inverse of `Δ - Δ'`** when `1 - GΔ'` is invertible: `cinv Π (Δ - Δ') = (1 - GΔ')⁻¹G`. -/
theorem cinv_perturb {P Δ Δ' Inv : Module.End ℂ V} (hP : ∀ x, P (P x) = P x) (hK : IsUnit (ckern P Δ))
    (h1 : (1 - cinv P Δ * Δ') * Inv = 1) (h2 : Inv * (1 - cinv P Δ * Δ') = 1) :
    IsUnit (ckern P (Δ - Δ')) ∧ cinv P (Δ - Δ') = Inv * cinv P Δ := by
  have hPP : P * P = P := LinearMap.ext hP
  obtain ⟨u, hu⟩ := hK
  set K₀ := ckern P Δ with hK₀
  have hKi : Ring.inverse K₀ = ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) := by rw [← hu, Ring.inverse_unit]
  have huK : (u : Module.End ℂ V) * ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) = 1 := u.mul_inv
  have hKu : ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) * (u : Module.End ℂ V) = 1 := u.inv_mul
  set Ki := ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) with hKi_def
  -- `Π` commutes with `K₀` and with its inverse
  have hPK : P * K₀ = P * Δ * P := by
    rw [hK₀, ckern, mul_add, mul_sub, mul_one, hPP, sub_self, add_zero, ← mul_assoc, ← mul_assoc, hPP]
  have hKP : K₀ * P = P * Δ * P := by
    rw [hK₀, ckern, add_mul, sub_mul, one_mul, hPP, sub_self, add_zero, mul_assoc, hPP]
  have hPKi : P * Ki = Ki * P := by
    have e : Ki * (P * K₀) * Ki = Ki * (K₀ * P) * Ki := by rw [hPK, hKP]
    rw [← hu] at e
    calc P * Ki = Ki * (↑u * P) * Ki := by
          rw [← mul_assoc, hKu, one_mul]
      _ = Ki * (P * ↑u) * Ki := by
          congr 2
          have := hPK.trans hKP.symm
          rw [← hu] at this
          exact this.symm
      _ = Ki * P := by rw [mul_assoc, mul_assoc, huK, mul_one]
  have hG : cinv P Δ = P * Ki := by rw [cinv, ← hK₀, hKi]
  set T := cinv P Δ * Δ' with hT
  have hPT : P * T = T := by rw [hT, hG, ← mul_assoc, ← mul_assoc, hPP]
  -- `ckern Π (Δ - Δ') = K₀(1 - TΠ)`
  have hfac : ckern P (Δ - Δ') = K₀ * (1 - T * P) := by
    have e1 : K₀ * (T * P) = P * Δ' * P := by
      rw [hT, hG]
      calc K₀ * (P * Ki * Δ' * P) = (K₀ * P) * Ki * Δ' * P := by noncomm_ring
        _ = (P * K₀) * Ki * Δ' * P := by rw [hPK, hKP]
        _ = P * (↑u * Ki) * Δ' * P := by rw [← hu]; noncomm_ring
        _ = P * Δ' * P := by rw [huK, mul_one]
    rw [mul_sub, mul_one, e1, hK₀, ckern, ckern]
    noncomm_ring
  -- `1 - TΠ` is invertible
  have h1' : Inv - T * Inv = 1 := by rw [← h1]; noncomm_ring
  have h2' : Inv - Inv * T = 1 := by rw [← h2]; noncomm_ring
  set W := 1 + T * Inv * P with hW
  have hW1 : (1 - T * P) * W = 1 := by
    have e : (1 - T * P) * W = 1 + T * (Inv - T * Inv - 1) * P := by
      rw [hW]
      calc (1 - T * P) * (1 + T * Inv * P) = 1 + T * Inv * P - T * P - T * (P * T) * Inv * P := by noncomm_ring
        _ = 1 + T * (Inv - T * Inv - 1) * P := by rw [hPT]; noncomm_ring
    rw [e, h1', sub_self, mul_zero, zero_mul, add_zero]
  have hW2 : W * (1 - T * P) = 1 := by
    have e : W * (1 - T * P) = 1 + T * (Inv - Inv * T - 1) * P := by
      rw [hW]
      calc (1 + T * Inv * P) * (1 - T * P) = 1 - T * P + T * Inv * P - T * Inv * (P * T) * P := by noncomm_ring
        _ = 1 + T * (Inv - Inv * T - 1) * P := by rw [hPT]; noncomm_ring
    rw [e, h2', sub_self, mul_zero, zero_mul, add_zero]
  let w : (Module.End ℂ V)ˣ := ⟨1 - T * P, W, hW1, hW2⟩
  have hKw : ckern P (Δ - Δ') = ((u * w : (Module.End ℂ V)ˣ) : Module.End ℂ V) := by
    rw [hfac, Units.val_mul, hu]
  refine ⟨⟨u * w, hKw.symm⟩, ?_⟩
  rw [cinv, hKw, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  show P * (W * Ki) = Inv * cinv P Δ
  rw [hG, hW]
  calc P * ((1 + T * Inv * P) * Ki) = P * Ki + (P * T) * Inv * (P * Ki) := by noncomm_ring
    _ = (1 + T * Inv) * (P * Ki) := by rw [hPT]; noncomm_ring
    _ = Inv * (P * Ki) := by
        congr 1
        rw [← h1']
        noncomm_ring

/-- **The compressed inverse of `Δ - Δ'` from an operator `R` with `R = GΔ'` on the range of `Π`**, in finite
dimensions: if `Inv` is the inverse of `1 - R`, then `cinv Π (Δ - Δ') = Inv·G`. -/
theorem cinv_perturb_on [FiniteDimensional ℂ V] {P Δ Δ' R Inv : Module.End ℂ V} (hP : ∀ x, P (P x) = P x)
    (hK : IsUnit (ckern P Δ)) (hR : ∀ x, P x = x → R x = cinv P Δ (Δ' x)) (h1 : (1 - R) * Inv = 1)
    (h2 : Inv * (1 - R) = 1) :
    IsUnit (ckern P (Δ - Δ')) ∧ cinv P (Δ - Δ') = Inv * cinv P Δ := by
  have hPG : ∀ x, P (cinv P Δ x) = cinv P Δ x := fun x => hP _
  -- `1 - GΔ'Π` is injective
  have hinj : IsUnit (1 - cinv P Δ * (Δ' * P)) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : x = cinv P Δ (Δ' (P x)) := sub_eq_zero.1 hx
    have hPx : P x = x := (congrArg P hx').trans ((hPG _).trans hx'.symm)
    have hRx : (1 - R) x = 0 := sub_eq_zero.2 (hx'.trans ((congrArg (fun y => cinv P Δ (Δ' y)) hPx).trans (hR x hPx).symm))
    exact (LinearMap.congr_fun h2 x).symm.trans ((congrArg Inv hRx).trans (map_zero Inv))
  obtain ⟨u, hu⟩ := hinj
  have hJ1 : (1 - cinv P Δ * (Δ' * P)) * ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) = 1 := by
    rw [← hu]; exact u.mul_inv
  have hJ2 : ((u⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) * (1 - cinv P Δ * (Δ' * P)) = 1 := by
    rw [← hu]; exact u.inv_mul
  obtain ⟨hU, hc⟩ := cinv_perturb hP hK hJ1 hJ2
  have hk : ckern P (Δ - Δ' * P) = ckern P (Δ - Δ') := LinearMap.ext fun x => by
    simp only [ckern_apply, LinearMap.sub_apply, Module.End.mul_apply, hP]
  have hc' : cinv P (Δ - Δ' * P) = cinv P (Δ - Δ') := by rw [cinv, cinv, hk]
  rw [hk] at hU
  rw [hc'] at hc
  refine ⟨hU, LinearMap.ext fun x => ?_⟩
  -- `y = cinv Π (Δ - Δ') x` lies in the range of `Π`, and `(1 - R)y = Gx`
  set y := cinv P (Δ - Δ') x with hy
  have hPy : P y = y := hP _
  have hy1 : (1 - cinv P Δ * (Δ' * P)) y = cinv P Δ x := by
    rw [hy, hc]
    exact LinearMap.congr_fun hJ1 (cinv P Δ x)
  have hy2 : (1 - R) y = cinv P Δ x := by
    rw [← hy1]
    exact congrArg (y - ·) ((hR y hPy).trans (congrArg (fun z => cinv P Δ (Δ' z)) hPy.symm))
  exact (LinearMap.congr_fun h2 y).symm.trans (congrArg Inv hy2)

end CompressedInverse
end CoreLean
