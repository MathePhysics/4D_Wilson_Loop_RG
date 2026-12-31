module

public import CoreLean.WilsonLoop.Core.LocalFactor

/-!
# Even and odd parts under linear maps and norm bounds

The formulas for subtraction and linear maps separate the linear response in
[WL] `lem:tensor-parity`. Both parts inherit any common norm bound at opposite points.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {α E X F : Type*} [Neg α]

section Algebra

variable [AddCommGroup E] [Module ℂ E] [AddCommGroup X]

/-- Taking the even part preserves differences ([WL] `lem:tensor-parity`). -/
theorem evenPart_sub (f g : α → E) : evenPart (f - g) = evenPart f - evenPart g := by
  rw [eq_sub_iff_add_eq, ← evenPart_add, sub_add_cancel]

/-- A complex linear map commutes with taking the even part ([WL] `lem:tensor-parity`). -/
theorem evenPart_comp_linearMap [Module ℂ X] [FunLike F X E] [LinearMapClass F ℂ X E]
    (L : F) (f : α → X) :
    evenPart (L ∘ f) = L ∘ evenPart f := by
  funext x
  simp only [evenPart_apply, Function.comp_apply, map_smul, map_add]

/-- The linear response has zero even part ([WL] `lem:tensor-parity`).
Additivity suffices. -/
@[simp] theorem evenPart_linearMap_eq_zero [FunLike F X E] [AddMonoidHomClass F X E] (L : F) :
    evenPart L = 0 :=
  evenPart_of_odd (map_neg L)

end Algebra

variable [SeminormedAddCommGroup E] [NormedSpace ℂ E] {f : α → E} {x : α} {r : ℝ}

private theorem norm_half_smul_le {z : E} (hz : ‖z‖ ≤ r + r) : ‖(2 : ℂ)⁻¹ • z‖ ≤ r := by
  rwa [norm_smul, norm_inv, Complex.norm_ofNat, inv_mul_le_iff₀ (by norm_num), two_mul]

/-- The even part inherits a bound at opposite fields ([WL] `lem:tensor-parity`). -/
theorem norm_evenPart_le (hx : ‖f x‖ ≤ r) (hn : ‖f (-x)‖ ≤ r) : ‖evenPart f x‖ ≤ r :=
  norm_half_smul_le ((norm_add_le _ _).trans (add_le_add hx hn))

/-- The odd part inherits a bound at opposite fields ([WL] `lem:tensor-parity`). -/
theorem norm_oddPart_le (hx : ‖f x‖ ≤ r) (hn : ‖f (-x)‖ ≤ r) : ‖oddPart f x‖ ≤ r :=
  norm_half_smul_le ((norm_sub_le _ _).trans (add_le_add hx hn))

end CoreLean.WilsonLoop
