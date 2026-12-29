module

public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Free actions detected by a displacement

An additive action of `H` on `X` is free when some map `f : X → K` to an additive group records
the displacement of every move through an injective homomorphism: `f (g +ᵥ x) = φ g + f x`.  Then
`g +ᵥ x = x` forces `φ g = 0`, so `g = 0`.  The translations of the sites of a torus, of its bonds
and of the pairs of a centre and a point of its block are free in this way, with `f` the base
point and `φ` the translation (or its lift to a finer lattice).  Free actions are Mathlib's
`IsCancelVAdd` (`isCancelVAdd_iff_stabilizer_eq_bot`).

## Main statements

* `AddAction.stabilizer_eq_bot_of_map_vadd`: the stabilizers of such an action are trivial.
* `AddAction.isCancelVAdd_of_map_vadd`: such an action is free.
-/

@[expose] public section

namespace AddAction

variable {H X K : Type*} [AddGroup H] [AddAction H X] [AddGroup K]

/-- **An action whose moves are recorded injectively is free**: if `f (g +ᵥ x) = φ g + f x` for
an injective homomorphism `φ`, every stabilizer is trivial. -/
theorem stabilizer_eq_bot_of_map_vadd {f : X → K} {φ : H →+ K} (hφ : Function.Injective φ)
    (hf : ∀ g x, f (g +ᵥ x) = φ g + f x) (x : X) : stabilizer H x = ⊥ := by
  refine eq_bot_iff.2 fun g hg ↦ AddSubgroup.mem_bot.2 (hφ ?_)
  have h := hf g x
  rwa [mem_stabilizer_iff.1 hg, right_eq_add, ← map_zero φ] at h

/-- **An action whose moves are recorded injectively is free** (`IsCancelVAdd`). -/
theorem isCancelVAdd_of_map_vadd {f : X → K} {φ : H →+ K} (hφ : Function.Injective φ)
    (hf : ∀ g x, f (g +ᵥ x) = φ g + f x) : IsCancelVAdd H X :=
  isCancelVAdd_iff_stabilizer_eq_bot.2 (stabilizer_eq_bot_of_map_vadd hφ hf)

end AddAction
