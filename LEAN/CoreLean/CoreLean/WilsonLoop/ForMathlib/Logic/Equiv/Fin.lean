module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# The first fibre of a sigma type over `Fin (n + 1)`

`Equiv.sigmaFinSucc β : (Σ i : Fin (n + 1), β i) ≃ β 0 ⊕ Σ i : Fin n, β i.succ` separates out the
fibre over `0`, the analogue for `Fin (n + 1)` of Mathlib's `Equiv.sigmaNatSucc`.  It splits a
family of variables indexed by blocks `i : Fin (n + 1)` into the first block and the others, for an
induction over the number of blocks.  A Mathlib candidate, next to `Equiv.sigmaNatSucc` in
`Mathlib/Logic/Equiv/Basic.lean`.
-/

namespace Equiv

universe u

/-- **The first fibre of a sigma type over `Fin (n + 1)`**: `Σ i : Fin (n + 1), β i` is the sum of
the fibre `β 0` and of `Σ i : Fin n, β i.succ`. -/
def sigmaFinSucc {n : ℕ} (β : Fin (n + 1) → Type u) :
    (Σ i, β i) ≃ β 0 ⊕ Σ i : Fin n, β i.succ where
  toFun x := Fin.cases (motive := fun i ↦ β i → β 0 ⊕ Σ i : Fin n, β i.succ) Sum.inl
    (fun i b ↦ Sum.inr ⟨i, b⟩) x.1 x.2
  invFun := Sum.elim (Sigma.mk 0) fun x ↦ ⟨x.1.succ, x.2⟩
  left_inv := by
    rintro ⟨i, b⟩
    cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (b | ⟨i, b⟩) <;> rfl

@[simp]
theorem sigmaFinSucc_symm_inl {n : ℕ} (β : Fin (n + 1) → Type u) (b : β 0) :
    (sigmaFinSucc β).symm (Sum.inl b) = ⟨0, b⟩ :=
  rfl

@[simp]
theorem sigmaFinSucc_symm_inr {n : ℕ} (β : Fin (n + 1) → Type u) (x : Σ i : Fin n, β i.succ) :
    (sigmaFinSucc β).symm (Sum.inr x) = ⟨x.1.succ, x.2⟩ :=
  rfl

@[simp]
theorem sigmaFinSucc_zero {n : ℕ} (β : Fin (n + 1) → Type u) (b : β 0) :
    sigmaFinSucc β ⟨0, b⟩ = Sum.inl b :=
  rfl

@[simp]
theorem sigmaFinSucc_succ {n : ℕ} (β : Fin (n + 1) → Type u) (i : Fin n) (b : β i.succ) :
    sigmaFinSucc β ⟨i.succ, b⟩ = Sum.inr ⟨i, b⟩ :=
  rfl

end Equiv
