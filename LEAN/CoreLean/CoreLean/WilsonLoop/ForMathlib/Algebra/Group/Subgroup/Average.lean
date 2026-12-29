module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs

/-!
# The average of a function over the translations of a finite subgroup

For a finite additive subgroup `S` of a group `α` and a function `f : α → M` with values in a
module over a division ring `k`, `S.average k f x = |S|⁻¹ Σ_{s ∈ S} f(x - s)` is the average of
`f` over the coset `x + S`.  It is invariant under the translations of `S`, fixes the functions
invariant under them, and is therefore idempotent.

Applied to the sites `(ℤ/K)^d` of a torus, it is the average over a subgroup `T` of the
translations of the fields of the cosets `ℤp` (Supplement `S-sec:symbols`, "Cosets").

## Main definitions

* `AddSubgroup.average k S f`: the average `x ↦ |S|⁻¹ Σ_{s ∈ S} f(x - s)`.

## Main statements

* `AddSubgroup.average_add_of_mem`: the average is invariant under the translations of `S`.
* `AddSubgroup.average_eq_self`: it fixes the functions invariant under them.
* `AddSubgroup.average_average`: it is idempotent.
* `AddSubgroup.average_comp_add_right`: in a commutative group it commutes with the translations.
-/

@[expose] public section

open Finset

noncomputable section

namespace AddSubgroup

variable {α M : Type*} (k : Type*) [AddGroup α] [DivisionRing k] [AddCommGroup M] [Module k M]
  (S : AddSubgroup α) [Fintype S]

/-- **The average of `f` over the translations of a finite subgroup `S`**:
`x ↦ |S|⁻¹ Σ_{s ∈ S} f(x - s)`, the mean of `f` on the coset `x + S`. -/
def average (f : α → M) (x : α) : M :=
  (Nat.card S : k)⁻¹ • ∑ s : S, f (x - s)

variable {k S}

theorem average_apply (f : α → M) (x : α) :
    S.average k f x = (Nat.card S : k)⁻¹ • ∑ s : S, f (x - s) :=
  rfl

/-- **The average is invariant under the translations of `S`.** -/
theorem average_add_of_mem (f : α → M) {s : α} (hs : s ∈ S) (x : α) :
    S.average k f (x + s) = S.average k f x := by
  rw [average_apply, average_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.subRight ⟨s, hs⟩) _ _ fun t ↦ ?_
  simp only [Equiv.subRight_apply, AddSubgroup.coe_add, AddSubgroup.coe_neg, sub_eq_add_neg,
    neg_add_rev, neg_neg, add_assoc]

/-- **The average fixes the functions invariant under the translations of `S`.** -/
theorem average_eq_self [CharZero k] {f : α → M} (hf : ∀ s ∈ S, ∀ x, f (x + s) = f x) :
    S.average k f = f := by
  funext x
  have hS : (Nat.card S : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h (s : S) : f (x - s) = f x := by
    rw [sub_eq_add_neg, hf _ (S.neg_mem s.2)]
  simp only [average_apply, h, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hS, one_smul]

/-- **The average is idempotent.** -/
theorem average_average [CharZero k] (f : α → M) : S.average k (S.average k f) = S.average k f :=
  average_eq_self fun _ hs x ↦ average_add_of_mem f hs x

/-- The average is additive in the function. -/
theorem average_sub (f g : α → M) : S.average k (f - g) = S.average k f - S.average k g := by
  funext x
  simp only [average_apply, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- In a commutative group the average commutes with the translations. -/
theorem average_comp_add_right {α : Type*} [AddCommGroup α] {S : AddSubgroup α} [Fintype S]
    (f : α → M) (a x : α) : S.average k (fun y ↦ f (y + a)) x = S.average k f (x + a) := by
  simp only [average_apply, sub_add_eq_add_sub]

end AddSubgroup

end
