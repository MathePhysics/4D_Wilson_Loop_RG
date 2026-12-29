module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The range `R₁` of the propagators, at the separation `R₂` of the minimiser

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) fixes in `thm:propagators` a number
`R₁ ≥ 21L`, the least separation of the sequences on which the propagators are formed with the block
size `M₁`.  The sets `𝒩` of `lem:base-setting` reach `(20 + 5R₁)M₁a_j` beyond the Dirichlet domain,
and the separation `R₂` of `thm:minimiser` is chosen with `R₂ ≥ R₁` and `R₂ ≥ L(20 + 5R₁) + 6`
(the proof of `thm:minimiser`, "Constants").  This file bundles `R₁` with these relations at a given
`L` and `R₂`, and derives the conditions which the users of `lem:base-setting` check: the separation
`RM ≥ 6LR₁M₁` of `lem:base-setting` for the sequences of `cor:minimiser-regular`
(`M ≥ LR₂M₁`, `R ≥ 27`), and `20 + 5R₁ ≤ R₂`, `M_c ≥ 6R₁M₁` of the chain (the remark after
`def:chain-members`, `eq:layer-condition-operators`).

## Main definitions

* `CoreLean.WilsonLoop.PropagatorNumbers L R₂`: the number `R₁` with `21L ≤ R₁` and
  `L(20 + 5R₁) + 6 ≤ R₂`.

## Implementation notes

The smallness `(20L + 3R₁)M₁L³a^v_0 ≤ c'_5` which `thm:minimiser` also asks of `a^v_0` is not
bundled here: the upper bounds on `a^v_0` of `thm:minimiser` are omitted from
`MinimiserConstants` as well.  Upstream's `retained_support` (`RetainedSupportComplete.lean`) and
the theorems of `Core/DataActionSupport.lean` state the same relations
`21L ≤ R₁ ≤ R₂`, `L(20 + 5R₁) + 6 ≤ R₂` as separate existentials.

## References

* Core, `thm:propagators`, `lem:base-setting`, `thm:minimiser` and its proof,
  `eq:layer-condition-operators`, the remark after `def:chain-members`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **The range `R₁` of `thm:propagators` at the separation `R₂`** (Core, `thm:propagators`,
`thm:minimiser`): a number `R₁ ≥ 21L` with `L(20 + 5R₁) + 6 ≤ R₂`, the condition by which the proof
of `thm:minimiser` chooses `R₂`.  It implies `R₁ ≤ R₂` (`PropagatorNumbers.R₁_le_R₂`). -/
structure PropagatorNumbers (L R₂ : ℕ) where
  /-- The least separation `R₁` of `thm:propagators`. -/
  R₁ : ℕ
  /-- `R₁ ≥ 21L` (`thm:propagators`). -/
  twentyOne_mul_le_R₁ : 21 * L ≤ R₁
  /-- `R₂ ≥ L(20 + 5R₁) + 6` (the proof of `thm:minimiser`). -/
  collar_add_six_le_R₂ : L * (20 + 5 * R₁) + 6 ≤ R₂

namespace PropagatorNumbers

variable {L R₂ : ℕ} (P : PropagatorNumbers L R₂)

/-- `20 + 5R₁ ≤ R₂` for `L ≥ 1` (the remark after `def:chain-members`). -/
theorem twenty_add_five_mul_le_R₂ (hL : 0 < L) : 20 + 5 * P.R₁ ≤ R₂ := by
  have := P.collar_add_six_le_R₂
  nlinarith

/-- `R₁ ≤ R₂` for `L ≥ 1` (`thm:minimiser`). -/
theorem R₁_le_R₂ (hL : 0 < L) : P.R₁ ≤ R₂ := by
  have := P.twenty_add_five_mul_le_R₂ hL
  omega

/-- **The separation of `lem:base-setting`**: a sequence with a block size `M ≥ LR₂M₁` and a
separation `R ≥ 27` (`cor:minimiser-regular`) has `RM ≥ 6LR₁M₁`. -/
theorem six_mul_le_mul (hL : 0 < L) {M M₁ R : ℕ} (hM : L * R₂ * M₁ ≤ M) (hR : 27 ≤ R) :
    6 * L * P.R₁ * M₁ ≤ R * M := by
  have h₁ : L * P.R₁ * M₁ ≤ L * R₂ * M₁ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (P.R₁_le_R₂ hL))
  calc 6 * L * P.R₁ * M₁ = 6 * (L * P.R₁ * M₁) := by ring
    _ ≤ 27 * M := by omega
    _ ≤ R * M := Nat.mul_le_mul_right _ hR

/-- **`M_c ≥ 6R₁M₁`** (`eq:layer-condition-operators`, the remark after `def:chain-members`): it
follows from `LR₂M₁ ≤ M_c` for `L ≥ 6`, as `R₁ ≤ R₂`. -/
theorem six_mul_le_of_mul_le (hL : 6 ≤ L) {M₁ Mc : ℕ} (h : L * R₂ * M₁ ≤ Mc) :
    6 * P.R₁ * M₁ ≤ Mc := by
  have h₁ : 6 * P.R₁ * M₁ ≤ L * R₂ * M₁ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hL (P.R₁_le_R₂ (by omega)))
  exact h₁.trans h

end PropagatorNumbers

end CoreLean.WilsonLoop
