module

public import CoreLean.MomentumFibre
public import CoreLean.RetainedRegularTerms
public import CoreLean.WilsonLoop.Core.LatticeSymmLinearPart
public import CoreLean.WilsonLoop.Core.SecondOrderVanishing

/-!
# Bridges from the symbols to upstream's momenta and signed permutations

The symbols of the Balaban supplement (`Core/SecondOrderVanishing.lean`) are functions of a
momentum in `EuclideanSpace ℝ ι`, covariant under the signed permutations `SignedPerm ι`.
Upstream's momenta are functions `Fin 4 → ℝ`, with the symbol `MomentumSymbols.d1sym` of the
difference operator, and upstream has its own signed permutations of the four axes,
`RetainedSmallField.SignedPerm`, with the signs in `Bool`.  This file connects them.

## Main definitions

* `CoreLean.RetainedSmallField.SignedPerm.equivSignedPerm`: upstream's signed permutations are the
  signed permutations `SignedPerm (Fin 4)`; `toSignedPerm` is the map.

## Main statements

* `CoreLean.WilsonLoop.pureGaugeAmplitude_apply_eq_d1sym`: the components of the pure gauge
  amplitude are `v_ν(p) w = ∂¹_ν(p) w`, with upstream's `d1sym`.
* `CoreLean.RetainedSmallField.SignedPerm.sgn_eq`, `apply_eq`: upstream's signs and action on the
  sites in terms of `toSignedPerm`.
* `CoreLean.RetainedSmallField.SignedPerm.linearPart_signedPerm`: the linear part of the lattice
  symmetry `x ↦ P x` is `P.toSignedPerm`.

## Implementation notes

Upstream's `neg μ = true` means `ε_μ = -1`, while the `sign μ = true` of
`CoreLean.WilsonLoop.LatticeSymm` means `ε_μ = 1`.  All three use the convention
`(P x)_{σ μ} = ε_μ x_μ`.  Upstream's type carries no group structure, so `equivSignedPerm` is an
equivalence of types.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The components of the pure gauge amplitude are `v_ν(p) w = ∂¹_ν(p) w`, with upstream's symbol
`MomentumSymbols.d1sym` of the difference operator of the unit lattice. -/
theorem pureGaugeAmplitude_apply_eq_d1sym (p : EuclideanSpace ℝ (Fin 4)) (w : W) (ν : Fin 4) :
    pureGaugeAmplitude p w ν = MomentumSymbols.d1sym p.ofLp ν • w := rfl

/-- The pure gauge amplitude at one of upstream's momenta `p : Fin 4 → ℝ`. -/
theorem pureGaugeAmplitude_toLp (p : Fin 4 → ℝ) (w : W) :
    pureGaugeAmplitude (WithLp.toLp 2 p) w = WithLp.toLp 2 fun ν ↦ MomentumSymbols.d1sym p ν • w :=
  rfl

end CoreLean.WilsonLoop

namespace CoreLean.RetainedSmallField.SignedPerm

/-- **Upstream's signed permutation as a `SignedPerm (Fin 4)`**: the same permutation, with the
sign `-1` where `neg` holds. -/
def toSignedPerm (P : SignedPerm) : _root_.SignedPerm (Fin 4) :=
  ⟨P.σ, fun μ ↦ if P.neg μ then -1 else 1⟩

@[simp] theorem toSignedPerm_perm (P : SignedPerm) : P.toSignedPerm.perm = P.σ := rfl

theorem toSignedPerm_sign (P : SignedPerm) (μ : Fin 4) :
    P.toSignedPerm.sign μ = if P.neg μ then -1 else 1 := rfl

/-- **Upstream's signed permutations are the signed permutations of the four axes.** -/
def equivSignedPerm : SignedPerm ≃ _root_.SignedPerm (Fin 4) where
  toFun := toSignedPerm
  invFun R := ⟨R.perm, fun μ ↦ decide (R.sign μ = -1)⟩
  left_inv P := by
    obtain ⟨σ, neg⟩ := P
    simp only [toSignedPerm, mk.injEq, true_and]
    funext μ
    by_cases h : neg μ = true <;> simp [h]
  right_inv R := by
    ext μ
    · rfl
    · rcases Int.units_eq_one_or (R.sign μ) with h | h <;> simp [toSignedPerm, h]

@[simp] theorem equivSignedPerm_apply (P : SignedPerm) : equivSignedPerm P = P.toSignedPerm := rfl

theorem toSignedPerm_injective : Function.Injective toSignedPerm := equivSignedPerm.injective

variable {n : ℕ}

/-- Upstream's sign `ε_μ` in `ZMod n` is the sign of `toSignedPerm`. -/
theorem sgn_eq (P : SignedPerm) (μ : Fin 4) :
    (P.sgn μ : ZMod n) = ((P.toSignedPerm.sign μ : ℤ) : ZMod n) := by
  unfold sgn
  rw [toSignedPerm_sign]
  split_ifs <;> simp

/-- Upstream's action on the sites, `(P x)_ν = ε_{σ⁻¹ ν} x_{σ⁻¹ ν}`, in terms of `toSignedPerm`:
the formula of `SignedPerm.linearIsometryEquiv_apply`. -/
theorem apply_eq (P : SignedPerm) (x : Site n) (ν : Fin 4) :
    P.apply x ν = ((P.toSignedPerm.sign (P.toSignedPerm.perm.symm ν) : ℤ) : ZMod n) *
      x (P.toSignedPerm.perm.symm ν) := by
  rw [apply, sgn_eq, toSignedPerm_perm]

/-- The linear part of the lattice symmetry `x ↦ P x` of one of upstream's signed permutations
`P` is `P.toSignedPerm`. -/
theorem linearPart_signedPerm (P : SignedPerm) :
    (WilsonLoop.LatticeSymm.signedPerm P.σ (fun μ ↦ !P.neg μ) :
      WilsonLoop.LatticeSymm n).linearPart = P.toSignedPerm := by
  ext μ
  · rfl
  · rw [WilsonLoop.LatticeSymm.linearPart_signedPerm, toSignedPerm_sign]
    by_cases h : P.neg μ = true <;> simp [h]

end CoreLean.RetainedSmallField.SignedPerm
