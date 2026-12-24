/-
`thm:walks`(iv) of BALABAN_CORE.tex in another norm of the result (the Hölder norms in their local form): the bound
of a walk term whose first factor is bounded, in a functional `Φ` of its value, by the block sups of its argument,
in the abstract form of `WalksG`.

* `walk_bound_phi`: if `Φ(F_{q₀}w) ≤ b_F Σ_{z ∈ q₀} e^{-δd(y, z)}[w]_z` for every argument, then
  `Φ(F_{q₀}E_{q₁}⋯E_{q_n}μ) ≤ b_F(bc)ⁿ Σ_{y' ∈ q_n} e^{-(δ/2)D_ω(y')}[μ]_{y'}`;
* `walk_bound_phi_last`: the same with the last factor `Lst`.
-/
module

public import CoreLean.WalksGL

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalksG

section BoundsPhi

variable {β : Type*} [Fintype β] [DecidableEq β] {D V : Type*} {nrm : V → β → ℝ} {pts : D → Finset β}
  {d : β → β → ℝ} {δ : ℝ}

/-- **The bound of a walk term in a functional `Φ` of the result**, from a bound of the first factor in `Φ`. -/
theorem walk_bound_phi (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hδ : 0 < δ)
    (Φ : V → ℝ) (F E : D → V → V) {bF b c : ℝ} (hbF : 0 ≤ bF) (hb : 0 ≤ b) (q₀ : D) (y : β)
    (hF : ∀ w, Φ (F q₀ w) ≤ bF * ∑ z ∈ pts q₀, Real.exp (-(δ * d y z)) * nrm w z)
    (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (l : List D) (μ : V)
    (Dω : β → ℝ) (hD : ∀ y' ∈ pts (lastCube q₀ l), IsLow pts d l y y' (Dω y')) :
    Φ (F q₀ (applyE E l μ)) ≤
      bF * (b * c) ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
  refine (hF (applyE E l μ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (chain_apply hn E hb hE μ l q₀ y) hbF).trans ?_
  have hK : ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y' ≤
      c ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' hy' => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (chain_kernel_le hd hδ hsum l y y' (Dω y') (hD y' hy')) (hn _ _)
  calc bF * (b ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y')
      ≤ bF * (b ^ l.length * (c ^ l.length *
          ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (pow_nonneg hb _)) hbF
    _ = bF * (b * c) ^ l.length *
          ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by ring

/-- **The bound in `Φ` with the last factor `Lst`.** -/
theorem walk_bound_phi_last (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hδ : 0 < δ)
    (Φ : V → ℝ) (F E Lst : D → V → V) {bF b c : ℝ} (hbF : 0 ≤ bF) (hb : 0 ≤ b) (q₀ : D) (y : β)
    (hF : ∀ w, Φ (F q₀ w) ≤ bF * ∑ z ∈ pts q₀, Real.exp (-(δ * d y z)) * nrm w z)
    (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b) (hL : ∀ q, FBound nrm d δ (Lst q) (pts q) fun _ => b)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (l : List D) (μ : V)
    (Dω : β → ℝ) (hD : ∀ y' ∈ pts (lastCube q₀ l), IsLow pts d l y y' (Dω y')) :
    Φ (F q₀ (applyEL E Lst l μ)) ≤
      bF * (b * c) ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
  refine (hF (applyEL E Lst l μ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (chain_apply_last hn E Lst hb hE hL μ l q₀ y) hbF).trans ?_
  have hK : ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y' ≤
      c ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' hy' => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (chain_kernel_le hd hδ hsum l y y' (Dω y') (hD y' hy')) (hn _ _)
  calc bF * (b ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Kw pts d δ l y y' * nrm μ y')
      ≤ bF * (b ^ l.length * (c ^ l.length *
          ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (pow_nonneg hb _)) hbF
    _ = bF * (b * c) ^ l.length *
          ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-(δ / 2 * Dω y')) * nrm μ y' := by ring

/-- **The bound in `Φ` with a last factor whose bound grows at most like `Ae^{εd(y,·)}`**, at the rate `δ - ε`. -/
theorem walk_bound_phi_lastw (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hd0 : ∀ y, d y y = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {ε : ℝ} (hε : 0 ≤ ε) (hδε : 0 < δ - ε)
    (Φ : V → ℝ) (F E Lst : D → V → V) {bF b c : ℝ} (hbF : 0 ≤ bF) (hb : 0 ≤ b) (q₀ : D) (y : β)
    (hF : ∀ w, Φ (F q₀ w) ≤ bF * ∑ z ∈ pts q₀, Real.exp (-(δ * d y z)) * nrm w z)
    (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b)
    {bL : β → ℝ} (hbL : ∀ y, 0 ≤ bL y) (hL : ∀ q, FBound nrm d δ (Lst q) (pts q) bL)
    (hsum : ∀ x, ∑ z, Real.exp (-((δ - ε) / 2 * d x z)) ≤ c) (l : List D) (hl : l ≠ []) (μ : V)
    {A : ℝ} (hA : ∀ z, bL z ≤ A * Real.exp (ε * d y z))
    (Dω : β → ℝ) (hD : ∀ y' ∈ pts (lastCube q₀ l), IsLow pts d l y y' (Dω y')) :
    Φ (F q₀ (applyEL E Lst l μ)) ≤
      bF * (A * b ^ (l.length - 1) * c ^ l.length) *
        ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω y')) * nrm μ y' := by
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left (le_trans (hbL y) (hA y)) (Real.exp_pos _)
  refine (hF (applyEL E Lst l μ)).trans ?_
  have hch := chain_apply_lastw hn hd hd_tri E Lst hb hε hE hbL hL y hA μ l hl q₀ y
  rw [hd0 y, mul_zero, Real.exp_zero, mul_one] at hch
  refine (mul_le_mul_of_nonneg_left hch hbF).trans ?_
  have hK : ∑ y' ∈ pts (lastCube q₀ l), Kw pts d (δ - ε) l y y' * nrm μ y' ≤
      c ^ l.length * ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω y')) * nrm μ y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' hy' => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (chain_kernel_le hd hδε hsum l y y' (Dω y') (hD y' hy')) (hn _ _)
  calc bF * (b ^ (l.length - 1) * A * ∑ y' ∈ pts (lastCube q₀ l), Kw pts d (δ - ε) l y y' * nrm μ y')
      ≤ bF * (b ^ (l.length - 1) * A * (c ^ l.length *
          ∑ y' ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω y')) * nrm μ y')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (mul_nonneg (pow_nonneg hb _) hA0)) hbF
    _ = _ := by ring

end BoundsPhi

end WalksG
end CoreLean

end
