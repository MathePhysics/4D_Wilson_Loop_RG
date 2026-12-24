/-
The composition used for the first term of the bound of `(G'^2 - G'^2_□)g` in `lem:domain-difference`(iii) of
BALABAN_CORE.tex: an operator with the block bound `(B_G, 2, ρ)` applied to a form `h` with
`[h]_{y''} ≤ K a_{j(y'')}²e^{-½ρd(y'', y')}` at every point of `𝐁`. The spacing at `y''` is moved to `y` by
`a_{j(y'')}² ≤ L²a_{j(y)}²e^{2εd(y, y'')}` (`lem:distance`(ii)), with `2ε ≤ ½ρ`, and the chain is summed at the rate
`¼ρ`: `[Gh]_y ≤ B_Ga_{j(y)}²·KL²a_{j(y)}²c₄e^{-¼ρd(y, y')}`.

* `chain_pow_bound`.
-/
module

public import CoreLean.WalkLocalValueSq

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **An operator with a block bound applied to a form decaying from `y'`.** -/
theorem chain_pow_bound {S : SeqDom}
    (G : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat))
    {BG ρ ε c4 K : ℝ} (hBG : 0 ≤ BG) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hερ : 2 * ε ≤ ρ / 2) (hK : 0 ≤ K)
    (hG : ∀ (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
      nrmB S (G μ) y ≤ BG * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
        ∑ y' : Bp S, Real.exp (-(ρ * S.dF y.1 y'.1)) * nrmB S μ y')
    (hpow : ∀ y y'' : Bp S, (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y''.1) ≤
      (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * Real.exp (2 * ε * S.dF y.1 y''.1))
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * S.dF y.1 z.1)) ≤ c4)
    (h : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)}
    (hh : ∀ y'' : Bp S, nrmB S h y'' ≤
      K * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y''.1) * Real.exp (-(ρ / 2 * S.dF y''.1 y')))
    (y : Bp S) :
    nrmB S (G h) y ≤ BG * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
      (K * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * c4 * Real.exp (-(ρ / 4 * S.dF y.1 y'))) := by
  have hdF0 : ∀ a b, 0 ≤ S.dF a b := fun a b => ENNReal.toReal_nonneg
  set Q := K * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * Real.exp (-(ρ / 4 * S.dF y.1 y')) with hQd
  have hQ0 : 0 ≤ Q := by simp only [hQd]; positivity
  have hterm : ∀ y'' : Bp S, Real.exp (-(ρ * S.dF y.1 y''.1)) * nrmB S h y'' ≤
      Q * Real.exp (-(ρ / 4 * S.dF y.1 y''.1)) := by
    intro y''
    have hd1 := hdF0 y.1 y''.1
    have hd2 := hdF0 y''.1 y'
    have htri := S.dF_triangle y.1 y''.1 y'
    have hp := hpow y y''
    have hE := Real.exp_pos (-(ρ * S.dF y.1 y''.1))
    have hexp : Real.exp (-(ρ * S.dF y.1 y''.1)) * Real.exp (2 * ε * S.dF y.1 y''.1) *
        Real.exp (-(ρ / 2 * S.dF y''.1 y')) ≤
        Real.exp (-(ρ / 4 * S.dF y.1 y')) * Real.exp (-(ρ / 4 * S.dF y.1 y''.1)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ρ / 4)
      have h2 := mul_le_mul_of_nonneg_right hερ hd1
      have h3 := mul_nonneg hρ hd1
      have h4 := mul_nonneg hρ hd2
      nlinarith
    calc Real.exp (-(ρ * S.dF y.1 y''.1)) * nrmB S h y''
        ≤ Real.exp (-(ρ * S.dF y.1 y''.1)) *
          (K * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * Real.exp (2 * ε * S.dF y.1 y''.1)) *
            Real.exp (-(ρ / 2 * S.dF y''.1 y'))) := by
          refine mul_le_mul_of_nonneg_left ((hh y'').trans ?_) hE.le
          gcongr
      _ = K * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
          (Real.exp (-(ρ * S.dF y.1 y''.1)) * Real.exp (2 * ε * S.dF y.1 y''.1) *
            Real.exp (-(ρ / 2 * S.dF y''.1 y'))) := by ring
      _ ≤ K * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
          (Real.exp (-(ρ / 4 * S.dF y.1 y')) * Real.exp (-(ρ / 4 * S.dF y.1 y''.1))) := by gcongr
      _ = Q * Real.exp (-(ρ / 4 * S.dF y.1 y''.1)) := by simp only [hQd]; ring
  refine (hG h y).trans ?_
  have hLy : 0 ≤ BG * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hLy
  calc ∑ y'' : Bp S, Real.exp (-(ρ * S.dF y.1 y''.1)) * nrmB S h y''
      ≤ ∑ y'' : Bp S, Q * Real.exp (-(ρ / 4 * S.dF y.1 y''.1)) := Finset.sum_le_sum fun y'' _ => hterm y''
    _ = Q * ∑ y'' : Bp S, Real.exp (-(ρ / 4 * S.dF y.1 y''.1)) := by rw [Finset.mul_sum]
    _ ≤ Q * c4 := mul_le_mul_of_nonneg_left (hsum y) hQ0
    _ = _ := by simp only [hQd]; ring

end WalkLocal
end CoreLean

end
