module

public import CoreLean.RetainedPairGeometry
public import CoreLean.RelativeAverageRef
public import CoreLean.ShortestExists

@[expose] public section

/-! # `lem:near-data-differences`: the Hölder bound at a pair of points

Proof of `lem:near-data-differences`, "Translations": "each difference is at most `a₀(a_j/a_n)^{β_d}Cα_*/a_n²`, by the
Hölder bound in `eq:near-data-field` for the pair `(x, x + e)` at the distance `a_j ⩽ a_n`, with the trivial transports."

The Hölder number `‖∇_{id}A‖^{(j)}_{β}` on a set `X` (`holderGradOn`) bounds every term of `eq:holder` at a pair `x ≠ x'`
with `|x − x'|₁ ⩽ a_j` whose box lies in `X`; with the trivial configuration the transport along a shortest path is
`id` (`hol_oneC`), so that `‖(∇A)_q(x') − (∇A)_q(x)‖ ⩽ H(|x − x'|₁/a_j)^β` (`holderGrad_pair_le`; at `x = x'` the left
side is `0`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages PairConcrete

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The Hölder bound at a pair of points** (see the module documentation). -/
theorem holderGrad_pair_le (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β H : ℝ} (hH0 : 0 ≤ H)
    (A : Form1 N (SequenceAverages.N0 S))
    (hH : holderGradOn S X j (fun _ _ => 1) β A ≤ H) (q : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S))
    (hP : pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
    (hd : Blocks.d1 x x' ≤ S.L ^ j) :
    ‖Transports.gradU (aC S) (fun _ _ => 1) A q x' - Transports.gradU (aC S) (fun _ _ => 1) A q x‖ ≤
      H * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := by
  rcases eq_or_ne x x' with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg hH0 (Real.rpow_nonneg (by positivity) _)
  obtain ⟨γ, hγ⟩ := Transports.exists_shortest x x'
  have hterm := (holderNormOn_le_iff hH0).1 hH q x x' γ hP hne hd hγ
  have hhol : Config.hol (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) γ = 1 :=
    RelativeAverage.hol_oneC γ
  rw [hhol, Ad_one] at hterm
  -- `d₁(x, x') ⩾ 1`, so the ratio is positive
  have hd1 : (0 : ℝ) < Blocks.d1 x x' := by
    have : Blocks.d1 x x' ≠ 0 := fun h0 => hne (Transports.eq_of_d1_eq_zero h0)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  set r : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j with hr
  have hr0 : 0 < r := div_pos hd1 hL
  have hrr : r ^ β * r ^ (-β) = 1 := by
    rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  calc ‖Transports.gradU (aC S) (fun _ _ => 1) A q x' - Transports.gradU (aC S) (fun _ _ => 1) A q x‖
      = r ^ β * (r ^ (-β) * ‖Transports.gradU (aC S) (fun _ _ => 1) A q x' -
          Transports.gradU (aC S) (fun _ _ => 1) A q x‖) := by rw [← mul_assoc, hrr, one_mul]
    _ ≤ r ^ β * H := mul_le_mul_of_nonneg_left hterm (Real.rpow_nonneg hr0.le _)
    _ = H * r ^ β := mul_comm _ _

end RetainedSmallField
end CoreLean

end
