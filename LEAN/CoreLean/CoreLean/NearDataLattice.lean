module

public import CoreLean.TacticBase
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

/-! # `lem:near-data-differences`: the straight paths

Proof of `lem:near-data-differences`, "Translations": "The difference `(τ_eA − A)(b)` at a bond `b` is the sum, along the
straight path of the `a_j/a_0` steps from `b` to `b + e`, of the differences of `A` between parallel bonds, each of which
is `a_0` times a component of `∇_{id}A`", and "the form `τ_eτ_{e'}A − τ_eA − τ_{e'}A + A` at a bond `b` is the sum, along
the straight path from `b` to `b + e'`, of the differences between the points `x` and `x + e` of `a_0` times a
component of `∇_{id}A`".

Abstractly, for a function `f` on an additive group and steps `u`, `u'` (the unit vectors of the fine lattice, with
`e = m·u` and `e' = m'·u'`):
* `trans_sub_eq_sum`: `f(x + mu) − f(x) = Σ_{i<m}(f(x + (i+1)u) − f(x + iu))`;
* `norm_trans_sub_le`: if each step difference is at most `G`, then `‖f(x + mu) − f(x)‖ ⩽ mG`;
* `second_trans_eq_sum`: `f(x + mu + m'u') − f(x + mu) − f(x + m'u') + f(x) = Σ_{i<m'}(g(x + mu + iu') − g(x + iu'))`
  with the step difference `g(y) = f(y + u') − f(y)`;
* `norm_second_trans_le`: if each of these differences of `g` between `y` and `y + mu` is at most `H`, the second
  difference is at most `m'H`. -/

noncomputable section

namespace CoreLean
namespace NearDataLattice

variable {X V : Type*} [AddCommGroup X] [NormedAddCommGroup V]

/-- `f(x + mu) − f(x) = Σ_{i<m}(f(x + (i+1)u) − f(x + iu))`. -/
theorem trans_sub_eq_sum (f : X → V) (x u : X) (m : ℕ) :
    f (x + m • u) - f x = ∑ i ∈ Finset.range m, (f (x + (i + 1) • u) - f (x + i • u)) := by
  rw [Finset.sum_range_sub (fun i => f (x + i • u)) m, zero_smul, add_zero]

/-- **The straight path**: `‖f(x + mu) − f(x)‖ ⩽ mG` if every step difference along it is at most `G`. -/
theorem norm_trans_sub_le (f : X → V) (x u : X) (m : ℕ) {G : ℝ}
    (hG : ∀ i < m, ‖f (x + (i + 1) • u) - f (x + i • u)‖ ≤ G) : ‖f (x + m • u) - f x‖ ≤ m * G := by
  rw [trans_sub_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range m) => hG i (Finset.mem_range.1 hi)
  simpa using this

/-- The second difference as a sum along the straight path in the direction `u'` of the differences of the step
difference `g(y) = f(y + u') − f(y)` between `y` and `y + mu`. -/
theorem second_trans_eq_sum (f : X → V) (x u u' : X) (m m' : ℕ) :
    f (x + m • u + m' • u') - f (x + m • u) - f (x + m' • u') + f x =
      ∑ i ∈ Finset.range m', ((f (x + m • u + i • u' + u') - f (x + m • u + i • u')) -
        (f (x + i • u' + u') - f (x + i • u'))) := by
  rw [Finset.sum_sub_distrib]
  have h1 := trans_sub_eq_sum f (x + m • u) u' m'
  have h2 := trans_sub_eq_sum f x u' m'
  have e : ∀ (y : X) (i : ℕ), y + (i + 1) • u' = y + i • u' + u' := fun y i => by rw [add_smul, one_smul, add_assoc]
  simp only [e] at h1 h2
  rw [← h1, ← h2]
  abel

/-- **The second difference along the straight path**: at most `m'H` if every difference of the step difference
`g(y) = f(y + u') − f(y)` between the points `y = x + iu'` and `y + mu`, `i < m'`, is at most `H`. -/
theorem norm_second_trans_le (f : X → V) (x u u' : X) (m m' : ℕ) {H : ℝ}
    (hH : ∀ i < m', ‖(f (x + i • u' + m • u + u') - f (x + i • u' + m • u)) -
      (f (x + i • u' + u') - f (x + i • u'))‖ ≤ H) :
    ‖f (x + m • u + m' • u') - f (x + m • u) - f (x + m' • u') + f x‖ ≤ m' * H := by
  rw [second_trans_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ i : ℕ, x + m • u + i • u' = x + i • u' + m • u := fun i => by abel
  have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range m') => hH i (Finset.mem_range.1 hi)
  simpa [e] using this

end NearDataLattice
end CoreLean

end
