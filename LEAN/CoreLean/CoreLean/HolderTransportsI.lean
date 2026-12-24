/-
`lem:holder-transports`(i) of BALABAN_CORE.tex, the geometric step ("Let `x' ∈ Δ̃(y)`, so that `|x'₁ - y₁| < a_j`. Moving from
`x'` parallel to `e₁`, away from `y` or in the direction `e₁` if `x'₁ = y₁`, we reach a site `x` with `|x₁ - y₁| = a_j` after a
distance of at most `a_j`"), on the fine lattice `Fin 4 → ℤ/nℤ` with `2a_j < n`:

* `exists_out`: for `x'` with `|x' - y|_∞ < A` there is a site `x` with `|x - y|_∞ ≥ A`, `|x - x'|₁ ≤ A`, `x ≠ x'` (a translate
  of `x'` along the coordinate `0` by `A - u` or `-A - u`, `u` the representative of `x'₀ - y₀` of the least modulus);
* `sup_le_tilde` (`lem:holder-transports`(i)): a form supported in `Δ̃(y) = {|x - y|_∞ < a_j}` with the Hölder bound `H` at the
  scale `k` satisfies `‖f(x')‖ ≤ (a_j/a_k)^βH`, by `sup_le` along a shortest path from that site (`exists_shortest`).
-/
module

public import CoreLean.HolderTransports
public import CoreLean.ShortestExists

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace Transports

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The representative of least modulus of an integer cast, for `2|t| < n`. -/
lemma valMinAbs_intCast_of_small {t : ℤ} (ht : 2 * t.natAbs < n) : ((t : ZMod n)).valMinAbs = t := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- **A site outside the cube within the distance `A`.** -/
theorem exists_out {A : ℕ} (hA : 1 ≤ A) (hn : 2 * A < n) (x' y : Site n) (hx' : Blocks.dinf x' y < A) :
    ∃ x : Site n, A ≤ Blocks.dinf x y ∧ Blocks.d1 x x' ≤ A ∧ x ≠ x' := by
  set w := x' 0 - y 0 with hw
  set u := w.valMinAbs with hu
  have hu_lt : u.natAbs < A := lt_of_le_of_lt (Blocks.cd_le_dinf x' y 0) hx'
  set t : ℤ := if 0 ≤ u then (A : ℤ) - u else -(A : ℤ) - u with ht
  have ht1 : 1 ≤ t.natAbs ∧ t.natAbs ≤ A := by
    rw [ht]; split_ifs with h <;> omega
  have hut : u + t = if 0 ≤ u then (A : ℤ) else -(A : ℤ) := by rw [ht]; split_ifs <;> ring
  set x : Site n := x' + Pi.single 0 (t : ZMod n) with hx
  have hx0 : x 0 - y 0 = ((u + t : ℤ) : ZMod n) := by
    simp only [hx, Pi.add_apply, Pi.single_eq_same, Int.cast_add, hu, ZMod.coe_valMinAbs, hw]
    ring
  have hxν : ∀ ν, ν ≠ 0 → x ν - x' ν = 0 := fun ν hν => by
    simp [hx, Pi.single_eq_of_ne hν]
  refine ⟨x, ?_, ?_, ?_⟩
  · -- `|x₀ - y₀| = A`
    have hc : Blocks.cd (x 0 - y 0) = A := by
      unfold Blocks.cd
      rw [hx0, valMinAbs_intCast_of_small]
      · rw [hut]; split_ifs <;> simp
      · rw [hut]; split_ifs <;> simp <;> omega
    rw [← hc]
    exact Blocks.cd_le_dinf x y 0
  · -- `|x - x'|₁ = |t|`
    unfold Blocks.d1
    rw [Fin.sum_univ_four]
    have h0 : Blocks.cd (x 0 - x' 0) = t.natAbs := by
      unfold Blocks.cd
      have : x 0 - x' 0 = (t : ZMod n) := by simp [hx]
      rw [this, valMinAbs_intCast_of_small (by omega)]
    have h1 : Blocks.cd (x 1 - x' 1) = 0 := by rw [hxν 1 (by decide)]; simp [Blocks.cd]
    have h2 : Blocks.cd (x 2 - x' 2) = 0 := by rw [hxν 2 (by decide)]; simp [Blocks.cd]
    have h3 : Blocks.cd (x 3 - x' 3) = 0 := by rw [hxν 3 (by decide)]; simp [Blocks.cd]
    rw [h0, h1, h2, h3]
    omega
  · -- `x ≠ x'`
    intro heq
    have : (t : ZMod n) = 0 := by
      have := congrFun heq 0
      simp only [hx, Pi.add_apply, Pi.single_eq_same, add_eq_left] at this
      exact this
    have h := valMinAbs_intCast_of_small (n := n) (t := t) (by omega)
    rw [this, ZMod.valMinAbs_zero] at h
    omega

/-- **`lem:holder-transports`(i)**: `‖f(x')‖ ≤ (a_j/a_k)^βH` for a form supported in `Δ̃(y)`. -/
theorem sup_le_tilde (S : Blocks.DomSeq n) {f : Site n → Mat} {U : Config N n} {β H : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hhol : HolderU S f U β H) {j : ℕ} (hj : j ≤ S.k) (hn : 2 * S.L ^ j < n) (y : Site n)
    (hsupp : ∀ z, S.L ^ j ≤ Blocks.dinf z y → f z = 0)
    (hU : ∀ μ x, ((U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ unitaryGroup (Fin N) ℂ) (x' : Site n) :
    ‖f x'‖ ≤ ((S.L : ℝ) ^ j / (S.L : ℝ) ^ S.k) ^ β * H := by
  by_cases hx' : Blocks.dinf x' y < S.L ^ j
  · have hA : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ (by have := S.three_le_L; omega)
    obtain ⟨x, hx1, hx2, hx3⟩ := exists_out hA hn x' y hx'
    obtain ⟨γ, hγ⟩ := exists_shortest x x'
    exact sup_le S hβ hH hhol hj hx3 hγ hx2 (hsupp x hx1) hU
  · push Not at hx'
    rw [hsupp x' hx', norm_zero]
    positivity

end Transports
end CoreLean

end
