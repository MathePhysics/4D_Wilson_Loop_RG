/-
`lem:walk-cube`(vi) of BALABAN_CORE.tex, the telescoping step, in the model of `Transports.lean`: along a path `γ` from
`x`, `Ad_{𝐔(γ)}f(pend x γ) - f(x)` is the sum over the bonds `b_l` of `Ad_{𝐔(γ_{l-1})}` applied to the bond difference
`Ad_{𝐔(b_l)}f(b_l^+) - f(b_l^-)` (a difference `D_{𝐔,μ}f` or `D^*_{𝐔,μ}f` at the spacing `1`), so that it is at most
`C Σ_l ‖Ad_{𝐔(b_l)}f(b_l^+) - f(b_l^-)‖` when the transports along the initial segments change the norm by a factor of at
most `C`.

* `bondDiff`: the bond difference;
* `telescope_le`: the estimate, with an accumulated transport `A` (`A = 1` for the statement of the core).
-/
module

public import CoreLean.HolderCube
public import CoreLean.WalkUnitsL2DD

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace Transports

open LatticePaths

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The difference along a bond, `Ad_{𝐔(b)}f(b^+) - f(b^-)`. -/
def bondDiff (U : Config N n) (f : Site n → Mat) (b : Bond n) : Mat := Ad (U.val b) (f b.plus) - f b.site

/-- **The telescoping estimate**: if `‖Ad_A(Ad_{𝐔(π)}Z)‖ ≤ C‖Z‖` for every initial segment `π` of `γ`, then
`‖Ad_A(Ad_{𝐔(γ)}f(pend x γ) - f(x))‖ ≤ C Σ_{b ∈ γ}‖Ad_{𝐔(b)}f(b^+) - f(b^-)‖`. -/
theorem telescope_le (U : Config N n) (f : Site n → Mat) {C : ℝ} :
    ∀ (γ : List (Bond n)) (x : Site n) (A : GLN), IsPath x γ →
      (∀ π : List (Bond n), π <+: γ → ∀ Z : Mat, ‖Ad A (Ad (U.hol π) Z)‖ ≤ C * ‖Z‖) →
      ‖Ad A (Ad (U.hol γ) (f (pend x γ)) - f x)‖ ≤ C * (γ.map fun b => ‖bondDiff U f b‖).sum
  | [], x, A, _, hC => by
    simp only [pend, Config.hol, List.map_nil, List.prod_nil, Ad_one, sub_self, List.sum_nil, mul_zero]
    have : Ad A (0 : Mat) = 0 := by simp [Ad]
    rw [this, norm_zero]
  | b :: γ, x, A, ⟨hb, hγ⟩, hC => by
    subst hb
    have e1 : U.hol (b :: γ) = U.val b * U.hol γ := hol_cons U b γ
    have e2 : Ad (U.hol (b :: γ)) (f (pend b.site (b :: γ))) - f b.site =
        Ad (U.val b) (Ad (U.hol γ) (f (pend b.plus γ)) - f b.plus) + bondDiff U f b := by
      rw [e1, Ad_mul]
      simp only [pend, bondDiff, Ad_sub]
      abel
    rw [e2, Ad_add, ← Ad_mul]
    refine (norm_add_le _ _).trans ?_
    have h1 := telescope_le U f γ b.plus (A * U.val b) hγ fun π hπ Z => by
      have := hC (b :: π) (List.cons_prefix_cons.2 ⟨rfl, hπ⟩) Z
      rwa [hol_cons, Ad_mul, ← Ad_mul A] at this
    have h2 : ‖Ad A (bondDiff U f b)‖ ≤ C * ‖bondDiff U f b‖ := by
      have := hC [] (List.nil_prefix) (bondDiff U f b)
      simpa [Config.hol] using this
    simp only [List.map_cons, List.sum_cons]
    linarith

end Transports
end CoreLean

end
