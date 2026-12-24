/-
`lem:walk-cube`(iv) of BALABAN_CORE.tex, the product inequality for the Hölder norms of `eq:holder`, in the model of
`HolderNorm.lean`: for a real function `φ` and a form `f`,
`‖φf‖^{(j)}_β ≤ ‖φ‖_∞‖f‖^{(j)}_β + ‖φ‖^{(j)}_β‖f‖_∞`, with any transports, from the identity
`Ad_{𝐔(γ)}(φf)(x') - (φf)(x) = φ(x')(Ad_{𝐔(γ)}f(x') - f(x)) + (φ(x') - φ(x))f(x)`.

* `holderNorm_smul_le`.
-/
module

public import CoreLean.HolderNorm

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace Transports

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`‖φf‖^{(j)}_β ≤ Φ_∞‖f‖^{(j)}_β + Φ_βF_∞`** for `|φ| ≤ Φ_∞`, `|φ(x) - φ(x')| ≤ Φ_β(|x - x'|₁/a_j)^β` on the pairs
which enter, and `‖f‖ ≤ F_∞`. -/
theorem holderNorm_smul_le {L j : ℕ} (hL : 0 < L) (U : Config N n) {β : ℝ} (hβ : 0 ≤ β) (φ : Site n → ℝ)
    (f : Site n → Mat) {Φi Φb Fi : ℝ} (hΦi : 0 ≤ Φi) (hΦb : 0 ≤ Φb) (hFi : 0 ≤ Fi)
    (hφi : ∀ x, |φ x| ≤ Φi)
    (hφb : ∀ x x', Blocks.d1 x x' ≤ L ^ j → |φ x' - φ x| ≤ Φb * ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β)
    (hfi : ∀ x, ‖f x‖ ≤ Fi) :
    holderNorm L j U β (fun (_ : Unit) x => ((φ x : ℝ) : ℂ) • f x) ≤
      Φi * holderNorm L j U β (fun (_ : Unit) => f) + Φb * Fi := by
  have hH0 : 0 ≤ Φi * holderNorm L j U β (fun (_ : Unit) => f) + Φb * Fi :=
    add_nonneg (mul_nonneg hΦi holderNorm_nonneg) (mul_nonneg hΦb hFi)
  refine (holderNorm_le_iff hH0).2 fun i x x' γ hne hd hγ => ?_
  rw [term_le_iff hne hL]
  set r := ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β
  have hr : 0 ≤ r := by positivity
  have h1 := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := U) (β := β) hL () hne hd hγ
  have e : Ad (U.hol γ) (((φ x' : ℝ) : ℂ) • f x') - ((φ x : ℝ) : ℂ) • f x =
      ((φ x' : ℝ) : ℂ) • (Ad (U.hol γ) (f x') - f x) + (((φ x' - φ x : ℝ)) : ℂ) • f x := by
    rw [Ad_smul]; push_cast; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have t1 : |φ x'| * ‖Ad (U.hol γ) (f x') - f x‖ ≤ Φi * (r * holderNorm L j U β (fun (_ : Unit) => f)) :=
    mul_le_mul (hφi x') h1 (norm_nonneg _) hΦi
  have t2 : |φ x' - φ x| * ‖f x‖ ≤ Φb * r * Fi :=
    mul_le_mul (hφb x x' hd) (hfi x) (norm_nonneg _) (by positivity)
  calc |φ x'| * ‖Ad (U.hol γ) (f x') - f x‖ + |φ x' - φ x| * ‖f x‖
      ≤ Φi * (r * holderNorm L j U β (fun (_ : Unit) => f)) + Φb * r * Fi := add_le_add t1 t2
    _ = r * (Φi * holderNorm L j U β (fun (_ : Unit) => f) + Φb * Fi) := by ring

end Transports
end CoreLean

end
