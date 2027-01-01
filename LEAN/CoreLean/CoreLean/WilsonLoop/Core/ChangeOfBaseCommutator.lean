module

public import CoreLean.WilsonLoop.Core.ChangeOfBase
import CoreLean.WilsonLoop.Core.AxialLift
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Commutator

/-!
# The change of transport as a commutator at a fixed site

The change of the transport by `e^{iaX}` is `E_a(X) Z = -efun a X Z`, which is `-i[X, Z]` to the
first order. In the proof of Supplement `lem:change-of-base`(iii) this commutator is compared with
the commutator `[X₀, Z₀]` of the values at one fixed site: the links near `1` are removed, and
both entries are replaced.

## Main statements

* `norm_Ad_neg_efun_add_commutator_le`: the estimate for matrices, with a link outside `E_a(X)` and
  a link inside.
* `norm_Ds2_sub_Ds2_expMul_sub_commutator_le`: the change of `D^*_U K` is near
  `i Σ_{ν ≠ μ} [A₀_ν, K₀_ν]`.
* `norm_D0_sub_D0_expMul_add_commutator_le`: the change of `D_U ψ` is near `-i [A₀, ψ₀]`.

## Implementation notes

The spacing `a` is any positive number and the fixed entries are any matrices. So the same
statements apply to the fine lattice, with the move `A'`, and to the block lattice, with the
relative average `Y`, about the same commutator. The signs in the two statements are opposite:
the backward link carries `e^{-iaA_ν}` and the forward link `e^{iaA_μ}`.

## References

Supplement `lem:change-of-base`(ii), (iii), `eq:change-of-base-commutator`.
Core `eq:backward-difference`, `eq:forward-difference`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset Complex

namespace CoreLean.WilsonLoop

open SpaceStability LatticePaths

variable {N n : ℕ} {a M P b d e f : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A transported commutator with errors in both entries** (Supplement
`eq:change-of-base-commutator`, as it is used in the proof of `lem:change-of-base`(iii)).
The three terms are the second-order error of the exponential, the two links, and the
replacement of the entries. -/
theorem norm_Ad_neg_efun_add_commutator_le {u v : GLN} {X Z X₀ Z₀ : Mat} (ha : 0 < a)
    (hX : 2 * a * ‖X‖ ≤ 1) (hu : IsU u) (hv : IsU v) (hub : ‖(u : Mat) - 1‖ ≤ b)
    (hvd : ‖(v : Mat) - 1‖ ≤ d) (hXM : ‖X‖ ≤ M) (hX₀ : ‖X₀‖ ≤ M) (hZ : ‖Z‖ ≤ P)
    (hXe : ‖X - X₀‖ ≤ e) (hZf : ‖Z - Z₀‖ ≤ f) :
    ‖Ad u (-efun a X (Ad v Z)) + I • (X₀ * Z₀ - Z₀ * X₀)‖ ≤
      6 * a * M ^ 2 * P + 4 * (b + d) * M * P + 2 * (e * P + M * f) := by
  have hM := (norm_nonneg X).trans hXM
  have hP := (norm_nonneg Z).trans hZ
  have hb := (norm_nonneg _).trans hub
  have hd := (norm_nonneg _).trans hvd
  have he := (norm_nonneg _).trans hXe
  have hvZ : ‖Ad v Z‖ ≤ P := (SupportCont.opNorm_Ad_unitary hv Z).trans_le hZ
  -- the exponential to the first order
  have h₁ : ‖Ad u (-efun a X (Ad v Z) + I • (X * Ad v Z - Ad v Z * X))‖ ≤ 6 * a * M ^ 2 * P := by
    rw [SupportCont.opNorm_Ad_unitary hu]
    exact (norm_changeOfBaseE_add_commutator_le ha hX _).trans (by gcongr)
  -- the outer link
  have h₂ : ‖Ad u (X * Ad v Z - Ad v Z * X) - (X * Ad v Z - Ad v Z * X)‖ ≤ 4 * b * M * P :=
    calc _ ≤ 2 * ‖(u : Mat) - 1‖ * (2 * (‖X‖ * ‖Ad v Z‖)) :=
          (norm_Ad_sub_le_of_isU hu _).trans (by gcongr; exact norm_commutator_le _ _)
      _ ≤ 2 * b * (2 * (M * P)) := by gcongr
      _ = _ := by ring
  -- the inner link and the two entries
  have h₃ : ‖Ad v Z - Z₀‖ ≤ 2 * d * P + f :=
    calc _ ≤ ‖Ad v Z - Z‖ + ‖Z - Z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add ((norm_Ad_sub_le_of_isU hv Z).trans (by gcongr)) hZf
  have h₄ : ‖(X * Ad v Z - Ad v Z * X) - (X₀ * Z₀ - Z₀ * X₀)‖ ≤
      2 * (e * P + M * (2 * d * P + f)) :=
    (norm_commutator_sub_commutator_le_add _ _ _ _).trans (by gcongr)
  have key : Ad u (-efun a X (Ad v Z)) + I • (X₀ * Z₀ - Z₀ * X₀) =
      Ad u (-efun a X (Ad v Z) + I • (X * Ad v Z - Ad v Z * X)) -
        I • ((Ad u (X * Ad v Z - Ad v Z * X) - (X * Ad v Z - Ad v Z * X)) +
          ((X * Ad v Z - Ad v Z * X) - (X₀ * Z₀ - Z₀ * X₀))) := by
    rw [Ad_add, Ad_smul, sub_add_sub_cancel, smul_sub I (Ad u _), add_sub_assoc,
      sub_sub_cancel]
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_I_smul]
  linarith [norm_add_le (Ad u (X * Ad v Z - Ad v Z * X) - (X * Ad v Z - Ad v Z * X))
    ((X * Ad v Z - Ad v Z * X) - (X₀ * Z₀ - Z₀ * X₀))]

/-- **The change of the backward differences at a site** (Supplement `lem:change-of-base`(iii), the
terms `T^B_μ` and `T^A_μ` about `B_μ`): it is near the *positive* commutator
`i Σ_{ν ≠ μ} [A₀_ν, K₀_ν]`, where `A₀_ν` and `K₀_ν` are near the values of `A_ν` and `K_{νμ}` at
the neighbour `x - e_ν`. -/
theorem norm_Ds2_sub_Ds2_expMul_sub_commutator_le (ha : 0 < a) {U : Config N n} {A : Form1 N n}
    {K : Form2 N n} {μ : Fin 4} {x : Site n} {A₀ K₀ : Fin 4 → Mat}
    (hU : ∀ ν ≠ μ, IsU (U ν (x - unit n ν)))
    (hb : ∀ ν ≠ μ, ‖(U ν (x - unit n ν) : Mat) - 1‖ ≤ b)
    (hA : ∀ ν ≠ μ, 2 * a * ‖A ν (x - unit n ν)‖ ≤ 1)
    (hAM : ∀ ν ≠ μ, ‖A ν (x - unit n ν)‖ ≤ M) (hA₀ : ∀ ν ≠ μ, ‖A₀ ν‖ ≤ M)
    (hK : ∀ ν ≠ μ, ‖K ν μ (x - unit n ν)‖ ≤ P)
    (hAe : ∀ ν ≠ μ, ‖A ν (x - unit n ν) - A₀ ν‖ ≤ e)
    (hKf : ∀ ν ≠ μ, ‖K ν μ (x - unit n ν) - K₀ ν‖ ≤ f) :
    ‖Ds2 a U K μ x - Ds2 a (expMul a A U) K μ x -
        I • ∑ ν ∈ univ.erase μ, (A₀ ν * K₀ ν - K₀ ν * A₀ ν)‖ ≤
      3 * (6 * a * M ^ 2 * P + 4 * b * M * P + 2 * (e * P + M * f)) := by
  rw [Ds2_sub_Ds2_expMul, smul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _
    (6 * a * M ^ 2 * P + 4 * b * M * P + 2 * (e * P + M * f)) fun ν hν ↦ ?_).trans_eq ?_)
  swap
  · rw [card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hν := ne_of_mem_erase hν
  have h := norm_Ad_neg_efun_add_commutator_le (u := (U ν (x - unit n ν))⁻¹) (v := 1)
    (X := -A ν (x - unit n ν)) (X₀ := -A₀ ν) (M := M) (d := 0) (e := e) ha
    (by rw [norm_neg]; exact hA ν hν) (hU ν hν).inv IsU.one
    ((norm_inv_sub_one' (hU ν hν)).trans_le (hb ν hν)) (by simp)
    ((norm_neg _).trans_le (hAM ν hν)) ((norm_neg _).trans_le (hA₀ ν hν)) (hK ν hν)
    (by rw [← neg_sub', norm_neg]; exact hAe ν hν) (hKf ν hν)
  rw [Ad_one, add_zero, neg_mul, mul_neg, ← neg_sub', smul_neg, ← sub_eq_add_neg] at h
  simpa only [Config.val, Bool.false_eq_true, ite_false] using h

/-- **The change of the forward difference at a site** (Supplement `lem:change-of-base`(iii), the
terms `T'^B_μ` and `T'^A_μ`): it is near the *negative* commutator `-i [A₀, ψ₀]`, where `A₀` is
near `A_μ(x)` and `ψ₀` near the value of `ψ` at the neighbour `x + e_μ`. -/
theorem norm_D0_sub_D0_expMul_add_commutator_le (ha : 0 < a) {U : Config N n} {A : Form1 N n}
    {ψ : Form0 N n} {μ : Fin 4} {x : Site n} {A₀ ψ₀ : Mat} (hU : IsU (U μ x))
    (hb : ‖(U μ x : Mat) - 1‖ ≤ b) (hA : 2 * a * ‖A μ x‖ ≤ 1) (hAM : ‖A μ x‖ ≤ M)
    (hA₀ : ‖A₀‖ ≤ M) (hψ : ‖ψ (x + unit n μ)‖ ≤ P) (hAe : ‖A μ x - A₀‖ ≤ e)
    (hψf : ‖ψ (x + unit n μ) - ψ₀‖ ≤ f) :
    ‖D0 a U ψ μ x - D0 a (expMul a A U) ψ μ x + I • (A₀ * ψ₀ - ψ₀ * A₀)‖ ≤
      6 * a * M ^ 2 * P + 4 * b * M * P + 2 * (e * P + M * f) := by
  have h := norm_Ad_neg_efun_add_commutator_le (u := 1) (b := 0) ha hA IsU.one hU (by simp) hb
    hAM hA₀ hψ hAe hψf
  rwa [Ad_one, zero_add, ← D0_sub_D0_expMul] at h

end CoreLean.WilsonLoop
