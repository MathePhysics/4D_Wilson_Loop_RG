module

public import CoreLean.RelativeAverageAnalytic
public import CoreLean.DA1

@[expose] public section

/-! # `lem:remainder-local`, RL5c: the term `G_y` of the gauge fixing

The proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": "For `y ∈ Γ_{n+1}` let
`G_y(A) ≔ Σ_{x ∈ B¹(y) \ {y}} a((e^{iB'}V^{(n)})(y, x)V^{(n)}(y, x)⁻¹)`, so that at the background
`Σ_yG_y(A) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`, the transports of `V^{(n)}` being `id`", with `a(W) = 1 − tr re W` and, at
complex fields, `re W = ½(W + W⁻¹)` (`reW`).
* `aTerm`, `gaugeTerm`;
* `norm_aTerm_le`: `|a(W)| ≤ 3` for `‖W − id‖ ≤ ½`; `norm_gaugeTerm_le`: `|G_y| ≤ 3(2h + 1)⁴` where every quotient
  is within `½` of `id` (the uniform bound which `lem:remainder-local`(iii) needs, RL5c note of the plan);
* `gaugeTerm_analyticAt`: `G_y` is holomorphic along holomorphic families of configurations and fields where the
  transports are (`trans_analyticAt`) and the quotients lie within `1` of `id`. -/

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `a(W) = 1 − tr re W`, `re W = ½(W + W⁻¹)`. -/
def aTerm (W : GLN) : ℂ := 1 - ntr (reW W)

/-- **`G_y`**: `Σ_{x ∈ B¹(y) \ {y}} a(trans(e^{iB}V)(y, x)·trans(V)(y, x)⁻¹)`. -/
def gaugeTerm {n : ℕ} (V : Config N n) (B : Fin 4 → Site n → Mat) (y : Site n) (h : ℕ) : ℂ :=
  ∑ x : Pts h, if offP h x ≠ 0 then aTerm (trans (moveC V B) y h x * (trans V y h x)⁻¹) else 0

variable [NeZero N]

/-- **`|a(W)| ≤ 3`** for `‖W − id‖ ≤ ½`. -/
lemma norm_aTerm_le (W : GLN) (hW : ‖(W : Mat) - 1‖ ≤ 1 / 2) : ‖aTerm W‖ ≤ 3 := by
  have hinv := DirectAction.norm_inv_sub_one_le W (by norm_num) hW
  have h1 : ‖(W : Mat)‖ ≤ 3 / 2 := by
    calc ‖(W : Mat)‖ = ‖((W : Mat) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖(W : Mat) - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := add_le_add hW (by rw [norm_one])
      _ = 3 / 2 := by norm_num
  have h2 : ‖((W⁻¹ : GLN) : Mat)‖ ≤ 2 := by
    calc ‖((W⁻¹ : GLN) : Mat)‖ = ‖(((W⁻¹ : GLN) : Mat) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖((W⁻¹ : GLN) : Mat) - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ (1 / 2) / (1 - 1 / 2) + 1 := add_le_add hinv (by rw [norm_one])
      _ = 2 := by norm_num
  have hre : ‖reW W‖ ≤ 7 / 4 := by
    unfold reW
    rw [norm_smul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(W : Mat) + ((W⁻¹ : GLN) : Mat)‖ ≤ 1 / 2 * (3 / 2 + 2) := by
          rw [norm_div, norm_one, Complex.norm_ofNat]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 7 / 4 := by norm_num
  unfold aTerm
  calc ‖1 - ntr (reW W)‖ ≤ ‖(1 : ℂ)‖ + ‖ntr (reW W)‖ := norm_sub_le _ _
    _ ≤ 1 + 7 / 4 := add_le_add (by rw [norm_one]) ((norm_ntr_le_opNorm _).trans hre)
    _ ≤ 3 := by norm_num

/-- **`|G_y| ≤ 3(2h + 1)⁴`** where every quotient is within `½` of `id`. -/
lemma norm_gaugeTerm_le {n : ℕ} (V : Config N n) (B : Fin 4 → Site n → Mat) (y : Site n) (h : ℕ)
    (hq : ∀ x : Pts h, ‖((trans (moveC V B) y h x * (trans V y h x)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2) :
    ‖gaugeTerm V B y h‖ ≤ 3 * (2 * h + 1) ^ 4 := by
  unfold gaugeTerm
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x : Pts h, ‖if offP h x ≠ 0 then aTerm (trans (moveC V B) y h x * (trans V y h x)⁻¹) else 0‖
      ≤ ∑ _x : Pts h, (3 : ℝ) := Finset.sum_le_sum fun x _ => by
        split_ifs
        · exact norm_aTerm_le _ (hq x)
        · simp
    _ = 3 * (2 * h + 1) ^ 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
          nsmul_eq_mul]
        push_cast
        ring

/-- **`G_y` is holomorphic** along holomorphic families where the transports are and the quotients lie within `1` of
`id`. -/
theorem gaugeTerm_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (V : E → Config N n)
    (B : E → Fin 4 → Site n → Mat) {p₀ : E} (y : Site n) (h : ℕ)
    (htA : ∀ x, AnalyticAt ℂ (fun p => ((trans (moveC (V p) (B p)) y h x : GLN) : Mat)) p₀)
    (ht : ∀ x, AnalyticAt ℂ (fun p => ((trans (V p) y h x : GLN) : Mat)) p₀) :
    AnalyticAt ℂ (fun p => gaugeTerm (V p) (B p) y h) p₀ := by
  unfold gaugeTerm
  refine Finset.analyticAt_fun_sum _ fun x _ => ?_
  by_cases hx : offP h x ≠ 0
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
    have hm : AnalyticAt ℂ
        (fun p => ((trans (moveC (V p) (B p)) y h x * (trans (V p) y h x)⁻¹ : GLN) : Mat)) p₀ := by
      simp only [Units.val_mul]
      exact (htA x).fun_mul (inv_analyticAt (ht x))
    have hmi : AnalyticAt ℂ
        (fun p => (((trans (moveC (V p) (B p)) y h x * (trans (V p) y h x)⁻¹)⁻¹ : GLN) : Mat)) p₀ := by
      simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
      exact (ht x).fun_mul (inv_analyticAt (htA x))
    unfold aTerm reW
    have hs : AnalyticAt ℂ (fun p => (1 / 2 : ℂ) •
        (((trans (moveC (V p) (B p)) y h x * (trans (V p) y h x)⁻¹ : GLN) : Mat) +
          (((trans (moveC (V p) (B p)) y h x * (trans (V p) y h x)⁻¹)⁻¹ : GLN) : Mat))) p₀ :=
      (hm.fun_add hmi).fun_const_smul
    exact analyticAt_const.sub ((ntrL (N := N)).analyticAt _ |>.comp hs)
  · simp only [ne_eq, not_not] at hx
    simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte]
    exact analyticAt_const

end RelativeAverage
end CoreLean
