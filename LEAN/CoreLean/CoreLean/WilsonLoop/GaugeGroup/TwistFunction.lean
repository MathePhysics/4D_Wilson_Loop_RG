module

public import CoreLean.CurrentExpansion
public import CoreLean.NearCancellationR
public import CoreLean.NearDataPsi

/-!
# The function `Φ(X, δ) = Ψ(X, -X + δ)`

Core (`BALABAN_CORE.tex`), the proof of `lem:membership-twist`: with the function `Ψ` of
`lem:product`, `e^{iΨ(X, Y)} = e^{iX} e^{iY}`, the function `Φ(X, δ) = Ψ(X, -X + δ)` vanishes at
`δ = 0`, so that it is bounded by `δ`, and its differences are bounded by those of `δ` and by the
product of `δ` with the differences of `X` (`eq:twist-function`).  The functions are written here
in the variables `X` and `Y = -X + δ`, so that `δ = X + Y`.

## Main statements

* `NearDataPsi.psi_second_diff_of_le`: the second difference of `Ψ` on the matrices of norm at most
  `1/48`, with the constants `288` and `6`; upstream's `NearDataPsi.psi_second_diff` has `1/128`.
* `norm_psi_le_norm_add`, `norm_psi_sub_psi_le`: the two bounds of `eq:twist-function`.
* `norm_Ad_expU_sub_le_three`: `‖Ad_{e^{iY}} Z - Z‖ ≤ 3 ‖Y‖ ‖Z‖` for a matrix `Y` of norm at most
  `1/32`, not necessarily self-adjoint; `norm_Ad_expU_le`, `hs_Ad_expU_le`: the norms of
  `Ad_{e^{iY}} Z`; `norm_Ad_expU_comm_le`: the commutator with a transport.
* `norm_sub_Ad_expU_le`, `norm_psi_twist_le`, `norm_psi_twist_sub_le`: the bounds for
  `Y = -Ad_{e^{iY'}} P`, the form in which `Φ` enters the field of a twisted pair.
* `psi_mem_lie_of_lieInput`: `Ψ(X, Y) ∈ 𝔤` for small `X, Y ∈ 𝔤`.

## References

* Core `lem:product`, `eq:twist-function`, `lem:membership-twist`.
-/

@[expose] public section

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The second difference of `Ψ`** on the matrices of norm at most `1/48`, from Cauchy's estimate
on the ball of radius `1/12`, on which `‖Ψ‖ ≤ 1/4` (`norm_psi_le_mul`). -/
theorem NearDataPsi.psi_second_diff_of_le {w₁ w₂ w₃ w₄ : Mat × Mat} (h₁ : ‖w₁‖ ≤ 1 / 48)
    (h₂ : ‖w₂‖ ≤ 1 / 48) (h₃ : ‖w₃‖ ≤ 1 / 48) (h₄ : ‖w₄‖ ≤ 1 / 48) :
    ‖psiP w₄ - psiP w₂ - psiP w₃ + psiP w₁‖ ≤
      288 * max ‖w₂ - w₁‖ ‖w₄ - w₃‖ * ‖w₄ - w₂‖ + 6 * ‖w₄ - w₂ - w₃ + w₁‖ := by
  have hsum {w : Mat × Mat} (hw : ‖w‖ < 1 / 12) : ‖w.1‖ + ‖w.2‖ ≤ 1 / 6 := by
    linarith [norm_fst_le w, norm_snd_le w]
  have ha : AnalyticOnNhd ℂ (psiP (N := N)) (ball 0 (1 / 12)) := fun w hw ↦
    analyticOnNhd_psi w (show ‖w.1‖ + ‖w.2‖ < Real.log 2 by
      linarith [hsum (mem_ball_zero_iff.1 hw), Real.log_two_gt_d9])
  have hb : ∀ w ∈ ball (0 : Mat × Mat) (1 / 12), ‖psiP w‖ ≤ 1 / 4 := fun w hw ↦ by
    have h := hsum (mem_ball_zero_iff.1 hw)
    exact (norm_psi_le_mul h).trans (by linarith)
  have hn : ∀ w ∈ closedBall (0 : Mat × Mat) (1 / 48), ‖w‖ ≤ 1 / 48 := fun w hw ↦
    mem_closedBall_zero_iff.1 hw
  have hin : ∀ w ∈ closedBall (0 : Mat × Mat) (1 / 48), w ∈ ball (0 : Mat × Mat) (1 / 12) :=
    fun w hw ↦ mem_ball_zero_iff.2 (by linarith [hn w hw])
  refine CauchyBanach.second_diff_le (convex_closedBall (0 : Mat × Mat) (1 / 48))
    (fun x hx ↦ (ha x (hin x hx)).differentiableAt)
    (fun x hx ↦ (ha.fderiv x (hin x hx)).differentiableAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (mem_closedBall_zero_iff.2 h₁) (mem_closedBall_zero_iff.2 h₂) (mem_closedBall_zero_iff.2 h₃)
    (mem_closedBall_zero_iff.2 h₄)
  · exact (CauchyBanach.norm_fderiv_le (by norm_num) ha.differentiableOn hb
      (by linarith [hn x hx])).trans (by norm_num)
  · exact (CauchyBanach.norm_fderiv2_le (by norm_num) ha hb (by linarith [hn x hx])).trans
      (by norm_num)

/-- **`Ψ(X, Y) ∈ 𝔤` for `X, Y ∈ 𝔤` with `‖X‖ + ‖Y‖ < 1/10`**, the real form of `psi_mem`.
Upstream's `RetainedUnit.psi_mem_lie_ball` has the larger ball `log 2`, for a closed group. -/
theorem psi_mem_lie_of_lieInput {G : GaugeGroup N} (hG : G.LieInput) {X Y : Mat} (hX : X ∈ G.lie)
    (hY : Y ∈ G.lie) (h : ‖X‖ + ‖Y‖ < 1 / 10) : psi X Y ∈ G.lie := by
  -- the real Lie algebra `i𝔤`
  let S : Submodule ℝ Mat := (GaugeGroup.lieSubmodule hG).map
    ((Complex.I • LinearMap.id : Mat →ₗ[ℂ] Mat).restrictScalars ℝ)
  have hS {Z : Mat} (hZ : Z ∈ G.lie) : Complex.I • Z ∈ S := ⟨Z, hZ, rfl⟩
  have hlie : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    refine ⟨_, hG.bracket_mem A hA B hB, ?_⟩
    simp [smul_smul, smul_sub]
  obtain ⟨Z, hZ, e⟩ := BakerCampbellHausdorff.bch_mem_of_isScalarTower (𝕂 := ℂ)
    (Submodule.isClosed_of_finiteDimensional S) hlie (hS hX) (hS hY)
    (by rwa [CoreLean.norm_I_smul, CoreLean.norm_I_smul])
  have e' : psi X Y = Z := by
    rw [psi, ← e]
    simp [smul_smul]
  exact e' ▸ hZ

/-- **The first bound of `eq:twist-function`**: `‖Ψ(X, Y)‖ ≤ 3 ‖X + Y‖` for `‖X‖ ≤ 1/128`, as
`Ψ(X, -X) = 0`. -/
theorem norm_psi_le_norm_add {X Y : Mat} (hX : ‖X‖ ≤ 1 / 128) (hY : ‖Y‖ ≤ 1 / 32) :
    ‖psi X Y‖ ≤ 3 * ‖X + Y‖ := by
  have h := psi_lipschitz (X := X) (Y := -X) (X' := X) (Y' := Y) (by linarith)
    (by rw [norm_neg]; linarith) (by linarith) hY
  rw [NearCancellationR.psi_neg_self, sub_self, norm_zero, mul_zero, zero_add, sub_zero, sub_zero,
    sub_neg_eq_add, add_comm Y X] at h
  have h1 := norm_le_insert' (psi X Y) (X + Y)
  have h2 := mul_le_mul_of_nonneg_right hX (norm_nonneg (X + Y))
  linarith

/-- **The second bound of `eq:twist-function`**, the difference of the values `Ψ(X, Y)` at two pairs
in terms of the sums `δ = X + Y`. -/
theorem norm_psi_sub_psi_le {X Y X' Y' : Mat} (hX : ‖X‖ ≤ 1 / 48) (hY : ‖Y‖ ≤ 1 / 48)
    (hX' : ‖X'‖ ≤ 1 / 48) (hY' : ‖Y'‖ ≤ 1 / 48) :
    ‖psi X' Y' - psi X Y‖ ≤ 288 * max ‖X + Y‖ ‖X' + Y'‖ *
      (‖X' - X‖ + ‖X' + Y' - (X + Y)‖) + 6 * ‖X' + Y' - (X + Y)‖ := by
  have h := NearDataPsi.psi_second_diff_of_le (w₁ := (X, -X)) (w₂ := (X, Y)) (w₃ := (X', -X'))
    (w₄ := (X', Y')) (by simpa [Prod.norm_def] using hX) (max_le hX hY)
    (by simpa [Prod.norm_def] using hX') (max_le hX' hY')
  have e1 : (X, Y) - (X, -X) = ((0 : Mat), X + Y) := by ext1 <;> simp [add_comm]
  have e2 : (X', Y') - (X', -X') = ((0 : Mat), X' + Y') := by ext1 <;> simp [add_comm]
  have e3 : (X', Y') - (X, Y) - (X', -X') + (X, -X) = ((0 : Mat), X' + Y' - (X + Y)) := by
    ext1 <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] <;> abel
  have n0 (Z : Mat) : ‖((0 : Mat), Z)‖ = ‖Z‖ := by simp [Prod.norm_def]
  rw [e3, e1, e2, n0, n0, n0] at h
  simp only [NearDataPsi.psiP, NearCancellationR.psi_neg_self, sub_zero, add_zero] at h
  refine h.trans ?_
  gcongr
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le (le_add_of_nonneg_right (norm_nonneg _)) ?_
  refine (norm_sub_le (X' + Y' - (X + Y)) (X' - X)).trans_eq' ?_ |>.trans_eq (add_comm _ _)
  congr 1
  abel

/-- `‖e^{iY} - 1‖ ≤ ‖Y‖ + ‖Y‖²` for a matrix with `‖Y‖ ≤ 1/32`; for a self-adjoint matrix the bound
is `‖Y‖` (`norm_expU_I_smul_sub_one_le`). -/
theorem norm_expU_I_smul_sub_one_le_of_le {Y : Mat} (hY : ‖Y‖ ≤ 1 / 32) :
    ‖((expU (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ ‖Y‖ + ‖Y‖ ^ 2 := by
  have h1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • Y)
  have h2 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ‖Y‖)
    (by rw [abs_of_nonneg (norm_nonneg _)]; linarith))
  rw [norm_I_smul] at h1
  rw [expU_val]
  linarith [h2.2]

/-- `‖(e^{iY})⁻¹‖ ≤ 1 + ‖Y‖ + ‖Y‖²` for `‖Y‖ ≤ 1/32`; for `-Y` it is the bound of `e^{iY}`. -/
theorem norm_expU_I_smul_inv_le {Y : Mat} (hY : ‖Y‖ ≤ 1 / 32) :
    ‖(((expU (Complex.I • Y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ ≤ 1 + (‖Y‖ + ‖Y‖ ^ 2) := by
  have h := norm_expU_I_smul_sub_one_le_of_le (Y := -Y) (by rwa [norm_neg])
  rw [norm_neg, smul_neg, ← expU_inv] at h
  have := norm_le_insert' (((expU (Complex.I • Y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) 1
  linarith [norm_one_mat_le (N := N)]

/-- **The adjoint action of `e^{iY}` is close to the identity**: `‖Ad_{e^{iY}} Z - Z‖ ≤ 3 ‖Y‖ ‖Z‖`
for a matrix `Y` with `‖Y‖ ≤ 1/32` (Core, the proof of `lem:membership-twist`; for a self-adjoint
matrix the constant is `2`, `norm_Ad_expU_sub_le`; upstream's `norm_Ad_exp_sub_le` has `6`). -/
theorem norm_Ad_expU_sub_le_three {Y : Mat} (hY : ‖Y‖ ≤ 1 / 32) (Z : Mat) :
    ‖Ad (expU (Complex.I • Y)) Z - Z‖ ≤ 3 * ‖Y‖ * ‖Z‖ := by
  have h1 := norm_expU_I_smul_sub_one_le_of_le hY
  have h2 := norm_expU_I_smul_inv_le hY
  have hy := norm_nonneg Y
  calc _ ≤ 2 * (‖Y‖ + ‖Y‖ ^ 2) * ‖Z‖ * (1 + (‖Y‖ + ‖Y‖ ^ 2)) :=
        (norm_Ad_sub_le (expU (Complex.I • Y)) Z).trans (by gcongr)
    _ = 2 * ((1 + ‖Y‖) * (1 + (‖Y‖ + ‖Y‖ ^ 2))) * (‖Y‖ * ‖Z‖) := by ring
    _ ≤ 2 * (3 / 2) * (‖Y‖ * ‖Z‖) := by gcongr; nlinarith
    _ = 3 * ‖Y‖ * ‖Z‖ := by ring

/-- `‖Ad_{e^{iY}} Z‖ ≤ (1 + 3 ‖Y‖) ‖Z‖` for `‖Y‖ ≤ 1/32`; the Core has `e^{2‖Y‖}`. -/
theorem norm_Ad_expU_le {Y : Mat} (hY : ‖Y‖ ≤ 1 / 32) (Z : Mat) :
    ‖Ad (expU (Complex.I • Y)) Z‖ ≤ (1 + 3 * ‖Y‖) * ‖Z‖ := by
  linarith [norm_le_insert' (Ad (expU (Complex.I • Y)) Z) Z, norm_Ad_expU_sub_le_three hY Z]

/-- `|Ad_{e^{iY}} Z| ≤ (1 + 6 ‖Y‖) |Z|` for the Hilbert–Schmidt norm and `‖Y‖ ≤ 1/32`. -/
theorem hs_Ad_expU_le {Y : Mat} (hY : ‖Y‖ ≤ 1 / 32) (Z : Mat) :
    hs (Ad (expU (Complex.I • Y)) Z) ≤ (1 + 6 * ‖Y‖) * hs Z := by
  have h := hs_add_le (Ad (expU (Complex.I • Y)) Z - Z) Z
  rw [sub_add_cancel] at h
  linarith [hs_Ad_exp_sub_le hY Z]

/-- **`Ad_{e^{iX}}` commutes with a transport up to the difference of `X`** (Core, the proof of
`lem:membership-twist`(ii)): `‖Ad_{e^{iX}} Ad_W Z - Ad_W Ad_{e^{iY}} Z‖ ≤ 8 ‖Ad_W Y - X‖ ‖Z‖`. -/
theorem norm_Ad_expU_comm_le [NeZero N] {G : GaugeGroup N} {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : W ∈ G.carrier) {X Y : Mat} (hX : ‖X‖ ≤ 1 / 32) (hY : ‖Y‖ ≤ 1 / 32) (Z : Mat) :
    ‖Ad (expU (Complex.I • X)) (Ad W Z) - Ad W (Ad (expU (Complex.I • Y)) Z)‖ ≤
      8 * ‖Ad W Y - X‖ * ‖Z‖ := by
  have e : Ad W (Ad (expU (Complex.I • Y)) Z) = Ad (expU (Complex.I • Ad W Y)) (Ad W Z) := by
    rw [← Ad_smul, ← expU_conj]
    simp only [← Ad_mul]
    congr 1
    group
  have h := norm_Ad_exp_sub_Ad_exp_le hX (X' := Ad W Y) (by rwa [G.opNorm_Ad hW]) (Ad W Z)
  rwa [G.opNorm_Ad hW, ← e, norm_sub_rev] at h

section Twist

variable {q m : ℝ} {X P Y X' P' Y' : Matrix (Fin N) (Fin N) ℂ}

/-- `δ = X - Ad_{e^{iY}} P` is of the first order `q`, if `P - X` and `Y` are. -/
theorem norm_sub_Ad_expU_le (hq : q ≤ 1) (hX : ‖X‖ ≤ m) (hP : ‖P - X‖ ≤ q * m)
    (hY : ‖Y‖ ≤ q / 32) : ‖X + -Ad (expU (Complex.I • Y)) P‖ ≤ 5 / 4 * q * m := by
  have hm := (norm_nonneg X).trans hX
  have hq0 : 0 ≤ q := by linarith [norm_nonneg Y]
  have hP2 : ‖P‖ ≤ 2 * m := by nlinarith [norm_le_insert' P X]
  have h := norm_Ad_expU_sub_le_three (hY.trans (by linarith)) P
  rw [show X + -Ad (expU (Complex.I • Y)) P =
    -(P - X) - (Ad (expU (Complex.I • Y)) P - P) by abel]
  calc _ ≤ q * m + 3 * (q / 32) * (2 * m) :=
        (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hP (h.trans (by gcongr)))
    _ ≤ 5 / 4 * q * m := by nlinarith [mul_nonneg hq0 hm]

/-- `‖Ad_{e^{iY}} P‖ ≤ 1/48` in the situation of `norm_sub_Ad_expU_le`. -/
theorem norm_Ad_expU_le_of_le (hq : q ≤ 1) (hm : m ≤ 1 / 128) (hX : ‖X‖ ≤ m)
    (hP : ‖P - X‖ ≤ q * m) (hY : ‖Y‖ ≤ q / 32) : ‖Ad (expU (Complex.I • Y)) P‖ ≤ 1 / 48 := by
  have h := norm_sub_Ad_expU_le hq hX hP hY
  have hm0 := (norm_nonneg X).trans hX
  have h1 := norm_le_insert' (Ad (expU (Complex.I • Y)) P) X
  rw [show Ad (expU (Complex.I • Y)) P - X = -(X + -Ad (expU (Complex.I • Y)) P) by abel,
    norm_neg] at h1
  nlinarith

/-- **The size of the field of a twist at a bond**, in the unit of the lattice:
`‖Ψ(X, -Ad_{e^{iY}} P)‖ ≤ 4 q m`, with `X = λ(x)`, `P = Ad_{U(b)} λ(x')` and `Y = a₀ A'(b)`. -/
theorem norm_psi_twist_le (hq : q ≤ 1) (hm : m ≤ 1 / 128) (hX : ‖X‖ ≤ m) (hP : ‖P - X‖ ≤ q * m)
    (hY : ‖Y‖ ≤ q / 32) : ‖psi X (-Ad (expU (Complex.I • Y)) P)‖ ≤ 4 * (q * m) := by
  have h := norm_psi_le_norm_add (hX.trans hm)
    (by rw [norm_neg]; exact (norm_Ad_expU_le_of_le hq hm hX hP hY).trans (by norm_num))
  linarith [norm_sub_Ad_expU_le hq hX hP hY, (norm_nonneg _).trans hP]

/-- **The difference of the fields of a twist at two neighbouring bonds**, in the unit of the
lattice, is at most `17 q² m`: the primed matrices are those of the translated bond, transported to
the first one. -/
theorem norm_psi_twist_sub_le (hq : q ≤ 1) (hm : m ≤ 1 / 128) (hX : ‖X‖ ≤ m) (hX' : ‖X'‖ ≤ m)
    (hXX : ‖X' - X‖ ≤ q * m) (hP : ‖P - X‖ ≤ q * m) (hP' : ‖P' - X'‖ ≤ q * m)
    (hPP : ‖P' - X' - (P - X)‖ ≤ q ^ 2 * m) (hY : ‖Y‖ ≤ q / 32) (hY' : ‖Y'‖ ≤ q / 32)
    (hYY : ‖Y' - Y‖ ≤ q ^ 2 / 64) :
    ‖psi X' (-Ad (expU (Complex.I • Y')) P') - psi X (-Ad (expU (Complex.I • Y)) P)‖ ≤
      17 * (q ^ 2 * m) := by
  have hm0 := (norm_nonneg X).trans hX
  have hq0 : 0 ≤ q := by linarith [norm_nonneg Y]
  have hqq : q ^ 2 ≤ q := by nlinarith
  have hP2 : ‖P'‖ ≤ 2 * m := by nlinarith [norm_le_insert' P' X']
  have hPd : ‖P' - P‖ ≤ 2 * (q * m) := by
    rw [show P' - P = (X' - X) + (P' - X' - (P - X)) by abel]
    nlinarith [norm_add_le (X' - X) (P' - X' - (P - X))]
  have hδ := norm_sub_Ad_expU_le hq hX hP hY
  have hδ' := norm_sub_Ad_expU_le hq hX' hP' hY'
  have hdiff : ‖X' + -Ad (expU (Complex.I • Y')) P' - (X + -Ad (expU (Complex.I • Y)) P)‖ ≤
      3 / 2 * (q ^ 2 * m) := by
    have h1 := norm_Ad_exp_sub_Ad_exp_le (hY.trans (by linarith)) (hY'.trans (by linarith)) P'
    have h2 := norm_Ad_expU_sub_le_three (hY.trans (by linarith)) (P' - P)
    rw [show X' + -Ad (expU (Complex.I • Y')) P' - (X + -Ad (expU (Complex.I • Y)) P) =
      -(P' - X' - (P - X)) - (Ad (expU (Complex.I • Y')) P' - Ad (expU (Complex.I • Y)) P') -
        (Ad (expU (Complex.I • Y)) (P' - P) - (P' - P)) by rw [Ad_sub]; abel]
    calc _ ≤ q ^ 2 * m + 8 * (q ^ 2 / 64) * (2 * m) + 3 * (q / 32) * (2 * (q * m)) := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (by rwa [norm_neg]) (h1.trans (by gcongr)))) (h2.trans (by gcongr)))
      _ ≤ 3 / 2 * (q ^ 2 * m) := by nlinarith [mul_nonneg (sq_nonneg q) hm0]
  refine (norm_psi_sub_psi_le (by linarith)
    (by rw [norm_neg]; exact norm_Ad_expU_le_of_le hq hm hX hP hY) (by linarith)
    (by rw [norm_neg]; exact norm_Ad_expU_le_of_le hq hm hX' hP' hY')).trans ?_
  calc _ ≤ 288 * (5 / 4 * q * m) * (q * m + 3 / 2 * (q ^ 2 * m)) + 6 * (3 / 2 * (q ^ 2 * m)) := by
        gcongr
        exact max_le hδ hδ'
    _ ≤ 288 * (5 / 4 * q * m) * (5 / 2 * (q * m)) + 6 * (3 / 2 * (q ^ 2 * m)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_right hqq hm0]
    _ = (900 * m + 9) * (q ^ 2 * m) := by ring
    _ ≤ 17 * (q ^ 2 * m) := by gcongr; linarith

end Twist

end CoreLean
