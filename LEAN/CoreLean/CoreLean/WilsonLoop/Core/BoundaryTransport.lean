module

public import CoreLean.RelativeAverageReduce
public import CoreLean.RelativeAverageCov
public import CoreLean.LP5a
public import CoreLean.WilsonLoop.Core.AverageCovariance
public import CoreLean.WilsonLoop.Core.BoundaryField

/-!
# The boundary field along a move, at a bond

`lem:boundary-transport` (Core, `BALABAN_CORE.tex`). At a bond `b` of `𝖲_i` let `m = M^{i-1}(𝐔)(b)` and
`m' = M^{i-1}(e^{ia₀𝐇}𝐔)(b)`, and let `u_±` be the values of the admissible transformation `u_𝐇` at the ends of `b`. The
transported boundary field is `𝒯(h) = (1/i) log(m' u₊⁻¹ m⁻¹ e^{ih} u₋)`, `eq:boundary-transport`.

* `boundaryTransport_one`: `𝒯 = h` without a move.
* `norm_boundaryTransport_sub_le`: `‖𝒯(h) - h‖ ≤ 48ρ` if `m'm⁻¹`, `m u₊⁻¹ m⁻¹`, and `u₋` have a distance of at most `ρ`
  from the identity (part (i)); the logarithm is Lipschitz there, and no product of exponentials is needed.
* `analyticAt_boundaryTransport`: the holomorphy (part (i)).
* `boundaryTransport_conj`: the covariance (part (ii)).
* `boundaryValue_eq_Ad_boundaryTransport`: the boundary field of the moved and transformed configuration (part (iii)).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
open NormedSpace RelativeAverage LatticePaths

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transported boundary field** `𝒯(h) = (1/i) log(m' u₊⁻¹ m⁻¹ e^{ih} u₋)` at a bond (`eq:boundary-transport`). -/
def boundaryTransport (m' m um up : GLN) (h : Mat) : Mat :=
  (-Complex.I) • LogM ((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat)

theorem neg_I_smul_I_smul (h : Mat) : (-Complex.I) • (Complex.I • h) = h := by
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem norm_I_smul' (h : Mat) : ‖Complex.I • h‖ = ‖h‖ := by rw [norm_smul, Complex.norm_I, one_mul]

/-- `(1/i) log e^{ih} = h` for `‖h‖ < log 2`. -/
theorem neg_I_smul_LogM_expU {h : Mat} (hh : ‖h‖ < Real.log 2) :
    (-Complex.I) • LogM ((expU (Complex.I • h) : GLN) : Mat) = h := by
  rw [show ((expU (Complex.I • h) : GLN) : Mat) = exp (Complex.I • h) from rfl, LogM_exp (by rwa [norm_I_smul']),
    neg_I_smul_I_smul]

/-- Without a move the boundary field does not change. -/
theorem boundaryTransport_one (m : GLN) {h : Mat} (hh : ‖h‖ < Real.log 2) : boundaryTransport m m 1 1 h = h := by
  unfold boundaryTransport
  rw [_root_.inv_one, mul_one, mul_one, mul_inv_cancel, one_mul]
  exact neg_I_smul_LogM_expU hh

/-- The factors before and after `e^{ih}` change it by at most `4ρ`. -/
theorem norm_prod_sub_exp_le {W W' E Z : Mat} {ρ : ℝ} (hρ : ρ ≤ 1 / 32) (hW : ‖W - 1‖ ≤ ρ) (hW' : ‖W' - 1‖ ≤ ρ)
    (hZ : ‖Z - 1‖ ≤ ρ) (hE : ‖E‖ ≤ 9 / 8) (h1 : ‖(1 : Mat)‖ ≤ 1) : ‖W * W' * E * Z - E‖ ≤ 4 * ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hW
  have hW1 : ‖W‖ ≤ 1 + ρ := by
    calc ‖W‖ = ‖(W - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hW, h1])
  have hW1' : ‖W'‖ ≤ 1 + ρ := by
    calc ‖W'‖ = ‖(W' - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hW', h1])
  have e : W * W' * E * Z - E = W * W' * E * (Z - 1) + W * (W' - 1) * E + (W - 1) * E := by noncomm_ring
  have h2 : ‖W * W' * E * (Z - 1)‖ ≤ (1 + ρ) * (1 + ρ) * (9 / 8) * ρ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hW1 hW1' (norm_nonneg _) (by positivity))) hE (norm_nonneg _) (by positivity))) hZ (norm_nonneg _)
        (by positivity))
  have h3 : ‖W * (W' - 1) * E‖ ≤ (1 + ρ) * ρ * (9 / 8) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hW1 hW' (norm_nonneg _) (by positivity)))
      hE (norm_nonneg _) (by positivity))
  have h4 : ‖(W - 1) * E‖ ≤ ρ * (9 / 8) := (norm_mul_le _ _).trans (mul_le_mul hW hE (norm_nonneg _) hρ0)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h2 h3)) h4).trans ?_)
  have h5 : ρ * ρ ≤ 1 / 32 * ρ := mul_le_mul_of_nonneg_right hρ hρ0
  have h6 : ρ * ρ * ρ ≤ 1 / 32 * ρ := by
    have h7 := mul_le_mul_of_nonneg_right h5 hρ0
    have h8 : 1 / 32 * ρ * ρ ≤ 1 / 32 * ρ := by
      have := mul_le_mul_of_nonneg_left (hρ.trans (by norm_num : (1 / 32 : ℝ) ≤ 1)) (by positivity : 0 ≤ 1 / 32 * ρ)
      linarith only [this]
    exact h7.trans h8
  linarith only [h5, h6, hρ0]

/-- `‖e^{ih}‖ ≤ 9/8` and `‖e^{ih} - 1‖ ≤ 1/8` for `‖h‖ ≤ 1/16`. -/
theorem norm_expU_I_smul_le [NeZero N] {h : Mat} (hh : ‖h‖ ≤ 1 / 16) :
    ‖((expU (Complex.I • h) : GLN) : Mat)‖ ≤ 9 / 8 ∧ ‖((expU (Complex.I • h) : GLN) : Mat) - 1‖ ≤ 1 / 8 := by
  have h1 : ‖(1 : Mat)‖ ≤ 1 := norm_one.le
  have h2 : ‖((expU (Complex.I • h) : GLN) : Mat) - 1‖ ≤ 1 / 8 := by
    refine (RetainedSmallField.norm_exp_sub_one_le_two (x := Complex.I • h) (by rw [norm_I_smul']; linarith only [hh])).trans ?_
    rw [norm_I_smul']; linarith only [hh]
  refine ⟨?_, h2⟩
  calc ‖((expU (Complex.I • h) : GLN) : Mat)‖ = ‖(((expU (Complex.I • h) : GLN) : Mat) - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ 9 / 8 := (norm_add_le _ _).trans (by linarith only [h2, h1])

/-- **`lem:boundary-transport`(i)**, the bound `eq:boundary-transport-bound`. -/
theorem norm_boundaryTransport_sub_le [NeZero N] {m' m um up : GLN} {h : Mat} {ρ : ℝ} (hρ : ρ ≤ 1 / 32)
    (hm : ‖((m' * m⁻¹ : GLN) : Mat) - 1‖ ≤ ρ) (hup : ‖((m * up⁻¹ * m⁻¹ : GLN) : Mat) - 1‖ ≤ ρ)
    (hum : ‖(um : Mat) - 1‖ ≤ ρ) (hh : ‖h‖ ≤ 1 / 16) :
    ‖((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) - 1‖ ≤ 1 / 4 ∧
      ‖boundaryTransport m' m um up h - h‖ ≤ 48 * ρ := by
  obtain ⟨hE, hE1⟩ := norm_expU_I_smul_le hh
  have e : ((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) =
      ((m' * m⁻¹ : GLN) : Mat) * ((m * up⁻¹ * m⁻¹ : GLN) : Mat) * ((expU (Complex.I • h) : GLN) : Mat) * (um : Mat) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have h2 := norm_prod_sub_exp_le hρ hm hup hum hE norm_one.le
  rw [← e] at h2
  have h3 : ‖((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) - 1‖ ≤ 1 / 4 := by
    have h4 := norm_sub_le_norm_sub_add_norm_sub ((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat)
      ((expU (Complex.I • h) : GLN) : Mat) 1
    linarith only [h2, h4, hE1, hρ]
  refine ⟨h3, ?_⟩
  have h5 := LogM_lip (h3.trans (by norm_num)) (hE1.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2))
  have hlog : ‖h‖ < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [hh, this]
  have e2 : boundaryTransport m' m um up h - h = (-Complex.I) •
      (LogM ((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) - LogM ((expU (Complex.I • h) : GLN) : Mat)) := by
    rw [smul_sub, neg_I_smul_LogM_expU hlog]; rfl
  rw [e2, norm_smul, norm_neg, Complex.norm_I, one_mul]
  linarith only [h5, h2]

/-- **`lem:boundary-transport`(i)**, the holomorphy: `𝒯` is holomorphic along holomorphic families of its arguments. -/
theorem analyticAt_boundaryTransport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m' m um up : E → GLN}
    {h : E → Mat} {e₀ : E} (hm' : AnalyticAt ℂ (fun e => (m' e : Mat)) e₀)
    (hm : AnalyticAt ℂ (fun e => (((m e)⁻¹ : GLN) : Mat)) e₀) (hum : AnalyticAt ℂ (fun e => (um e : Mat)) e₀)
    (hup : AnalyticAt ℂ (fun e => (((up e)⁻¹ : GLN) : Mat)) e₀) (hh : AnalyticAt ℂ h e₀)
    (hnear : ‖((m' e₀ * (up e₀)⁻¹ * (m e₀)⁻¹ * expU (Complex.I • h e₀) * um e₀ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun e => boundaryTransport (m' e) (m e) (um e) (up e) (h e)) e₀ := by
  have h1 : AnalyticAt ℂ (fun e => ((expU (Complex.I • h e) : GLN) : Mat)) e₀ :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (Complex.I • h e₀)).comp_of_eq (hh.const_smul (c := Complex.I)) rfl
  have h2 : AnalyticAt ℂ (fun e => ((m' e * (up e)⁻¹ * (m e)⁻¹ * expU (Complex.I • h e) * um e : GLN) : Mat)) e₀ := by
    simp only [Units.val_mul]
    exact (((hm'.mul hup).mul hm).mul h1).mul hum
  have h4 : AnalyticAt ℂ (LogM (N := N))
      ((m' e₀ * (up e₀)⁻¹ * (m e₀)⁻¹ * expU (Complex.I • h e₀) * um e₀ : GLN) : Mat) := analyticOnNhd_LogM _ hnear
  have h3 := AnalyticAt.comp_of_eq (g := LogM (N := N)) h4 h2 rfl
  exact h3.const_smul (c := -Complex.I)

/-- **`lem:boundary-transport`(ii)**, the covariance under a gauge transformation with the values `v_±` at the ends. -/
theorem boundaryTransport_conj (m' m um up vm vp : GLN) (h : Mat) :
    boundaryTransport (vm * m' * vp⁻¹) (vm * m * vp⁻¹) (vm * um * vm⁻¹) (vp * up * vp⁻¹) (Ad vm h) =
      Ad vm (boundaryTransport m' m um up h) := by
  have h1 : expU (Complex.I • Ad vm h) = vm * expU (Complex.I • h) * vm⁻¹ := by
    rw [← Ad_smul, expU_Ad]
  have e : vm * m' * vp⁻¹ * (vp * up * vp⁻¹)⁻¹ * (vm * m * vp⁻¹)⁻¹ * expU (Complex.I • Ad vm h) * (vm * um * vm⁻¹) =
      vm * (m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um) * vm⁻¹ := by
    rw [h1]; group
  unfold boundaryTransport
  rw [e]
  have h2 := Average.logU_conj vm (m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um)
  unfold Average.logU at h2
  rw [h2]
  exact (Ad_smul _ _ _).symm

/-- **`lem:boundary-transport`(iii)**: if the transports of the step are trivial for the configurations `U` and
`U' = (e^{ia₀𝐇}U)^w` and their localised fields coincide, `𝔳`, the boundary field of `U'` is `Ad_{w₋}𝒯(𝐇(U))`. Here `m` and `m'`
are the averages of `U` and `e^{ia₀𝐇}U` at the bond. -/
theorem boundaryValue_eq_Ad_boundaryTransport (m' m wm wp 𝔳 : GLN) (hm : ‖((m * 𝔳⁻¹ : GLN) : Mat) - 1‖ < 1) :
    boundaryValue 1 1 (wm * m' * wp⁻¹) 𝔳 = Ad wm (boundaryTransport m' m wm wp (boundaryValue 1 1 m 𝔳)) := by
  have h1 : boundaryValue 1 1 m 𝔳 = (-Complex.I) • LogM ((m * 𝔳⁻¹ : GLN) : Mat) := by
    rw [boundaryValue_one_one]; rfl
  have h2 : expU (Complex.I • boundaryValue 1 1 m 𝔳) = m * 𝔳⁻¹ := by
    refine Units.ext ?_
    rw [h1, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact exp_LogM hm
  unfold boundaryTransport
  rw [h2]
  have e : wm * m' * wp⁻¹ * 𝔳⁻¹ = wm * (m' * wp⁻¹ * m⁻¹ * (m * 𝔳⁻¹) * wm) * wm⁻¹ := by group
  have h3 := Average.logU_conj wm (m' * wp⁻¹ * m⁻¹ * (m * 𝔳⁻¹) * wm)
  rw [boundaryValue_one_one, e, h3]
  unfold Average.logU
  exact (Ad_smul _ _ _).symm

end CoreLean.WilsonLoop

end
