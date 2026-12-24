module

public import CoreLean.RetainedUnitBondAnalysis
public import CoreLean.RetainedSecondPart

@[expose] public section

/-!
# `lem:unit-average-bond`(i), (ii): the map `q_c` and the remainder

BALABAN_CORE.tex (`caba3218c234`), under the hypothesis `BondHyp` of the lemma.

* `Ec`, `Ec_norm`, `LQ_formula`, `qc_formula`: `Lq_c = L⁻³(I + E_c)Ad_{u(z_c)}`, `q_c = L⁻⁴(I + E_c)Ad_{u(z_c)}` with
  `‖E_c‖ ≤ 1/32`; `q_unit`: `Lq_c` is invertible with an inverse of norm at most `2L³`.
* `gt`: the function `g(X) = G(A₀, X) - D_BG(A₀, 0)X`; `Ct_eq_gt`: `C̃(B)(c) = g(TB)`; `Ct_bound`, `Ct_lipschitz`
  (`eq:unit-remainder`), `Ct2_bound`.
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n}

/-- **`E_c`**: `L³(D_BG(A₀, 0) - D_BG(0, 0))` on the forms supported on `b₀(c)`. -/
def Ec (y : Site n) (μ : Fin 4) (h : ℕ) (A : Form1 N n) : Mat →L[ℂ] Mat :=
  ((Lr h ^ 3 : ℝ) : ℂ) • ((fderiv ℂ (fun X => Gfun y μ h (restrictC y h μ A) X) 0 -
    fderiv ℂ (fun X => Gfun y μ h 0 X) 0).comp (deltaB (bZero y μ h)))

section Hyp

variable (H : BondHyp G h rM y μ V u A)
include H

lemma Ec_norm (hrM : 0 < rM) : ‖Ec y μ h A‖ ≤ 1 / 32 := by
  have hr := r0_pos (h := h) hrM
  have hL := Lr_pos h
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun W => ?_
  simp only [Ec, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul]
  have h1 := slice_deriv_diff y μ hrM (norm_A0_lt H hrM) (deltaB (bZero y μ h) W)
  rw [norm_deltaB, norm_A0 H] at h1
  have h2 : ‖((Lr h ^ 3 : ℝ) : ℂ)‖ = Lr h ^ 3 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2]
  calc Lr h ^ 3 * ‖_‖ ≤ Lr h ^ 3 * (normC y h μ A * ‖W‖ / r0 h rM ^ 2) := by gcongr
    _ ≤ Lr h ^ 3 * (r0 h rM ^ 2 / (32 * Lr h ^ 3) * ‖W‖ / r0 h rM ^ 2) := by
        gcongr; exact H.A_small
    _ = 1 / 32 * ‖W‖ := by field_simp

/-- **`Lq_c = L⁻³(I + E_c)Ad_{u(z_c)}`**. -/
lemma LQ_formula (hrM : 0 < rM) :
    ((2 * h + 1 : ℕ) : ℂ) • qc V y μ h =
      (((Lr h ^ 3)⁻¹ : ℝ) : ℂ) • ((1 + Ec y μ h A) * AdL (u (zc y μ h))) := by
  have hn := H.hn
  have hL := Lr_pos h
  ext1 Z
  have hT : Tmap y μ h u (deltaB (bZero y μ h) Z) = deltaB (bZero y μ h) (Ad (u (zc y μ h)) Z) := by
    rw [Tmap_apply, AdF_deltaB, restrictC_deltaB_bZero hn]
  have h0f : (fun X => Gfun y μ h 0 X) = fun X => unitLog (oneC (N := N)) X y μ h :=
    funext fun X => Gfun_zero_left y μ X
  have h0 : fderiv ℂ (fun X => Gfun y μ h 0 X) 0 = fderiv ℂ (fun X => unitLog (oneC (N := N)) X y μ h) 0 := by
    rw [h0f]
  have hid : fderiv ℂ (fun X => Gfun y μ h (restrictC y h μ A) X) 0 (deltaB (bZero y μ h) (Ad (u (zc y μ h)) Z)) =
      (((Lr h ^ 3)⁻¹ : ℝ) : ℂ) • (Ad (u (zc y μ h)) Z + Ec y μ h A (Ad (u (zc y μ h)) Z)) := by
    have e1 : fderiv ℂ (fun X => Gfun y μ h 0 X) 0 (deltaB (bZero y μ h) (Ad (u (zc y μ h)) Z)) =
        (((Lr h ^ 3)⁻¹ : ℝ) : ℂ) • Ad (u (zc y μ h)) Z := by
      rw [h0, fderiv_unitLog_oneC_deltaB hn]
      congr 1; push_cast; rfl
    simp only [Ec, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      smul_add, smul_smul]
    rw [← e1]
    have hc : ((Lr h ^ 3)⁻¹ : ℝ) * (Lr h ^ 3 : ℝ) = 1 := by field_simp
    rw [show (((Lr h ^ 3)⁻¹ : ℝ) : ℂ) * ((Lr h ^ 3 : ℝ) : ℂ) = 1 by exact_mod_cast hc, one_smul]
    abel
  simp only [ContinuousLinearMap.smul_apply, qc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, AdL_apply]
  rw [← ContinuousLinearMap.smul_apply, LQt_eq H, fderiv_unitLog_eq H hrM, ContinuousLinearMap.comp_apply, hT, hid]

/-- **`q_c = L⁻⁴(I + E_c)Ad_{u(z_c)}`**. -/
lemma qc_formula (hrM : 0 < rM) :
    qc V y μ h = (((Lr h ^ 4)⁻¹ : ℝ) : ℂ) • ((1 + Ec y μ h A) * AdL (u (zc y μ h))) := by
  have hL := Lr_pos h
  have hL' : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e := LQ_formula H hrM
  have e2 : qc V y μ h = ((2 * h + 1 : ℕ) : ℂ)⁻¹ • (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) := by
    rw [smul_smul, inv_mul_cancel₀ hL', one_smul]
  rw [e2, e, smul_smul]
  congr 1
  have : ((2 * h + 1 : ℕ) : ℂ) = ((Lr h : ℝ) : ℂ) := by simp [Lr]
  rw [this]
  push_cast
  field_simp

/-- **`Lq_c` is invertible and `‖(Lq_c)⁻¹‖ ≤ 2L³`**. -/
lemma q_unit [NeZero N] (hrM : 0 < rM) :
    IsUnit (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) ∧
      ‖Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h)‖ ≤ 2 * Lr h ^ 3 := by
  have hL := Lr_pos h
  have hzc : u (zc y μ h) ∈ G.carrier := H.u_G _ (Or.inl (zc_Bm H.hn y μ))
  obtain ⟨Vinv, hV1, hV2, hVn⟩ := UnitAverageQ.inverse_bound (R := Mat →L[ℂ] Mat) ((Ec_norm H hrM).trans
    (by norm_num))
  set Ad := AdL (u (zc y μ h))
  set Adinv := AdL (u (zc y μ h))⁻¹
  have hA1 : Ad * Adinv = 1 := by
    ext1 X; simp only [Ad, Adinv, ContinuousLinearMap.mul_apply, AdL_apply, ← Ad_mul, mul_inv_cancel, Ad_one,
      ContinuousLinearMap.one_apply]
  have hA2 : Adinv * Ad = 1 := by
    ext1 X; simp only [Ad, Adinv, ContinuousLinearMap.mul_apply, AdL_apply, ← Ad_mul, inv_mul_cancel, Ad_one,
      ContinuousLinearMap.one_apply]
  have hAn : ‖Adinv‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => by
    simp only [Adinv, AdL_apply, GaugeGroup.opNorm_Ad (G.carrier.inv_mem hzc), one_mul, le_refl]
  set c : ℂ := (((Lr h ^ 3)⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp only [c]; exact_mod_cast (inv_ne_zero (by positivity))
  set W := c⁻¹ • (Adinv * Vinv)
  have key1 : ((1 + Ec y μ h A) * Ad) * (Adinv * Vinv) = 1 := by
    rw [mul_assoc, ← mul_assoc Ad, hA1, one_mul, hV1]
  have key2 : (Adinv * Vinv) * ((1 + Ec y μ h A) * Ad) = 1 := by
    rw [mul_assoc, ← mul_assoc Vinv, hV2, one_mul, hA2]
  have hW1 : (c • ((1 + Ec y μ h A) * Ad)) * W = 1 := by
    ext1 X
    have hX := congrArg (fun T : Mat →L[ℂ] Mat => T X) key1
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at hX
    simp only [W, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, one_smul, ContinuousLinearMap.one_apply, hX]
  have hW2 : W * (c • ((1 + Ec y μ h A) * Ad)) = 1 := by
    ext1 X
    have hX := congrArg (fun T : Mat →L[ℂ] Mat => T X) key2
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at hX
    simp only [W, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, one_smul, ContinuousLinearMap.one_apply, hX]
  have hU : IsUnit (c • ((1 + Ec y μ h A) * Ad)) := ⟨⟨_, W, hW1, hW2⟩, rfl⟩
  rw [LQ_formula H hrM]
  refine ⟨hU, ?_⟩
  have hinv : Ring.inverse (c • ((1 + Ec y μ h A) * Ad)) = W := by
    rw [show c • ((1 + Ec y μ h A) * Ad) = ((⟨_, W, hW1, hW2⟩ : (Mat →L[ℂ] Mat)ˣ) : Mat →L[ℂ] Mat) from rfl,
      Ring.inverse_unit]; rfl
  rw [hinv]
  have hcn : ‖c⁻¹‖ = Lr h ^ 3 := by
    simp only [c, ← Complex.ofReal_inv, inv_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤
      Lr h ^ 3)]
  calc ‖W‖ = Lr h ^ 3 * ‖Adinv * Vinv‖ := by rw [norm_smul, hcn]
    _ ≤ Lr h ^ 3 * (1 * (4 / 3)) := by
        gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hAn hVn (norm_nonneg _) zero_le_one)
    _ ≤ 2 * Lr h ^ 3 := by nlinarith [pow_pos hL 3]

end Hyp

/-! ### The remainder -/

/-- The function `g(X) = G(A₀, X) - D_BG(A₀, 0)X` of the proof of (ii). -/
def gt (y : Site n) (μ : Fin 4) (h : ℕ) (A : Form1 N n) (X : Form1 N n) : Mat :=
  Gfun y μ h (restrictC y h μ A) X - fderiv ℂ (fun X' => Gfun y μ h (restrictC y h μ A) X') 0 X

section Hyp2

variable (H : BondHyp G h rM y μ V u A)
include H

lemma gt_analytic (hrM : 0 < rM) : AnalyticOnNhd ℂ (gt y μ h A) (ball 0 (r0 h rM)) := fun X hX =>
  (slice_analytic y μ (norm_A0_lt H hrM).le X hX).sub (ContinuousLinearMap.analyticAt _ _)

lemma gt_bound (hrM : 0 < rM) : ∀ X ∈ ball (0 : Form1 N n) (r0 h rM), ‖gt y μ h A X‖ ≤ 2 := fun X hX => by
  have h1 := slice_bound y μ (norm_A0_lt H hrM).le X hX
  have h2 := slice_deriv_bound y μ hrM (norm_A0_lt H hrM).le X
  rw [mem_ball, dist_zero_right] at hX
  have hr := r0_pos (h := h) hrM
  have h3 : 1 / 2 * ‖X‖ / r0 h rM ≤ 1 / 2 := by rw [div_le_iff₀ hr]; nlinarith
  exact (norm_sub_le _ _).trans (by linarith)

lemma gt_zero : gt y μ h A 0 = 0 := by simp [gt, Gfun_zero_right]

lemma gt_hasFDerivAt (hrM : 0 < rM) : HasFDerivAt (gt y μ h A) (0 : Form1 N n →L[ℂ] Mat) 0 := by
  have h1 := slice_hasFDerivAt y μ hrM (norm_A0_lt H hrM).le
  have h2 := (fderiv ℂ (fun X' => Gfun y μ h (restrictC y h μ A) X') 0).hasFDerivAt (x := (0 : Form1 N n))
  have := h1.sub h2
  rwa [sub_self] at this

/-- **`C̃(B)(c) = g(TB)`**. -/
lemma Ct_eq_gt (hrM : 0 < rM) (B : Form1 N n) : Ct V B y μ h = gt y μ h A (Tmap y μ h u B) := by
  rw [Ct, ← ContinuousLinearMap.smul_apply, LQt_eq H, fderiv_unitLog_eq H hrM, ContinuousLinearMap.comp_apply,
    unitLog_eq_T H]
  rfl

lemma Ct_fun_eq (hrM : 0 < rM) : (fun B => Ct V B y μ h) = gt y μ h A ∘ Tmap y μ h u := by
  funext B; exact Ct_eq_gt H hrM B

/-- **`eq:unit-remainder`, the first bound**: `‖C̃(B)(c)‖ ≤ 4‖B‖_c²/r₀²` for `‖B‖_c < r₀`. -/
lemma Ct_bound (hrM : 0 < rM) (B : Form1 N n) (hB : normC y h μ B < r0 h rM) :
    ‖Ct V B y μ h‖ ≤ 4 * normC y h μ B ^ 2 / r0 h rM ^ 2 := by
  rw [Ct_eq_gt H hrM, ← norm_Tmap H B]
  exact UnitRemainder.remainder_square (r0_pos hrM) (gt_analytic H hrM).differentiableOn (gt_bound H hrM) (gt_zero H)
    (gt_hasFDerivAt H hrM) (by rw [mem_ball, dist_zero_right, norm_Tmap H]; exact hB)

/-- **`eq:unit-remainder`, the second bound**. -/
lemma Ct_lipschitz (hrM : 0 < rM) (B B' : Form1 N n) (hB : normC y h μ B ≤ r0 h rM / 4)
    (hB' : normC y h μ B' ≤ r0 h rM / 4) :
    ‖Ct V B y μ h - Ct V B' y μ h‖ ≤
      16 / r0 h rM ^ 2 * max (normC y h μ B) (normC y h μ B') * normC y h μ (B - B') := by
  rw [Ct_eq_gt H hrM, Ct_eq_gt H hrM, ← norm_Tmap H B, ← norm_Tmap H B', ← norm_Tmap H (B - B'), map_sub]
  exact UnitRemainder.remainder_lipschitz (r0_pos hrM) (gt_analytic H hrM).differentiableOn (gt_bound H hrM)
    (gt_hasFDerivAt H hrM).fderiv (by rw [norm_Tmap H]; exact hB) (by rw [norm_Tmap H]; exact hB')

/-- The derivative of `C̃(·)(c)`: `‖D_BC̃(B)Y‖ ≤ 16‖B‖_c‖Y‖_c/r₀²` for `‖B‖_c ≤ r₀/4`. -/
lemma Ct_deriv_bound (hrM : 0 < rM) (B : Form1 N n) (hB : normC y h μ B ≤ r0 h rM / 4) (Y : Form1 N n) :
    ‖fderiv ℂ (fun B' => Ct V B' y μ h) B Y‖ ≤ 16 * normC y h μ B * normC y h μ Y / r0 h rM ^ 2 := by
  have hr := r0_pos (h := h) hrM
  rw [Ct_fun_eq H hrM]
  have hTB : Tmap y μ h u B ∈ ball (0 : Form1 N n) (r0 h rM) := by
    rw [mem_ball, dist_zero_right, norm_Tmap H]; linarith
  rw [((gt_analytic H hrM _ hTB).differentiableAt.hasFDerivAt.comp B (Tmap y μ h u).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ← norm_Tmap H B, ← norm_Tmap H Y]
  exact UnitRemainder.deriv_small hr (gt_analytic H hrM) (gt_bound H hrM) (gt_hasFDerivAt H hrM).fderiv
    (by rw [norm_Tmap H]; exact hB) _

/-- `C̃(·)(c)` is holomorphic on `‖B‖_c < r₀`. -/
lemma Ct_analyticOn (hrM : 0 < rM) :
    AnalyticOnNhd ℂ (fun B => Ct V B y μ h) {B | normC y h μ B < r0 h rM} := fun B hB => by
  rw [Ct_fun_eq H hrM]
  exact (gt_analytic H hrM _ (by rw [mem_ball, dist_zero_right, norm_Tmap H]; exact hB)).comp
    ((Tmap y μ h u).analyticAt B)

/-- **The part of the second order**: `‖C̃^{(2)}(B)(c)‖ ≤ 8‖B‖_c²/r₀²` (for every `B`). -/
lemma Ct2_bound (hrM : 0 < rM) (B : Form1 N n) :
    ‖Ct2 V B y μ h‖ ≤ 8 * normC y h μ B ^ 2 / r0 h rM ^ 2 := by
  have hr := r0_pos (h := h) hrM
  rw [Ct2, Ct_fun_eq H hrM, secondPart_comp _ hr (gt_analytic H hrM), ← norm_Tmap H B]
  have := secondPart_bound hr (gt_analytic H hrM) (gt_bound H hrM) (Tmap y μ h u B)
  linarith

end Hyp2

end RetainedUnit
end CoreLean

end
