module

public import CoreLean.RetainedUnitBondMaps

@[expose] public section

/-!
# `lem:unit-average-bond`(iii): the fixed point `D̃`

BALABAN_CORE.tex (`caba3218c234`), under the hypothesis `BondHyp`. With `ι z = δ_c(Lq_c)⁻¹z` (`iotaC`), the equation
`z = C̃(B - ιz)(c)` has exactly one solution `D̃(B)(c)` with `‖z‖ ≤ a₇` for `‖B‖_c ≤ a₇` (`Dt_spec`), with
`‖D̃(B)(c)‖ ≤ C_ul‖B‖_c²`; `D̃` is holomorphic on `‖B‖_c < a₇` (`Dt_analyticOn`), and its part of the second order is
`C̃^{(2)}` (`Dt_secondPart`). The solution is selected by `WalkLocal.retainedDivergenceSelectedFixed`, whose
analyticity theorem gives the holomorphy (the core takes the uniform limit of the iterates).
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

variable {n : ℕ} [NeZero n] {h : ℕ}

/-- `ι z = δ_c(Lq_c)⁻¹z`, the form with the value `(Lq_c)⁻¹z` at `b₀(c)`. -/
def iotaC (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →L[ℂ] Form1 N n :=
  (deltaB (bZero y μ h)).comp (Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h))

/-- **`D̃(B)(c)`**: the solution `z` of `z = C̃(B - δ_c(Lq_c)⁻¹z)(c)` with `‖z‖ ≤ a`, where it is unique. -/
def Dt (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (a : ℝ) (B : Form1 N n) : Mat :=
  WalkLocal.retainedDivergenceSelectedFixed (fun q : Form1 N n × Mat => Ct V (q.1 - iotaC V y μ h q.2) y μ h) a B

variable {G : GaugeGroup N} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N n} (H : BondHyp G h rM y μ V u A)
include H

lemma restrictC_iotaC (z : Mat) : restrictC y h μ (iotaC V y μ h z) = iotaC V y μ h z :=
  restrictC_deltaB_bZero H.hn y μ _

lemma norm_iotaC [NeZero N] (hrM : 0 < rM) (z : Mat) : ‖iotaC V y μ h z‖ ≤ 2 * Lr h ^ 3 * ‖z‖ := by
  rw [iotaC, ContinuousLinearMap.comp_apply, norm_deltaB]
  exact (ContinuousLinearMap.le_opNorm (Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h)) z).trans
    (mul_le_mul_of_nonneg_right (q_unit H hrM).2 (norm_nonneg _))

lemma Tmap_restrictC (X : Form1 N n) : Tmap y μ h u (restrictC y h μ X) = Tmap y μ h u X := by
  funext ν z
  simp only [Tmap_apply]
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb, restrictC_of_bond hb, AdF, AdF, restrictC_of_bond hb]
  · rw [restrictC_of_not_bond hb, restrictC_of_not_bond hb]

lemma Ct_restrictC (hrM : 0 < rM) (X : Form1 N n) : Ct V X y μ h = Ct V (restrictC y h μ X) y μ h := by
  rw [Ct_eq_gt H hrM, Ct_eq_gt H hrM, Tmap_restrictC H]

lemma normC_sub_le (X Y : Form1 N n) : normC y h μ (X - Y) ≤ normC y h μ X + normC y h μ Y := by
  rw [normC_sub]; exact norm_sub_le _ _

lemma normC_iotaC [NeZero N] (hrM : 0 < rM) (z : Mat) : normC y h μ (iotaC V y μ h z) ≤ 2 * Lr h ^ 3 * ‖z‖ :=
  (normC_le_norm y μ _).trans (norm_iotaC H hrM z)

/-- The arguments of `C̃` in the fixed-point equation: `‖B - ιz‖_c ≤ ‖B‖_c + 2L³a₇ ≤ 3L³a₇ ≤ r₀/4`. -/
lemma arg_small [NeZero N] (hrM : 0 < rM) {B : Form1 N n} (hB : normC y h μ B ≤ a7 h rM) {z : Mat}
    (hz : ‖z‖ ≤ a7 h rM) :
    normC y h μ (B - iotaC V y μ h z) ≤ normC y h μ B + 2 * Lr h ^ 3 * a7 h rM ∧
      normC y h μ B + 2 * Lr h ^ 3 * a7 h rM ≤ 3 * Lr h ^ 3 * a7 h rM ∧ 3 * Lr h ^ 3 * a7 h rM ≤ r0 h rM / 4 := by
  have hL := Lr_ge_one h
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  have hr := r0_pos (h := h) hrM
  have hr1 := r0_le_one h rM
  have ha := a7_pos (h := h) hrM
  refine ⟨(normC_sub_le H _ _).trans (add_le_add le_rfl ((normC_iotaC H hrM z).trans
    (mul_le_mul_of_nonneg_left hz (by positivity)))), by nlinarith, ?_⟩
  have e : 3 * Lr h ^ 3 * a7 h rM = r0 h rM ^ 2 / (64 * Lr h ^ 3) := by unfold a7; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hr1 hr.le]

/-- **(iii), existence, uniqueness, and the bound**. -/
lemma fixed_exists [NeZero N] (hrM : 0 < rM) (B : Form1 N n) (hB : normC y h μ B ≤ a7 h rM) :
    (∃! z : Mat, ‖z‖ ≤ a7 h rM ∧ Ct V (B - iotaC V y μ h z) y μ h = z) ∧
      ∀ z : Mat, ‖z‖ ≤ a7 h rM → Ct V (B - iotaC V y μ h z) y μ h = z → ‖z‖ ≤ Cul h rM * normC y h μ B ^ 2 := by
  have hr := r0_pos (h := h) hrM
  have hL := Lr_ge_one h
  -- the abstract fixed point with `𝒞 = C̃(·)(c)` on the forms in the supremum norm
  have hCa : AnalyticOnNhd ℂ (fun X => Ct V X y μ h) (ball 0 (r0 h rM)) := fun X hX =>
    Ct_analyticOn H hrM X (by
      rw [mem_ball, dist_zero_right] at hX; exact (normC_le_norm y μ X).trans_lt hX)
  have hCb : ∀ X ∈ ball (0 : Form1 N n) (r0 h rM), ‖Ct V X y μ h‖ ≤ 2 := fun X hX => by
    rw [Ct_eq_gt H hrM]
    refine gt_bound H hrM _ ?_
    rw [mem_ball, dist_zero_right, norm_Tmap H] at *
    exact (normC_le_norm y μ X).trans_lt hX
  have hC0 : Ct V 0 y μ h = 0 := by rw [Ct_eq_gt H hrM, map_zero, gt_zero H]
  have hCD : HasFDerivAt (fun X => Ct V X y μ h) (0 : Form1 N n →L[ℂ] Mat) 0 := by
    rw [Ct_fun_eq H hrM]
    have hT : HasFDerivAt (Tmap y μ h u) (Tmap y μ h u) (0 : Form1 N n) := (Tmap y μ h u).hasFDerivAt
    have hg : HasFDerivAt (gt y μ h A) (0 : Form1 N n →L[ℂ] Mat) (Tmap y μ h u 0) := by
      rw [map_zero]; exact gt_hasFDerivAt H hrM
    simpa using hg.comp (0 : Form1 N n) hT
  have hι : ∀ z, ‖(iotaC V y μ h).restrictScalars ℝ z‖ ≤ 2 * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * ‖z‖ := fun z =>
    norm_iotaC H hrM z
  have hrB : ‖restrictC y h μ B‖ ≤ r0 h rM ^ 2 / (192 * ((2 * h + 1 : ℕ) : ℝ) ^ 6) := hB
  obtain ⟨z, ⟨hz, hfix⟩, huniq, hbd⟩ := UnitAverageBond.unit_fixed_point_analytic (Lr_ge_one h) hr
    (r0_le_one h rM) ((iotaC V y μ h).restrictScalars ℝ) hι (fun X => Ct V X y μ h) hCa.differentiableOn hCb hC0 hCD _ hrB
  have hred : ∀ z, Ct V (restrictC y h μ B - iotaC V y μ h z) y μ h = Ct V (B - iotaC V y μ h z) y μ h := fun z => by
    rw [Ct_restrictC H hrM (B - iotaC V y μ h z)]
    congr 1
    have e : restrictC y h μ (B - iotaC V y μ h z) = restrictCL y h μ (B - iotaC V y μ h z) := rfl
    rw [e, map_sub, restrictCL_apply, restrictCL_apply, restrictC_iotaC H]
  simp only [ContinuousLinearMap.coe_restrictScalars', hred] at hfix huniq
  refine ⟨⟨z, ⟨hz, hfix⟩, fun z' hz' => huniq z' hz'⟩, fun z' hz' hfix' => ?_⟩
  have := huniq z' ⟨hz', hfix'⟩
  subst this
  exact hbd.trans (le_of_eq (by
    show 16 * normC y h μ B ^ 2 / r0 h rM ^ 2 = Cul h rM * normC y h μ B ^ 2
    rw [Cul]; ring))

/-- `D̃(B)(c)` is the solution for `‖B‖_c ≤ a₇`. -/
lemma Dt_spec [NeZero N] (hrM : 0 < rM) (B : Form1 N n) (hB : normC y h μ B ≤ a7 h rM) :
    ‖Dt V y μ h (a7 h rM) B‖ ≤ a7 h rM ∧
      Ct V (B - iotaC V y μ h (Dt V y μ h (a7 h rM) B)) y μ h = Dt V y μ h (a7 h rM) B := by
  obtain ⟨hex, -⟩ := fixed_exists H hrM B hB
  unfold Dt WalkLocal.retainedDivergenceSelectedFixed
  rw [dif_pos hex]
  exact Classical.choose_spec hex.exists

lemma Dt_bound [NeZero N] (hrM : 0 < rM) (B : Form1 N n) (hB : normC y h μ B ≤ a7 h rM) :
    ‖Dt V y μ h (a7 h rM) B‖ ≤ Cul h rM * normC y h μ B ^ 2 :=
  (fixed_exists H hrM B hB).2 _ (Dt_spec H hrM B hB).1 (Dt_spec H hrM B hB).2

lemma a7_le_r0 (hrM : 0 < rM) : a7 h rM ≤ r0 h rM / 4 := by
  have hL := Lr_ge_one h
  have hL6 : 1 ≤ Lr h ^ 6 := one_le_pow₀ hL
  have hr := r0_pos (h := h) hrM
  have hr1 := r0_le_one h rM
  unfold a7
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hr1 hr.le]

/-- **(iii), holomorphy in `B`**: `D̃(·)(c)` is holomorphic on `‖B‖_c < a₇`. -/
lemma Dt_analyticOn [NeZero N] (hrM : 0 < rM) :
    AnalyticOnNhd ℂ (Dt V y μ h (a7 h rM)) {B | normC y h μ B < a7 h rM} := fun B hB => by
  have hB' : normC y h μ B < a7 h rM := hB
  have hr := r0_pos (h := h) hrM
  have ha := a7_pos (h := h) hrM
  have hL := Lr_ge_one h
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  set P : Form1 N n × Mat →L[ℂ] Form1 N n :=
    ContinuousLinearMap.fst ℂ _ _ - (iotaC V y μ h).comp (ContinuousLinearMap.snd ℂ _ _)
  have hP : ∀ q : Form1 N n × Mat, P q = q.1 - iotaC V y μ h q.2 := fun q => rfl
  refine (WalkLocal.retainedDivergence_selected_fixed_analytic
    (fun q : Form1 N n × Mat => Ct V (q.1 - iotaC V y μ h q.2) y μ h) (p := B) ha ?_ ?_ ?_).1
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB'.le hx
    have hc := Ct_analyticOn H hrM (B - iotaC V y μ h x)
      (show normC y h μ (B - iotaC V y μ h x) < r0 h rM by linarith)
    exact hc.comp (x := (B, x)) (P.analyticAt (B, x))
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB'.le hx
    have hs : normC y h μ (B - iotaC V y μ h x) < 3 * Lr h ^ 3 * a7 h rM := by nlinarith
    have hs0 : 0 ≤ normC y h μ (B - iotaC V y μ h x) := norm_nonneg _
    refine (Ct_bound H hrM _ (by linarith)).trans_lt ?_
    have e : 4 * (3 * Lr h ^ 3 * a7 h rM) ^ 2 / r0 h rM ^ 2 = 3 / 16 * a7 h rM := by
      unfold a7; field_simp; ring
    calc 4 * normC y h μ (B - iotaC V y μ h x) ^ 2 / r0 h rM ^ 2 < 4 * (3 * Lr h ^ 3 * a7 h rM) ^ 2 / r0 h rM ^ 2 := by
          gcongr
      _ < a7 h rM := by rw [e]; linarith
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB'.le hx
    have hd : HasFDerivAt (fun z => Ct V (B - iotaC V y μ h z) y μ h)
        ((fderiv ℂ (fun X => Ct V X y μ h) (B - iotaC V y μ h x)).comp (-iotaC V y μ h)) x := by
      have hCd := (Ct_analyticOn H hrM (B - iotaC V y μ h x)
        (show normC y h μ (B - iotaC V y μ h x) < r0 h rM by linarith)).differentiableAt.hasFDerivAt
      have hin : HasFDerivAt (fun z => B - iotaC V y μ h z) (-iotaC V y μ h) x := by
        simpa using ((iotaC V y μ h).hasFDerivAt (x := x)).const_sub B
      exact hCd.comp x hin
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply]
    refine (Ct_deriv_bound H hrM _ (by linarith) _).trans ?_
    have hw : normC y h μ (-iotaC V y μ h w) ≤ 2 * Lr h ^ 3 * ‖w‖ := by
      rw [show -iotaC V y μ h w = (-1 : ℂ) • iotaC V y μ h w by simp, normC_smul]; simpa using normC_iotaC H hrM w
    have e : 16 * (3 * Lr h ^ 3 * a7 h rM) * (2 * Lr h ^ 3 * ‖w‖) / r0 h rM ^ 2 = 1 / 2 * ‖w‖ := by
      unfold a7; field_simp; ring
    have hp3 : 0 ≤ 3 * Lr h ^ 3 * a7 h rM := mul_nonneg (by positivity) ha.le
    have hn1 : 0 ≤ normC y h μ (B - iotaC V y μ h x) := norm_nonneg _
    have hn2 : 0 ≤ normC y h μ (-iotaC V y μ h w) := norm_nonneg _
    calc 16 * normC y h μ (B - iotaC V y μ h x) * normC y h μ (-iotaC V y μ h w) / r0 h rM ^ 2
        ≤ 16 * (3 * Lr h ^ 3 * a7 h rM) * (2 * Lr h ^ 3 * ‖w‖) / r0 h rM ^ 2 := by
          gcongr; linarith
      _ = 1 / 2 * ‖w‖ := e

/-- **(iii), the part of the second order of `D̃` is `C̃^{(2)}`**. -/
lemma Dt_secondPart [NeZero N] (hrM : 0 < rM) (B : Form1 N n) :
    secondPart (Dt V y μ h (a7 h rM)) B = Ct2 V B y μ h := by
  have ha := a7_pos (h := h) hrM
  have hr := r0_pos (h := h) hrM
  have har := a7_le_r0 H hrM
  have hL := Lr_ge_one h
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  have hDa : AnalyticOnNhd ℂ (Dt V y μ h (a7 h rM)) (ball 0 (a7 h rM)) := fun X hX =>
    Dt_analyticOn H hrM X (by rw [mem_ball, dist_zero_right] at hX; exact (normC_le_norm y μ X).trans_lt hX)
  have hCa : AnalyticOnNhd ℂ (fun X => Ct V X y μ h) (ball 0 (a7 h rM)) := fun X hX =>
    Ct_analyticOn H hrM X (by rw [mem_ball, dist_zero_right] at hX
                              show normC y h μ X < r0 h rM
                              exact (normC_le_norm y μ X).trans_lt (by linarith))
  have hsub := secondPart_sub ha hDa hCa B
  have hcub : secondPart (fun X => Dt V y μ h (a7 h rM) X - Ct V X y μ h) B = 0 := by
    refine secondPart_eq_zero_of_cubic ha (fun X hX => (hDa X hX).sub (hCa X hX))
      (K := 64 * Lr h ^ 3 * Cul h rM / r0 h rM ^ 2) (fun X hX => ?_) B
    rw [mem_ball, dist_zero_right] at hX
    have hnX : normC y h μ X ≤ a7 h rM := (normC_le_norm y μ X).trans hX.le
    obtain ⟨hD1, hD2⟩ := Dt_spec H hrM X hnX
    have hDb := Dt_bound H hrM X hnX
    set D := Dt V y μ h (a7 h rM) X
    obtain ⟨h1, h2, h3⟩ := arg_small H hrM hnX hD1
    have hCul := Cul_a7 (h := h) hrM
    have hCul0 : 0 ≤ Cul h rM := by unfold Cul; positivity
    have hnX0 : 0 ≤ normC y h μ X := norm_nonneg _
    have hι : normC y h μ (iotaC V y μ h D) ≤ 2 * Lr h ^ 3 * (Cul h rM * normC y h μ X ^ 2) :=
      (normC_iotaC H hrM D).trans (mul_le_mul_of_nonneg_left hDb (by positivity))
    have hsmall : 2 * Lr h ^ 3 * Cul h rM * normC y h μ X ≤ 1 := by
      have : 2 * Lr h ^ 3 * Cul h rM * normC y h μ X ≤ 2 * Lr h ^ 3 * Cul h rM * a7 h rM :=
        mul_le_mul_of_nonneg_left hnX (by positivity)
      have h4 : 12 * Lr h ^ 3 * Cul h rM * a7 h rM ≤ 1 := by
        rw [hCul]; exact inv_le_one_of_one_le₀ hL3
      nlinarith
    have hmax : max (normC y h μ (X - iotaC V y μ h D)) (normC y h μ X) ≤ 2 * normC y h μ X := by
      refine max_le ((normC_sub_le H _ _).trans ?_) (by linarith)
      nlinarith
    have hlip := Ct_lipschitz H hrM (X - iotaC V y μ h D) X (by linarith) (hnX.trans har)
    rw [hD2, show X - iotaC V y μ h D - X = (-1 : ℂ) • iotaC V y μ h D by simp, normC_smul] at hlip
    simp only [norm_neg, norm_one, one_mul] at hlip
    calc ‖D - Ct V X y μ h‖ ≤ 16 / r0 h rM ^ 2 * max (normC y h μ (X - iotaC V y μ h D)) (normC y h μ X) *
          normC y h μ (iotaC V y μ h D) := hlip
      _ ≤ 16 / r0 h rM ^ 2 * (2 * normC y h μ X) * (2 * Lr h ^ 3 * (Cul h rM * normC y h μ X ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmax (div_nonneg (by norm_num) (sq_nonneg _))) hι
            (norm_nonneg _) (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (by linarith))
      _ = 64 * Lr h ^ 3 * Cul h rM / r0 h rM ^ 2 * normC y h μ X ^ 3 := by ring
      _ ≤ 64 * Lr h ^ 3 * Cul h rM / r0 h rM ^ 2 * ‖X‖ ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnX0 (normC_le_norm y μ X) 3)
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hCul0) (sq_nonneg _))
  rw [hcub] at hsub
  rw [Ct2]
  exact sub_eq_zero.1 hsub.symm

end RetainedUnit
end CoreLean

end
