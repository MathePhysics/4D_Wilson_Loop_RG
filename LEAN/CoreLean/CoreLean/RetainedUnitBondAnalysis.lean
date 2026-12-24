module

public import CoreLean.RetainedUnitBondLocal
public import CoreLean.UnitAverageQ
public import CoreLean.UnitAverageAssembly
public import CoreLean.SchwarzCauchy
public import CoreLean.RetainedDivergenceFixedAnalytic

@[expose] public section

/-!
# `lem:unit-average-bond`(i), (ii): the analysis

BALABAN_CORE.tex (`caba3218c234`). The numbers `r₀ = min{(256L)⁻¹, r_M/4}`, `a₇ = r₀²/(192L⁶)`, `C_ul = 16/r₀²`
(`r0`, `a7`, `Cul`), and, under the hypothesis of the lemma (`BondHyp`): with `A₀` the restriction of `A` to the
bonds of `B¹(c)` and `T B = (B^u)|_{B¹(c)}` (`Tmap`), `F(V; B) = G(A₀, TB)` and `‖TB‖ = ‖B‖_c`
(`unitLog_eq_T`, `norm_Tmap`), so that every statement on `F(V; ·)` in the norm `‖·‖_c` is one on the slice
`G(A₀, ·)` in the supremum norm, a bounded holomorphic function on the ball of radius `r₀`.

* (i): `matrix_bound`, `unitLog_norm_le`, `unitLog_analyticOn`; `q_formula` (`q_c = L⁻⁴(I + E_c)Ad_{u(z_c)}` with
  `‖E_c‖ ≤ 1/32 ≤ 1/4`), `q_unit` (`‖(Lq_c)⁻¹‖ ≤ 2L³`), `LQt_bound`.
* (ii): `gt` (the function `g` of the proof), `Ct_eq_gt`, `Ct_bounds`, `Ct2_bound`.
-/

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The numbers of the lemma -/

/-- `L = 2h + 1` as a real number. -/
abbrev Lr (h : ℕ) : ℝ := ((2 * h + 1 : ℕ) : ℝ)

/-- `r₀ = min{(256L)⁻¹, r_M/4}`. -/
def r0 (h : ℕ) (rM : ℝ) : ℝ := min (1 / (256 * Lr h)) (rM / 4)

/-- `a₇ = r₀²/(192L⁶)`. -/
def a7 (h : ℕ) (rM : ℝ) : ℝ := r0 h rM ^ 2 / (192 * Lr h ^ 6)

/-- `C_ul = 16/r₀²`. -/
def Cul (h : ℕ) (rM : ℝ) : ℝ := 16 / r0 h rM ^ 2

lemma Lr_ge_one (h : ℕ) : 1 ≤ Lr h := by simp only [Lr]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)

lemma Lr_pos (h : ℕ) : 0 < Lr h := zero_lt_one.trans_le (Lr_ge_one h)

lemma r0_pos {h : ℕ} {rM : ℝ} (hrM : 0 < rM) : 0 < r0 h rM :=
  lt_min (by have := Lr_pos h; positivity) (by positivity)

lemma Lr_mul_r0 (h : ℕ) (rM : ℝ) : Lr h * r0 h rM ≤ 1 / 256 := by
  have hL := Lr_pos h
  calc Lr h * r0 h rM ≤ Lr h * (1 / (256 * Lr h)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le
    _ = 1 / 256 := by field_simp

lemma r0_le_one (h : ℕ) (rM : ℝ) : r0 h rM ≤ 1 := by
  have hL := Lr_ge_one h
  refine (min_le_left _ _).trans ?_
  rw [div_le_one (by positivity)]; linarith

lemma a7_pos {h : ℕ} {rM : ℝ} (hrM : 0 < rM) : 0 < a7 h rM := by
  have := r0_pos (h := h) hrM; have := Lr_pos h; unfold a7; positivity

/-- **`12L³C_ul a₇ = L⁻³ ≤ 1`**. -/
lemma Cul_a7 {h : ℕ} {rM : ℝ} (hrM : 0 < rM) : 12 * Lr h ^ 3 * Cul h rM * a7 h rM = (Lr h ^ 3)⁻¹ := by
  have := r0_pos (h := h) hrM; have := Lr_pos h
  unfold Cul a7; field_simp; ring

lemma A_small_le {h : ℕ} {rM : ℝ} (hrM : 0 < rM) : r0 h rM ^ 2 / (32 * Lr h ^ 3) < r0 h rM := by
  have h0 := r0_pos (h := h) hrM; have h1 := r0_le_one h rM; have hL := Lr_ge_one h
  rw [div_lt_iff₀ (by positivity)]
  have : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  nlinarith

/-! ### The slices of `G` -/

section Slices

variable {n : ℕ} [NeZero n] {h : ℕ} {rM : ℝ} (y : Site n) (μ : Fin 4)

lemma pair_small {A' B : Form1 N n} (hA' : ‖A'‖ ≤ r0 h rM) (hB : ‖B‖ ≤ r0 h rM) :
    ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 128 := by
  have := Lr_mul_r0 h rM; have hL := Lr_pos h
  calc Lr h * (‖A'‖ + ‖B‖) ≤ Lr h * (r0 h rM + r0 h rM) := mul_le_mul_of_nonneg_left (add_le_add hA' hB) hL.le
    _ ≤ 1 / 128 := by linarith

lemma slice_analytic {A' : Form1 N n} (hA' : ‖A'‖ ≤ r0 h rM) :
    AnalyticOnNhd ℂ (fun B => Gfun y μ h A' B) (ball 0 (r0 h rM)) := fun B hB => by
  rw [mem_ball, dist_zero_right] at hB
  exact (Gfun_analyticAt y μ (A', B) (pair_small hA' hB.le)).comp (f := fun B : Form1 N n => (A', B))
    (analyticAt_const.prod analyticAt_id)

lemma slice_bound {A' : Form1 N n} (hA' : ‖A'‖ ≤ r0 h rM) :
    ∀ B ∈ ball (0 : Form1 N n) (r0 h rM), ‖Gfun y μ h A' B‖ ≤ 1 / 2 := fun B hB => by
  rw [mem_ball, dist_zero_right] at hB
  exact Gfun_bound y μ A' B (pair_small hA' hB.le)

lemma unitLog_zero (V : Config N n) : unitLog V 0 y μ h = 0 := by
  unfold unitLog
  rw [RelativeAverage.moveC_zero]
  simp [LogM_one]

lemma Gfun_zero_right (A' : Form1 N n) : Gfun y μ h A' 0 = 0 := unitLog_zero y μ _

lemma Gfun_zero_left (B : Form1 N n) : Gfun y μ h 0 B = unitLog (oneC (N := N)) B y μ h := by
  simp only [Gfun, moveC_zero]

lemma slice_hasFDerivAt {A' : Form1 N n} (hrM : 0 < rM) (hA' : ‖A'‖ ≤ r0 h rM) :
    HasFDerivAt (fun B => Gfun y μ h A' B) (fderiv ℂ (fun B => Gfun y μ h A' B) 0) 0 :=
  ((slice_analytic y μ hA') 0 (mem_ball_self (r0_pos hrM))).differentiableAt.hasFDerivAt

/-- `‖D_BG(A', 0)X‖ ≤ ‖X‖/(2r₀)` (Cauchy's estimate on the ball of radius `r₀`). -/
lemma slice_deriv_bound {A' : Form1 N n} (hrM : 0 < rM) (hA' : ‖A'‖ ≤ r0 h rM) (X : Form1 N n) :
    ‖fderiv ℂ (fun B => Gfun y μ h A' B) 0 X‖ ≤ 1 / 2 * ‖X‖ / r0 h rM := by
  have := SchwarzCauchy.cauchy_fderiv (c := 0) (slice_analytic y μ hA').differentiableOn
    (slice_bound y μ hA') (mem_ball_self (r0_pos hrM)) X
  simpa using this

/-- **The linear part depends on the field**: `‖(D_BG(A', 0) - D_BG(0, 0))X‖ ≤ ‖A'‖‖X‖/r₀²` for `‖A'‖ < r₀`
(`lem:holomorphic-estimates`(i) for `G(A', B) - G(0, B)` and Cauchy's estimate). -/
lemma slice_deriv_diff {A' : Form1 N n} (hrM : 0 < rM) (hA' : ‖A'‖ < r0 h rM) (X : Form1 N n) :
    ‖((fderiv ℂ (fun B => Gfun y μ h A' B) 0 - fderiv ℂ (fun B => Gfun y μ h 0 B) 0 :
      Form1 N n →L[ℂ] Mat)) X‖ ≤
      ‖A'‖ * ‖X‖ / r0 h rM ^ 2 := by
  have hr := r0_pos (h := h) hrM
  set r := r0 h rM
  set φ : Form1 N n × Form1 N n → Mat := fun p => Gfun y μ h p.1 p.2 - Gfun y μ h 0 p.2
  have hφd : DifferentiableOn ℂ φ (ball (0 : Form1 N n) r ×ˢ ball (0 : Form1 N n) r) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_ball, dist_zero_right] at ha hb
    have h1 := (Gfun_analyticAt y μ (a, b) (pair_small ha.le hb.le)).differentiableAt
    have h2 := (Gfun_analyticAt y μ ((0 : Form1 N n), b) (pair_small (by simp; exact hr.le) hb.le)).comp
      (x := ((a, b) : Form1 N n × Form1 N n))
      (f := fun p : Form1 N n × Form1 N n => ((0 : Form1 N n), p.2)) (analyticAt_const.prod analyticAt_snd)
    exact (h1.sub h2.differentiableAt).differentiableWithinAt
  have hφb : ∀ x ∈ ball (0 : Form1 N n) r, ∀ b ∈ ball (0 : Form1 N n) r, ‖φ (x, b)‖ ≤ 1 := by
    intro x hx b hb
    rw [mem_ball, dist_zero_right] at hx
    have h1 := slice_bound y μ hx.le b hb
    have h2 := slice_bound y μ (A' := 0) (by simp; exact hr.le) b hb
    exact (norm_sub_le _ _).trans (by linarith)
  have hest := (RelativeAverage.holomorphic_estimates hr hr hφd hφb).1
    (fun x => by simp [φ, Gfun_zero_right]) (fun b => by simp [φ])
  have hA'b : A' ∈ ball (0 : Form1 N n) r := by rw [mem_ball, dist_zero_right]; exact hA'
  -- the slice `ψ = φ(A', ·)`
  have hψd : DifferentiableOn ℂ (fun b => φ (A', b)) (ball 0 r) := fun b hb => by
    exact (hφd (A', b) ⟨hA'b, hb⟩).comp b ((differentiableAt_const A').prodMk differentiableAt_id).differentiableWithinAt
      fun b' hb' => ⟨hA'b, hb'⟩
  have hψb : ∀ b ∈ ball (0 : Form1 N n) r, ‖φ (A', b)‖ ≤ ‖A'‖ / r := fun b hb => by
    have := hest A' hA'b b hb
    rw [mem_ball, dist_zero_right] at hb
    calc ‖φ (A', b)‖ ≤ 1 * ‖A'‖ * ‖b‖ / (r * r) := this
      _ ≤ 1 * ‖A'‖ * r / (r * r) := by gcongr
      _ = ‖A'‖ / r := by field_simp
  have hc := SchwarzCauchy.cauchy_fderiv (c := 0) hψd hψb (mem_ball_self hr) X
  have e : fderiv ℂ (fun b => φ (A', b)) 0 =
      fderiv ℂ (fun B => Gfun y μ h A' B) 0 - fderiv ℂ (fun B => Gfun y μ h 0 B) 0 :=
    fderiv_sub (slice_hasFDerivAt y μ hrM hA'.le).differentiableAt
      (slice_hasFDerivAt y μ hrM (A' := 0) (by simp; exact hr.le)).differentiableAt
  rw [e] at hc
  calc _ ≤ ‖A'‖ / r * ‖X‖ / (r - ‖(0 : Form1 N n) - 0‖) := hc
    _ = ‖A'‖ * ‖X‖ / r ^ 2 := by simp; field_simp

end Slices

/-! ### The hypothesis of the lemma -/

/-- The hypothesis of `lem:unit-average-bond` at the bond `c = (y, y + Le_μ)`: a transformation `u` of the sites of
`B¹(c)` with values in `G` and `u(c₋) = id`, and a form `A` with values in `𝔤^c` and `‖A‖_c ≤ r₀²/(32L³)`, such that
`V^u = e^{iA}` on the bonds of `B¹(c)`. -/
structure BondHyp (G : GaugeGroup N) {n : ℕ} [NeZero n] (h : ℕ) (rM : ℝ) (y : Site n) (μ : Fin 4)
    (V : Config N n) (u : Site n → GLN) (A : Form1 N n) : Prop where
  hn : 4 * h + 2 ≤ n
  u_G : ∀ z, InBc y h μ z → u z ∈ G.carrier
  u0 : u y = 1
  A_lieC : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lieC
  A_small : normC y h μ A ≤ r0 h rM ^ 2 / (32 * Lr h ^ 3)
  gauge : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = expU (Complex.I • A ν z)

section Hyp

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n} (H : BondHyp G h rM y μ V u A)
include H

/-- `T B = (B^u)|_{B¹(c)}`. -/
def Tmap (y : Site n) (μ : Fin 4) (h : ℕ) (u : Site n → GLN) : Form1 N n →L[ℂ] Form1 N n :=
  (restrictCL y h μ).comp (AdFL u)

omit H in
lemma Tmap_apply (B : Form1 N n) : Tmap y μ h u B = restrictC y h μ (AdF u B) := rfl

lemma norm_Tmap (B : Form1 N n) : ‖Tmap y μ h u B‖ = normC y h μ B := by
  rw [Tmap_apply, ← normC, normC_AdF H.u_G]

lemma norm_A0 : ‖restrictC y h μ A‖ = normC y h μ A := rfl

lemma norm_A0_lt (hrM : 0 < rM) : ‖restrictC y h μ A‖ < r0 h rM :=
  H.A_small.trans_lt (A_small_le hrM)

/-- **`F(V; B) = G(A₀, TB)`**. -/
lemma unitLog_eq_T (B : Form1 N n) :
    unitLog V B y μ h = Gfun y μ h (restrictC y h μ A) (Tmap y μ h u B) := by
  rw [unitLog_reduce H.hn H.u0 H.gauge, Gfun_restrict_left H.hn, Gfun_restrict_right H.hn (A' := restrictC y h μ A)]
  rfl

lemma unitLog_fun_eq_T :
    (fun B => unitLog V B y μ h) = (fun X => Gfun y μ h (restrictC y h μ A) X) ∘ Tmap y μ h u := by
  funext B; exact unitLog_eq_T H B

/-- **The matrix under the logarithm** lies within `1/4` of `id` for `‖B‖_c < r₀`. -/
lemma matrix_bound (hrM : 0 < rM) (B : Form1 N n) (hB : normC y h μ B < r0 h rM) :
    ‖((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 4 := by
  rw [quot_reduce H.hn H.u0 H.gauge, avgM_W2_restrict H.hn, avgM_W2_restrict H.hn y μ A 0]
  have e : restrictC y h μ (0 : Form1 N n) = 0 := by funext ν z; by_cases hb : BondBc y h μ ν z <;> simp [restrictC]
  rw [e]
  refine avgM_W2_quot y μ _ _ (pair_small (norm_A0_lt H hrM).le ?_)
  rw [← Tmap_apply, norm_Tmap H]; exact hB.le

lemma unitLog_norm_le (hrM : 0 < rM) (B : Form1 N n) (hB : normC y h μ B < r0 h rM) :
    ‖unitLog V B y μ h‖ ≤ 1 := by
  rw [unitLog_eq_T H]
  refine (slice_bound y μ (norm_A0_lt H hrM).le _ ?_).trans (by norm_num)
  rw [mem_ball, dist_zero_right, norm_Tmap H]; exact hB

lemma unitLog_analyticOn (hrM : 0 < rM) :
    AnalyticOnNhd ℂ (fun B => unitLog V B y μ h) {B | normC y h μ B < r0 h rM} := fun B hB => by
  rw [unitLog_fun_eq_T H]
  refine AnalyticAt.comp (slice_analytic y μ (norm_A0_lt H hrM).le _ ?_) ((Tmap y μ h u).analyticAt B)
  rw [mem_ball, dist_zero_right, norm_Tmap H]; exact hB

/-- `L · Q̃ = D_BF(V; 0)`. -/
lemma LQt_eq : ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h = fderiv ℂ (fun B => unitLog V B y μ h) 0 := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Qt, Qpl, smul_smul, mul_inv_cancel₀ hL, one_smul]; rfl

lemma fderiv_unitLog_eq (hrM : 0 < rM) :
    fderiv ℂ (fun B => unitLog V B y μ h) 0 =
      (fderiv ℂ (fun X => Gfun y μ h (restrictC y h μ A) X) 0).comp (Tmap y μ h u) := by
  rw [unitLog_fun_eq_T H]
  have hd := (slice_hasFDerivAt y μ hrM (norm_A0_lt H hrM).le)
  rw [show (0 : Form1 N n) = Tmap y μ h u 0 from (map_zero _).symm] at hd
  exact (hd.comp 0 (Tmap y μ h u).hasFDerivAt).fderiv.trans (by rw [map_zero])

/-- **`‖L(Q̃B)(c)‖ ≤ ‖B‖_c/r₀`** (with the factor `1/2`). -/
lemma LQt_bound (hrM : 0 < rM) (B : Form1 N n) :
    ‖((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B‖ ≤ normC y h μ B / r0 h rM := by
  rw [← ContinuousLinearMap.smul_apply, LQt_eq H, fderiv_unitLog_eq H hrM, ContinuousLinearMap.comp_apply]
  refine (slice_deriv_bound y μ hrM (norm_A0_lt H hrM).le _).trans ?_
  rw [norm_Tmap H]
  have hr := r0_pos (h := h) hrM
  have h0 : 0 ≤ normC y h μ B := norm_nonneg (restrictC y h μ B)
  rw [div_le_div_iff_of_pos_right hr]
  linarith

end Hyp

end RetainedUnit
end CoreLean

end
