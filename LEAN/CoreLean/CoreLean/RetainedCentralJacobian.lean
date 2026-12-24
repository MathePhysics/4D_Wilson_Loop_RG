module

public import CoreLean.RetainedFluctuationCoordinates

@[expose] public section

/-!
# The central Jacobian of `thm:fluctuation-coordinates`

BALABAN_CORE.tex (`950cc689bbc5`), the proof of `thm:fluctuation-coordinates`, paragraph "The central bond of one
coarse bond". Plan: `SECTION10_PLAN.md`, A4, (F5a)–(F5f).

* (F5a) `central_identity`: with `K = ∂_{b₀(c)} D̃(B)(c)` and `P = ∂_{b₀(c)} C̃(B')(c)`, `B' = B - hD̃(B)`,
  `K = P(I - (Lq_c)⁻¹K)`.
* (F5b) `central_product`: `(Lq_c + P)(I - (Lq_c)⁻¹K) = Lq_c`.
* (F5c) `norm_Kc_le`, `norm_qinv_Kc_le`: Cauchy's estimate, `‖K_cY‖ ≤ 4C_ul a₇‖Y‖`, `‖(Lq_c)⁻¹K_cY‖ ≤ ‖Y‖/3` for
  `‖B‖ ≤ a₇/2` (radius `a₇/4`, inside the open ball of analyticity).
* (F5d) `qinv_mem_lie`, `Lq_mem_lie`, `Kc_mem_lie`, `Pc_mem_lie`, `DD_mem_lie`: in a real setting the maps preserve `𝔤`.
* (F5e) `det_central`, `central_det`: on `𝔤`, `det(I - (Lq_c)⁻¹K_c) > 0`, `det(Lq_c) ≠ 0`, and
  `det(Lq_c + P_c) det(I - (Lq_c)⁻¹K_c) = det(Lq_c)`.
* (F5f) `det_linearising_factor`: `det(I - h ∂D̃/∂B)` on `𝖻' → 𝔤` is `∏_c det(I - (Lq_c)⁻¹K_c)` (Sylvester's identity
  `det_one_sub_comp_comm`, locality `DD_deltaB_ne`, `det_one_sub_pi`).
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ}

/-- `K_c = ∂_{b₀(c)} D̃(B)(c)`, the derivative of `D̃(B)(c)` in the value at the central bond of `c`. -/
def Kc (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) :
    Mat →L[ℂ] Mat :=
  fderiv ℂ (fun Y : Mat => Dset σ (a7 h rM) (B + deltaB (cb h m k j c) Y) c) 0

/-- `P_c = ∂_{b₀(c)} C̃(B')(c)`, the derivative of `C̃(B')(c)` in the value at the central bond of `c`. -/
def Pc (σ : CoordSetting G (r0 h rM) h m k j) (B' : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) :
    Mat →L[ℂ] Mat :=
  fderiv ℂ (fun Z : Mat => σ.Ct (B' + deltaB (cb h m k j c) Z) c) 0

/-- `L q_c`. -/
def Lq (σ : CoordSetting G (r0 h rM) h m k j) (c : Fin 4 × CoarseL h m k j) : Mat →L[ℂ] Mat :=
  ((2 * h + 1 : ℕ) : ℂ) • σ.q c

section Setting

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

/-- `ι_c z = δ_{b₀(c)}(Lq_c)⁻¹z`. -/
lemma iotaC_eq_qinv (c : Fin 4 × CoarseL h m k j) (z : Mat) :
    iotaC σ.Vref (cm h m k j c) c.1 h z = deltaB (cb h m k j c) (σ.qinv c z) := rfl

include hh hm hj

/-- The fixed-point equation of `D̃(B + δY)(c)` written around `B' = B - hD̃(B)`:
`D̃(B + δY)(c) = C̃(B' + δ(Y - (Lq_c)⁻¹(D̃(B + δY)(c) - D̃(B)(c))))(c)`. -/
lemma D_shift_eq [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ ≤ a7 h rM) {Y : Mat} (hY : ‖B + deltaB (cb h m k j c) Y‖ ≤ a7 h rM) :
    Dset σ (a7 h rM) (B + deltaB (cb h m k j c) Y) c =
      σ.Ct (B - σ.hmap (Dset σ (a7 h rM) B) + deltaB (cb h m k j c) (Y - σ.qinv c
        (Dset σ (a7 h rM) (B + deltaB (cb h m k j c) Y) c - Dset σ (a7 h rM) B c))) c := by
  set δ := deltaB (cb h m k j c) (N := N) (n := nn h m k j)
  set F : Mat := Dset σ (a7 h rM) (B + δ Y) c
  set F0 : Mat := Dset σ (a7 h rM) B c
  have h1 := ((coord_linearising_ii σ hh hm hj hrM _ hY).1 c hc).2
  rw [coord_Ct_hmap σ hh hm hj hrM hc] at h1
  have e : B - σ.hmap (Dset σ (a7 h rM) B) + δ (Y - σ.qinv c (F - F0)) =
      (B + δ (Y - σ.qinv c (F - F0))) - σ.hmap (Dset σ (a7 h rM) B) := by abel
  rw [e, coord_Ct_hmap σ hh hm hj hrM hc, iotaC_eq_qinv]
  rw [iotaC_eq_qinv] at h1
  have e2 : B + δ (Y - σ.qinv c (F - F0)) - δ (σ.qinv c (Dset σ (a7 h rM) B c)) =
      B + δ Y - δ (σ.qinv c F) := by
    simp only [map_sub, F0]
    abel
  rw [e2]
  exact h1

/-- `‖B - hD̃(B)‖ ≤ (1 + 2L³)a₇ < r₀` for `‖B‖ ≤ a₇`. -/
lemma normC_Bp_lt [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ ≤ a7 h rM) :
    normC (cm h m k j c) h c.1 (B - σ.hmap (Dset σ (a7 h rM) B)) < r0 h rM := by
  have ha := a7_pos (h := h) hrM
  have hr := r0_pos (h := h) hrM
  have hr1 := r0_le_one h rM
  have hL := Lr_ge_one h
  have hD := (coord_linearising_ii σ hh hm hj hrM B hB).1
  have hhm : ‖σ.hmap (Dset σ (a7 h rM) B)‖ ≤ 2 * Lr h ^ 3 * a7 h rM := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (pi_norm_le_iff_of_nonneg (by positivity)).2
      fun z => ?_
    exact coord_hmap_norm σ hh hm hj hrM ha.le (fun c hc => (hD c hc).1) ν z
  have hn := normC_le_norm (h := h) (cm h m k j c) c.1 (B - σ.hmap (Dset σ (a7 h rM) B))
  have hsum : ‖B - σ.hmap (Dset σ (a7 h rM) B)‖ ≤ a7 h rM + 2 * Lr h ^ 3 * a7 h rM :=
    (norm_sub_le _ _).trans (add_le_add hB hhm)
  refine lt_of_le_of_lt (hn.trans hsum) ?_
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  have hL6 : Lr h ^ 6 = Lr h ^ 3 * Lr h ^ 3 := by ring
  have e : a7 h rM + 2 * Lr h ^ 3 * a7 h rM = r0 h rM ^ 2 * (1 + 2 * Lr h ^ 3) / (192 * Lr h ^ 6) := by
    unfold a7; ring
  rw [e, div_lt_iff₀ (by positivity), hL6]
  have h2 : r0 h rM ^ 2 ≤ r0 h rM := by nlinarith
  have h3 : 1 + 2 * Lr h ^ 3 < 192 * (Lr h ^ 3 * Lr h ^ 3) := by nlinarith
  calc r0 h rM ^ 2 * (1 + 2 * Lr h ^ 3) ≤ r0 h rM * (1 + 2 * Lr h ^ 3) := by gcongr
    _ < r0 h rM * (192 * (Lr h ^ 3 * Lr h ^ 3)) := by gcongr

/-- `Y ↦ D̃(B + δY)(c)` has the derivative `K_c` at `0` for `‖B‖ < a₇`. -/
lemma hasFDerivAt_D [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ < a7 h rM) :
    HasFDerivAt (fun Y : Mat => Dset σ (a7 h rM) (B + deltaB (cb h m k j c) Y) c) (Kc σ B c) 0 := by
  have han := (coord_linearising_ii_props σ hh hm hj hrM).1 c
  have hB' : B + deltaB (cb h m k j c) (0 : Mat) ∈ {B : Form1 N (nn h m k j) | ‖B‖ < a7 h rM} := by
    simpa using hB
  have h1 := (han _ hB').differentiableAt
  have h2 : DifferentiableAt ℂ (fun Y : Mat => B + deltaB (cb h m k j c) Y) 0 :=
    (differentiableAt_const _).add (deltaB (cb h m k j c)).differentiableAt
  exact (h1.comp (0 : Mat) h2).hasFDerivAt

/-- `Z ↦ C̃(B' + δZ)(c)` has the derivative `P_c` at `0` for `B' = B - hD̃(B)`, `‖B‖ ≤ a₇`. -/
lemma hasFDerivAt_C [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ ≤ a7 h rM) :
    HasFDerivAt (fun Z : Mat => σ.Ct (B - σ.hmap (Dset σ (a7 h rM) B) + deltaB (cb h m k j c) Z) c)
      (Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c) 0 := by
  have H := coordBondHyp σ hh hm hj hc
  have hn := normC_Bp_lt σ hh hm hj hrM hc hB
  have han := Ct_analyticOn H hrM
  have hB' : B - σ.hmap (Dset σ (a7 h rM) B) + deltaB (cb h m k j c) (0 : Mat) ∈
      {X : Form1 N (nn h m k j) | normC (cm h m k j c) h c.1 X < r0 h rM} := by
    simpa using hn
  have h1 := (han _ hB').differentiableAt
  have h2 : DifferentiableAt ℂ (fun Z : Mat => B - σ.hmap (Dset σ (a7 h rM) B) + deltaB (cb h m k j c) Z) 0 :=
    (differentiableAt_const _).add (deltaB (cb h m k j c)).differentiableAt
  exact (h1.comp (0 : Mat) h2).hasFDerivAt

omit hh hm hj in
/-- Near `Y = 0`, `‖B + δY‖ ≤ a₇`. -/
lemma eventually_small {B : Form1 N (nn h m k j)} (hB : ‖B‖ < a7 h rM) (c : Fin 4 × CoarseL h m k j) :
    ∀ᶠ Y in 𝓝 (0 : Mat), ‖B + deltaB (cb h m k j c) Y‖ ≤ a7 h rM := by
  have hcont : Continuous (fun Y : Mat => ‖B + deltaB (cb h m k j c) Y‖) :=
    (continuous_const.add (deltaB (cb h m k j c)).continuous).norm
  have h0 : ‖B + deltaB (cb h m k j c) (0 : Mat)‖ < a7 h rM := by simpa using hB
  exact (hcont.continuousAt.eventually (gt_mem_nhds h0)).mono fun Y hY => hY.le

/-- `Y ↦ D̃(B + δY)(c)`. -/
def Fd (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) (Y : Mat) :
    Mat :=
  Dset σ (a7 h rM) (B + deltaB (cb h m k j c) Y) c

/-- `Z ↦ C̃(B - hD̃(B) + δZ)(c)`. -/
def Phid (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j)
    (Z : Mat) : Mat :=
  σ.Ct (B - σ.hmap (Dset σ (a7 h rM) B) + deltaB (cb h m k j c) Z) c

/-- `Y ↦ Y - (Lq_c)⁻¹(D̃(B + δY)(c) - D̃(B)(c))`. -/
def gd (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) (Y : Mat) :
    Mat :=
  Y - σ.qinv c (Fd σ B c Y - Fd σ B c 0)

lemma Fd_eq [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ ≤ a7 h rM) {Y : Mat} (hY : ‖B + deltaB (cb h m k j c) Y‖ ≤ a7 h rM) :
    Fd σ B c Y = Phid σ B c (gd σ B c Y) := by
  have e0 : Fd σ B c 0 = Dset σ (a7 h rM) B c := by
    unfold Fd; rw [map_zero, add_zero]
  unfold gd
  rw [e0]
  exact D_shift_eq σ hh hm hj hrM hc hB hY

lemma hasFDerivAt_gd [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ < a7 h rM) : HasFDerivAt (gd σ B c) (1 - (σ.qinv c).comp (Kc σ B c)) 0 := by
  have hK : HasFDerivAt (Fd σ B c) (Kc σ B c) 0 := hasFDerivAt_D σ hh hm hj hrM c hB
  have h1 : HasFDerivAt (fun Y => Fd σ B c Y - Fd σ B c 0) (Kc σ B c) 0 := hK.sub_const _
  have h2 : HasFDerivAt (fun Y => σ.qinv c (Fd σ B c Y - Fd σ B c 0)) ((σ.qinv c).comp (Kc σ B c)) 0 :=
    (σ.qinv c).hasFDerivAt.comp (0 : Mat) h1
  have h3 := (hasFDerivAt_id (𝕜 := ℂ) (0 : Mat)).sub h2
  exact h3

/-- **(F5a)** `K = P(I - (Lq_c)⁻¹K)`, at `‖B‖ < a₇`, `B' = B - hD̃(B)`. -/
theorem central_identity [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ < a7 h rM) :
    Kc σ B c = (Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c).comp (1 - (σ.qinv c).comp (Kc σ B c)) := by
  have hK : HasFDerivAt (Fd σ B c) (Kc σ B c) 0 := hasFDerivAt_D σ hh hm hj hrM c hB
  have hP : HasFDerivAt (Phid σ B c) (Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c) 0 :=
    hasFDerivAt_C σ hh hm hj hrM hc hB.le
  have hgd := hasFDerivAt_gd σ hh hm hj hrM c hB
  have hg0 : gd σ B c 0 = 0 := by unfold gd; rw [sub_self, map_zero, sub_zero]
  rw [← hg0] at hP
  have hPg := hP.comp (0 : Mat) hgd
  have heq : Fd σ B c =ᶠ[𝓝 (0 : Mat)] Phid σ B c ∘ gd σ B c :=
    (eventually_small hB c).mono fun Y hY => Fd_eq σ hh hm hj hrM hc hB.le hY
  exact hK.unique (hPg.congr_of_eventuallyEq heq)

/-- **(F5b)** `(Lq_c + P)(I - (Lq_c)⁻¹K) = Lq_c`. -/
theorem central_product [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ < a7 h rM) :
    (Lq σ c + Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c).comp (1 - (σ.qinv c).comp (Kc σ B c)) = Lq σ c := by
  have hU := (coord_linearising_i σ hh hm hj hrM hc).2.2.1
  have hinv : (Lq σ c).comp (σ.qinv c) = 1 := by
    have := Ring.mul_inverse_cancel _ hU
    exact this
  have hid := central_identity σ hh hm hj hrM hc hB
  ext1 x
  have h1 := congrArg (fun T : Mat →L[ℂ] Mat => T x) hid
  have h2 := congrArg (fun T : Mat →L[ℂ] Mat => T (Kc σ B c x)) hinv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, map_sub] at h1 h2 ⊢
  rw [eq_sub_iff_add_eq] at h1
  rw [h2, h1]
  abel

omit hh hm hj in
lemma norm_deltaB_le (b : Fin 4 × FineL h m k j) (Z : Mat) : ‖deltaB (N := N) b Z‖ ≤ ‖Z‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    fun z => ?_
  rw [deltaB_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

/-- `Y ↦ D̃(B + δY)(c)` is differentiable at the `Y` with `‖B + δY‖ < a₇`. -/
lemma Fd_differentiableAt [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    {Y : Mat} (hY : ‖B + deltaB (cb h m k j c) Y‖ < a7 h rM) : DifferentiableAt ℂ (Fd σ B c) Y := by
  have han := (coord_linearising_ii_props σ hh hm hj hrM).1 c
  have h1 := (han _ (show B + deltaB (cb h m k j c) Y ∈ {B : Form1 N (nn h m k j) | ‖B‖ < a7 h rM} from hY))
    |>.differentiableAt
  have h2 : DifferentiableAt ℂ (fun Y : Mat => B + deltaB (cb h m k j c) Y) Y :=
    (differentiableAt_const _).add (deltaB (cb h m k j c)).differentiableAt
  exact h1.comp Y h2

omit hh hm hj in
lemma norm_line_le {B : Form1 N (nn h m k j)} (c : Fin 4 × CoarseL h m k j) {Y : Mat} {t : ℂ} {a R : ℝ}
    (hB : ‖B‖ ≤ a) (ht : ‖t‖ ≤ R) : ‖B + deltaB (cb h m k j c) (t • Y)‖ ≤ a + R * ‖Y‖ := by
  have h1 : ‖deltaB (N := N) (cb h m k j c) (t • Y)‖ ≤ ‖t‖ * ‖Y‖ :=
    (norm_deltaB_le _ _).trans (norm_smul_le _ _)
  have h2 : ‖t‖ * ‖Y‖ ≤ R * ‖Y‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add hB (h1.trans h2))

/-- The line `t ↦ D̃(B + δ(tY))(c)`. -/
def fline (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j)
    (Y : Mat) (t : ℂ) : Mat :=
  Fd σ B c (t • Y)

lemma fline_diffContOnCl [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ ≤ a7 h rM / 2) (Y : Mat) {R : ℝ} (hR : R * ‖Y‖ ≤ a7 h rM / 4) :
    DiffContOnCl ℂ (fline σ B c Y) (ball 0 R) := by
  have ha := a7_pos (h := h) hrM
  have hdiff : DifferentiableOn ℂ (fline σ B c Y) (closedBall 0 R) := fun t ht => by
    have ht' : ‖t‖ ≤ R := by simpa using ht
    have hs := norm_line_le c (Y := Y) hB ht'
    have h1 := Fd_differentiableAt σ hh hm hj hrM c (Y := t • Y) (by linarith)
    exact (h1.comp t ((differentiableAt_id).smul_const Y)).differentiableWithinAt
  exact hdiff.diffContOnCl_ball subset_rfl

lemma fline_bound [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ ≤ a7 h rM / 2) (Y : Mat) {R : ℝ} (hR : R * ‖Y‖ ≤ a7 h rM / 4) {t : ℂ} (ht : ‖t‖ ≤ R) :
    ‖fline σ B c Y t‖ ≤ Cul h rM * a7 h rM ^ 2 := by
  have ha := a7_pos (h := h) hrM
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have hs := norm_line_le c (Y := Y) hB ht
  have hb := (coord_linearising_ii_props σ hh hm hj hrM).2.2.2.1 _ (by linarith) c
  refine hb.trans ?_
  have h0 : 0 ≤ ‖B + deltaB (cb h m k j c) (t • Y)‖ := norm_nonneg _
  have : ‖B + deltaB (cb h m k j c) (t • Y)‖ ^ 2 ≤ a7 h rM ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left this hCul

lemma fline_hasDerivAt [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ < a7 h rM) (Y : Mat) : HasDerivAt (fline σ B c Y) (Kc σ B c Y) 0 := by
  have hK : HasFDerivAt (Fd σ B c) (Kc σ B c) 0 := hasFDerivAt_D σ hh hm hj hrM c hB
  have h1 : HasDerivAt (fun t : ℂ => t • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const Y
  have h2 : HasFDerivAt (Fd σ B c) (Kc σ B c) ((0 : ℂ) • Y) := by rw [zero_smul]; exact hK
  exact h2.comp_hasDerivAt (0 : ℂ) h1

/-- **(F5c)** Cauchy's estimate: for `‖B‖ ≤ a₇/2`, `‖K_cY‖ ≤ 4C_ul a₇‖Y‖`. -/
theorem norm_Kc_le [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ ≤ a7 h rM / 2) (Y : Mat) : ‖Kc σ B c Y‖ ≤ 4 * Cul h rM * a7 h rM * ‖Y‖ := by
  have ha := a7_pos (h := h) hrM
  by_cases hY0 : Y = 0
  · simp [hY0]
  have hYp : 0 < ‖Y‖ := norm_pos_iff.2 hY0
  have hR0 : 0 < a7 h rM / (4 * ‖Y‖) := by positivity
  have hR : a7 h rM / (4 * ‖Y‖) * ‖Y‖ ≤ a7 h rM / 4 := le_of_eq (by field_simp)
  have hcl := fline_diffContOnCl σ hh hm hj hrM c hB Y hR
  have hbd : ∀ t ∈ sphere (0 : ℂ) (a7 h rM / (4 * ‖Y‖)), ‖fline σ B c Y t‖ ≤ Cul h rM * a7 h rM ^ 2 :=
    fun t ht => fline_bound σ hh hm hj hrM c hB Y hR (by rw [mem_sphere_zero_iff_norm] at ht; exact ht.le)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hcl hbd
  rw [(fline_hasDerivAt σ hh hm hj hrM c (by linarith) Y).deriv] at hc
  refine hc.trans (le_of_eq ?_)
  field_simp

/-- **(F5c)** `‖(Lq_c)⁻¹K_cY‖ ≤ ‖Y‖/3` for `‖B‖ ≤ a₇/2`. -/
theorem norm_qinv_Kc_le [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ ≤ a7 h rM / 2) (Y : Mat) :
    ‖σ.qinv c (Kc σ B c Y)‖ ≤ ‖Y‖ / 3 := by
  have hq := (coord_linearising_i σ hh hm hj hrM hc).2.2.2.1
  have hK := norm_Kc_le σ hh hm hj hrM c hB Y
  have hr := r0_pos (h := h) hrM
  have hL : (3 : ℝ) ≤ Lr h := by
    rw [Lr_eq_real]; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hL3 : 27 ≤ Lr h ^ 3 := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ Lr h ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hY := norm_nonneg Y
  have e : 2 * Lr h ^ 3 * (4 * Cul h rM * a7 h rM) = 2 / (3 * Lr h ^ 3) := by
    unfold Cul a7
    have : Lr h ≠ 0 := (Lr_pos h).ne'
    field_simp
    ring
  calc ‖σ.qinv c (Kc σ B c Y)‖ ≤ ‖σ.qinv c‖ * ‖Kc σ B c Y‖ := (σ.qinv c).le_opNorm _
    _ ≤ 2 * Lr h ^ 3 * (4 * Cul h rM * a7 h rM * ‖Y‖) := by gcongr
    _ = 2 / (3 * Lr h ^ 3) * ‖Y‖ := by rw [← e]; ring
    _ ≤ ‖Y‖ / 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-! ### (F5d) Reality -/

omit hh hm hj in
/-- A derivative at `0` of a map which takes the real points near `0` to the closed set `𝔤` lies in `𝔤`. -/
lemma hasDerivAt_mem_lie (hG : G.LieInput) (hS : IsClosed G.lie) {f : ℂ → Mat} {v : Mat}
    (hf : HasDerivAt f v 0) (hmem : ∀ᶠ t : ℝ in 𝓝 0, f t ∈ G.lie) : v ∈ G.lie := by
  have hr := hasDerivAt_iff_tendsto_slope.1 hf
  have hof : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.2 ht
  refine hS.mem_of_tendsto (hr.comp hof) ?_
  have h0 : f 0 ∈ G.lie := by
    have := hmem.self_of_nhds
    rwa [Complex.ofReal_zero] at this
  filter_upwards [nhdsWithin_le_nhds hmem] with t ht
  have hd : f t - f 0 ∈ G.lie := by
    rw [sub_eq_add_neg]; exact hG.add_mem _ ht _ (G.neg_mem_lie h0)
  have e : (slope f 0 ∘ fun t : ℝ => (t : ℂ)) t = ((t⁻¹ : ℝ) : ℂ) • (f t - f 0) := by
    simp only [Function.comp_apply, slope_def_module, sub_zero, Complex.ofReal_inv]
  rw [e]
  exact G.smul_mem_lie hd _

omit hh hm hj in
lemma eventually_normC_line_lt {y : Site (nn h m k j)} {μ : Fin 4} {B : Form1 N (nn h m k j)} {a : ℝ}
    (hB : normC y h μ B < a) (b : Fin 4 × FineL h m k j) (Y : Mat) :
    ∀ᶠ t : ℝ in 𝓝 0, normC y h μ (B + deltaB b (((t : ℂ)) • Y)) < a := by
  have hcont : Continuous (fun t : ℝ => ‖restrictCL y h μ (B + deltaB b (((t : ℂ)) • Y))‖) :=
    ((restrictCL y h μ).continuous.comp (continuous_const.add ((deltaB b).continuous.comp
      (Complex.continuous_ofReal.smul continuous_const)))).norm
  have h0 : ‖restrictCL y h μ (B + deltaB b ((((0 : ℝ) : ℂ)) • Y))‖ < a := by
    rw [restrictCL_apply]; simpa [normC] using hB
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with t ht
  rw [restrictCL_apply] at ht
  exact ht

omit hh hm hj in
lemma deltaB_mem_lie' {Z : Mat} (hZ : Z ∈ G.lie) (b : Fin 4 × FineL h m k j) :
    ∀ ν z, deltaB (N := N) b Z ν z ∈ G.lie := fun ν z => by
  rw [deltaB_apply]
  split_ifs
  · exact hZ
  · exact G.zero_mem_lie

omit hh hm hj in
/-- Near `t = 0`, `‖B + δ(tY)‖ < a`. -/
lemma eventually_line_lt {B : Form1 N (nn h m k j)} {a : ℝ} (hB : ‖B‖ < a) (b : Fin 4 × FineL h m k j) (Y : Mat) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖B + deltaB b (((t : ℂ)) • Y)‖ < a := by
  have hcont : Continuous (fun t : ℝ => ‖B + deltaB b (((t : ℂ)) • Y)‖) :=
    (continuous_const.add ((deltaB b).continuous.comp (Complex.continuous_ofReal.smul continuous_const))).norm
  have h0 : ‖B + deltaB b (((0 : ℝ) : ℂ) • Y)‖ < a := by simpa using hB
  exact hcont.continuousAt.eventually (gt_mem_nhds h0)


/-- `(Lq_c)⁻¹` maps `𝔤` to itself. -/
lemma qinv_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h))
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) {Z : Mat} (hZ : Z ∈ G.lie) :
    σ.qinv c Z ∈ G.lie :=
  inv_mem_lie (coordBondHyp σ hh hm hj hc) hG hGc hLog hrM hrMG
    (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) hZ

/-- `L q_c` maps `𝔤` to itself. -/
lemma Lq_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h))
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) {Z : Mat} (hZ : Z ∈ G.lie) :
    Lq σ c Z ∈ G.lie := by
  have h1 := coord_linearising_i_real σ hh hm hj hG hGc hreal hLog hrM hrMG hc hZ
  have e : Lq σ c Z = (((2 * h + 1 : ℕ) : ℝ) : ℂ) • σ.q c Z := by
    simp only [Lq, ContinuousLinearMap.smul_apply]; push_cast; rfl
  rw [e]; exact G.smul_mem_lie h1 _

omit hh hm hj in
/-- **`hD` has values in `𝔤`** (Core, `def:unit-average`(ii)) as soon as `(Lq_c)⁻¹ D(c) ∈ 𝔤` at
every coarse bond `c` of the setting, at any radius: `hD` is the sum over `c ∈ c'` of the forms
with the value `(Lq_c)⁻¹ D(c)` at `b₀(c)`. -/
theorem CoordSetting.hmap_mem_lie_of_qinv {r₀ : ℝ} (τ : CoordSetting G r₀ h m k j)
    (hG : G.LieInput) {D : Fin 4 × CoarseL h m k j → Mat}
    (hD : ∀ c ∈ τ.cset, τ.qinv c (D c) ∈ G.lie) : ∀ ν z, τ.hmap D ν z ∈ G.lie := by
  classical
  intro ν z
  have e : τ.hmap D ν z = ∑ c ∈ τ.cset, deltaB (cb h m k j c) (τ.qinv c (D c)) ν z := by
    simp only [CoordSetting.hmap, Finset.sum_apply]
  rw [e]
  exact (lieSub hG).sum_mem fun c hc ↦ deltaB_mem_lie' (hD c hc) _ ν z

/-- `hD` has values in `𝔤` for `D` with values in `𝔤`. -/
lemma hmap_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h))
    {D : Fin 4 × CoarseL h m k j → Mat} (hD : ∀ c ∈ σ.cset, D c ∈ G.lie) :
    ∀ ν z, σ.hmap D ν z ∈ G.lie :=
  σ.hmap_mem_lie_of_qinv hG fun c hc ↦
    qinv_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG hc (hD c hc)

/-- **(F5d)** `K_c` maps `𝔤` to itself, at `B` with values in `𝔤` and `‖B‖ < a₇`. -/
theorem Kc_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h))
    (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hBg : ∀ ν z, B ν z ∈ G.lie) (hB : ‖B‖ < a7 h rM) {Y : Mat} (hY : Y ∈ G.lie) : Kc σ B c Y ∈ G.lie := by
  refine hasDerivAt_mem_lie hG (GaugeGroup.isClosed_lie hGc) (fline_hasDerivAt σ hh hm hj hrM c hB Y) ?_
  filter_upwards [eventually_line_lt hB (cb h m k j c) Y] with t ht
  have hg : ∀ ν z, (B + deltaB (cb h m k j c) (((t : ℂ)) • Y)) ν z ∈ G.lie := fun ν z =>
    hG.add_mem _ (hBg ν z) _ (deltaB_mem_lie' (G.smul_mem_lie hY t) _ ν z)
  exact coord_linearising_ii_real σ hh hm hj hG hGc hreal hLog hrM hrMG hg ht.le c

/-- **(F5d)** `P_c` maps `𝔤` to itself, at `B' = B - hD̃(B)`, `B` with values in `𝔤` and `‖B‖ < a₇`. -/
theorem Pc_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h))
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) {B : Form1 N (nn h m k j)}
    (hBg : ∀ ν z, B ν z ∈ G.lie) (hB : ‖B‖ < a7 h rM) {Y : Mat} (hY : Y ∈ G.lie) :
    Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c Y ∈ G.lie := by
  have H := coordBondHyp σ hh hm hj hc
  set B' := B - σ.hmap (Dset σ (a7 h rM) B) with hB'
  have hP := hasFDerivAt_C σ hh hm hj hrM hc hB.le
  have h1 : HasDerivAt (fun t : ℂ => t • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const Y
  have h2 : HasFDerivAt (Phid σ B c) (Pc σ B' c) ((0 : ℂ) • Y) := by rw [zero_smul]; exact hP
  have hd : HasDerivAt (fun t : ℂ => Phid σ B c (t • Y)) (Pc σ B' c Y) 0 := by
    have := h2.comp_hasDerivAt (0 : ℂ) h1
    exact this
  refine hasDerivAt_mem_lie hG (GaugeGroup.isClosed_lie hGc) hd ?_
  have hD : ∀ c ∈ σ.cset, Dset σ (a7 h rM) B c ∈ G.lie := fun c _ =>
    coord_linearising_ii_real σ hh hm hj hG hGc hreal hLog hrM hrMG hBg hB.le c
  have hB'g : ∀ ν z, B' ν z ∈ G.lie := fun ν z => by
    rw [hB', Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg]
    exact hG.add_mem _ (hBg ν z) _ (G.neg_mem_lie (hmap_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG hD ν z))
  have hn := normC_Bp_lt σ hh hm hj hrM hc hB.le
  filter_upwards [eventually_normC_line_lt hn (cb h m k j c) Y] with t ht
  have hg : ∀ ν z, (B' + deltaB (cb h m k j c) (((t : ℂ)) • Y)) ν z ∈ G.lie := fun ν z =>
    hG.add_mem _ (hB'g ν z) _ (deltaB_mem_lie' (G.smul_mem_lie hY t) _ ν z)
  exact Ct_mem_lie H hG hGc hLog hrM hrMG (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) hg ht


end Setting

/-! ### (F5e) The determinants on `𝔤` -/

section Det

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- The real restriction to `𝔤` of a complex linear map of the matrices which maps `𝔤` to itself. -/
def restrictLie (T : Mat →L[ℂ] Mat) (hT : ∀ Z ∈ G.lie, T Z ∈ G.lie) : lieSub hG →ₗ[ℝ] lieSub hG where
  toFun w := ⟨T w, hT w w.2⟩
  map_add' a b := by ext; simp
  map_smul' c a := by
    ext
    simp only [SetLike.val_smul, RingHom.id_apply]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

@[simp] lemma restrictLie_apply (T : Mat →L[ℂ] Mat) (hT : ∀ Z ∈ G.lie, T Z ∈ G.lie) (w : lieSub hG) :
    ((restrictLie hG T hT w : lieSub hG) : Mat) = T w := rfl

/-- `det(I - tT) > 0` on `[0, 1]` for a real linear map `T` of `𝔤` with `‖Tx‖ ≤ ‖x‖/3`. -/
lemma det_one_sub_pos (T : lieSub hG →ₗ[ℝ] lieSub hG) (hT : ∀ x : lieSub hG, ‖(T x : Mat)‖ ≤ ‖(x : Mat)‖ / 3) :
    0 < LinearMap.det (1 - T) := by
  classical
  let b := Module.finBasis ℝ (lieSub hG)
  set M := LinearMap.toMatrix b b T with hM
  have hdet : ∀ t : ℝ, LinearMap.det (1 - t • T) = (1 - t • M).det := fun t => by
    have e1 := map_sub (LinearMap.toMatrix b b) (1 : lieSub hG →ₗ[ℝ] lieSub hG) (t • T)
    have e2 := map_smul (LinearMap.toMatrix b b) t T
    rw [LinearMap.toMatrix_one, e2] at e1
    rw [← LinearMap.det_toMatrix b]
    exact congrArg Matrix.det e1
  have hcont : Continuous fun t : ℝ => (1 - t • M).det :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t • M).det ≠ 0 := fun t ht h0 => by
    rw [← hdet] at h0
    obtain ⟨x, hx, hx0⟩ := SetLike.exists_of_lt (LinearMap.bot_lt_ker_of_det_eq_zero h0)
    have hx' : x = t • T x := by
      have := LinearMap.mem_ker.1 hx
      rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, sub_eq_zero] at this
      exact this
    have hxv : (x : Mat) = (t : ℂ) • (T x : Mat) := by
      rw [Complex.coe_smul]
      exact congrArg Subtype.val hx'
    have hn : ‖(x : Mat)‖ ≤ ‖(x : Mat)‖ / 3 := by
      have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      have e : ‖(x : Mat)‖ = |t| * ‖(T x : Mat)‖ := by
        rw [hxv, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖(x : Mat)‖ = |t| * ‖(T x : Mat)‖ := e
        _ ≤ 1 * (‖(x : Mat)‖ / 3) :=
            mul_le_mul ht1 (hT x) (norm_nonneg _) zero_le_one
        _ = ‖(x : Mat)‖ / 3 := one_mul _
    have hx00 : (x : Mat) = 0 := norm_eq_zero.1 (by linarith [norm_nonneg (x : Mat)])
    exact hx0 (by rw [Submodule.mem_bot]; exact Subtype.ext hx00)
  have h0 : (1 - (0 : ℝ) • M).det = 1 := by simp
  rw [show (1 : lieSub hG →ₗ[ℝ] lieSub hG) - T = 1 - (1 : ℝ) • T by rw [one_smul], hdet]
  by_contra hle
  push_neg at hle
  have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn
  obtain ⟨t, ht, hzero⟩ := hivt ⟨hle, by rw [h0]; norm_num⟩
  exact hne t ht hzero

/-- **(F5e)**, abstract form: from `(Lq + P)(I - q⁻¹K) = Lq`, `Lq q⁻¹ = I`, and `‖q⁻¹KY‖ ≤ ‖Y‖/3` on `𝔤`,
for maps of `𝔤` to itself: `det(I - q⁻¹K) > 0`, `det Lq ≠ 0`, and `det(Lq + P) det(I - q⁻¹K) = det Lq` on `𝔤`. -/
theorem det_central {Lq P K qi : Mat →L[ℂ] Mat} (hLq : ∀ Z ∈ G.lie, Lq Z ∈ G.lie) (hP : ∀ Z ∈ G.lie, P Z ∈ G.lie)
    (hK : ∀ Z ∈ G.lie, K Z ∈ G.lie) (hqi : ∀ Z ∈ G.lie, qi Z ∈ G.lie)
    (hprod : (Lq + P).comp (1 - qi.comp K) = Lq) (hinv : Lq.comp qi = 1)
    (hsmall : ∀ Y ∈ G.lie, ‖qi (K Y)‖ ≤ ‖Y‖ / 3) :
    0 < LinearMap.det (1 - restrictLie hG qi hqi ∘ₗ restrictLie hG K hK) ∧
      LinearMap.det (restrictLie hG Lq hLq) ≠ 0 ∧
      LinearMap.det (restrictLie hG Lq hLq + restrictLie hG P hP) *
        LinearMap.det (1 - restrictLie hG qi hqi ∘ₗ restrictLie hG K hK) = LinearMap.det (restrictLie hG Lq hLq) := by
  refine ⟨det_one_sub_pos hG _ fun x => hsmall x x.2, ?_, ?_⟩
  · have e : restrictLie hG Lq hLq ∘ₗ restrictLie hG qi hqi = 1 := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      rw [LinearMap.comp_apply, restrictLie_apply, restrictLie_apply, Module.End.one_apply]
      exact congrArg (fun T : Mat →L[ℂ] Mat => T x) hinv
    have := congrArg LinearMap.det e
    rw [LinearMap.det_comp, map_one] at this
    exact left_ne_zero_of_mul_eq_one this
  · rw [← LinearMap.det_comp]
    congr 1
    refine LinearMap.ext fun x => Subtype.ext ?_
    have := congrArg (fun T : Mat →L[ℂ] Mat => T x) hprod
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_sub] at this
    have hc : (((1 - restrictLie hG qi hqi ∘ₗ restrictLie hG K hK) x : lieSub hG) : Mat) = (x : Mat) - qi (K x) :=
      rfl
    rw [LinearMap.comp_apply, LinearMap.add_apply, Submodule.coe_add]
    simp only [restrictLie_apply]
    rw [hc, map_sub, map_sub]
    convert this using 1
    abel

end Det

section Inst

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
include hh hm hj

lemma Lq_qinv [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) :
    (Lq σ c).comp (σ.qinv c) = 1 :=
  Ring.mul_inverse_cancel _ (coord_linearising_i σ hh hm hj hrM hc).2.2.1

/-- **(F5e)** In a real setting, at `B` with values in `𝔤` and `‖B‖ ≤ a₇/2`, on `𝔤`:
`det(I - (Lq_c)⁻¹K_c) > 0`, `det(Lq_c) ≠ 0`, and `det(Lq_c + P_c) det(I - (Lq_c)⁻¹K_c) = det(Lq_c)`. -/
theorem central_det [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hBg : ∀ ν z, B ν z ∈ G.lie) (hB : ‖B‖ ≤ a7 h rM / 2) :
    ∃ (hLq : ∀ Z ∈ G.lie, Lq σ c Z ∈ G.lie)
      (hP : ∀ Z ∈ G.lie, Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c Z ∈ G.lie)
      (hK : ∀ Z ∈ G.lie, Kc σ B c Z ∈ G.lie) (hqi : ∀ Z ∈ G.lie, σ.qinv c Z ∈ G.lie),
      0 < LinearMap.det (1 - restrictLie hG (σ.qinv c) hqi ∘ₗ restrictLie hG (Kc σ B c) hK) ∧
      LinearMap.det (restrictLie hG (Lq σ c) hLq) ≠ 0 ∧
      LinearMap.det (restrictLie hG (Lq σ c) hLq + restrictLie hG (Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c) hP) *
        LinearMap.det (1 - restrictLie hG (σ.qinv c) hqi ∘ₗ restrictLie hG (Kc σ B c) hK) =
        LinearMap.det (restrictLie hG (Lq σ c) hLq) := by
  have ha := a7_pos (h := h) hrM
  have hB' : ‖B‖ < a7 h rM := by linarith
  have hLq : ∀ Z ∈ G.lie, Lq σ c Z ∈ G.lie := fun Z hZ =>
    Lq_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG hc hZ
  have hP : ∀ Z ∈ G.lie, Pc σ (B - σ.hmap (Dset σ (a7 h rM) B)) c Z ∈ G.lie := fun Z hZ =>
    Pc_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG hc hBg hB' hZ
  have hK : ∀ Z ∈ G.lie, Kc σ B c Z ∈ G.lie := fun Z hZ =>
    Kc_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG c hBg hB' hZ
  have hqi : ∀ Z ∈ G.lie, σ.qinv c Z ∈ G.lie := fun Z hZ =>
    qinv_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG hc hZ
  exact ⟨hLq, hP, hK, hqi, det_central hG hLq hP hK hqi (central_product σ hh hm hj hrM hc hB')
    (Lq_qinv σ hh hm hj hrM hc) fun Y _ => norm_qinv_Kc_le σ hh hm hj hrM hc hB Y⟩

end Inst

/-! ### (F5f) The factorisation of `det(I - h ∂D̃/∂B)` -/

section LinAlg

/-- Sylvester's identity for linear maps: `det(I - ιA) = det(I - Aι)`. -/
lemma det_one_sub_comp_comm {E S : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S] (ι : S →ₗ[ℝ] E) (A : E →ₗ[ℝ] S) :
    LinearMap.det (1 - ι ∘ₗ A) = LinearMap.det (1 - A ∘ₗ ι) := by
  classical
  let bE := Module.finBasis ℝ E
  let bS := Module.finBasis ℝ S
  have e1 := map_sub (LinearMap.toMatrix bE bE) (1 : E →ₗ[ℝ] E) (ι ∘ₗ A)
  rw [LinearMap.toMatrix_one, LinearMap.toMatrix_comp bE bS bE ι A] at e1
  have e2 := map_sub (LinearMap.toMatrix bS bS) (1 : S →ₗ[ℝ] S) (A ∘ₗ ι)
  rw [LinearMap.toMatrix_one, LinearMap.toMatrix_comp bS bE bS A ι] at e2
  rw [← LinearMap.det_toMatrix bE, ← LinearMap.det_toMatrix bS]
  calc (LinearMap.toMatrix bE bE (1 - ι ∘ₗ A)).det
      = (1 - LinearMap.toMatrix bS bE ι * LinearMap.toMatrix bE bS A).det := congrArg Matrix.det e1
    _ = (1 - LinearMap.toMatrix bE bS A * LinearMap.toMatrix bS bE ι).det := Matrix.det_one_sub_mul_comm _ _
    _ = (LinearMap.toMatrix bS bS (1 - A ∘ₗ ι)).det := (congrArg Matrix.det e2).symm

/-- `det(I - ⊕_i f_i) = ∏_i det(I - f_i)`. -/
lemma det_one_sub_pi {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (f : ι → M →ₗ[ℝ] M) :
    LinearMap.det (1 - LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))) =
      ∏ i, LinearMap.det (1 - f i) := by
  have e : (1 : (ι → M) →ₗ[ℝ] (ι → M)) - LinearMap.pi (fun i => (f i).comp (LinearMap.proj i)) =
      LinearMap.pi (fun i => (1 - f i).comp (LinearMap.proj i)) := by
    ext x i
    simp
  rw [e, LinearMap.det_pi]

end LinAlg

section DDer

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

/-- `∂D̃/∂B(B)` at `c`: the derivative of `B ↦ D̃(B)(c)`. -/
def DD (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) :
    Form1 N (nn h m k j) →L[ℂ] Mat :=
  fderiv ℂ (fun B' => Dset σ (a7 h rM) B' c) B

include hh hm hj

lemma hasFDerivAt_DD [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ < a7 h rM) : HasFDerivAt (fun B' => Dset σ (a7 h rM) B' c) (DD σ B c) B :=
  ((coord_linearising_ii_props σ hh hm hj hrM).1 c B hB).differentiableAt.hasFDerivAt

/-- `K_c = ∂D̃/∂B(B)(c) ∘ δ_{b₀(c)}`. -/
lemma Kc_eq_DD [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ < a7 h rM) : Kc σ B c = (DD σ B c).comp (deltaB (cb h m k j c)) := by
  have h1 : HasFDerivAt (fun Y : Mat => B + deltaB (cb h m k j c) Y) (deltaB (cb h m k j c)) 0 :=
    (deltaB (cb h m k j c)).hasFDerivAt.const_add B
  have h2 : HasFDerivAt (fun B' => Dset σ (a7 h rM) B' c) (DD σ B c) (B + deltaB (cb h m k j c) (0 : Mat)) := by
    rw [map_zero, add_zero]; exact hasFDerivAt_DD σ hh hm hj hrM c hB
  exact (h2.comp (0 : Mat) h1).fderiv

/-- The derivative of `D̃(B)(c)` in the value at the central bond of `c' ≠ c` vanishes (locality). -/
lemma DD_deltaB_ne [NeZero N] (hrM : 0 < rM) {c c' : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) (hne : c' ≠ c)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ < a7 h rM) (Z : Mat) : DD σ B c (deltaB (cb h m k j c') Z) = 0 := by
  have hloc := (coord_linearising_ii_props σ hh hm hj hrM).2.2.1 c hc
  have hconst : (fun t : ℂ => Dset σ (a7 h rM) (B + t • deltaB (cb h m k j c') Z) c) =
      fun _ => Dset σ (a7 h rM) B c := funext fun t => by
    refine hloc _ _ ?_
    rw [← restrictCL_apply, ← restrictCL_apply, map_add, map_smul, restrictCL_apply _ _ _ (deltaB _ Z),
      restrictC_deltaB_of_not (fun hb => hne (central_bond_unique hh hm hj hb)), smul_zero, add_zero]
  have h1 : HasDerivAt (fun t : ℂ => B + t • deltaB (cb h m k j c') Z) (deltaB (cb h m k j c') Z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (deltaB (cb h m k j c') Z)).const_add B
  have h2 : HasFDerivAt (fun B' => Dset σ (a7 h rM) B' c) (DD σ B c)
      (B + (0 : ℂ) • deltaB (cb h m k j c') Z) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_DD σ hh hm hj hrM c hB
  have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
  have h4 : HasDerivAt (fun t : ℂ => Dset σ (a7 h rM) (B + t • deltaB (cb h m k j c') Z) c) 0 0 := by
    rw [hconst]; exact hasDerivAt_const _ _
  exact h3.unique h4

omit hh hm hj in
lemma eventually_line_lt' {B X : Form1 N (nn h m k j)} {a : ℝ} (hB : ‖B‖ < a) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖B + ((t : ℂ)) • X‖ < a := by
  have hcont : Continuous (fun t : ℝ => ‖B + ((t : ℂ)) • X‖) :=
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).norm
  have h0 : ‖B + (((0 : ℝ) : ℂ)) • X‖ < a := by simpa using hB
  exact hcont.continuousAt.eventually (gt_mem_nhds h0)

/-- In a real setting `∂D̃/∂B(B)(c)` maps the forms with values in `𝔤` to `𝔤`. -/
theorem DD_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hBg : ∀ ν z, B ν z ∈ G.lie) (hB : ‖B‖ < a7 h rM) {X : Form1 N (nn h m k j)} (hX : ∀ ν z, X ν z ∈ G.lie) :
    DD σ B c X ∈ G.lie := by
  have h1 : HasDerivAt (fun t : ℂ => B + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const X).const_add B
  have h2 : HasFDerivAt (fun B' => Dset σ (a7 h rM) B' c) (DD σ B c) (B + (0 : ℂ) • X) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_DD σ hh hm hj hrM c hB
  have h3 : HasDerivAt (fun t : ℂ => Dset σ (a7 h rM) (B + t • X) c) (DD σ B c X) 0 := by
    have := h2.comp_hasDerivAt (0 : ℂ) h1
    exact this
  refine hasDerivAt_mem_lie hG (GaugeGroup.isClosed_lie hGc) h3 ?_
  filter_upwards [eventually_line_lt' (X := X) hB] with t ht
  have hg : ∀ ν z, (B + ((t : ℂ)) • X) ν z ∈ G.lie := fun ν z =>
    hG.add_mem _ (hBg ν z) _ (G.smul_mem_lie (hX ν z) t)
  exact coord_linearising_ii_real σ hh hm hj hG hGc hreal hLog hrM hrMG hg ht.le c

end DDer

section Factor

variable (σ : CoordSetting G (r0 h rM) h m k j) (hG : G.LieInput)

open Classical in
/-- A function on `𝖻'` with values in `𝔤`, extended by zero to a form. -/
def extE (X : ↥σ.bset → lieSub hG) : Form1 N (nn h m k j) := fun ν z =>
  if hb : (ν, z) ∈ σ.bset then (X ⟨(ν, z), hb⟩ : Mat) else 0

lemma extE_mem (X : ↥σ.bset → lieSub hG) : ∀ ν z, extE σ hG X ν z ∈ G.lie := fun ν z => by
  unfold extE
  split_ifs
  · exact (X _).2
  · exact G.zero_mem_lie

/-- The extension by zero, a real linear map. -/
def extL : (↥σ.bset → lieSub hG) →ₗ[ℝ] Form1 N (nn h m k j) where
  toFun := extE σ hG
  map_add' X Y := by
    funext ν z
    simp only [Pi.add_apply, extE]
    split_ifs <;> simp
  map_smul' a X := by
    funext ν z
    simp only [Pi.smul_apply, extE, RingHom.id_apply]
    split_ifs <;> simp

/-- `h ∘ ∂D̃/∂B(B)`, a complex linear map of the forms. -/
def HD (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) →L[ℂ] Form1 N (nn h m k j) :=
  ∑ c ∈ σ.cset, (deltaB (cb h m k j c)).comp ((σ.qinv c).comp (DD σ B c))

lemma HD_apply (B X : Form1 N (nn h m k j)) : HD σ B X = σ.hmap (fun c => DD σ B c X) := by
  simp only [HD, CoordSetting.hmap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]

/-- The value at `b`, a real linear map of the forms. -/
def evalB (b : Fin 4 × FineL h m k j) : Form1 N (nn h m k j) →ₗ[ℝ] Mat :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : FineL h m k j => Mat) b.2).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => FineL h m k j → Mat) b.1)

/-- The `b`-component of `h ∂D̃/∂B(B)` on the functions on `𝖻'` with values in `𝔤`. -/
def phiT (B : Form1 N (nn h m k j)) (b : ↥σ.bset) : (↥σ.bset → lieSub hG) →ₗ[ℝ] Mat :=
  (evalB b.1).comp (((HD σ B : Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k j)).restrictScalars ℝ).comp
    (extL σ hG))

lemma phiT_apply (B : Form1 N (nn h m k j)) (b : ↥σ.bset) (X : ↥σ.bset → lieSub hG) :
    phiT σ hG B b X = σ.hmap (fun c => DD σ B c (extE σ hG X)) b.1.1 b.1.2 := by
  simp only [phiT, evalB, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.restrictScalars_apply,
    ContinuousLinearMap.coe_coe]
  rw [HD_apply]; rfl

/-- **`T = h ∂D̃/∂B(B)`** on the real space of the functions on `𝖻'` with values in `𝔤`. -/
def Tmat (B : Form1 N (nn h m k j)) (hT : ∀ X b, phiT σ hG B b X ∈ G.lie) :
    (↥σ.bset → lieSub hG) →ₗ[ℝ] (↥σ.bset → lieSub hG) :=
  LinearMap.pi fun b => (phiT σ hG B b).codRestrict (lieSub hG) (fun X => hT X b)

/-- The `c`-component of `A = (Lq)⁻¹ ∂D̃/∂B(B)`. -/
def psiA (B : Form1 N (nn h m k j)) (c : ↥σ.cset) : (↥σ.bset → lieSub hG) →ₗ[ℝ] Mat :=
  ((((σ.qinv c.1).comp (DD σ B c.1) : Form1 N (nn h m k j) →L[ℂ] Mat) : Form1 N (nn h m k j) →ₗ[ℂ] Mat).restrictScalars
    ℝ).comp (extL σ hG)

lemma psiA_apply (B : Form1 N (nn h m k j)) (c : ↥σ.cset) (X : ↥σ.bset → lieSub hG) :
    psiA σ hG B c X = σ.qinv c.1 (DD σ B c.1 (extE σ hG X)) := rfl

/-- `A = (Lq)⁻¹ ∂D̃/∂B(B)` from `𝖻' → 𝔤` to `𝖼' → 𝔤`. -/
def Amat (B : Form1 N (nn h m k j)) (hA : ∀ c X, psiA σ hG B c X ∈ G.lie) :
    (↥σ.bset → lieSub hG) →ₗ[ℝ] (↥σ.cset → lieSub hG) :=
  LinearMap.pi fun c => (psiA σ hG B c).codRestrict (lieSub hG) (hA c)

open Classical in
/-- `ι`: a function on `𝖼'` placed on the central bonds. -/
def iotaM : (↥σ.cset → lieSub hG) →ₗ[ℝ] (↥σ.bset → lieSub hG) :=
  LinearMap.pi fun b => ∑ c : ↥σ.cset, if cb h m k j c.1 = b.1 then LinearMap.proj c else 0

open Classical in
lemma iotaM_apply (z : ↥σ.cset → lieSub hG) (b : ↥σ.bset) :
    ((iotaM σ hG z b : lieSub hG) : Mat) = ∑ c ∈ σ.cset.attach, if cb h m k j c.1 = b.1 then (z c : Mat) else 0 := by
  simp only [iotaM, LinearMap.pi_apply, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr (Finset.univ_eq_attach _) fun c _ => ?_
  split_ifs <;> simp

end Factor

section FactorProof

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hG : G.LieInput)

/-- `T = ιA`: `h` places `(Lq_c)⁻¹∂D̃/∂B(B)(c)` on the central bond of `c`. -/
lemma Tmat_eq (B : Form1 N (nn h m k j)) (hT : ∀ X b, phiT σ hG B b X ∈ G.lie)
    (hA : ∀ c X, psiA σ hG B c X ∈ G.lie) : Tmat σ hG B hT = iotaM σ hG ∘ₗ Amat σ hG B hA := by
  classical
  refine LinearMap.ext fun X => funext fun b => Subtype.ext ?_
  have e : ((Tmat σ hG B hT X b : lieSub hG) : Mat) = phiT σ hG B b X := rfl
  rw [LinearMap.comp_apply, iotaM_apply, e, phiT_apply]
  simp only [CoordSetting.hmap, Finset.sum_apply, deltaB_apply]
  rw [← Finset.sum_attach σ.cset]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hiff : (b.1.1 = (cb h m k j c.1).1 ∧ b.1.2 = (cb h m k j c.1).2) ↔ cb h m k j c.1 = b.1 := by
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext h1.symm h2.symm
    · rintro hb; rw [← hb]; exact ⟨rfl, rfl⟩
  by_cases hcb : cb h m k j c.1 = b.1
  · rw [if_pos (hiff.2 hcb), if_pos hcb]; rfl
  · rw [if_neg (fun hb => hcb (hiff.1 hb)), if_neg hcb]

/-- The extension of `ιz` is the form with the values `z(c)` at the central bonds. -/
lemma extE_iota (z : ↥σ.cset → lieSub hG) :
    extE σ hG (iotaM σ hG z) = ∑ c ∈ σ.cset.attach, deltaB (cb h m k j c.1) (z c : Mat) := by
  classical
  funext ν w
  simp only [Finset.sum_apply, deltaB_apply]
  unfold extE
  split_ifs with hb
  · rw [iotaM_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcb : cb h m k j c.1 = (ν, w)
    · rw [if_pos hcb, if_pos (by rw [hcb]; exact ⟨rfl, rfl⟩)]
    · rw [if_neg hcb, if_neg (fun hh' => hcb (Prod.ext hh'.1.symm hh'.2.symm))]
  · symm
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hb (by rw [show (ν, w) = cb h m k j c.1 from Prod.ext h1 h2]; exact σ.central_mem c.1 c.2)

include hh hm hj

/-- `Aι = ⊕_c (Lq_c)⁻¹K_c`: by locality only the central bond of `c` contributes at `c`. -/
lemma Amat_iota [NeZero N] (hrM : 0 < rM) {B : Form1 N (nn h m k j)} (hB : ‖B‖ < a7 h rM)
    (hA : ∀ c X, psiA σ hG B c X ∈ G.lie) (hqi : ∀ c : ↥σ.cset, ∀ Z ∈ G.lie, σ.qinv c.1 Z ∈ G.lie)
    (hK : ∀ c : ↥σ.cset, ∀ Z ∈ G.lie, Kc σ B c.1 Z ∈ G.lie) :
    Amat σ hG B hA ∘ₗ iotaM σ hG = LinearMap.pi (fun c : ↥σ.cset =>
      (restrictLie hG (σ.qinv c.1) (hqi c) ∘ₗ restrictLie hG (Kc σ B c.1) (hK c)).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : ↥σ.cset => ↥(lieSub hG)) c)) := by
  classical
  refine LinearMap.ext fun z => funext fun c => Subtype.ext ?_
  have e : ((Amat σ hG B hA (iotaM σ hG z) c : lieSub hG) : Mat) =
      σ.qinv c.1 (DD σ B c.1 (extE σ hG (iotaM σ hG z))) := rfl
  rw [LinearMap.comp_apply, e, extE_iota, map_sum, Finset.sum_eq_single c]
  · have e2 : DD σ B c.1 (deltaB (cb h m k j c.1) (z c : Mat)) = Kc σ B c.1 (z c : Mat) := by
      rw [Kc_eq_DD σ hh hm hj hrM c.1 hB]; rfl
    rw [e2]; rfl
  · intro c' _ hne
    exact DD_deltaB_ne σ hh hm hj hrM c.2 (fun he => hne (Subtype.ext he)) hB _
  · intro hc; exact absurd (Finset.mem_attach _ c) hc

/-- **(F5f)** In a real setting, at `B` with values in `𝔤` and `‖B‖ ≤ a₇/2`: the determinant of
`I - h ∂D̃/∂B(B)` on the functions on `𝖻'` with values in `𝔤` is the product over `c ∈ 𝖼'` of
`det(I - (Lq_c)⁻¹K_c)` on `𝔤`. -/
theorem det_linearising_factor [NeZero N] (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {B : Form1 N (nn h m k j)} (hBg : ∀ ν z, B ν z ∈ G.lie)
    (hB : ‖B‖ ≤ a7 h rM / 2) :
    ∃ (hT : ∀ X b, phiT σ hG B b X ∈ G.lie) (hqi : ∀ c : ↥σ.cset, ∀ Z ∈ G.lie, σ.qinv c.1 Z ∈ G.lie)
      (hK : ∀ c : ↥σ.cset, ∀ Z ∈ G.lie, Kc σ B c.1 Z ∈ G.lie),
      LinearMap.det (1 - Tmat σ hG B hT) =
        ∏ c : ↥σ.cset, LinearMap.det (1 - restrictLie hG (σ.qinv c.1) (hqi c) ∘ₗ restrictLie hG (Kc σ B c.1) (hK c)) := by
  have ha := a7_pos (h := h) hrM
  have hB' : ‖B‖ < a7 h rM := by linarith
  have hDD : ∀ c X, DD σ B c (extE σ hG X) ∈ G.lie := fun c X =>
    DD_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG c hBg hB' (extE_mem σ hG X)
  have hT : ∀ X b, phiT σ hG B b X ∈ G.lie := fun X b => by
    rw [phiT_apply]
    exact hmap_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG (fun c _ => hDD c X) _ _
  have hA : ∀ c X, psiA σ hG B c X ∈ G.lie := fun c X => by
    rw [psiA_apply]
    exact qinv_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG c.2 (hDD c.1 X)
  have hqi : ∀ c : ↥σ.cset, ∀ Z ∈ G.lie, σ.qinv c.1 Z ∈ G.lie := fun c Z hZ =>
    qinv_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG c.2 hZ
  have hK : ∀ c : ↥σ.cset, ∀ Z ∈ G.lie, Kc σ B c.1 Z ∈ G.lie := fun c Z hZ =>
    Kc_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG c.1 hBg hB' hZ
  refine ⟨hT, hqi, hK, ?_⟩
  rw [Tmat_eq σ hG B hT hA, det_one_sub_comp_comm, Amat_iota σ hh hm hj hG hrM hB' hA hqi hK, det_one_sub_pi]

end FactorProof

end RetainedUnit
end CoreLean

end
