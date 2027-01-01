module

public import CoreLean.LevelsBridge
public import CoreLean.NearDataLattice
public import CoreLean.RelativeAverageKernelsUniform
public import CoreLean.SFCovariance
public import CoreLean.WilsonLoop.Core.AverageLift
public import CoreLean.WilsonLoop.Core.AverageSquare
public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.FaceLiftNearOne

/-!
# The averages of a slowly varying configuration

Core, the proof of `lem:cut-source-size`: for a configuration `U = e^{iX}` whose exponents have the size `rL^{-j}` and differences of the size `rL^{-2j}`, the averages `M^l(U)`, `l ≤ j`, are gauge transforms of configurations `e^{iB_l}` with the size `CrL^{l-j}` and the differences `CrL^{2(l-j)}`, by gauge transformations within `CrL^{l-j}` of `1`.

* `MultiscaleAverages.exists_relLog_oneC_lipschitz`: the relative average at the trivial configuration is Lipschitz with the constant `L + Cη`.
* `MultiscaleAverages.exists_Mcfg_eq_gauge`: one average.
* `MultiscaleAverages.exists_Mpow_eq_gauge`: all averages.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace MultiscaleAverages

open LatticePaths BlockPaths AxialReference RelativeAverage RetainedUnit AverageHolo AxialRegular StraightExtension

/-- **The relative average at the trivial configuration is Lipschitz** with the constant `L + Cη` on the forms of size `η` (Core, `prop:relative-average`(v), (vi)): the linear part is `L` times a mean. -/
theorem exists_relLog_oneC_lipschitz (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j → ∀ (μ : Fin 4) (y : Site (nn h m k (j + 1))) (B B' : Form1 N (nn h m k j)) {η : ℝ}, ‖B‖ ≤ η → ‖B'‖ ≤ η → η ≤ c →
    ‖relLog oneC B (up h m k j y) μ h - relLog oneC B' (up h m k j y) μ h‖ ≤ (((2 * h + 1 : ℕ) : ℝ) + C * η) * ‖B - B'‖ := by
  classical
  obtain ⟨c₁, C₀, C₁, C₂, C₃, hc₁, -, -, -, hC₃, hbox⟩ := relative_average_box_uniform (N := N) h
  choose c₂ hc₂ hdiff using fun μ : Fin 4 ↦ relLog_core_pair_differentiableAt (N := N) h μ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min c₁ (Finset.univ.inf' Finset.univ_nonempty c₂) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; exact lt_min hc₁ ((Finset.lt_inf'_iff _).2 fun μ _ ↦ hc₂ μ)
  refine ⟨c / 2, C₃, by positivity, hC₃, fun {m k j} hj hn μ y B B' η hB hB' hη ↦ ?_⟩
  have hη₀ : 0 ≤ η := (norm_nonneg B).trans hB
  have hηc : η < c := by linarith only [hη, hc₀]
  have hηc₁ : η < c₁ := hηc.trans_le (by rw [hc]; exact min_le_left _ _)
  have hηc₂ : η < c₂ μ := hηc.trans_le (by rw [hc]; exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ μ)))
  obtain ⟨y', hy'⟩ : ∃ y' : Site (nn h m k j), y' = up h m k j y := ⟨_, rfl⟩
  have hplaq (μ' ν' : Fin 4) (z : Site (nn h m k j)) : hs (((plaq (oneC : Config N (nn h m k j)) μ' ν' z : GLN) : Mat) - 1) ≤ 0 := by
    rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, SupportCont.hs_zero]
  have hball (A : Form1 N (nn h m k j)) (hA : ‖A‖ ≤ η) : DifferentiableAt ℂ (fun A' : Form1 N (nn h m k j) ↦ Crem oneC A' y' μ h) A ∧ ‖fderiv ℂ (fun A' : Form1 N (nn h m k j) ↦ Crem oneC A' y' μ h) A‖ ≤ C₃ * η := by
    have hAr : ‖restrictF A (InBoxB y' h μ)‖ ≤ η := (norm_restrictF_le A _).trans hA
    refine ⟨?_, ?_⟩
    · have h₁ := hdiff μ (oneC : Config N (nn h m k j)) LevelsBridge.oneC_gauge hn y' 0 le_rfl (hc₂ μ).le (fun μ' ν' z _ ↦ hplaq μ' ν' z) 0 A ((norm_restrictF_le 0 _).trans_lt (by rw [norm_zero]; exact hc₂ μ)) (hAr.trans_lt hηc₂)
      have h₂ : DifferentiableAt ℂ (fun A' : Form1 N (nn h m k j) ↦ ((0, A') : Form1 N (nn h m k j) × Form1 N (nn h m k j))) A := (differentiableAt_const _).prodMk differentiableAt_id
      have h₃ : DifferentiableAt ℂ (fun A' : Form1 N (nn h m k j) ↦ relLog oneC A' y' μ h) A := by
        have h₄ := DifferentiableAt.comp (g := fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) ↦ relLog (moveC oneC p.1) p.2 y' μ h) (f := fun A' : Form1 N (nn h m k j) ↦ ((0, A') : Form1 N (nn h m k j) × Form1 N (nn h m k j))) A h₁ h₂
        simpa only [Function.comp_def, RelativeAverage.moveC_zero] using h₄
      exact h₃.sub ((((2 * h + 1 : ℕ) : ℂ) • Qlin oneC y' μ h).differentiableAt)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have h₁ := ((hbox μ (oneC : Config N (nn h m k j)) LevelsBridge.oneC_gauge hn y' 0 0 le_rfl le_rfl hc₁.le hc₁.le (fun μ' ν' z _ ↦ hplaq μ' ν' z) 0 (fun _ _ _ ↦ by rw [Pi.zero_apply, Pi.zero_apply, norm_zero]) A).2.2 (hAr.trans_lt hηc₁)).2 v
      rw [RelativeAverage.moveC_zero] at h₁
      exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hAr hC₃) (norm_restrictF_le v _) (norm_nonneg _) (by positivity))
  have h₁ : ‖Crem oneC B y' μ h - Crem oneC B' y' μ h‖ ≤ C₃ * η * ‖B - B'‖ :=
    (convex_closedBall (0 : Form1 N (nn h m k j)) η).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (f := fun A' : Form1 N (nn h m k j) ↦ Crem oneC A' y' μ h) (fun A hA ↦ (hball A (mem_closedBall_zero_iff.1 hA)).1) (fun A hA ↦ (hball A (mem_closedBall_zero_iff.1 hA)).2) (mem_closedBall_zero_iff.2 hB') (mem_closedBall_zero_iff.2 hB)
  have h₂ : ‖((2 * h + 1 : ℕ) : ℂ) • Qlin oneC y' μ h (B - B')‖ ≤ ((2 * h + 1 : ℕ) : ℝ) * ‖B - B'‖ := by
    rw [norm_smul, Complex.norm_natCast, hy']
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact norm_Qstep_one_apply_le (B := B - B') (M := ‖B - B'‖) (fun ν z ↦ (norm_le_pi_norm ((B - B') ν) z).trans (norm_le_pi_norm (B - B') ν)) μ y
  rw [← hy']
  have h₃ : relLog oneC B y' μ h - relLog oneC B' y' μ h = ((2 * h + 1 : ℕ) : ℂ) • Qlin oneC y' μ h (B - B') + (Crem oneC B y' μ h - Crem oneC B' y' μ h) := by
    rw [Crem, Crem, map_sub, smul_sub]
    abel
  rw [h₃]
  exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

/-- **The site factors at the trivial configuration** (Core, `prop:relative-average`): within `Cη` of `1` for a form of size `η`. -/
theorem exists_norm_siteFactor_oneC_sub_one_le [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 2 ≤ n → ∀ (B : Form1 N n) (y : Site n) {η : ℝ}, ‖B‖ ≤ η → η ≤ c →
    (∀ ν z, ‖(UX B ν z : Mat) - 1‖ ≤ 2 * η) ∧ ‖(siteFactor oneC B y h : Mat) - 1‖ ≤ C * η ∧ ‖(((siteFactor oneC B y h)⁻¹ : GLN) : Mat) - 1‖ ≤ C * η := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4096 * (h + 1) := ⟨_, rfl⟩
  have hT₁ : 4096 ≤ T := by rw [hT]; linarith only [(Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))]
  refine ⟨1 / (64 * T), 4 * T, by positivity, by positivity, fun {n} _ hn B y η hB hη ↦ ?_⟩
  have hη₀ : 0 ≤ η := (norm_nonneg B).trans hB
  have hTη : 64 * (T * η) ≤ 1 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 hη
    linarith only [h₁]
  have hη₁ : η ≤ 1 / 2 := by linarith only [hTη, mul_le_mul_of_nonneg_right hT₁ hη₀, hη₀]
  have hexp {A : Mat} {t : ℝ} (hA : ‖A‖ ≤ t) (ht : t ≤ 1) : ‖(expU A : Mat) - 1‖ ≤ 2 * t := by
    have h₂ := exp_small_bound (norm_nonneg A) (hA.trans ht)
    have h₃ : ‖A‖ ^ 2 ≤ ‖A‖ := by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg A) (hA.trans ht)
    rw [expU_val]
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ A).trans (by linarith only [h₂, h₃, hA])
  have hBv (ν : Fin 4) (z : Site n) : ‖(UX B ν z : Mat) - 1‖ ≤ 2 * η := by
    have h₁ : UX B ν z = expU (Complex.I • B ν z) := by rw [UX, moveC, oneC, mul_one]
    rw [h₁]
    refine hexp ?_ (by linarith only [hη₁])
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((norm_le_pi_norm (B ν) z).trans (norm_le_pi_norm B ν)).trans hB
  have htr (x : Pts h) : ‖LogM ((trans (moveC oneC B) y h x * (trans oneC y h x)⁻¹ : GLN) : Mat)‖ ≤ 2 * (T * η) := by
    have h₁ : ‖(trans (UX B) y h x : Mat) - 1‖ ≤ 2048 * (h + 1) * (2 * η) := (analyticAt_trans_near_one (E := ℂ) (V := fun _ ↦ UX B) (e₀ := 0) (y := y) (δ := 2 * η) hn (by positivity) (by rw [hT] at hTη; linarith only [hTη]) (fun ν z _ _ ↦ ⟨analyticAt_const, hBv ν z⟩) x).2
    have h₂ : 2048 * (h + 1) * (2 * η) = T * η := by rw [hT]; ring
    rw [h₂] at h₁
    rw [trans_oneC, _root_.inv_one, mul_one]
    exact (RegularAverages.norm_LogM_le (h₁.trans (by linarith only [hTη]))).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  obtain ⟨S, hS⟩ : ∃ S : Mat, S = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x : Pts h, LogM ((trans (moveC oneC B) y h x * (trans oneC y h x)⁻¹ : GLN) : Mat) := ⟨_, rfl⟩
  have hsf : siteFactor oneC B y h = expU S := by rw [hS]; rfl
  have hSn : ‖S‖ ≤ 2 * (T * η) := by
    rw [hS, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le_of_le (s := Finset.univ) (f := fun x : Pts h ↦ LogM ((trans (moveC oneC B) y h x * (trans oneC y h x)⁻¹ : GLN) : Mat)) (n := fun _ ↦ 2 * (T * η)) fun x _ ↦ htr x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, BlockPaths.card_pts, nsmul_eq_mul, Nat.cast_pow]
  have hT₂ : 2 * (T * η) ≤ 1 := by linarith only [hTη, mul_nonneg (by linarith only [hT₁] : 0 ≤ T) hη₀]
  refine ⟨hBv, ?_, ?_⟩
  · rw [hsf]
    exact (hexp hSn hT₂).trans_eq (by ring)
  · rw [hsf, expU_inv]
    exact (hexp ((norm_neg S).trans_le hSn) hT₂).trans_eq (by ring)

/-- **One average of a slowly varying configuration** (Core, `lem:cut-source-size`): the average of the gauge transform of `e^{iB}` by `g` is the gauge transform of `e^{iB'}` by `g(Ly)v(y)`, with the relative average `B'` of `B` and the site factors `v`. The form grows by the factor `L + Cη` and its differences by `(L + Cη)L`. -/
theorem exists_Mcfg_eq_gauge [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j → ∀ (B : Form1 N (nn h m k j)) (g : Site (nn h m k j) → GLN) {η δ : ℝ}, ‖B‖ ≤ η → (∀ ν κ z, ‖B ν (z + unit _ κ) - B ν z‖ ≤ δ) → η ≤ c →
    ∃ (B' : Form1 N (nn h m k (j + 1))) (v : Site (nn h m k (j + 1)) → GLN), Mcfg h m k (fun _ ↦ True) logM j ((UX B).gauge g) = (UX B').gauge (fun y ↦ g (up h m k j y) * v y) ∧ ‖B'‖ ≤ (((2 * h + 1 : ℕ) : ℝ) + C * η) * η ∧
      (∀ ν κ y, ‖B' ν (y + unit _ κ) - B' ν y‖ ≤ (((2 * h + 1 : ℕ) : ℝ) + C * η) * (((2 * h + 1 : ℕ) : ℝ) * δ)) ∧ ∀ y, ‖(v y : Mat) - 1‖ ≤ C * η ∧ ‖(((v y)⁻¹ : GLN) : Mat) - 1‖ ≤ C * η := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hlip⟩ := exists_relLog_oneC_lipschitz (N := N) h
  obtain ⟨c₂, C₂, hc₂, hC₂, hsite⟩ := exists_norm_siteFactor_oneC_sub_one_le (N := N) h
  have hL := Lr_pos h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min c₁ c₂) (min (1 / (16 * (C₂ + 1))) (1 / (2048 * Lr h))) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  refine ⟨c, C₁ + C₂, hc₀, by positivity, fun {m k j} hj hn B g η δ hB hδ hη ↦ ?_⟩
  have hη₀ : 0 ≤ η := (norm_nonneg B).trans hB
  have hηc₁ : η ≤ c₁ := hη.trans (by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hηc₂ : η ≤ c₂ := hη.trans (by rw [hc]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hC₂η : 16 * (C₂ * η) ≤ 1 := by
    have h₁ : η ≤ 1 / (16 * (C₂ + 1)) := hη.trans (by rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _))
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    linarith only [h₂, hη₀]
  have hLη : 1024 * Lr h * (2 * η) ≤ 1 := by
    have h₁ : η ≤ 1 / (2048 * Lr h) := hη.trans (by rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _))
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    linarith only [h₂]
  have hn₂ : 4 * h + 2 ≤ nn h m k j := by omega
  have hCC₁ : ((2 * h + 1 : ℕ) : ℝ) + C₁ * η ≤ ((2 * h + 1 : ℕ) : ℝ) + (C₁ + C₂) * η := by linarith only [mul_nonneg hC₂ hη₀]
  have hCC₂ : C₂ * η ≤ (C₁ + C₂) * η := by linarith only [mul_nonneg hC₁ hη₀]
  refine ⟨fun μ y ↦ relLog oneC B (up h m k j y) μ h, fun y ↦ siteFactor oneC B (up h m k j y) h, ?_, ?_, fun ν κ y ↦ ?_, fun y ↦ ⟨(hsite hn₂ B (up h m k j y) hB hηc₂).2.1.trans hCC₂, (hsite hn₂ B (up h m k j y) hB hηc₂).2.2.trans hCC₂⟩⟩
  · funext μ y
    obtain ⟨z, hz⟩ : ∃ z : Site (nn h m k j), z = up h m k j y := ⟨_, rfl⟩
    have hz' : up h m k j (y + unit _ μ) = cPlus z μ h := by rw [hz, RetainedUnit.cPlus_up h m k j hj]
    have hmul {a b : Mat} {s t : ℝ} (ha : ‖a - 1‖ ≤ s) (hb : ‖b - 1‖ ≤ t) (ht : t ≤ 1) : ‖a * b - 1‖ ≤ 2 * s + t := by
      have h₁ : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
      have h₂ := mul_le_mul ha (hb.trans ht) (norm_nonneg _) ((norm_nonneg _).trans ha)
      rw [h₁]
      exact (norm_add₃_le).trans (by linarith only [norm_mul_le (a - 1) (b - 1), h₂, ha, hb])
    have h₁ : ‖(relAvg oneC B z μ h : Mat) - 1‖ < 1 := by
      have h₂ := (norm_avgM_sub_one_le z μ (V := UX B) (a := 2 * η) (hsite hn₂ B z hB hηc₂).1 hLη).2
      have h₃ := hmul (hsite hn₂ B z hB hηc₂).2.2 h₂ (by linarith only [hLη])
      have h₄ := hmul h₃ (hsite hn₂ B (cPlus z μ h) hB hηc₂).2.1 (by linarith only [hC₂η, mul_nonneg hC₂ hη₀])
      have h₅ : (relAvg oneC B z μ h : Mat) = (((siteFactor oneC B z h)⁻¹ : GLN) : Mat) * (avgM (UX B) z μ h : Mat) * (siteFactor oneC B (cPlus z μ h) h : Mat) := by
        rw [relAvg, avgM_oneC, _root_.inv_one, mul_one, Units.val_mul, Units.val_mul]
        rfl
      rw [h₅]
      exact h₄.trans_lt (by linarith only [hLη, hC₂η])
    have h₂ : expU (Complex.I • relLog oneC B z μ h) = relAvg oneC B z μ h := by
      refine Units.ext ?_
      rw [expU_val, relLog, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
      exact exp_LogM h₁
    have h₃ : avgM (UX B) z μ h = siteFactor oneC B z h * relAvg oneC B z μ h * (siteFactor oneC B (cPlus z μ h) h)⁻¹ := by
      rw [relAvg, avgM_oneC, UX]
      group
    rw [Mcfg_LogM, avgM_gauge, ← hz, h₃]
    simp only [Config.gauge, UX, moveC, oneC, mul_one]
    rw [← hz, hz']
    change _ = g z * siteFactor oneC B z h * expU (Complex.I • relLog oneC B z μ h) * _
    rw [h₂]
    group
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y ↦ ?_
    have h₁ := hlip hj hn μ y B 0 hB ((norm_zero).trans_le hη₀) hηc₁
    rw [LevelsBridge.relLog_zero', sub_zero, sub_zero] at h₁
    exact h₁.trans (mul_le_mul hCC₁ hB (norm_nonneg B) (by positivity))
  · obtain ⟨t, ht⟩ : ∃ t : Site (nn h m k j), t = (2 * h + 1 : ℕ) • unit (nn h m k j) κ := ⟨_, rfl⟩
    have hup : up h m k j (y + unit _ κ) = up h m k j y + t := by
      rw [← RetainedUnit.cPlus_up h m k j hj, cPlus, AverageHolo.ofs_single, natCast_zsmul, ht]
    obtain ⟨A, hA⟩ : ∃ A : Form1 N (nn h m k j), A = (translateForm t).symm B := ⟨_, rfl⟩
    have h₁ : relLog oneC B (up h m k j y + t) ν h = relLog oneC A (up h m k j y) ν h := by
      have h₂ := relLog_translate (oneC : Config N (nn h m k j)) A t (up h m k j y) ν h
      rw [hA, ContinuousLinearEquiv.apply_symm_apply] at h₂
      rw [hA]
      exact h₂
    have hAB : ‖A - B‖ ≤ ((2 * h + 1 : ℕ) : ℝ) * δ := by
      have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 0)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
      rw [hA, ht]
      exact NearDataLattice.norm_trans_sub_le (B σ) z (unit _ κ) (2 * h + 1) fun i _ ↦ by rw [succ_nsmul, ← add_assoc]; exact hδ σ κ _
    have hAn : ‖A‖ ≤ η := by
      refine (pi_norm_le_iff_of_nonneg hη₀).2 fun σ ↦ (pi_norm_le_iff_of_nonneg hη₀).2 fun z ↦ ?_
      rw [hA]
      exact ((norm_le_pi_norm (B σ) (z + t)).trans (norm_le_pi_norm B σ)).trans hB
    change ‖relLog oneC B (up h m k j (y + unit _ κ)) ν h - relLog oneC B (up h m k j y) ν h‖ ≤ _
    rw [hup, h₁]
    exact (hlip hj hn ν y A B hAn hB hηc₁).trans (mul_le_mul hCC₁ hAB (norm_nonneg _) (by positivity))

/-- **The averages of a slowly varying configuration** (Core, `lem:cut-source-size`): for `‖X‖ ≤ rL^{-j}` with differences at most `rL^{-2j}`, the average `M^l(e^{iX})`, `l ≤ j`, is a gauge transform of a configuration `e^{iB}` with `‖B‖ ≤ 2rL^{l-j}` and differences at most `2rL^{2(l-j)}`, by a gauge transformation within `CrL^{l-j}` of `1`. -/
theorem exists_Mpow_eq_gauge [NeZero N] {h : ℕ} (hh : 1 ≤ h) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j ≤ k → (∀ l < j, 4 * h + 4 ≤ nn h m k l) → ∀ (X : Form1 N (nn h m k 0)) {r : ℝ}, 0 ≤ r → r ≤ c → ‖X‖ ≤ r * (1 / ((2 * h + 1 : ℕ) : ℝ) ^ j) →
    (∀ ν κ z, ‖X ν (z + unit _ κ) - X ν z‖ ≤ r * (1 / ((2 * h + 1 : ℕ) : ℝ) ^ j) ^ 2) → ∀ l ≤ j, ∃ (B : Form1 N (nn h m k l)) (g : Site (nn h m k l) → GLN), Mpow h m k (fun _ ↦ True) logM (UX X) l = (UX B).gauge g ∧
      ‖B‖ ≤ 2 * (r * (((2 * h + 1 : ℕ) : ℝ) ^ l / ((2 * h + 1 : ℕ) : ℝ) ^ j)) ∧ (∀ ν κ z, ‖B ν (z + unit _ κ) - B ν z‖ ≤ 2 * (r * (((2 * h + 1 : ℕ) : ℝ) ^ l / ((2 * h + 1 : ℕ) : ℝ) ^ j) ^ 2)) ∧
      ∀ z, ‖(g z : Mat) - 1‖ ≤ C * (r * (((2 * h + 1 : ℕ) : ℝ) ^ l / ((2 * h + 1 : ℕ) : ℝ) ^ j)) ∧ ‖(((g z)⁻¹ : GLN) : Mat) - 1‖ ≤ C * (r * (((2 * h + 1 : ℕ) : ℝ) ^ l / ((2 * h + 1 : ℕ) : ℝ) ^ j)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hstep⟩ := exists_Mcfg_eq_gauge (N := N) h
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ((2 * h + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hL₃ : 3 ≤ L := by rw [hL]; exact_mod_cast (by omega : 3 ≤ 2 * h + 1)
  have hL₀ : 0 < L := by linarith only [hL₃]
  rw [← hL] at hstep ⊢
  refine ⟨min (c₁ / 2) (1 / (2 * C₁ + 1)), 2 * C₁, by positivity, by positivity, fun {m k j} hjk hn X r hr hrc hX hδ ↦ ?_⟩
  have hrc₁ : 2 * r ≤ c₁ := by linarith only [hrc.trans (min_le_left _ _)]
  have hrc₂ : 2 * C₁ * r ≤ 1 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (hrc.trans (min_le_right _ _))
    linarith only [h₁, hr]
  have hLj : 0 < L ^ j := pow_pos hL₀ j
  have hq₁ (l : ℕ) (hl : l ≤ j) : L ^ l / L ^ j ≤ 1 := (div_le_one hLj).2 (pow_le_pow_right₀ (by linarith only [hL₃]) hl)
  have key (l : ℕ) : l ≤ j → ∀ q a : ℝ, q = L ^ l / L ^ j → a = r * q → ∃ (B : Form1 N (nn h m k l)) (g : Site (nn h m k l) → GLN), Mpow h m k (fun _ ↦ True) logM (UX X) l = (UX B).gauge g ∧
      ‖B‖ ≤ a * (1 + C₁ * a) ∧ (∀ ν κ z, ‖B ν (z + unit _ κ) - B ν z‖ ≤ a * q * (1 + C₁ * a)) ∧ ∀ z, ‖(g z : Mat) - 1‖ ≤ 2 * C₁ * a ∧ ‖(((g z)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * C₁ * a := by
    induction l with
    | zero =>
      intro _ q a hq ha
      have hq₀ : q = 1 / L ^ j := by rw [hq, pow_zero]
      have ha₀ : 0 ≤ a := by rw [ha, hq₀]; positivity
      have hCa : 0 ≤ C₁ * a := by positivity
      refine ⟨X, fun _ ↦ 1, ?_, ?_, fun ν κ z ↦ ?_, fun z ↦ ?_⟩
      · funext ν z
        rw [Config.gauge, one_mul, _root_.inv_one, mul_one]
        rfl
      · refine hX.trans ?_
        rw [← hq₀, ← ha]
        exact le_mul_of_one_le_right ha₀ (by linarith only [hCa])
      · refine (hδ ν κ z).trans ?_
        rw [← hq₀, sq, ← mul_assoc, ← ha]
        exact le_mul_of_one_le_right (mul_nonneg ha₀ (by rw [hq₀]; positivity)) (by linarith only [hCa])
      · rw [_root_.inv_one, Units.val_one, sub_self, norm_zero]
        exact ⟨by positivity, by positivity⟩
    | succ l ih =>
      intro hl q' a' hq' ha'
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = L ^ l / L ^ j := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = r * q := ⟨_, rfl⟩
      have hqq : q' = L * q := by rw [hq', hq, pow_succ]; ring
      have haa : a' = L * a := by rw [ha', ha, hqq]; ring
      have hq₀ : 0 ≤ q := by rw [hq]; positivity
      have ha₀ : 0 ≤ a := by rw [ha]; positivity
      have har : a ≤ r := by rw [ha]; exact mul_le_of_le_one_right hr (by rw [hq]; exact hq₁ l (by omega))
      obtain ⟨B, g, hMB, hB, hBδ, hg⟩ := ih (by omega) q a hq ha
      have hC₁a : 2 * C₁ * a ≤ 1 := (mul_le_mul_of_nonneg_left har (by positivity)).trans hrc₂
      have hCa₀ : 0 ≤ C₁ * a := by positivity
      have hη₂ : a * (1 + C₁ * a) ≤ 2 * a := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hC₁a, hCa₀] : 1 + C₁ * a ≤ 2) ha₀
        linarith only [this]
      obtain ⟨B', v, hMv, hB', hB'δ, hv⟩ := hstep (by omega : l < k) (hn l (by omega)) B g hB hBδ (hη₂.trans (by linarith only [har, hrc₁]))
      have hCη : C₁ * (a * (1 + C₁ * a)) ≤ 2 * (C₁ * a) := (mul_le_mul_of_nonneg_left hη₂ hC₁).trans_eq (by ring)
      have hkey : (L + C₁ * (a * (1 + C₁ * a))) * (1 + C₁ * a) ≤ L * (1 + C₁ * (L * a)) := by
        have h₁ : (L + C₁ * (a * (1 + C₁ * a))) * (1 + C₁ * a) ≤ (L + 2 * (C₁ * a)) * (1 + C₁ * a) := mul_le_mul_of_nonneg_right (by linarith only [hCη]) (by positivity)
        have h₂ : C₁ * a * (C₁ * a) ≤ C₁ * a := mul_le_of_le_one_right hCa₀ (by linarith only [hC₁a, hCa₀])
        have h₃ : 3 * (L * (C₁ * a)) ≤ L * (L * (C₁ * a)) := mul_le_mul_of_nonneg_right hL₃ (by positivity)
        have h₄ : 3 * (C₁ * a) ≤ L * (C₁ * a) := mul_le_mul_of_nonneg_right hL₃ hCa₀
        linarith only [h₁, h₂, h₃, h₄, hCa₀]
      have hmul {A D : Mat} (hA : ‖A - 1‖ ≤ 2 * C₁ * a) (hD : ‖D - 1‖ ≤ 2 * (C₁ * a)) : ‖A * D - 1‖ ≤ 2 * C₁ * a' ∧ ‖D * A - 1‖ ≤ 2 * C₁ * a' := by
        have h₁ : A * D - 1 = (A - 1) * (D - 1) + (A - 1) + (D - 1) := by noncomm_ring
        have h₂ : D * A - 1 = (D - 1) * (A - 1) + (A - 1) + (D - 1) := by noncomm_ring
        have h₃ : ‖A - 1‖ * ‖D - 1‖ ≤ 1 * (2 * (C₁ * a)) := mul_le_mul (hA.trans hC₁a) hD (norm_nonneg _) (by norm_num)
        have h₄ : 3 * (C₁ * a) ≤ L * (C₁ * a) := mul_le_mul_of_nonneg_right hL₃ hCa₀
        rw [h₁, h₂, haa]
        refine ⟨norm_add₃_le.trans ?_, norm_add₃_le.trans ?_⟩
        · linarith only [norm_mul_le (A - 1) (D - 1), h₃, h₄, hA, hD]
        · linarith only [norm_mul_le (D - 1) (A - 1), h₃, h₄, hA, hD]
      refine ⟨B', fun y ↦ g (up h m k l y) * v y, ?_, ?_, fun ν κ y ↦ ?_, fun y ↦ ?_⟩
      · rw [← hMv, ← hMB]
        rfl
      · refine hB'.trans ?_
        rw [haa]
        have := mul_le_mul_of_nonneg_left hkey ha₀
        linarith only [this]
      · refine (hB'δ ν κ y).trans ?_
        rw [haa, hqq]
        have := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ L * (a * q))
        linarith only [this]
      · rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
        exact ⟨(hmul (hg (up h m k l y)).1 ((hv y).1.trans hCη)).1, (hmul (hg (up h m k l y)).2 ((hv y).2.trans hCη)).2⟩
  intro l hl
  obtain ⟨B, g, hMB, hB, hBδ, hg⟩ := key l hl _ _ rfl rfl
  have hq₀ : 0 ≤ L ^ l / L ^ j := by positivity
  have har : r * (L ^ l / L ^ j) ≤ r := mul_le_of_le_one_right hr (hq₁ l hl)
  have h₁ : 1 + C₁ * (r * (L ^ l / L ^ j)) ≤ 2 := by linarith only [mul_le_mul_of_nonneg_left har hC₁, hrc₂, mul_nonneg hC₁ hr]
  refine ⟨B, g, hMB, hB.trans ?_, fun ν κ z ↦ (hBδ ν κ z).trans ?_, hg⟩
  · exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring)

end MultiscaleAverages

end CoreLean

end

end
