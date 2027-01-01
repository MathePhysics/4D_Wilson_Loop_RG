module

public import CoreLean.WilsonLoop.Core.AverageLift
public import CoreLean.WilsonLoop.Core.FaceLift
public import CoreLean.WilsonLoop.Core.PrincipalConstraintAnalytic
public import CoreLean.WilsonLoop.Core.RotatedDatum

/-!
# The mean over a face near the trivial configuration

Core, the proof of `lem:cut-source-size` ("`‖Q^{pl}𝓛⁰ - I‖ ≤ C r (t/R)²`"): for a configuration within `a` of `1` the map `Q^{pl}(V)𝓛⁰` and its inverse are within `C a` of the identity. `exists_norm_faceMean_sub_le` of `FaceLift.lean` has the bound `1/2` for a larger class of configurations.

* `RelativeAverage.exists_norm_faceMean_sub_le_mul`: the two bounds.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference RegularAverages AverageHolo AxialRegular RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Q^{pl}(V)𝓛⁰` and its inverse near the trivial configuration** (Core, `lem:cut-source-size`): within `C a` of the identity, for a configuration within `a ≤ c` of `1`; the numbers depend on `N` and `h` only. -/
theorem exists_norm_faceMean_sub_le_mul [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 2 ≤ n → ∀ (V : Config N n) (y : Site n) (μ : Fin 4) {a : ℝ},
    (∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ a) → a ≤ c → ∀ Z : Mat, ‖faceMean V y μ h Z - Z‖ ≤ C * a * ‖Z‖ ∧ ‖Ring.inverse (faceMean V y μ h) Z - Z‖ ≤ C * a * ‖Z‖ := by
  have hL := Lr_pos h
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 16384 * (h + 1) + 32 * (256 * Lr h) ^ 2 := ⟨_, rfl⟩
  have hC₀₀ : 0 < C₀ := by rw [hC₀]; positivity
  refine ⟨min (min (1 / 2) (1 / (2048 * Lr h))) (min (1 / (131072 * (h + 1))) (1 / (2 * C₀))), 2 * C₀, by positivity, by positivity, fun {n} _ hn V y μ a hV hac ↦ ?_⟩
  have ha : 0 ≤ a := (norm_nonneg _).trans (hV 0 y)
  have ha₁ : a ≤ 1 / 2 := hac.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha₂ : 2 * a ≤ 1 / (1024 * Lr h) := by
    have h₁ : a ≤ 1 / (2048 * Lr h) := hac.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h₂ : 1 / (1024 * Lr h) = 2 * (1 / (2048 * Lr h)) := by field_simp; norm_num
    linarith only [h₁, h₂]
  have ha₃ : (h + 1) * a ≤ 1 / 131072 := by
    have h₁ : a ≤ 1 / (131072 * (h + 1)) := hac.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h₂ : (h + 1 : ℝ) * (1 / (131072 * (h + 1))) = 1 / 131072 := by field_simp
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂.le
  have ha₄ : C₀ * a ≤ 1 / 2 := by
    have h₁ : a ≤ 1 / (2 * C₀) := hac.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h₂ : C₀ * (1 / (2 * C₀)) = 1 / 2 := by field_simp
    exact (mul_le_mul_of_nonneg_left h₁ hC₀₀.le).trans h₂.le
  -- the configuration as an exponential
  obtain ⟨X, hXV, hX⟩ : ∃ X : Form1 N n, UX X = V ∧ ‖X‖ ≤ 2 * a := by
    refine ⟨fun ν z ↦ (1 / Complex.I : ℂ) • LogM (V ν z : Mat), ?_, ?_⟩
    · funext ν z
      refine Units.ext ?_
      simp only [UX, moveC, oneC, mul_one, expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
      exact exp_LogM ((hV ν z).trans_lt (by linarith only [ha₁]))
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
      rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
      exact (norm_LogM_le ((hV ν z).trans ha₁)).trans (by linarith only [hV ν z])
  -- the transports
  obtain ⟨p, hp₀⟩ : ∃ p : ℝ, p = 16384 * (h + 1) * a := ⟨_, rfl⟩
  have hT (x : Pts h) (Z : Mat) : ‖Ad (trans V y h x)⁻¹ Z - Z‖ ≤ p * ‖Z‖ := by
    rw [hp₀]
    have h₁ : ‖(trans V y h x : Mat) - 1‖ ≤ 2048 * (h + 1) * a :=
      (analyticAt_trans_near_one (E := ℂ) (V := fun _ ↦ V) (e₀ := 0) (y := y) hn ha ha₃ (fun ν z _ _ ↦ ⟨analyticAt_const, hV ν z⟩) x).2
    have h₂ : 2048 * (h + 1) * a ≤ 1 / 4 := by linarith only [ha₃]
    have h₃ : ‖(((trans V y h x)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * (2048 * (h + 1) * a) := Units.norm_inv_sub_one_le_two_mul _ h₁ (by linarith only [h₂])
    exact (WilsonLoop.norm_Ad_sub_le_of_near (by linarith only [h₂]) h₃ Z).trans_eq (by ring)
  have hp : p ≤ 1 := by rw [hp₀]; linarith only [ha₃]
  have hF (Z : Mat) : ‖faceMean V y μ h Z - Z‖ ≤ C₀ * a * ‖Z‖ := by
    obtain ⟨B, hB⟩ : ∃ B : Form1 N n, B = faceLift₀ V y μ h Z := ⟨_, rfl⟩
    have hZ := norm_nonneg Z
    have hBn : ‖B‖ ≤ 2 * Lr h * ‖Z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
      by_cases hz : B ν z = 0
      · rw [hz, norm_zero]
        positivity
      rw [hB] at hz
      obtain ⟨x, hx, rfl, rfl⟩ := exists_of_faceLift₀_apply_ne_zero hz
      rw [hB, faceLift₀_apply_ofs (by omega) _ y Z hx, norm_smul, Complex.norm_natCast, mul_right_comm, mul_comm _ (Lr h)]
      refine mul_le_mul_of_nonneg_left ?_ hL.le
      have h₁ := norm_le_norm_add_norm_sub' (Ad (trans V y h x)⁻¹ Z) Z
      have h₂ := (hT x Z).trans (mul_le_mul_of_nonneg_right hp hZ)
      linarith only [h₁, h₂]
    have h₁ : ‖((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B - ((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y μ h B‖ ≤ 8 * (256 * Lr h) ^ 2 * (2 * a) * (2 * Lr h * ‖Z‖) := by
      have h := LQt_lipschitz y μ h X (hX.trans ha₂) B
      rw [← UX, hXV] at h
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hBn (norm_nonneg _) (by positivity))
    have h₂ : ‖((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y μ h B - ((2 * h + 1 : ℕ) : ℂ) • Z‖ ≤ Lr h * (p * ‖Z‖) := by
      have e : Z = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ _x : Pts h, Z := by
        have := Qpl_oneC_faceLift₀ hn oneC y μ Z
        simp only [Ad_inv_trans_oneC] at this
        exact (congrArg (fun T : Module.End ℂ Mat ↦ T Z) (faceMean_oneC hn y μ)).symm.trans this
      rw [← smul_sub, norm_smul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ hL.le
      change ‖Qpl oneC y μ h B - Z‖ ≤ _
      rw [hB, Qpl_oneC_faceLift₀ hn]
      nth_rw 2 [e]
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
      have h₃ : ‖∑ x : Pts h, (Ad (trans V y h (crossPt μ x))⁻¹ Z - Z)‖ ≤ ∑ _x : Pts h, p * ‖Z‖ := norm_sum_le_of_le (s := Finset.univ) (f := fun x : Pts h ↦ Ad (trans V y h (crossPt μ x))⁻¹ Z - Z) (n := fun _ ↦ p * ‖Z‖) fun x _ ↦ hT (crossPt μ x) Z
      have h₄ : ∑ _x : Pts h, p * ‖Z‖ = ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (p * ‖Z‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact h₃.trans h₄.le
    have h₃ : ‖((2 * h + 1 : ℕ) : ℂ) • (faceMean V y μ h Z - Z)‖ ≤ Lr h * (C₀ * a * ‖Z‖) := by
      have e : faceMean V y μ h Z = Qt V y μ h B := by rw [hB]; rfl
      rw [e, smul_sub]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
      rw [hC₀, hp₀]
      ring
    rwa [norm_smul, Complex.norm_natCast, mul_le_mul_iff_right₀ hL] at h₃
  have hF' (Z : Mat) : ‖faceMean V y μ h Z - Z‖ ≤ 1 / 2 * ‖Z‖ := (hF Z).trans (mul_le_mul_of_nonneg_right ha₄ (norm_nonneg Z))
  intro Z
  have hCa : 0 ≤ C₀ * a * ‖Z‖ := by positivity
  refine ⟨(hF Z).trans (by linarith only [hCa]), ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Mat, Y = Ring.inverse (faceMean V y μ h) Z := ⟨_, rfl⟩
  have hFY : faceMean V y μ h Y = Z := by
    rw [hY]
    exact congrArg (fun T : Module.End ℂ Mat ↦ T Z) (Ring.mul_inverse_cancel _ (isUnit_faceMean_of_norm_sub_le hF'))
  have hYn : ‖Y‖ ≤ 2 * ‖Z‖ := by rw [hY]; exact norm_inverse_faceMean_le_of_norm_sub_le hF' Z
  have h₁ := hF Y
  rw [hFY, norm_sub_rev] at h₁
  rw [← hY]
  exact (h₁.trans (mul_le_mul_of_nonneg_left hYn (by positivity))).trans_eq (by ring)

end RelativeAverage

end CoreLean

end

end
