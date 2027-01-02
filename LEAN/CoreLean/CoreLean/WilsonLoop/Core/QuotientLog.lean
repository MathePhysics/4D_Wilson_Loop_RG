module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.CentralBond
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic

@[expose] public section

/-!
# The logarithm of a small factor times an exponential

Core, `eq:read-boundary-field`: the field `h^c` with `e^{ih^c} = W e^{iX}`, where `W` is the quotient of two averages, is close to `X` if `W` is close to one.

* `exists_norm_logU_mul_expU_sub_le`: the bound, with a constant which depends on `N` only.
* `analyticAt_logU_mul_expU`: the field is a holomorphic function of `W` and `X`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.Average

variable {N : ℕ}

/-- **The field of a small factor times an exponential** (Core, `eq:read-boundary-field`, `lem:logarithm`): `(1/i) log(W e^{iX})` differs from `X` by at most a multiple of `‖W - 1‖`. -/
theorem exists_norm_logU_mul_expU_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {W : (Matrix (Fin N) (Fin N) ℂ)ˣ} {X : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}, t ≤ 1 / 8 → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t → ‖X‖ ≤ t →
    ‖((W * expU (Complex.I • X) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 4 * t ∧ ‖(-Complex.I) • logU (W * expU (Complex.I • X)) - X‖ ≤ K * ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ := by
  obtain ⟨K, hK, H⟩ := CentralBond.exists_logM_lipschitz (N := N) (r := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨K * 2, by positivity, fun {W X t} ht hW hX ↦ ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (Matrix (Fin N) (Fin N) ℂ)ˣ, F = expU (Complex.I • X) := ⟨_, rfl⟩
  have hX₁ : ‖X‖ ≤ 1 := hX.trans (ht.trans (by norm_num))
  have hF₁ : ‖(F : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * ‖X‖ := hF ▸ norm_expU_I_smul_sub_one_le_two_mul hX₁
  have hdiff : ((W * F : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - F = ((W : Matrix (Fin N) (Fin N) ℂ) - 1) * ((F : Matrix (Fin N) (Fin N) ℂ) - 1) + ((W : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    rw [Units.val_mul]
    noncomm_ring
  have hd : ‖((W * F : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - F‖ ≤ 2 * ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ := by
    rw [hdiff]
    have h₁ : ‖((W : Matrix (Fin N) (Fin N) ℂ) - 1) * ((F : Matrix (Fin N) (Fin N) ℂ) - 1)‖ ≤ ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ * 1 := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (by linarith only [hF₁, hX, ht]) (norm_nonneg _))
    linarith only [h₁, norm_add_le (((W : Matrix (Fin N) (Fin N) ℂ) - 1) * ((F : Matrix (Fin N) (Fin N) ℂ) - 1)) ((W : Matrix (Fin N) (Fin N) ℂ) - 1)]
  have hWF : ‖((W * F : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 4 * t := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub ((W * F : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N) ℂ) 1
    linarith only [h₁, hd, hF₁, hW, hX]
  rw [← hF]
  refine ⟨hWF, ?_⟩
  have hX₂ : (-Complex.I) • logU F = X := by
    rw [hF]
    exact neg_I_smul_LogM_expU (by linarith only [hX, ht, Real.log_two_gt_d9])
  have h := H ((W * F : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N) ℂ) (by linarith only [hWF, ht]) (by linarith only [hF₁, hX, ht])
  calc ‖(-Complex.I) • logU (W * F) - X‖ = ‖(-Complex.I) • (logU (W * F) - logU F)‖ := by rw [smul_sub, hX₂]
    _ = ‖logU (W * F) - logU F‖ := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    _ ≤ K * ‖((W * F : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - F‖ := h
    _ ≤ K * (2 * ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖) := mul_le_mul_of_nonneg_left hd hK
    _ = K * 2 * ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ := by ring

/-- **Holomorphy of the field of a factor times an exponential** (Core, `eq:read-boundary-field`). -/
theorem analyticAt_logU_mul_expU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : E → (Matrix (Fin N) (Fin N) ℂ)ˣ} {X : E → Matrix (Fin N) (Fin N) ℂ} {e : E} (hW : AnalyticAt ℂ (fun z ↦ (W z : Matrix (Fin N) (Fin N) ℂ)) e) (hX : AnalyticAt ℂ X e)
    (h : ‖((W e * expU (Complex.I • X e) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) : AnalyticAt ℂ (fun z ↦ (-Complex.I) • logU (W z * expU (Complex.I • X z))) e := by
  have h₁ : AnalyticAt ℂ (fun z ↦ ((W z * expU (Complex.I • X z) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) e := hW.mul (analyticAt_expU_I_smul hX)
  have h₂ : AnalyticAt ℂ (fun z ↦ LogM ((W z * expU (Complex.I • X z) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) e :=
    AnalyticAt.comp_of_eq (g := LogM) (f := fun z ↦ ((W z * expU (Complex.I • X z) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (x := e) (analyticOnNhd_LogM _ h) h₁ rfl
  exact (analyticAt_const (v := -Complex.I)).smul h₂

end CoreLean.WilsonLoop

end
