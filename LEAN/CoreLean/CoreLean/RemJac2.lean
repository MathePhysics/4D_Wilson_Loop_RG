module

public import CoreLean.RemJac
public import CoreLean.AnalyticSeries

@[expose] public section

/-! # `lem:remainder-local`, RL5b: the term `J_c` of the Jacobian

The proof of `lem:remainder-local`: "`J_c(A) ≔ log det(I − (Lq_c)⁻¹K_c)`, with the derivative `K_c` of `D̃(B)(c)` in the
value `B(b₀(c))` … `|J_c| ≤ C‖B‖_∞`, since `K_c = O(B)`".
* `norm_Kc_lin`: `‖K_c(B)‖ ≤ 4C_ul‖B‖` for `‖B‖ ≤ a₇/4`: Cauchy's estimate at the centre on the disc of the radius `‖B‖`
  in the value at the central bond, where `‖D̃(B + δY)(c)‖ ≤ C_ul(2‖B‖)²` (`coord_linearising_ii_props`); at `B = 0` on
  every small disc;
* `Jc`, `norm_Jc_le`: `|J_c(B)| ≤ (3/2)K_det·2L³·4C_ul‖B‖` (`norm_log_detLie_le`, `‖(Lq_c)⁻¹‖ ≤ 2L³`). -/

open Matrix Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ}
variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
include hh hm hj

/-- **`‖K_c(B)‖ ≤ 4C_ul‖B‖`** for `‖B‖ ≤ a₇/4`. -/
theorem norm_Kc_lin [NeZero N] (hrM : 0 < rM) (c : Fin 4 × CoarseL h m k j) {B : Form1 N (nn h m k j)}
    (hB : ‖B‖ ≤ a7 h rM / 4) : ‖Kc σ B c‖ ≤ 4 * Cul h rM * ‖B‖ := by
  have ha := a7_pos (h := h) hrM
  have hCul : 0 ≤ Cul h rM := by unfold Cul; have := r0_pos (h := h) hrM; positivity
  obtain ⟨hAn, -, -, hbd, -⟩ := coord_linearising_ii_props σ hh hm hj hrM
  -- Cauchy's estimate on the disc of the radius `ρ`
  have hcauchy : ∀ ρ : ℝ, 0 < ρ → ‖B‖ + ρ ≤ a7 h rM / 2 →
      ‖Kc σ B c‖ ≤ Cul h rM * (‖B‖ + ρ) ^ 2 / ρ := by
    intro ρ hρ hBρ
    set g : Mat → Mat := fun Y => Dset σ (a7 h rM) (B + deltaB (cb h m k j c) Y) c with hg
    have hnorm : ∀ Y ∈ ball (0 : Mat) ρ, ‖B + deltaB (cb h m k j c) Y‖ ≤ ‖B‖ + ρ := fun Y hY => by
      rw [mem_ball_zero_iff] at hY
      exact (norm_add_le _ _).trans (by linarith [norm_deltaB_le (N := N) (cb h m k j c) Y])
    have hd : DifferentiableOn ℂ g (ball 0 ρ) := fun Y hY => by
      have hmem : B + deltaB (cb h m k j c) Y ∈ {B' : Form1 N (nn h m k j) | ‖B'‖ < a7 h rM} := by
        simp only [Set.mem_setOf_eq]; linarith [hnorm Y hY]
      have haff : AnalyticAt ℂ (fun Y : Mat => B + deltaB (cb h m k j c) Y) Y :=
        analyticAt_const.add ((deltaB (cb h m k j c)).analyticAt Y)
      exact ((hAn c _ hmem).comp (g := fun B' => Dset σ (a7 h rM) B' c) (f := fun Y : Mat => B + deltaB (cb h m k j c) Y) haff).differentiableAt.differentiableWithinAt
    have hb : ∀ Y ∈ ball (0 : Mat) ρ, ‖g Y‖ ≤ Cul h rM * (‖B‖ + ρ) ^ 2 := fun Y hY => by
      have h1 := hnorm Y hY
      have h2 := hbd (B + deltaB (cb h m k j c) Y) (by linarith) c
      refine h2.trans ?_
      have h0 := norm_nonneg (B + deltaB (cb h m k j c) Y)
      gcongr
    exact AnalyticSeries.norm_fderiv_le_center hρ hd hb
  by_cases hB0 : B = 0
  · subst hB0
    rw [norm_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set ρ := min (a7 h rM / 2) (ε / (Cul h rM + 1)) with hρ
    have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
    have h1 := hcauchy ρ hρ0 (by rw [norm_zero, zero_add]; exact min_le_left _ _)
    rw [norm_zero, zero_add] at h1
    have h2 : Cul h rM * ρ ^ 2 / ρ = Cul h rM * ρ := by field_simp
    rw [h2] at h1
    have h3 : Cul h rM * ρ ≤ ε := by
      have : ρ ≤ ε / (Cul h rM + 1) := min_le_right _ _
      calc Cul h rM * ρ ≤ (Cul h rM + 1) * (ε / (Cul h rM + 1)) := by
            apply mul_le_mul (by linarith) this hρ0.le (by linarith)
        _ = ε := by field_simp
    linarith
  · have hn : 0 < ‖B‖ := norm_pos_iff.2 hB0
    have h1 := hcauchy ‖B‖ hn (by linarith)
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring

/-- **`J_c(B) = log det(I − (Lq_c)⁻¹K_c(B))`**, the determinant on `𝔤^c`. -/
def Jc (hG : G.LieInput) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) : ℂ :=
  Complex.log (detLie hG (ContinuousLinearMap.id ℂ Mat - (σ.qinv c).comp (Kc σ B c)))

omit hh hm hj in
/-- The constant of `norm_Jc_le`. -/
def CJc (hG : G.LieInput) : ℝ := 3 / 2 * detK hG * (2 * Lr h ^ 3) * (4 * Cul h rM)

/-- **`|J_c(B)| ≤ C_J‖B‖`** for `‖B‖ ≤ a₇/4` and `2K_det·2L³·4C_ul‖B‖ ≤ 1`. -/
theorem norm_Jc_le [NeZero N] (hG : G.LieInput) (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B : Form1 N (nn h m k j)} (hB : ‖B‖ ≤ a7 h rM / 4)
    (hsmall : 2 * detK hG * (2 * Lr h ^ 3 * (4 * Cul h rM * ‖B‖)) ≤ 1) :
    ‖Jc σ hG B c‖ ≤ CJc (h := h) (rM := rM) hG * ‖B‖ := by
  have hq := (coord_linearising_i σ hh hm hj hrM hc).2.2.2.1
  have hK := norm_Kc_lin σ hh hm hj hrM c hB
  have hT : ‖(σ.qinv c).comp (Kc σ B c)‖ ≤ 2 * Lr h ^ 3 * (4 * Cul h rM * ‖B‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hq hK (norm_nonneg _) (by
      have := Lr_ge_one h; positivity))
  have hKd := detK_pos hG
  have hsm : 2 * detK hG * ‖(σ.qinv c).comp (Kc σ B c)‖ ≤ 1 :=
    le_trans (by gcongr) hsmall
  refine (norm_log_detLie_le hG _ hsm).trans ?_
  unfold CJc
  calc 3 / 2 * (detK hG * ‖(σ.qinv c).comp (Kc σ B c)‖) ≤
      3 / 2 * (detK hG * (2 * Lr h ^ 3 * (4 * Cul h rM * ‖B‖))) := by gcongr
    _ = _ := by ring

end RetainedUnit
end CoreLean
