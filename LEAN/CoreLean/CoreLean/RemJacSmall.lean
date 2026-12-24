module

public import CoreLean.RemJac
public import CoreLean.RemJacW
public import CoreLean.AnalyticSeries
public import CoreLean.RetainedUnitLatticeKernel
public import CoreLean.RetainedUnitBondLocal

@[expose] public section

/-! # The determinants of the Jacobian lie in the domain of the logarithm for small fields

The proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": "`J_c(A) = log det(I − (Lq_c)⁻¹K_c)` …
`|J_c| ≤ C‖B‖_∞`, since `K_c = O(B)`", and `J_b(A) = log(σ(B'(b))/σ₀)`. For the logarithms to be holomorphic the
determinants must lie off the negative axis:

* `detLie_slit`: `det(I − T) ∈ ℂ ∖ (−∞, 0]` for `2K_d‖T‖ ≤ 1` (`detLie_sub_one_le`: `|det(I − T) − 1| ≤ K_d‖T‖`);
* `detC_slit_ball`: `detC(X) ∈ ℂ ∖ (−∞, 0]` for `‖X‖ < r_d` (`detC(0) = 1` and continuity);
* `KcW_bound`: `‖K_c(B)‖ ≤ 4C_ul‖B‖_c` for `2‖B‖_c < a₇`, if `D̃(·)(c)` is holomorphic on `{‖X‖_c < a₇}` and
  `‖D̃(X)(c)‖ ≤ C_ul‖X‖_c²` there: Cauchy's estimate on the ball of the radius `‖B‖_c + η` about `0` for
  `Y ↦ D̃(B + δ_{b₀(c)}Y)(c)`, bounded there by `C_ul(2‖B‖_c + η)²`, and `η → 0`.
* `detLie_slit`, `detC_slit_ball`, `KcW_bound`. -/

open Matrix Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`det(I − T)` lies off the negative axis** for `2K_d‖T‖ ≤ 1`. -/
theorem detLie_slit (T : Mat →L[ℂ] Mat) (hT : 2 * detK hG * ‖T‖ ≤ 1) :
    detLie hG (ContinuousLinearMap.id ℂ Mat - T) ∈ Complex.slitPlane := by
  have hK1 : 1 ≤ detK hG := by
    have h0 : 0 ≤ (Nat.factorial (Module.finrank ℝ ↥(lieSub hG)) : ℝ) *
        entryBound hG ^ Module.finrank ℝ ↥(lieSub hG) := by
      have := entryBound_nonneg hG
      positivity
    unfold detK
    linarith only [h0]
  have hT0 := norm_nonneg T
  have hT2 : ‖T‖ ≤ 1 / 2 := by nlinarith only [hT, hK1, hT0]
  have h1 := detLie_sub_one_le hG T hT2
  have h2 : ‖detLie hG (ContinuousLinearMap.id ℂ Mat - T) - 1‖ ≤ 1 / 2 := by linarith only [h1, hT]
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have h3 := Complex.abs_re_le_norm (detLie hG (ContinuousLinearMap.id ℂ Mat - T) - 1)
  rw [Complex.sub_re, Complex.one_re] at h3
  have h4 := neg_abs_le ((detLie hG (ContinuousLinearMap.id ℂ Mat - T)).re - 1)
  linarith only [h2, h3, h4]

/-- **`detC(X)` lies off the negative axis** for `‖X‖ < r_d`. -/
theorem detC_slit_ball : ∃ r : ℝ, 0 < r ∧ ∀ X : Mat, ‖X‖ < r → detC hG X ∈ Complex.slitPlane := by
  have hc : ContinuousAt (detC hG) 0 := (analyticAt_detC hG 0).continuousAt
  have hmem : detC hG 0 ∈ Complex.slitPlane := by rw [detC_zero]; exact Complex.one_mem_slitPlane
  have hev := hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hmem)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
  exact ⟨r, hr, fun X hX => hball (mem_ball_zero_iff.2 hX)⟩

/-- **`‖K_c(B)‖ ≤ 4C_ul‖B‖_c`** for `2‖B‖_c < a₇`, if `D̃(·)(c)` is holomorphic on `{‖X‖_c < a₇}` and bounded there by
`C_ul‖X‖_c²`. -/
theorem KcW_bound {h m k j : ℕ} [NeZero (nn h m k j)] (cset : Finset (Fin 4 × CoarseL h m k j)) (rM : ℝ)
    (W : Config N (nn h m k j)) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hDa : ∀ X : Form1 N (nn h m k j), normC (cm h m k j c) h c.1 X < a7 h rM →
      AnalyticAt ℂ (fun X => Dt W (cm h m k j c) c.1 h (a7 h rM) X) X)
    (hDb : ∀ X : Form1 N (nn h m k j), normC (cm h m k j c) h c.1 X < a7 h rM →
      ‖Dt W (cm h m k j c) c.1 h (a7 h rM) X‖ ≤ Cu * normC (cm h m k j c) h c.1 X ^ 2)
    (B : Form1 N (nn h m k j)) (hB : 2 * normC (cm h m k j c) h c.1 B < a7 h rM) :
    ‖KcW cset rM W B c‖ ≤ 4 * Cu * normC (cm h m k j c) h c.1 B := by
  classical
  set t := normC (cm h m k j c) h c.1 B with htd
  have ht0 : 0 ≤ t := norm_nonneg _
  set g : Mat → Mat := fun Y => DsetW cset W (a7 h rM) (B + deltaB (cb h m k j c) Y) c with hgd
  have hge : g = fun Y => Dt W (cm h m k j c) c.1 h (a7 h rM) (B + deltaB (cb h m k j c) Y) := by
    funext Y; simp only [hgd, DsetW, hc, ↓reduceIte]
  -- the norm of `B + δY` on `B¹(c)`
  have hnC : ∀ Y : Mat, normC (cm h m k j c) h c.1 (B + deltaB (cb h m k j c) Y) ≤ t + ‖Y‖ := by
    intro Y
    show ‖restrictC (cm h m k j c) h c.1 (B + deltaB (cb h m k j c) Y)‖ ≤ t + ‖Y‖
    rw [restrictC_add]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (normC_le_norm (h := h) (cm h m k j c) c.1 (deltaB (cb h m k j c) Y)).trans (norm_deltaB_le _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η : ℝ := min (ε / (4 * Cu + 1)) ((a7 h rM - 2 * t) / 2) with hηd
  have hη : 0 < η := lt_min (by positivity) (by linarith only [hB])
  have hη1 : η ≤ ε / (4 * Cu + 1) := min_le_left _ _
  have hη2 : η ≤ (a7 h rM - 2 * t) / 2 := min_le_right _ _
  have hs : 0 < t + η := by linarith only [ht0, hη]
  -- Cauchy's estimate on the ball of the radius `t + η`
  have hd : DifferentiableOn ℂ g (ball 0 (t + η)) := by
    intro Y hY
    have hY' : ‖Y‖ < t + η := mem_ball_zero_iff.1 hY
    have hlt : normC (cm h m k j c) h c.1 (B + deltaB (cb h m k j c) Y) < a7 h rM := by
      have := hnC Y; linarith only [this, hY', hη2, hB]
    have hin : AnalyticAt ℂ (fun Y : Mat => B + deltaB (cb h m k j c) Y) Y :=
      analyticAt_const.add ((deltaB (cb h m k j c)).analyticAt Y)
    rw [hge]
    exact (AnalyticAt.comp_of_eq (hDa _ hlt) hin rfl).differentiableAt.differentiableWithinAt
  have hb : ∀ Y ∈ ball (0 : Mat) (t + η), ‖g Y‖ ≤ Cu * (2 * t + η) ^ 2 := by
    intro Y hY
    have hY' : ‖Y‖ < t + η := mem_ball_zero_iff.1 hY
    have h1 := hnC Y
    have hlt : normC (cm h m k j c) h c.1 (B + deltaB (cb h m k j c) Y) < a7 h rM := by
      linarith only [h1, hY', hη2, hB]
    rw [hge]
    refine (hDb _ hlt).trans (mul_le_mul_of_nonneg_left ?_ hCu)
    exact pow_le_pow_left₀
      (show (0 : ℝ) ≤ normC (cm h m k j c) h c.1 (B + deltaB (cb h m k j c) Y) from norm_nonneg _)
      (by linarith only [h1, hY']) 2
  have hK := AnalyticSeries.norm_fderiv_le_center hs hd hb
  have hKc : KcW cset rM W B c = fderiv ℂ g 0 := rfl
  rw [hKc]
  have hsq : (2 * t + η) ^ 2 ≤ 4 * (t + η) * (t + η) := by nlinarith only [ht0, hη]
  have h4 : Cu * (2 * t + η) ^ 2 / (t + η) ≤ 4 * Cu * (t + η) := by
    rw [div_le_iff₀ hs]
    nlinarith only [hsq, hCu]
  have h5 : 4 * Cu * η ≤ ε := by
    have := mul_le_mul_of_nonneg_left hη1 (show 0 ≤ 4 * Cu by positivity)
    have e : 4 * Cu * (ε / (4 * Cu + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [hε, hCu]
    linarith only [this, e]
  linarith only [hK, h4, h5]

end RetainedUnit
end CoreLean
