module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.UnitAverageNearOne
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyLinearTests
public import CoreLean.WilsonLoop.Lattice.ConfigMove

/-!
# Uniform holomorphic extension of the logarithm of the last average

`Mpow` iterates the block average, and `RetainedUnit.logRel 1` takes the complex logarithm in
field coordinates.

## Main statements

* `exists_hasBoundedHolomorphicExtension_logRel_Mpow` works at every depth `k` and on
  every torus, assuming a common small bound on `L^k X` for the fine exponent `X`.

## References

Supplement `S-lem:top-taylor` (i), Core `prop:relative-average-order` (vi),
`lem:average-domain` (ii), `lem:logarithm`.
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.MultiscaleAverages

open WilsonLoop AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {r : ℝ} {h : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The estimate for `B_k` in `S-lem:top-taylor` (i), before real projection.
The smallness threshold is independent of the number of averages. At each earlier
level it keeps the loops in the domain of the analytic branch of the average. -/
theorem exists_hasBoundedHolomorphicExtension_logRel_Mpow (hr : G.IsLogRadius r)
    (hh : 1 ≤ h) :
    ∃ ε > (0 : ℝ), ∀ {m k : ℕ}, 1 ≤ m → ∀ {ρ : ℝ}
      (X : ℂ → Form1 N (nn h m k 0)), AnalyticOnNhd ℂ X (ball 0 ρ) →
      (∀ z ∈ ball (0 : ℂ) ρ, ∀ μ x, ((2 * h + 1 : ℕ) : ℝ) ^ k * ‖X z μ x‖ ≤ ε) →
      ∀ U : ℝ → Config N (nn h m k 0), (∀ᶠ t in 𝓝 0, U t = moveC 1 (X t)) →
        HasBoundedHolomorphicExtension (fun t ↦ RetainedUnit.logRel 1
          (Mpow h m k (Average.InBall r) Average.logU (U t) k)) 0 ρ 1 := by
  obtain ⟨δ, hδ, C, hC, hdev⟩ :=
    exists_norm_Mpow_inBall_moveC_one_sub_one_le (N := N) hr.pos hh
  set s := min (1 / 2 : ℝ) (unitRadius r (2 * h + 1) / 2)
  have hs : 0 < s := lt_min (by norm_num) (half_pos (unitRadius_pos hr.pos (by omega)))
  set ε := min δ (s / (C + 1))
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hCs : C * ε ≤ s := by
    calc C * ε ≤ (C + 1) * (s / (C + 1)) :=
           mul_le_mul (by linarith) (min_le_right _ _) hε.le (by positivity)
         _ = s := by field_simp
  refine ⟨ε, hε, ?_⟩
  intro m k hm ρ X hX hb U he
  let V := fun (z : ℂ) (i : ℕ) ↦ Mpow h m k (Average.InBall r) Average.logU (moveC 1 (X z)) i
  have hV (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (i : ℕ) (hi : i ≤ k) (μ : Fin 4)
      (x : Site (nn h m k i)) : ‖((V z i μ x : GLN) : Mat) - 1‖ ≤ s := by
    refine (hdev hm i hi (X z) (min_le_left _ _) ?_ μ x).trans hCs
    intro ν y
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ 2 * h + 1 by omega) : (1 : ℝ) ≤ ↑(2 * h + 1 : ℕ))
      hi) (norm_nonneg _)).trans (hb z hz ν y)
  have hs' : s ≤ 1 / 2 := min_le_left _ _
  have hl : 2 * s ≤ unitRadius r (2 * h + 1) := by
    linarith only [show s ≤ unitRadius r (2 * h + 1) / 2 from min_le_right _ _]
  have han : AnalyticOnNhd ℂ (fun z ↦ RetainedUnit.logRel 1 (V z k)) (ball 0 ρ) := by
    intro z hz
    have ha : ∀ σ w, AnalyticAt ℂ (fun t ↦ ((V t k σ w : GLN) : Mat)) z := by
      refine analyticAt_Mpow_inBall_apply hr.lt_one.le
        (fun σ w ↦ analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) (hX z hz) σ w)
        k le_rfl (fun i hi _ μ y ↦ ?_)
      have hm' : 2 ≤ nn h m k (i + 1) := Nat.le_mul_of_pos_right 2 (by positivity)
      exact Config.avgLoopsLtAt_of_norm_sub_one_le hr ⟨h, rfl⟩ hm' hs' hl
        (fun σ w ↦ by rw [Config.cast_apply_eq]; exact hV z hz i hi.le σ _) μ y
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    simp only [RetainedUnit.logRel, Pi.one_apply, inv_one, mul_one]
    apply AnalyticAt.fun_const_smul
    exact AnalyticAt.comp (f := fun t ↦ ((V t k μ x : GLN) : Mat))
      (analyticOnNhd_LogM _ ((hV z hz k le_rfl μ x).trans_lt (by linarith : s < 1)))
      (ha μ x)
  refine ⟨fun z ↦ RetainedUnit.logRel 1 (V z k), by simpa using han.differentiableOn, ?_, ?_⟩
  · rw [Complex.ofReal_zero]
    intro z hz
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun μ ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x ↦ ?_
    simp only [RetainedUnit.logRel, Pi.one_apply, inv_one, mul_one, norm_smul, norm_div,
      norm_one, Complex.norm_I, div_one, one_mul]
    have hv := (hV z hz k le_rfl μ x).trans hs'
    exact (RegularAverages.norm_LogM_le hv).trans (by linarith)
  · filter_upwards [he] with t ht
    rw [ht]

end CoreLean.MultiscaleAverages
