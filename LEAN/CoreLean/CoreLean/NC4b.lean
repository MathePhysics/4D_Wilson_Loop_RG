module

public import CoreLean.NC4a

@[expose] public section

/-! # `lem:near-cancellation`, Step 4 (part 2): the function `𝗋` on the diagonal

Proof of `lem:near-cancellation`, Step 4: "Let `𝗋(L, Y, L') ≔ (1/i)log(e^{iL}e^{iY}e^{−iL'}) − Y − L + L'`, a holomorphic
function on the polydisc in which the three arguments have norms less than `1/8`, bounded there by a number `C` and
vanishing to the second order at `0`. [...] the function `(L, Y₀) ↦ 𝗋(L, Y₀, L + Y₀)` vanishes for `L = 0` and for
`Y₀ = 0`, so that [...] it is at most `C‖L‖‖Y₀‖` for `‖L‖, ‖Y₀‖ ≤ 1/32`." With `Φ(L, w) ≔ 𝗋(L, Y₀ + w, L + Y₀)`, so that
`N(c) = Φ(L_n, Δ(c))` at a bond of `Q`, we prove on the polydisc `‖Y₀‖ ≤ 1/1024`, `‖L‖ ≤ 1/64`, `‖w‖ ≤ 1/1024` (the
radius `1/64` in `L` is needed, `‖L_n‖ ≤ 20Rhα ≤ 1/204`):
* `psi_sub_left`, `psi_sub_right`: the Lipschitz bounds of `Ψ` in each argument (`psi_lipschitz`);
* `Phi_zero_bound`: `‖Φ(L, 0)‖ ≤ 1536‖L‖‖Y₀‖` (`Ψ(L', −L') = 0`, `‖Ψ(L, Y₀) − L − Y₀‖ ≤ 256‖L‖‖Y₀‖`; the core's mixed
  Cauchy estimate, here by algebra);
* `Phi_lip`: `‖Φ(L, w') − Φ(L, w)‖ ≤ 1536(‖L‖ + ‖Y₀‖)‖w' − w‖`;
* `Phi_crude`: `‖Φ(L, w)‖ ≤ 1/4`;
* `Phi_analyticAt`: `Φ` is holomorphic in `(L, w)` there (`analyticOnNhd_psi`).
* `Phi`, `psi_sub_left`, `psi_sub_right`, `Phi_zero_bound`, `Phi_lip`, `Phi_crude`, `Phi_analyticAt`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `Φ(L, w) = 𝗋(L, Y₀ + w, L + Y₀)`. -/
def Phi (Y₀ L w : Mat) : Mat := rfun L (Y₀ + w) (L + Y₀)

theorem psi_sub_right {X Y Y' : Mat} (hX : ‖X‖ ≤ 1 / 32) (hY : ‖Y‖ ≤ 1 / 32) (hY' : ‖Y'‖ ≤ 1 / 32) :
    ‖psi X Y' - psi X Y - (Y' - Y)‖ ≤ 256 * ‖X‖ * ‖Y' - Y‖ := by
  have h := psi_lipschitz hX hY hX hY'
  rw [sub_self, norm_zero, mul_zero, zero_add, sub_zero] at h
  linarith only [h]

theorem psi_sub_left {X X' Y : Mat} (hX : ‖X‖ ≤ 1 / 32) (hX' : ‖X'‖ ≤ 1 / 32) (hY : ‖Y‖ ≤ 1 / 32) :
    ‖psi X' Y - psi X Y - (X' - X)‖ ≤ 256 * ‖Y‖ * ‖X' - X‖ := by
  have h := psi_lipschitz hX hY hX' hY
  rw [sub_self, sub_zero, norm_zero, mul_zero, add_zero] at h
  linarith only [h]

/-- The norm of `Ψ(L, Y)` for small arguments. -/
theorem psi_small {L Y : Mat} (hL : ‖L‖ ≤ 1 / 64) (hY : ‖Y‖ ≤ 1 / 512) :
    ‖psi L Y‖ ≤ ‖L‖ + ‖Y‖ + 256 * ‖L‖ * ‖Y‖ ∧ ‖psi L Y‖ ≤ 1 / 32 := by
  have h := SpaceStability.complex_part (X := L) (Y := Y) (by linarith only [hL]) (by linarith only [hY])
  have h2 := norm_le_insert' (psi L Y - Y) L
  have h3 := norm_le_insert' (psi L Y) Y
  have h1 : ‖psi L Y‖ ≤ ‖L‖ + ‖Y‖ + 256 * ‖L‖ * ‖Y‖ := by
    have e : psi L Y - Y - L = psi L Y - Y - L := rfl
    linarith only [h, h2, h3]
  refine ⟨h1, h1.trans ?_⟩
  have hm : ‖L‖ * ‖Y‖ ≤ 1 / 64 * (1 / 512) := mul_le_mul hL hY (norm_nonneg _) (by norm_num)
  linarith only [hm, hL, hY]

/-- **`‖Φ(L, 0)‖ ≤ 1536‖L‖‖Y₀‖`**. -/
theorem Phi_zero_bound {Y₀ L : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (hL : ‖L‖ ≤ 1 / 64) :
    ‖Phi Y₀ L 0‖ ≤ 1536 * ‖L‖ * ‖Y₀‖ := by
  unfold Phi rfun
  rw [add_zero]
  have hL' : ‖L + Y₀‖ ≤ 1 / 64 + 1 / 1024 := (norm_add_le _ _).trans (add_le_add hL hY)
  obtain ⟨hP1, hP2⟩ := psi_small hL (hY.trans (by norm_num))
  have hc := SpaceStability.complex_part (X := L) (Y := Y₀) (by linarith only [hL]) (by linarith only [hY])
  have hs := psi_sub_left (X := L + Y₀) (X' := psi L Y₀) (Y := -(L + Y₀)) (by linarith only [hL'])
    hP2 (by rw [norm_neg]; linarith only [hL'])
  rw [psi_neg_self, sub_zero, norm_neg] at hs
  have e1 : psi L Y₀ - (L + Y₀) = psi L Y₀ - Y₀ - L := by abel
  rw [e1] at hs
  have e2 : psi (psi L Y₀) (-(L + Y₀)) - Y₀ - L + (L + Y₀) =
      (psi (psi L Y₀) (-(L + Y₀)) - (psi L Y₀ - Y₀ - L)) + (psi L Y₀ - Y₀ - L) := by abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  have hm : ‖L + Y₀‖ * ‖psi L Y₀ - Y₀ - L‖ ≤ (1 / 64 + 1 / 1024) * (256 * ‖L‖ * ‖Y₀‖) :=
    mul_le_mul hL' hc (norm_nonneg _) (by norm_num)
  have h0 : 0 ≤ ‖L‖ * ‖Y₀‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith only [hs, hm, hc, h0]

/-- **`‖Φ(L, w') − Φ(L, w)‖ ≤ 1536(‖L‖ + ‖Y₀‖)‖w' − w‖`**. -/
theorem Phi_lip {Y₀ L w w' : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (hL : ‖L‖ ≤ 1 / 64) (hw : ‖w‖ ≤ 1 / 1024)
    (hw' : ‖w'‖ ≤ 1 / 1024) : ‖Phi Y₀ L w' - Phi Y₀ L w‖ ≤ 1536 * (‖L‖ + ‖Y₀‖) * ‖w' - w‖ := by
  unfold Phi rfun
  have hYw : ‖Y₀ + w‖ ≤ 1 / 512 := (norm_add_le _ _).trans (by linarith only [hY, hw])
  have hYw' : ‖Y₀ + w'‖ ≤ 1 / 512 := (norm_add_le _ _).trans (by linarith only [hY, hw'])
  have hL' : ‖L + Y₀‖ ≤ ‖L‖ + ‖Y₀‖ := norm_add_le _ _
  obtain ⟨-, hP⟩ := psi_small hL hYw
  obtain ⟨-, hP'⟩ := psi_small hL hYw'
  have h1 := psi_sub_right (X := L) (Y := Y₀ + w) (Y' := Y₀ + w') (by linarith only [hL])
    (by linarith only [hYw]) (by linarith only [hYw'])
  have h2 := psi_sub_left (X := psi L (Y₀ + w)) (X' := psi L (Y₀ + w')) (Y := -(L + Y₀)) hP hP'
    (by rw [norm_neg]; linarith only [hL', hL, hY])
  rw [norm_neg] at h2
  have ew : Y₀ + w' - (Y₀ + w) = w' - w := by abel
  rw [ew] at h1
  have hPP : ‖psi L (Y₀ + w') - psi L (Y₀ + w)‖ ≤ 5 * ‖w' - w‖ := by
    have := norm_le_insert' (psi L (Y₀ + w') - psi L (Y₀ + w)) (w' - w)
    have hm : 256 * ‖L‖ * ‖w' - w‖ ≤ 4 * ‖w' - w‖ := by nlinarith only [hL, norm_nonneg (w' - w)]
    linarith only [this, h1, hm]
  have e : psi (psi L (Y₀ + w')) (-(L + Y₀)) - (Y₀ + w') - L + (L + Y₀) -
      (psi (psi L (Y₀ + w)) (-(L + Y₀)) - (Y₀ + w) - L + (L + Y₀)) =
      (psi (psi L (Y₀ + w')) (-(L + Y₀)) - psi (psi L (Y₀ + w)) (-(L + Y₀)) -
        (psi L (Y₀ + w') - psi L (Y₀ + w))) + (psi L (Y₀ + w') - psi L (Y₀ + w) - (w' - w)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hm2 : ‖L + Y₀‖ * ‖psi L (Y₀ + w') - psi L (Y₀ + w)‖ ≤ (‖L‖ + ‖Y₀‖) * (5 * ‖w' - w‖) :=
    mul_le_mul hL' hPP (norm_nonneg _) (by positivity)
  have h0 : 0 ≤ ‖Y₀‖ * ‖w' - w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith only [h1, h2, hm2, h0, norm_nonneg L, norm_nonneg (w' - w)]

/-- A crude bound: `‖Φ(L, w)‖ ≤ 1/4`. -/
theorem Phi_crude {Y₀ L w : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (hL : ‖L‖ ≤ 1 / 64) (hw : ‖w‖ ≤ 1 / 1024) :
    ‖Phi Y₀ L w‖ ≤ 1 / 4 := by
  have h := Phi_lip hY hL (norm_zero.le.trans (by norm_num)) hw
  have h0 := Phi_zero_bound hY hL
  rw [sub_zero] at h
  have h1 := norm_le_insert' (Phi Y₀ L w) (Phi Y₀ L 0)
  have hm1 : 1536 * ‖L‖ * ‖Y₀‖ ≤ 1536 * (1 / 64) * (1 / 1024) := by
    have := mul_le_mul hL hY (norm_nonneg _) (by norm_num)
    nlinarith only [this]
  have hm2 : 1536 * (‖L‖ + ‖Y₀‖) * ‖w‖ ≤ 1536 * (1 / 64 + 1 / 1024) * (1 / 1024) := by
    have := mul_le_mul (add_le_add hL hY) hw (norm_nonneg _) (by norm_num)
    nlinarith only [this]
  linarith only [h, h0, h1, hm1, hm2]

/-- **`Φ` is holomorphic** in `(L, w)` on the polydisc. -/
theorem Phi_analyticAt {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) {L w : Mat} (hL : ‖L‖ < 1 / 32) (hw : ‖w‖ < 1 / 32) :
    AnalyticAt ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L, w) := by
  have hlog := log_two_gt_eighth
  have hA := analyticOnNhd_psi (N := N)
  -- the inner `Ψ(L, Y₀ + w)`
  have hin : AnalyticAt ℂ (fun p : Mat × Mat => ((p.1, Y₀ + p.2) : Mat × Mat)) (L, w) :=
    analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)
  have hYw : ‖Y₀ + w‖ < 1 / 16 := lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hY, hw])
  have hm1 : ((L, Y₀ + w) : Mat × Mat) ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := by
    show ‖L‖ + ‖Y₀ + w‖ < Real.log 2
    linarith only [hL, hYw, hlog]
  have h1 : AnalyticAt ℂ (fun p : Mat × Mat => psi p.1 (Y₀ + p.2)) (L, w) :=
    AnalyticAt.comp (g := fun v : Mat × Mat => psi v.1 v.2) (f := fun p : Mat × Mat => ((p.1, Y₀ + p.2) : Mat × Mat))
      (hA (L, Y₀ + w) hm1) hin
  -- the outer `Ψ(Ψ(L, Y₀ + w), −(L + Y₀))`
  have hP : ‖psi L (Y₀ + w)‖ ≤ 3 / 2 * (‖L‖ + ‖Y₀ + w‖) := norm_psi_le_mul (by linarith only [hL, hYw])
  have hout : AnalyticAt ℂ (fun p : Mat × Mat => ((psi p.1 (Y₀ + p.2), -(p.1 + Y₀)) : Mat × Mat)) (L, w) :=
    h1.prod ((analyticAt_fst.add analyticAt_const).neg)
  have hLY : ‖-(L + Y₀)‖ < 1 / 16 := by
    rw [norm_neg]; exact lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hL, hY])
  have hm2 : ((psi L (Y₀ + w), -(L + Y₀)) : Mat × Mat) ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := by
    show ‖psi L (Y₀ + w)‖ + ‖-(L + Y₀)‖ < Real.log 2
    have hl2 := Real.log_two_gt_d9
    norm_num at hl2
    linarith only [hP, hLY, hL, hYw, hl2]
  have h2 : AnalyticAt ℂ (fun p : Mat × Mat => psi (psi p.1 (Y₀ + p.2)) (-(p.1 + Y₀))) (L, w) :=
    AnalyticAt.comp (g := fun v : Mat × Mat => psi v.1 v.2)
      (f := fun p : Mat × Mat => ((psi p.1 (Y₀ + p.2), -(p.1 + Y₀)) : Mat × Mat)) (hA _ hm2) hout
  exact ((h2.sub (analyticAt_const.add analyticAt_snd)).sub analyticAt_fst).add (analyticAt_fst.add analyticAt_const)

end RetainedNear
end CoreLean

end
