module

public import CoreLean.WilsonLoop.Core.LinearGauge

/-!
# The differences of a field in the linear gauge

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The linear gauge": the first differences of the transform `𝐁^g` of a field `C + b'` by the transformation `g = e^{iμ}` with the linear exponent `μ(x) = Σ_ν C_ν(x - x₀)_ν` are compared with those at `x₀`. A bound of the terms which contain the constants `C` at the two sites separately is not enough, since these are of the second order in `C`. Their leading parts are equal at the two sites and cancel.

* `norm_upsilon_second_diff_le`, `norm_upsilon_increment_sub_le`: the two differences of `Υ(y, c, β) = i⁻¹ log(e^{iy}e^{i(c + β)}e^{-i(y + c)})`.
* `norm_upsilon_step_sub_le`: the first difference of the field at a site and at `x₀`.
-/

@[expose] public section

open Set Metric NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete LatticePaths RelativeAverage RegularAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The second difference of `Υ` in its first argument** at the last argument zero is of the third order: `‖Υ(y + w, c, 0) - Υ(y, c, 0) - Υ(w, c, 0) + Υ(0, c, 0)‖ ≤ 2^{21}‖w‖‖y‖‖c‖`. -/
theorem norm_upsilon_second_diff_zero_le {y w c : Mat} (hy : ‖y‖ < 1 / 128) (hw : ‖w‖ < 1 / 128) (hc : ‖c‖ < 1 / 64) :
    ‖(upsilon (y + w) c 0 - upsilon y c 0) - (upsilon w c 0 - upsilon 0 c 0)‖ ≤ 2 ^ 21 * ‖w‖ * ‖y‖ * ‖c‖ := by
  have hz : ‖(0 : Mat)‖ ≤ 1 / 64 := by rw [norm_zero]; norm_num
  have hz' : ‖(0 : Mat)‖ < 1 / 64 := by rw [norm_zero]; norm_num
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Mat) (Y := Mat) (Z := Mat)
    (f := fun p => ((upsilon (p.1 + w) p.2 0 - upsilon p.1 p.2 0) - (upsilon w p.2 0 - upsilon 0 p.2 0)) - ((upsilon (p.1 + w) 0 0 - upsilon p.1 0 0) - (upsilon w 0 0 - upsilon 0 0 0)))
    (r₁ := 1 / 128) (r₂ := 1 / 64) (M := 2 ^ 8 * ‖w‖) (by norm_num) (by norm_num)
    (fun p hp => by
      have p1 := (mem_ball_zero_iff.1 hp.1).le
      have p2 := (mem_ball_zero_iff.1 hp.2).le
      have p1' : ‖p.1‖ ≤ 1 / 64 := p1.trans (by norm_num)
      have p5 : ‖p.1 + w‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [hw, p1])
      have q1 : DifferentiableAt ℂ (fun p : Mat × Mat => p.1 + w) p := differentiableAt_fst.add (differentiableAt_const w)
      have hw' : ‖w‖ ≤ 1 / 64 := hw.le.trans (by norm_num)
      have k : ∀ {f : Mat × Mat → Mat}, DifferentiableAt ℂ f p → ‖f p‖ ≤ 1 / 64 → DifferentiableAt ℂ (fun p => upsilon (f p) p.2 0) p := fun hf h => differentiableAt_upsilon hf differentiableAt_snd (differentiableAt_const _) h p2 hz
      have k0 : ∀ {f : Mat × Mat → Mat}, DifferentiableAt ℂ f p → ‖f p‖ ≤ 1 / 64 → DifferentiableAt ℂ (fun p => upsilon (f p) 0 0) p := fun hf h => differentiableAt_upsilon hf (differentiableAt_const _) (differentiableAt_const _) h hz hz
      exact ((((k q1 p5).sub (k differentiableAt_fst p1')).sub ((k (differentiableAt_const w) hw').sub (k (differentiableAt_const 0) hz))).sub (((k0 q1 p5).sub (k0 differentiableAt_fst p1')).sub (differentiableAt_const _))).differentiableWithinAt)
    (fun x hx q hq => by
      have p1 := (mem_ball_zero_iff.1 hx).le
      have p2 := mem_ball_zero_iff.1 hq
      have b1 := norm_upsilon_add_sub_le p1 hw p2 hz'
      have b2 := norm_upsilon_add_sub_le (y := (0 : Mat)) (by rw [norm_zero]; norm_num) hw p2 hz'
      have e0 : ∀ u : Mat, ‖u‖ < 1 / 4 → upsilon u 0 0 = 0 := fun u hu => upsilon_zero_right hu
      have n1 : ‖x + w‖ < 1 / 4 := (norm_add_le _ _).trans_lt (by linarith only [hw, p1])
      simp only [e0 _ n1, e0 x (p1.trans_lt (by norm_num)), e0 w (hw.trans (by norm_num)), e0 0 (by rw [norm_zero]; norm_num), sub_zero]
      rw [zero_add] at b2
      have c1 := norm_sub_le (upsilon (x + w) q 0 - upsilon x q 0) (upsilon w q 0 - upsilon 0 q 0)
      have m1 : max ‖q‖ ‖(0 : Mat)‖ ≤ 1 / 64 := max_le p2.le hz
      have m2 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 2 ^ 13 * ‖w‖ by positivity)
      linarith only [b1, b2, c1, m2])
  have h2 := h1 (fun x => by simp only [sub_self]) (fun x => by simp only [zero_add, sub_self]) y (mem_ball_zero_iff.2 hy) c (mem_ball_zero_iff.2 hc)
  have e0 : ∀ u : Mat, ‖u‖ < 1 / 4 → upsilon u 0 0 = 0 := fun u hu => upsilon_zero_right hu
  have n1 : ‖y + w‖ < 1 / 4 := (norm_add_le _ _).trans_lt (by linarith only [hw, hy])
  simp only [e0 _ n1, e0 y (hy.trans (by norm_num)), e0 w (hw.trans (by norm_num)), e0 0 (by rw [norm_zero]; norm_num), sub_zero] at h2
  exact h2.trans_eq (by ring)

/-- The increment of `Υ` in its first argument changes with the last argument by at most `2^{13}‖w‖‖β‖`. -/
theorem norm_upsilon_add_sub_zero_le {y w c β : Mat} (hy : ‖y‖ ≤ 1 / 128) (hw : ‖w‖ < 1 / 128) (hc : ‖c‖ ≤ 1 / 64) (hβ : ‖β‖ < 1 / 64) :
    ‖(upsilon (y + w) c β - upsilon y c β) - (upsilon (y + w) c 0 - upsilon y c 0)‖ ≤ 2 ^ 13 * ‖w‖ * ‖β‖ := by
  have hz : ‖(0 : Mat)‖ ≤ 1 / 64 := by rw [norm_zero]; norm_num
  have hy' : ‖y‖ ≤ 1 / 64 := hy.trans (by norm_num)
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Mat) (Y := Mat) (Z := Mat)
    (f := fun p => (upsilon (y + p.1) c p.2 - upsilon y c p.2) - (upsilon (y + p.1) c 0 - upsilon y c 0))
    (r₁ := 1 / 128) (r₂ := 1 / 64) (M := 1) (by norm_num) (by norm_num)
    (fun p hp => by
      have p1 := (mem_ball_zero_iff.1 hp.1).le
      have p2 := (mem_ball_zero_iff.1 hp.2).le
      have p5 : ‖y + p.1‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [hy, p1])
      have q1 : DifferentiableAt ℂ (fun p : Mat × Mat => y + p.1) p := (differentiableAt_const y).add differentiableAt_fst
      exact (((differentiableAt_upsilon q1 (differentiableAt_const _) differentiableAt_snd p5 hc p2).sub
        (differentiableAt_upsilon (differentiableAt_const _) (differentiableAt_const _) differentiableAt_snd hy' hc p2)).sub
        ((differentiableAt_upsilon q1 (differentiableAt_const _) (differentiableAt_const _) p5 hc hz).sub (differentiableAt_const _))).differentiableWithinAt)
    (fun x hx q hq => by
      have p1 := (mem_ball_zero_iff.1 hx).le
      have p2 := (mem_ball_zero_iff.1 hq).le
      have p5 : ‖y + x‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [hy, p1])
      have b1 := norm_upsilon_le p5 hc p2
      have b2 := norm_upsilon_le hy' hc p2
      have b3 := norm_upsilon_le p5 hc hz
      have b4 := norm_upsilon_le hy' hc hz
      have c1 := norm_sub_le (upsilon (y + x) c q - upsilon y c q) (upsilon (y + x) c 0 - upsilon y c 0)
      have c2 := norm_sub_le (upsilon (y + x) c q) (upsilon y c q)
      have c3 := norm_sub_le (upsilon (y + x) c 0) (upsilon y c 0)
      show ‖(upsilon (y + x) c q - upsilon y c q) - (upsilon (y + x) c 0 - upsilon y c 0)‖ ≤ 1
      linarith only [b1, b2, b3, b4, c1, c2, c3])
  have h2 := h1 (fun x => by simp only [sub_self]) (fun x => by simp only [add_zero, sub_self]) w (mem_ball_zero_iff.2 hw) β (mem_ball_zero_iff.2 hβ)
  exact h2.trans_eq (by ring)

/-- **The increment of `Υ` in its first argument** at `(y, β)` and at `(0, 0)`: the difference is at most `2^{21}‖w‖‖y‖‖c‖ + 2^{13}‖w‖‖β‖`. -/
theorem norm_upsilon_second_diff_le {y w c β : Mat} (hy : ‖y‖ < 1 / 128) (hw : ‖w‖ < 1 / 128) (hc : ‖c‖ < 1 / 64) (hβ : ‖β‖ < 1 / 64) :
    ‖(upsilon (y + w) c β - upsilon y c β) - (upsilon w c 0 - upsilon 0 c 0)‖ ≤ 2 ^ 21 * ‖w‖ * ‖y‖ * ‖c‖ + 2 ^ 13 * ‖w‖ * ‖β‖ := by
  have h1 := norm_upsilon_second_diff_zero_le hy hw hc
  have h2 := norm_upsilon_add_sub_zero_le hy.le hw hc.le hβ
  have h3 := norm_add_le ((upsilon (y + w) c β - upsilon y c β) - (upsilon (y + w) c 0 - upsilon y c 0)) ((upsilon (y + w) c 0 - upsilon y c 0) - (upsilon w c 0 - upsilon 0 c 0))
  rw [sub_add_sub_cancel] at h3
  linarith only [h1, h2, h3]

/-- **The increment of `Υ` in its last argument** at `(y, β)` and at `(0, 0)`: the difference is at most `2^5‖δ - δ₀‖ + 2^{14}‖δ₀‖ max(‖y‖, ‖β‖)`. -/
theorem norm_upsilon_increment_sub_le {y c β δ δ₀ : Mat} (hy : ‖y‖ < 1 / 256) (hc : ‖c‖ < 1 / 64) (hβ : ‖β‖ < 1 / 256) (hδ : ‖δ‖ < 1 / 256) (hδ₀ : ‖δ₀‖ < 1 / 256) :
    ‖(upsilon y c (β + δ) - upsilon y c β) - (upsilon 0 c δ₀ - upsilon 0 c 0)‖ ≤ 2 ^ 5 * ‖δ - δ₀‖ + 2 ^ 16 * ‖δ₀‖ * max ‖y‖ ‖β‖ := by
  have hz : ‖(0 : Mat)‖ ≤ 1 / 64 := by rw [norm_zero]; norm_num
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Mat) (Y := Mat × Mat) (Z := Mat)
    (f := fun p => (upsilon p.2.1 c (p.2.2 + p.1) - upsilon p.2.1 c p.2.2) - (upsilon 0 c p.1 - upsilon 0 c 0))
    (r₁ := 1 / 256) (r₂ := 1 / 256) (M := 1) (by norm_num) (by norm_num)
    (fun p hp => by
      have p1 := (mem_ball_zero_iff.1 hp.1).le
      have p2 := (mem_ball_zero_iff.1 hp.2).le
      have p3 : ‖p.2.1‖ ≤ 1 / 64 := ((norm_fst_le _).trans p2).trans (by norm_num)
      have p4 : ‖p.2.2‖ ≤ 1 / 256 := (norm_snd_le _).trans p2
      have p5 : ‖p.2.2 + p.1‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [p4, p1])
      have q3 : DifferentiableAt ℂ (fun p : Mat × Mat × Mat => p.2.1) p := differentiableAt_snd.fst
      have q4 : DifferentiableAt ℂ (fun p : Mat × Mat × Mat => p.2.2) p := differentiableAt_snd.snd
      exact (((differentiableAt_upsilon q3 (differentiableAt_const _) (q4.add differentiableAt_fst) p3 hc.le p5).sub
        (differentiableAt_upsilon q3 (differentiableAt_const _) q4 p3 hc.le (p4.trans (by norm_num)))).sub
        ((differentiableAt_upsilon (differentiableAt_const _) (differentiableAt_const _) differentiableAt_fst hz hc.le (p1.trans (by norm_num))).sub (differentiableAt_const _))).differentiableWithinAt)
    (fun x hx q hq => by
      have p1 := (mem_ball_zero_iff.1 hx).le
      have p2 := (mem_ball_zero_iff.1 hq).le
      have p3 : ‖q.1‖ ≤ 1 / 64 := ((norm_fst_le _).trans p2).trans (by norm_num)
      have p4 : ‖q.2‖ ≤ 1 / 256 := (norm_snd_le _).trans p2
      have p5 : ‖q.2 + x‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [p4, p1])
      have b1 := norm_upsilon_le p3 hc.le p5
      have b2 := norm_upsilon_le p3 hc.le (p4.trans (by norm_num))
      have b3 := norm_upsilon_le hz hc.le (p1.trans (by norm_num))
      have b4 := norm_upsilon_le hz hc.le hz
      have c1 := norm_sub_le (upsilon q.1 c (q.2 + x) - upsilon q.1 c q.2) (upsilon 0 c x - upsilon 0 c 0)
      have c2 := norm_sub_le (upsilon q.1 c (q.2 + x)) (upsilon q.1 c q.2)
      have c3 := norm_sub_le (upsilon 0 c x) (upsilon 0 c 0)
      show ‖(upsilon q.1 c (q.2 + x) - upsilon q.1 c q.2) - (upsilon 0 c x - upsilon 0 c 0)‖ ≤ 1
      linarith only [b1, b2, b3, b4, c1, c2, c3])
  have hm : ‖(y, β)‖ < 1 / 256 := by rw [Prod.norm_def]; exact max_lt hy hβ
  have h2 := h1 (fun x => by simp only [Prod.fst_zero, Prod.snd_zero, zero_add, sub_self]) (fun x => by simp only [add_zero, sub_self]) δ₀ (mem_ball_zero_iff.2 hδ₀) (y, β) (mem_ball_zero_iff.2 hm)
  have s1 : ‖β + δ‖ ≤ 1 / 128 := (norm_add_le _ _).trans (by linarith only [hβ, hδ])
  have s2 : ‖β + δ₀‖ ≤ 1 / 128 := (norm_add_le _ _).trans (by linarith only [hβ, hδ₀])
  have h3 := norm_upsilon_sub_le (hy.trans (by norm_num)) hc s1 s2
  rw [add_sub_add_left_eq_sub] at h3
  have h4 := norm_add_le (upsilon y c (β + δ) - upsilon y c (β + δ₀)) ((upsilon y c (β + δ₀) - upsilon y c β) - (upsilon 0 c δ₀ - upsilon 0 c 0))
  have e : (upsilon y c (β + δ) - upsilon y c (β + δ₀)) + ((upsilon y c (β + δ₀) - upsilon y c β) - (upsilon 0 c δ₀ - upsilon 0 c 0)) = (upsilon y c (β + δ) - upsilon y c β) - (upsilon 0 c δ₀ - upsilon 0 c 0) := by abel
  rw [e] at h4
  refine h4.trans (add_le_add h3 (h2.trans_eq ?_))
  rw [Prod.norm_def]
  ring

/-- **The first difference of the field in the linear gauge at a site and at `x₀`** (Core, the proof of `lem:cell-smooth`, "The linear gauge"): `y` is the exponent at the site, `w` its increment, `c` the constant part, `β` the variable part at the site, and `δ`, `δ₀` are its increments at the site and at `x₀`, where the exponent and the variable part vanish. -/
theorem norm_upsilon_step_sub_le {y w c β δ δ₀ : Mat} (hy : ‖y‖ < 1 / 256) (hw : ‖w‖ < 1 / 256) (hc : ‖c‖ < 1 / 64) (hβ : ‖β‖ < 1 / 256) (hδ : ‖δ‖ < 1 / 256) (hδ₀ : ‖δ₀‖ < 1 / 256) :
    ‖(upsilon (y + w) c (β + δ) - upsilon y c β) - (upsilon w c δ₀ - upsilon 0 c 0)‖ ≤ 2 ^ 21 * ‖w‖ * ‖y‖ * ‖c‖ + 2 ^ 13 * ‖w‖ * (‖β‖ + ‖δ‖ + ‖δ₀‖) + 2 ^ 5 * ‖δ - δ₀‖ + 2 ^ 16 * ‖δ₀‖ * (‖y‖ + ‖β‖) := by
  have s1 : ‖β + δ‖ < 1 / 64 := (norm_add_le _ _).trans_lt (by linarith only [hβ, hδ])
  have h1 := norm_upsilon_second_diff_le (hy.trans (by norm_num)) (hw.trans (by norm_num)) hc s1
  have h2 := norm_upsilon_second_diff_le (y := (0 : Mat)) (by rw [norm_zero]; norm_num) (hw.trans (by norm_num)) hc (hδ₀.trans (by norm_num))
  rw [zero_add, norm_zero, mul_zero, zero_mul, zero_add] at h2
  have h3 := norm_upsilon_increment_sub_le hy hc hβ hδ hδ₀
  have h4 := mul_le_mul_of_nonneg_left (norm_add_le β δ) (show 0 ≤ 2 ^ 13 * ‖w‖ by positivity)
  have h5 := mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg y) (norm_nonneg β)) (show 0 ≤ 2 ^ 16 * ‖δ₀‖ by positivity)
  have e : (upsilon (y + w) c (β + δ) - upsilon y c β) - (upsilon w c δ₀ - upsilon 0 c 0) = ((upsilon (y + w) c (β + δ) - upsilon y c (β + δ)) - (upsilon w c 0 - upsilon 0 c 0)) - ((upsilon w c δ₀ - upsilon 0 c δ₀) - (upsilon w c 0 - upsilon 0 c 0)) + ((upsilon y c (β + δ) - upsilon y c β) - (upsilon 0 c δ₀ - upsilon 0 c 0)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  linarith only [h4, h5]

end CoreLean.WilsonLoop

end
