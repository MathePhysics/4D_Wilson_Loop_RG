module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The stage displacement inside a fixed move radius — Supplement `eq:stage-iteration`

In the stages of a treated component (Supplement `sec:two-run-density-operation`), `Δ_m` is the
maximum link discrepancy of the two runs on the shared layers at stage `m ≤ N`. The one-step
comparison `eq:stage-shift` gives `Δ_m ≤ C (Δ_{m+1} + L^{-κ j})`, but only while the input
`Δ_{m+1}` lies within the fixed move radius `r` of the supported moves. The box comparison gives
`Δ_N ≤ C R_n² L^{-λ h}` at the top stage. Starting at `N` and descending, `eq:stage-iteration`
bounds every `Δ_m` by `C^{N+1} R_n² L^{-λ h} = ξ_n` and so justifies, stage by stage, every use of
the radius; on the retained range `ξ_n` is exponentially small in `K`.

## Main statements

* `le_of_reverse_stage_recursion`: the conditional backward recursion. If the terminal value is at
  most `C b`, the errors are at most `b`, and `(2 C)^{N+1} b ≤ r`, then
  `Δ_m ≤ (2 C)^{N-m+1} b ≤ r` for every `m ≤ N`.
* `pow_le_rpow_mul_log`: at a logarithmic depth `N ≤ A log K`, `x^N ≤ K^{A log x}` for `x ≥ 1`.
* `eventually_stage_displacement_le_exp`: for `N ≤ A log (K + 2)` and
  `b ≤ (K + 2)^A e^{-c K}`, the envelope `(2 C)^{N+1} b` is at most `e^{-c K / 2}`, which is below
  `r`, for all large `K`, uniformly in `N` and `b`.
* `eventually_forall_stage_displacement_le_exp`: the two combined, the form used in
  `eq:stage-iteration`: every `Δ_m` is at most `e^{-c K / 2}` for all large `K`.

## Implementation notes

The constant `C` of `eq:stage-iteration` is existential in the source; the induction doubles it,
`C (x + b) ≤ 2 C x` for `x ≥ b`, so that the error at each stage is absorbed by the propagated
bound. The recursion is applied at stage `m` only after the bound at `m + 1` has placed `Δ_{m+1}`
inside the radius: the hypothesis is the conditional form of `eq:stage-shift`.

The application takes `b = R_n² L^{-λ h}` with its coefficient enlarged to cover the errors
`L^{-κ j}` and the terminal estimate, `h ≥ c₀ K` on the retained range, and the logarithmic depth
`N = O(log ℓ_n)`; these geometric inputs are obligations of the application.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `eq:stage-shift`,
`eq:stage-iteration`, used for `eq:gauge-exp-change` and `prop:two-run-density-operation`.
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- Supplement `eq:stage-iteration`, the conditional backward recursion.

Let `Δ_m ≤ C (Δ_{m+1} + e_m)` hold at every stage `m < N` whose input `Δ_{m+1}` is within the
radius `r` (the form of `eq:stage-shift`), with errors `e_m ≤ b` and terminal value `Δ_N ≤ C b`.
If `(2 C)^{N+1} b ≤ r`, then `Δ_m ≤ (2 C)^{N-m+1} b` and `Δ_m ≤ r` for every `m ≤ N`: descending
from `N`, each stage lies within the radius before the recursion is used at the stage below.

The source writes `C^{N+1}` with an existential `C`; the doubled base absorbs the additive error. -/
theorem le_of_reverse_stage_recursion {N : ℕ} {Δ e : ℕ → ℝ} {C b r : ℝ} (hC : 1 ≤ C)
    (hb : 0 ≤ b) (hr : (2 * C) ^ (N + 1) * b ≤ r) (hN : Δ N ≤ C * b) (he : ∀ m < N, e m ≤ b)
    (hrec : ∀ m < N, Δ (m + 1) ≤ r → Δ m ≤ C * (Δ (m + 1) + e m)) :
    ∀ m ≤ N, Δ m ≤ (2 * C) ^ (N - m + 1) * b ∧ Δ m ≤ r := by
  have h2C : 1 ≤ 2 * C := by linarith
  have hle : ∀ m ≤ N, (2 * C) ^ (N - m + 1) * b ≤ r := fun m _ ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2C (by omega)) hb).trans hr
  suffices h : ∀ m ≤ N, Δ m ≤ (2 * C) ^ (N - m + 1) * b from
    fun m hm ↦ ⟨h m hm, (h m hm).trans (hle m hm)⟩
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self => rw [Nat.sub_self, zero_add, pow_one]; nlinarith
  | of_succ k hk ih =>
    have hpow : 1 ≤ (2 * C) ^ (N - k) := one_le_pow₀ h2C
    have hsucc : N - (k + 1) + 1 = N - k := by omega
    rw [hsucc] at ih
    calc Δ k ≤ C * (Δ (k + 1) + e k) := hrec k hk (ih.trans (hsucc ▸ hle (k + 1) hk))
      _ ≤ C * ((2 * C) ^ (N - k) * b + (2 * C) ^ (N - k) * b) := by
          gcongr
          exact (he k hk).trans (le_mul_of_one_le_left hb hpow)
      _ = (2 * C) ^ (N - k + 1) * b := by ring

/-- A power `x^N` with `x ≥ 1` at a logarithmic depth `N ≤ A log K` is at most the power
`K^{A log x}`: both are `e^{A log x log K}` at the largest depth. -/
theorem pow_le_rpow_mul_log {x A K : ℝ} {N : ℕ} (hx : 1 ≤ x) (hK : 0 < K)
    (hN : (N : ℝ) ≤ A * Real.log K) : x ^ N ≤ K ^ (A * Real.log x) :=
  calc x ^ N = x ^ (N : ℝ) := (Real.rpow_natCast _ N).symm
    _ ≤ x ^ (A * Real.log K) := Real.rpow_le_rpow_of_exponent_le hx hN
    _ = K ^ (A * Real.log x) := by
        rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hK]
        ring_nf

/-- Supplement `eq:stage-iteration`, the size of the envelope on the retained range.

At a depth `N ≤ A log (K + 2)` and for `b ≤ (K + 2)^A e^{-c K}`, the bound `(2 C)^{N+1} b` of
`le_of_reverse_stage_recursion` is at most `e^{-c K / 2}`, and `e^{-c K / 2} ≤ r`, for all large
`K`. The threshold for `K` is chosen before `N` and `b`. -/
theorem eventually_stage_displacement_le_exp (C A : ℝ) {c r : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hr : 0 < r) :
    ∀ᶠ K : ℕ in atTop, ∀ (N : ℕ) (b : ℝ),
      (N : ℝ) ≤ A * Real.log (K + 2) →
      b ≤ (K + 2 : ℝ) ^ A * Real.exp (-c * K) →
      (2 * C) ^ (N + 1) * b ≤ Real.exp (-(c / 2) * K) ∧
        Real.exp (-(c / 2) * K) ≤ r := by
  set p := A * Real.log (2 * C) + A
  have hshift : Tendsto (fun K : ℕ ↦ (K : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hpoly := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c / 2) (half_pos hc)).comp
    hshift).const_mul (2 * C * Real.exp c)
  have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c / 2) (half_pos hc)).comp
    tendsto_natCast_atTop_atTop
  rw [mul_zero] at hpoly
  filter_upwards [hpoly.eventually_le_const one_pos, hexp.eventually_le_const hr] with K hK hKr
  simp only [Function.comp_apply, Real.rpow_zero, one_mul] at hK hKr
  refine fun N b hN hbK ↦ ⟨?_, hKr⟩
  rcases le_total b 0 with hb | hb
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb).trans (Real.exp_pos _).le
  have hK₂ : (0 : ℝ) < K + 2 := by positivity
  have hsplit : Real.exp (-c * K) =
      Real.exp c * Real.exp (-(c / 2) * (K + 2)) * Real.exp (-(c / 2) * K) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc (2 * C) ^ (N + 1) * b
      ≤ 2 * C * (K + 2 : ℝ) ^ (A * Real.log (2 * C)) * ((K + 2 : ℝ) ^ A * Real.exp (-c * K)) := by
        rw [pow_succ', mul_assoc (2 * C), mul_assoc (2 * C)]
        have hpow := pow_le_rpow_mul_log (x := 2 * C) (by linarith) hK₂ hN
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpow hbK hb (by positivity)) (by linarith)
    _ = 2 * C * Real.exp c * ((K + 2 : ℝ) ^ p * Real.exp (-(c / 2) * (K + 2))) *
          Real.exp (-(c / 2) * K) := by
        rw [Real.rpow_add hK₂, hsplit]
        ring
    _ ≤ Real.exp (-(c / 2) * K) := mul_le_of_le_one_left (Real.exp_pos _).le hK

/-- Supplement `eq:stage-iteration`: on the retained range every stage displacement is
exponentially small.

For all large `K`, uniformly in the depth `N ≤ A log (K + 2)`, in `b ≤ (K + 2)^A e^{-c K}` and in
the displacements `Δ` satisfying the conditional recursion of `eq:stage-shift` within the radius
`r`, every `Δ_m` with `m ≤ N` is at most `e^{-c K / 2}`; in particular every use of the radius in
the recursion is justified (`eventually_stage_displacement_le_exp` gives `e^{-c K / 2} ≤ r`). -/
theorem eventually_forall_stage_displacement_le_exp (C A : ℝ) {c r : ℝ} (hC : 1 ≤ C)
    (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ K : ℕ in atTop, ∀ (N : ℕ) (Δ e : ℕ → ℝ) (b : ℝ),
      (N : ℝ) ≤ A * Real.log (K + 2) → 0 ≤ b →
      b ≤ (K + 2 : ℝ) ^ A * Real.exp (-c * K) → Δ N ≤ C * b → (∀ m < N, e m ≤ b) →
      (∀ m < N, Δ (m + 1) ≤ r → Δ m ≤ C * (Δ (m + 1) + e m)) →
      ∀ m ≤ N, Δ m ≤ Real.exp (-(c / 2) * K) := by
  filter_upwards [eventually_stage_displacement_le_exp C A hC hc hr] with K hK
  intro N Δ e b hN hb hbK hΔN he hrec m hm
  obtain ⟨hξ, hξr⟩ := hK N b hN hbK
  calc Δ m ≤ (2 * C) ^ (N - m + 1) * b :=
        (le_of_reverse_stage_recursion hC hb (hξ.trans hξr) hΔN he hrec m hm).1
    _ ≤ (2 * C) ^ (N + 1) * b := by
        gcongr
        exacts [by linarith, by omega]
    _ ≤ Real.exp (-(c / 2) * K) := hξ

end CoreLean.WilsonLoop
