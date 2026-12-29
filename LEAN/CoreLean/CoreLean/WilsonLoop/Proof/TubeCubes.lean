module

public import CoreLean.WilsonLoop.Proof.StoppingIndex
public import CoreLean.WilsonLoop.Proof.Tube

/-!
# The cube sizes of two scales

The cube sizes `R^{[n]}` are defined in `CoreLean.WilsonLoop.StoppingData` for all couplings
`ḡ` at once, because the stopping index of the statement of Theorem 1.5 is a function of `ḡ`.
This file first connects them with the tubes: a tube, with the exponents `m` and `r`, gives the
numbers of a `StoppingData`, and the number `u` of the two is the same.

It then proves [WL] `lem:tube-cubes`(iii) (`eq:tube-two-nine`), which compares the cube sizes
of two scales of a tube: for `m < n`,

`R_m ≤ L (1 + ĝ_n² b' (n - m))^{β₀} R_n` and `R_m ≤ (L + 1) (n - m)^{β₀} R_n`.

In terms of the number `a` of steps between the scale `n` and the unit scale and of
`s = n - m`, with `u = ĝ⁻² = ḡ⁻² + b' a + C_W`, this reads
`R^{[a + s]} ≤ L (1 + b' s / u)^{β₀} R^{[a]}`.

## Main definitions

* `CoreLean.WilsonLoop.Tube.toStoppingData`: the numbers `m`, `r`, `b'`, `C_W` of a tube.

## Main results

* `CoreLean.WilsonLoop.Tube.upper_toStoppingData`: the two definitions of `u` agree.
* `CoreLean.WilsonLoop.StoppingData.upper_add`: `u_m = u_n (1 + ĝ_n² b' (n - m))`.
* `CoreLean.WilsonLoop.StoppingData.cubeSize_add_le`,
  `CoreLean.WilsonLoop.StoppingData.cubeSize_add_le_succ_mul_rpow`: the two inequalities.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Tube

variable {𝔠 : TubeClass} (T : Tube 𝔠) {L : ℕ}

/-- The numbers of a tube on which the cube sizes and the stopping index depend, with the
exponents `m` of the block size and `r` of the cube sizes. -/
def toStoppingData (m r : ℕ) (hL : 2 ≤ L) : StoppingData L where
  m := m
  r := r
  b' := T.b'
  CW := T.CW
  two_le_L := hL
  b'_nonneg := T.b'_pos.le
  CW_nonneg := T.CW_nonneg

/-- The number `u = ḡ⁻² + b' n + C_W` of `CoreLean.WilsonLoop.StoppingData.upper`, at the coupling
of the tube, is the upper end of the window of the tube. -/
@[simp]
theorem upper_toStoppingData (m r : ℕ) (hL : 2 ≤ L) (n : ℕ) :
    (T.toStoppingData m r hL).upper T.gbar n = T.upper n :=
  rfl

/-- `ḡ ≤ γ` for the coupling of a tube: `ḡ⁻² ≥ γ⁻² + C_W ≥ γ⁻²` ([WL] `eq:tube-class`). -/
theorem gbar_le_gamma : T.gbar ≤ 𝔠.γ := by
  have h := T.coupling_le_gamma (n := 0) (x := T.t) (by simp [Tube.lower, T.CW_nonneg])
  rwa [T.inv_sqrt_t] at h

/-- `ḡ ≤ 1` for the coupling of a tube with `γ ≤ 1`. -/
theorem gbar_le_one (hγ : 𝔠.γ ≤ 1) : T.gbar ≤ 1 :=
  T.gbar_le_gamma.trans hγ

end Tube

namespace StoppingData

variable {L : ℕ} {D : StoppingData L} {gbar : ℝ}

/-- `u_m = u_n + b' (n - m)` ([WL], the proof of `lem:tube-couplings`(iii)). -/
theorem upper_add (a s : ℕ) : D.upper gbar (a + s) = D.upper gbar a + D.b' * s := by
  unfold upper
  push_cast
  ring

/-- The cube sizes are at least `L` if `log u > 1` and `r ≥ 1`: then `(log u)^r > 1 = L^0`
([WL] `lem:tube-cubes`(i), where `log u ≥ log γ⁻² > 1`). -/
theorem one_le_cubeExp_of_one_lt_log (hr : 1 ≤ D.r) {n : ℕ}
    (hlog : 1 < Real.log (D.upper gbar n)) : 1 ≤ D.cubeExp gbar n := by
  by_contra hcon
  have h1 := StoppingData.log_pow_le_cubeSize (D := D) (gbar := gbar) n
  rw [StoppingData.cubeSize, show D.cubeExp gbar n = 0 by omega, pow_zero, Nat.cast_one] at h1
  have h2 : Real.log (D.upper gbar n) ≤ Real.log (D.upper gbar n) ^ D.r :=
    le_self_pow₀ hlog.le (by omega)
  linarith

variable (hg : 0 < gbar) (hg1 : gbar ≤ 1)
include hg hg1

/-- **[WL] `lem:tube-cubes`(iii)**, the first inequality of `eq:tube-two-nine`:
`R_m ≤ L (1 + ĝ_n² b' (n - m))^{β₀} R_n`, if `log ĝ_n⁻² ≥ 1` and `r / log ĝ_n⁻² ≤ β₀`
(in [WL], `r / log γ⁻² ≤ β₀` by the second condition of `eq:gamma-conditions`). -/
theorem cubeSize_add_le {β₀ : ℝ} (a s : ℕ)
    (hlog : 1 ≤ Real.log (D.upper gbar a))
    (hβ : (D.r : ℝ) ≤ β₀ * Real.log (D.upper gbar a)) :
    (D.cubeSize gbar (a + s) : ℝ) ≤
      L * (1 + D.b' * s / D.upper gbar a) ^ β₀ * D.cubeSize gbar a := by
  have hu : 0 < D.upper gbar a := lt_of_lt_of_le one_pos (one_le_upper hg hg1 a)
  have hy : 0 ≤ D.b' * s / D.upper gbar a :=
    div_nonneg (mul_nonneg D.b'_nonneg (Nat.cast_nonneg s)) hu.le
  have hL : (0 : ℝ) < L := by linarith [D.one_lt_L]
  have hmono : Real.log (D.upper gbar a) ≤ Real.log (D.upper gbar (a + s)) :=
    Real.log_le_log hu (upper_mono (Nat.le_add_right a s))
  -- `log u_m = log u_n + log (1 + ĝ_n² b' (n - m))`
  have hsplit : Real.log (D.upper gbar (a + s)) =
      Real.log (D.upper gbar a) + Real.log (1 + D.b' * s / D.upper gbar a) := by
    rw [← Real.log_mul hu.ne' (by linarith), upper_add]
    congr 1
    field_simp
  have hpow := rpow_le_of_le_add_log (lam := Real.log (D.upper gbar a))
    (mu := Real.log (D.upper gbar (a + s))) (c := 1 + D.b' * s / D.upper gbar a)
    (p := (D.r : ℝ)) (e := β₀) (by linarith) (by linarith) (by linarith) hsplit.le
    (Nat.cast_nonneg _) hβ
  rw [Real.rpow_natCast, Real.rpow_natCast] at hpow
  have h1 : (1 : ℝ) ≤ Real.log (D.upper gbar (a + s)) ^ D.r := one_le_pow₀ (hlog.trans hmono)
  have h2 := (cubeSize_lt (D := D) (a + s) h1).le
  have h3 := log_pow_le_cubeSize (D := D) (gbar := gbar) a
  have hc : 0 ≤ (1 + D.b' * s / D.upper gbar a) ^ β₀ := Real.rpow_nonneg (by linarith) _
  calc (D.cubeSize gbar (a + s) : ℝ) ≤ L * Real.log (D.upper gbar (a + s)) ^ D.r := h2
    _ ≤ L * ((1 + D.b' * s / D.upper gbar a) ^ β₀ * Real.log (D.upper gbar a) ^ D.r) :=
        mul_le_mul_of_nonneg_left hpow hL.le
    _ ≤ L * ((1 + D.b' * s / D.upper gbar a) ^ β₀ * D.cubeSize gbar a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hc) hL.le
    _ = L * (1 + D.b' * s / D.upper gbar a) ^ β₀ * D.cubeSize gbar a := by ring

/-- **[WL] `lem:tube-cubes`(iii)**, the second inequality of `eq:tube-two-nine`:
`R_m ≤ (L + 1) (n - m)^{β₀} R_n` for `m < n`, with `β₀ ∈ [0, 1]`.

[WL] derives it from the fifth condition of `eq:gamma-conditions`.  Here it follows from the
first inequality under the condition `hsmall`, `b' ĝ_n² ≤ 1 / L`, which is not among the
conditions of [WL] but is of the same kind: it holds for `γ` small, since
`b' ĝ_n² ≤ b^* γ²`. -/
theorem cubeSize_add_le_succ_mul_rpow {β₀ : ℝ} (hβ0 : 0 ≤ β₀)
    (hβ1 : β₀ ≤ 1) (a : ℕ) {s : ℕ} (hs : 1 ≤ s) (hlog : 1 ≤ Real.log (D.upper gbar a))
    (hβ : (D.r : ℝ) ≤ β₀ * Real.log (D.upper gbar a))
    (hsmall : D.b' * L ≤ D.upper gbar a) :
    (D.cubeSize gbar (a + s) : ℝ) ≤ (L + 1) * (s : ℝ) ^ β₀ * D.cubeSize gbar a := by
  have hu : 0 < D.upper gbar a := lt_of_lt_of_le one_pos (one_le_upper hg hg1 a)
  have hL : (0 : ℝ) < L := by linarith [D.one_lt_L]
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hx : 0 ≤ D.b' / D.upper gbar a := div_nonneg D.b'_nonneg hu.le
  have hxL : D.b' / D.upper gbar a ≤ 1 / L := by
    rw [div_le_div_iff₀ hu hL]
    linarith
  -- `(1 + b' s / u)^{β₀} ≤ (1 + 1 / L) s^{β₀}`
  have h1 : 1 + D.b' * s / D.upper gbar a ≤ (1 + D.b' / D.upper gbar a) * s := by
    have e : D.b' * s / D.upper gbar a = D.b' / D.upper gbar a * s := by ring
    rw [e]
    nlinarith
  have h2 : (1 + D.b' * s / D.upper gbar a) ^ β₀ ≤ (1 + 1 / (L : ℝ)) * (s : ℝ) ^ β₀ := by
    calc (1 + D.b' * s / D.upper gbar a) ^ β₀
        ≤ ((1 + D.b' / D.upper gbar a) * s) ^ β₀ :=
          Real.rpow_le_rpow
            (by have := div_nonneg (mul_nonneg D.b'_nonneg (Nat.cast_nonneg s)) hu.le; linarith)
            h1 hβ0
      _ = (1 + D.b' / D.upper gbar a) ^ β₀ * (s : ℝ) ^ β₀ :=
          Real.mul_rpow (by linarith) (by linarith)
      _ ≤ (1 + D.b' / D.upper gbar a) ^ (1 : ℝ) * (s : ℝ) ^ β₀ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1) (Real.rpow_nonneg (by linarith) _)
      _ ≤ (1 + 1 / (L : ℝ)) * (s : ℝ) ^ β₀ := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  have h3 := cubeSize_add_le (D := D) hg hg1 a s hlog hβ
  have hR : (0 : ℝ) ≤ D.cubeSize gbar a := Nat.cast_nonneg _
  calc (D.cubeSize gbar (a + s) : ℝ)
      ≤ L * (1 + D.b' * s / D.upper gbar a) ^ β₀ * D.cubeSize gbar a := h3
    _ ≤ L * ((1 + 1 / (L : ℝ)) * (s : ℝ) ^ β₀) * D.cubeSize gbar a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hL.le) hR
    _ = (L + 1) * (s : ℝ) ^ β₀ * D.cubeSize gbar a := by
        field_simp

end StoppingData

end WilsonLoop

end CoreLean
