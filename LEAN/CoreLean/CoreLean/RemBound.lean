module

public import CoreLean.RemainderTaylor

@[expose] public section

/-! # `lem:remainder-local`(iii), RL6b: the bound of the form `𝒬(Y; A)`

The proof of `lem:remainder-local`(iii): "For the terms of `𝐕_g(Y)`, `F = g⁻²C'M⁴e^{-(κ₁−1)#(Y∖Y_c(□))}` for a cube and
`F = g⁻²CL⁴r_*²` for a block …; there are at most `2⁴#(Y)` cubes `□` with `Y_c(□) ⊂ Y`, and at most `C#(Y)` blocks with
`Y_y = Y`, the latter only for `#(Y) ≤ 2⁴`. With `#(Y∖Y_c(□)) = #(Y) − 4⁴`, `r_*^{-3} = c_rl^{-3}e^{384κ₁}`, and
`#(Y)e^{−#(Y)} ≤ 1`, the terms of the cubes contribute at most `C''c_rl^{-3}e^{384κ₁}e^{256(κ₁−1)}M⁴g‖A‖e^{−(κ₁−2)#(Y)}` …
Both are at most the first bound of `eq:remainder-local-bounds`."

Here the block terms carry a uniform bound `C₀` (`|G_y| ≤ 3(2h + 1)⁴`), which suffices, and the number of the blocks
with `Y_y = Y` is at most `C_BM⁴#(Y)`: a cube of `π_n` contains `(M/L)⁴` points of `T^{(n+1)}` (F600; the core counts
`C#(Y)`). For `κ₁ ≥ 2`:
* `exp_count_le`: `n·e^{−(κ₁−1)n} ≤ e^{−(κ₁−2)n}`;
* `Q_bound`: `‖𝒬(Y; A)(b, b')‖ ≤ C_rl·e^{640κ₁}M⁴g‖A‖e^{−(κ₁−2)#(Y)}`, with
  `C_rl = 243c^{-3}(2⁴C'e^{256} + C_BC₀e^{32})` (`r_* = ce^{−128κ₁}`, `R = r_*/g`). -/

open Metric Set

noncomputable section

namespace CoreLean
namespace RemainderLocal

/-- **`n e^{−(κ−1)n} ≤ e^{−(κ−2)n}`.** -/
lemma exp_count_le (κ : ℝ) (n : ℕ) : (n : ℝ) * Real.exp (-(κ - 1) * n) ≤ Real.exp (-(κ - 2) * n) := by
  have h1 : (n : ℝ) ≤ Real.exp n := by
    have := Real.add_one_le_exp (n : ℝ)
    linarith
  calc (n : ℝ) * Real.exp (-(κ - 1) * n) ≤ Real.exp n * Real.exp (-(κ - 1) * n) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(κ - 2) * n) := by rw [← Real.exp_add]; ring_nf

/-- **The bound of `𝒬(Y; A)`** from the bounds and the counts of the terms (see the module documentation). -/
theorem Q_bound {κ₁ c g M C' C₀ CB : ℝ} (hκ : 2 ≤ κ₁) (hc : 0 < c) (hg : 0 < g) (hM : 1 ≤ M) (hC' : 0 ≤ C')
    (hC₀ : 0 ≤ C₀) (hCB : 0 ≤ CB) (nY : ℕ) (nC nB : ℕ) (hnC : nC ≤ 16 * nY) (hnB : nB ≤ CB * M ^ 4 * nY)
    (hB16 : 0 < nB → nY ≤ 16) {a : ℝ} (ha : 0 ≤ a) :
    let r := c * Real.exp (-(128 * κ₁))
    let R := r / g
    nC * (g⁻¹ ^ 2 * (243 * (C' * M ^ 4 * Real.exp (-(κ₁ - 1) * ((nY : ℝ) - 256))) * a / R ^ 3)) +
        nB * (g⁻¹ ^ 2 * (243 * C₀ * a / R ^ 3)) ≤
      243 * c⁻¹ ^ 3 * (16 * C' * Real.exp 256 + CB * C₀ * Real.exp 32) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) *
        Real.exp (-(κ₁ - 2) * nY) := by
  intro r R
  have hr : 0 < r := by positivity
  set E := Real.exp (384 * κ₁) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hR3 : R ^ 3 = c ^ 3 / (E * g ^ 3) := by
    have h1 : Real.exp (-(128 * κ₁)) ^ 3 = E⁻¹ := by
      rw [← Real.exp_nat_mul, hEdef, ← Real.exp_neg]; push_cast; ring_nf
    simp only [R, r, div_pow, mul_pow, h1]
    field_simp
  have hM4 : (1 : ℝ) ≤ M ^ 4 := one_le_pow₀ hM
  -- the cubes
  have hcube : nC * (g⁻¹ ^ 2 * (243 * (C' * M ^ 4 * Real.exp (-(κ₁ - 1) * ((nY : ℝ) - 256))) * a / R ^ 3)) ≤
      243 * c⁻¹ ^ 3 * (16 * C' * Real.exp 256) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) * Real.exp (-(κ₁ - 2) * nY) := by
    have hcnt := exp_count_le κ₁ nY
    have e1 : g⁻¹ ^ 2 * (243 * (C' * M ^ 4 * Real.exp (-(κ₁ - 1) * ((nY : ℝ) - 256))) * a / R ^ 3) =
        243 * c⁻¹ ^ 3 * C' * Real.exp (256 * κ₁ - 256) * Real.exp (384 * κ₁) * M ^ 4 * (g * a) *
          Real.exp (-(κ₁ - 1) * nY) := by
      rw [hR3]
      have hexp : Real.exp (-(κ₁ - 1) * ((nY : ℝ) - 256)) = Real.exp (256 * κ₁ - 256) * Real.exp (-(κ₁ - 1) * nY) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      field_simp
      rw [hEdef]
      ring_nf
    rw [e1]
    have hnC' : (nC : ℝ) ≤ 16 * nY := by exact_mod_cast hnC
    have hpos : 0 ≤ 243 * c⁻¹ ^ 3 * C' * Real.exp (256 * κ₁ - 256) * Real.exp (384 * κ₁) * M ^ 4 * (g * a) := by
      positivity
    calc (nC : ℝ) * (243 * c⁻¹ ^ 3 * C' * Real.exp (256 * κ₁ - 256) * Real.exp (384 * κ₁) * M ^ 4 * (g * a) *
          Real.exp (-(κ₁ - 1) * nY)) ≤ 16 * (243 * c⁻¹ ^ 3 * C' * Real.exp (256 * κ₁ - 256) * Real.exp (384 * κ₁) *
          M ^ 4 * (g * a)) * ((nY : ℝ) * Real.exp (-(κ₁ - 1) * nY)) := by
          have h0 : 0 ≤ Real.exp (-(κ₁ - 1) * nY) := (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_right hnC' (mul_nonneg hpos h0)]
      _ ≤ 16 * (243 * c⁻¹ ^ 3 * C' * Real.exp (256 * κ₁ - 256) * Real.exp (384 * κ₁) * M ^ 4 * (g * a)) *
          Real.exp (-(κ₁ - 2) * nY) := by gcongr
      _ ≤ 243 * c⁻¹ ^ 3 * (16 * C' * Real.exp 256) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) *
          Real.exp (-(κ₁ - 2) * nY) := by
          have hE : Real.exp (256 * κ₁ - 256) * Real.exp (384 * κ₁) ≤ Real.exp 256 * Real.exp (640 * κ₁) := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
          have h0 : 0 ≤ 243 * c⁻¹ ^ 3 * C' * M ^ 4 * (g * a) * Real.exp (-(κ₁ - 2) * nY) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hE h0]
  -- the blocks
  have hblock : nB * (g⁻¹ ^ 2 * (243 * C₀ * a / R ^ 3)) ≤
      243 * c⁻¹ ^ 3 * (CB * C₀ * Real.exp 32) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) * Real.exp (-(κ₁ - 2) * nY) := by
    rcases Nat.eq_zero_or_pos nB with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]
      positivity
    have h16 := hB16 hpos
    have e1 : g⁻¹ ^ 2 * (243 * C₀ * a / R ^ 3) = 243 * c⁻¹ ^ 3 * C₀ * Real.exp (384 * κ₁) * (g * a) := by
      rw [hR3]
      field_simp
      rw [hEdef]
    rw [e1]
    have hnB' : (nB : ℝ) ≤ CB * M ^ 4 * nY := hnB
    have hnY16 : (nY : ℝ) ≤ 16 := by exact_mod_cast h16
    -- `nY e^{384κ₁} ≤ e^{32} e^{640κ₁} e^{−(κ₁−2)nY}`, `nY ≤ 16`
    have hE : (nY : ℝ) * Real.exp (384 * κ₁) ≤ Real.exp 32 * Real.exp (640 * κ₁) * Real.exp (-(κ₁ - 2) * nY) := by
      have h1 : (nY : ℝ) ≤ Real.exp nY := by have := Real.add_one_le_exp (nY : ℝ); linarith
      rw [← Real.exp_add, ← Real.exp_add]
      calc (nY : ℝ) * Real.exp (384 * κ₁) ≤ Real.exp nY * Real.exp (384 * κ₁) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (nY + 384 * κ₁) := by rw [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    have hpos0 : 0 ≤ 243 * c⁻¹ ^ 3 * C₀ * (g * a) := by positivity
    have hM40 : (0 : ℝ) ≤ M ^ 4 := by positivity
    calc (nB : ℝ) * (243 * c⁻¹ ^ 3 * C₀ * Real.exp (384 * κ₁) * (g * a)) ≤
        CB * M ^ 4 * ((nY : ℝ) * Real.exp (384 * κ₁)) * (243 * c⁻¹ ^ 3 * C₀ * (g * a)) := by
          have h0 : 0 ≤ Real.exp (384 * κ₁) * (243 * c⁻¹ ^ 3 * C₀ * (g * a)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hnB' h0]
      _ ≤ CB * M ^ 4 * (Real.exp 32 * Real.exp (640 * κ₁) * Real.exp (-(κ₁ - 2) * nY)) *
          (243 * c⁻¹ ^ 3 * C₀ * (g * a)) := by
          gcongr
      _ = 243 * c⁻¹ ^ 3 * (CB * C₀ * Real.exp 32) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) *
          Real.exp (-(κ₁ - 2) * nY) := by ring
  calc _ ≤ 243 * c⁻¹ ^ 3 * (16 * C' * Real.exp 256) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) * Real.exp (-(κ₁ - 2) * nY) +
        243 * c⁻¹ ^ 3 * (CB * C₀ * Real.exp 32) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) * Real.exp (-(κ₁ - 2) * nY) :=
        add_le_add hcube hblock
    _ = _ := by ring

end RemainderLocal
end CoreLean
