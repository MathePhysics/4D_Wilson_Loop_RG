module

public import CoreLean.WilsonLoop.RGConstruction
public import CoreLean.WilsonLoop.Proof.InverseSquare

/-!
# The level threshold `q_♯`

The proof of [WL] Theorem 1.5 (Section 11.6) collects the requirements on the coupling which
involve the representations of an ensemble into one number `γ_♯(c) > 0`, nonincreasing in the
constant `c = c_𝒞` of the ensemble, below which the coupling `γ_q` of the stopping scale has to
lie.  The level threshold is then given by [WL] `eq:level-threshold`,

`q_♯(c, ḡ) = max(0, ⌈(γ_♯(c)⁻² - ḡ⁻² + C_W) / b⌉)`.

This file defines it and proves the properties which Theorem 1.5 states: it is nondecreasing in
each argument and, for every `c`, equal to `0` for all sufficiently small `ḡ`.

## Main definitions

* `CoreLean.WilsonLoop.levelThreshold`: the function `q_♯` of [WL] `eq:level-threshold`.
* `CoreLean.WilsonLoop.Constants.ofThreshold`: the constants of Theorem 1.5 with this `q_♯`.

## Main results

* `CoreLean.WilsonLoop.le_of_levelThreshold_le`: [WL] `eq:level-threshold-consequence`,
  `ḡ⁻² + b q - C_W ≥ γ_♯(c)⁻²` for `q ≥ q_♯(c, ḡ)`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The level threshold `q_♯(c, ḡ) = max(0, ⌈(γ_♯(c)⁻² - ḡ⁻² + C_W) / b⌉)` of
[WL] `eq:level-threshold`, for the constants `b` and `C_W` of the coupling flow and the bound
`γ_♯` on the coupling of the stopping scale. -/
def levelThreshold (b CW : ℝ) (γsharp : ℝ → ℝ) (c gbar : ℝ) : ℕ :=
  ⌈((γsharp c) ^ (-2 : ℤ) - gbar ^ (-2 : ℤ) + CW) / b⌉₊

section

variable {b CW : ℝ} {γsharp : ℝ → ℝ}

/-- **`q_♯` does not decrease when the value of the bound decreases**: if
`0 < γ_♯'(c') ≤ γ_♯(c)`, then `q_♯(c, ḡ)` with the bound `γ_♯` is at most `q_♯(c', ḡ)` with the
bound `γ_♯'`.  With one bound `γ_♯`, which does not increase, `q_♯` is nondecreasing in `c`. -/
theorem levelThreshold_le_levelThreshold (hb : 0 < b) {γsharp' : ℝ → ℝ} {c c' : ℝ} (gbar : ℝ)
    (hpos : 0 < γsharp' c') (hle : γsharp' c' ≤ γsharp c) :
    levelThreshold b CW γsharp c gbar ≤ levelThreshold b CW γsharp' c' gbar := by
  unfold levelThreshold
  have := zpow_le_zpow_left_of_nonpos₀ (n := -2) (by norm_num) hpos hle
  gcongr

@[deprecated (since := "2026-12-26")]
alias levelThreshold_mono_left := levelThreshold_le_levelThreshold

/-- `q_♯` is nondecreasing in `ḡ`. -/
theorem levelThreshold_mono_right (hb : 0 < b) (c : ℝ) {g g' : ℝ} (hg : 0 < g) (hgg' : g ≤ g') :
    levelThreshold b CW γsharp c g ≤ levelThreshold b CW γsharp c g' := by
  unfold levelThreshold
  have := zpow_le_zpow_left_of_nonpos₀ (n := -2) (by norm_num) hg hgg'
  gcongr

/-- `q_♯(c, ḡ) = 0` as soon as `ḡ⁻² ≥ γ_♯(c)⁻² + C_W`. -/
theorem levelThreshold_eq_zero (hb : 0 < b) {c gbar : ℝ}
    (h : (γsharp c) ^ (-2 : ℤ) + CW ≤ gbar ^ (-2 : ℤ)) :
    levelThreshold b CW γsharp c gbar = 0 := by
  unfold levelThreshold
  rw [Nat.ceil_eq_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le

/-- For every `c`, `q_♯(c, ḡ) = 0` for all sufficiently small `ḡ`. -/
theorem exists_levelThreshold_eq_zero (hb : 0 < b) (hCW : 0 ≤ CW) {c : ℝ}
    (hpos : 0 < γsharp c) :
    ∃ g₁ : ℝ, 0 < g₁ ∧ ∀ g : ℝ, 0 < g → g ≤ g₁ → levelThreshold b CW γsharp c g = 0 := by
  set A : ℝ := (γsharp c) ^ (-2 : ℤ) + CW with hA
  have hApos : 0 < A := by positivity
  refine ⟨(Real.sqrt A)⁻¹, by positivity, fun g hg hle ↦ levelThreshold_eq_zero hb ?_⟩
  have h1 : ((Real.sqrt A)⁻¹) ^ (-2 : ℤ) ≤ g ^ (-2 : ℤ) :=
    zpow_le_zpow_left_of_nonpos₀ (by norm_num) hg hle
  have h2 : ((Real.sqrt A)⁻¹) ^ (-2 : ℤ) = A := inv_sqrt_zpow_neg_two hApos.le
  rw [← hA]
  linarith

/-- [WL] `eq:level-threshold-consequence`: if `q ≥ q_♯(c, ḡ)`, then
`ḡ⁻² + b q - C_W ≥ γ_♯(c)⁻²`.  With `j_q ≥ q` this is the bound `γ_q ≤ γ_♯(c)` on the coupling
of the stopping scale. -/
theorem le_of_levelThreshold_le (hb : 0 < b) {c gbar : ℝ} {q : ℕ}
    (hq : levelThreshold b CW γsharp c gbar ≤ q) :
    (γsharp c) ^ (-2 : ℤ) ≤ gbar ^ (-2 : ℤ) + b * q - CW := by
  have h1 : ((γsharp c) ^ (-2 : ℤ) - gbar ^ (-2 : ℤ) + CW) / b ≤ q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hq)
  rw [div_le_iff₀ hb] at h1
  linarith

end

/-- The constants of [WL] Theorem 1.5 for the window constants `b ≤ b'` and `C_W` of the coupling
flow, the bound `γ₀` on the coupling, and a positive nonincreasing bound `γ_♯` on the coupling
of the stopping scale: the level threshold is that of [WL] `eq:level-threshold`. -/
def Constants.ofThreshold (γ₀ b b' CW : ℝ) (γsharp : ℝ → ℝ) (hγ₀ : 0 < γ₀) (hb : 0 < b)
    (hbb' : b ≤ b') (hCW : 0 ≤ CW) (hpos : ∀ c, 0 ≤ c → 0 < γsharp c)
    (hanti : ∀ c c', 0 ≤ c → c ≤ c' → γsharp c' ≤ γsharp c) : Constants where
  γ₀ := γ₀
  b := b
  b' := b'
  CW := CW
  qsharp := levelThreshold b CW γsharp
  γ₀_pos := hγ₀
  b_pos := hb
  b_le := hbb'
  CW_nonneg := hCW
  qsharp_mono_left c c' g hc hcc' _ _ :=
    levelThreshold_le_levelThreshold hb g (hpos c' (hc.trans hcc')) (hanti c c' hc hcc')
  qsharp_mono_right c _ _ _ hg hgg' _ := levelThreshold_mono_right hb c hg hgg'
  qsharp_eq_zero c hc := exists_levelThreshold_eq_zero hb hCW (hpos c hc)

end WilsonLoop

end CoreLean
