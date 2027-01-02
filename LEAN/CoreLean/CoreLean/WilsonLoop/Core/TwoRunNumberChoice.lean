module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.RetainedTripleRadius

/-!
# The choice of the numbers of a step of two runs

The numbers of a step of two runs (`TwoRunNumbers`) are chosen in the order `B_s`, `a₃`, block size.
This file has the two choices which do not depend on the walks: the radius `a₃` after `B_s`, and the
exponent `m₀` of the block size after all numbers.

## Main statements

* `TwoRunNumbers.exists_isBlockExponent`: a large block size exists for all numbers.
* `TwoRunNumbers.exists_linearising_radius`: every `a₃` below a positive bound, which depends on
  `L`, `B_s` and the row constants, satisfies the conditions of the linearising equation.
* `exists_twoRunNumbers_of_even`: the numbers for an even scale factor.

## Implementation notes

* **Even `L`.**  The scale factor of a sequence of domains is odd (`SeqDom.L_odd`), so there is no
  geometry of a step for even `L`.  The choice of the numbers is stated for all `L ≥ 28` and asks
  for numbers also then.

## References

* Supplement `def:two-run-step`, `lem:two-run-linearising`.
* Core `def:block-size`, `prop:linearising-pair`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop

open WalkLocal

namespace TwoRunNumbers

/-- **A large block size exists for every choice of the numbers** (Core `def:block-size`,
`eq:block-size`): the powers of `L ≥ 2` exceed every bound. -/
theorem exists_isBlockExponent (ν : TwoRunNumbers) (hL : 2 ≤ ν.L) (hδ : 0 < ν.δ) :
    ∃ m₀, ν.IsBlockExponent m₀ := by
  have hpow : Tendsto (fun m : ℕ ↦ (ν.L : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)
  have h (c : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ m : ℕ in atTop, c ≤ r * (ν.L : ℝ) ^ m :=
    (hpow.const_mul_atTop hr).eventually_ge_atTop c
  have hwalk : ∀ᶠ m : ℕ in atTop, (20 + 2 * ν.RW) * ν.L * ν.L ^ ν.mw ≤ ν.L ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt hL).eventually_ge_atTop _
  obtain ⟨m₀, h₁, h₂, h₃, h₄, h₅⟩ := (hwalk.and ((h _ hδ).and ((h _ ν.δfam_pos).and
    ((h _ hδ).and (h _ ν.δfam_pos))))).exists
  exact ⟨m₀, h₁, h₂, h₃, h₄, h₅⟩

/-- **The bound of `a₃` for the linearising equation** (Supplement `lem:two-run-linearising`; Core
`prop:linearising-pair`): half of the smaller one of the contraction radius and of
`1/(2(C₂ + 1)L²)`.  It depends on `L`, `B_s` and the row constants, so `a₃` is chosen after them. -/
theorem exists_linearising_radius (N L : ℕ) [NeZero N] (hL : 0 < L) (ε C₂ C₃ Bs : ℝ)
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hBs : 1 ≤ Bs) :
    ∃ ρ > 0, ∀ (ν : TwoRunNumbers) (c : ℝ), ν.L = L → ν.Bs = Bs → ν.ccube ∈ Set.Icc 0 c →
      ν.a₃ ≤ ρ → ν.IsLinearisingFor N c ε C₂ C₃ := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hr : 0 < retainedLinearisingRadius L ε ((C₂ + 1) * (L : ℝ) ^ 2) ((C₃ + 1) * (L : ℝ) ^ 2)
      (Bs * Real.sqrt N) := by
    unfold retainedLinearisingRadius
    positivity
  have hK : 0 < 2 * ((C₂ + 1) * (L : ℝ) ^ 2) := by positivity
  refine ⟨min (retainedLinearisingRadius L ε ((C₂ + 1) * (L : ℝ) ^ 2) ((C₃ + 1) * (L : ℝ) ^ 2)
    (Bs * Real.sqrt N) / 2) (1 / (2 * ((C₂ + 1) * (L : ℝ) ^ 2))), by positivity, ?_⟩
  rintro ν c rfl rfl hc ha
  exact
    { ccube_mem := hc
      one_le_Bs := hBs
      a₃_lt := (ha.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
      two_mul_a₃_le := by
        rw [mul_comm]
        exact (le_div_iff₀ hK).1 (ha.trans (min_le_right _ _)) }

end TwoRunNumbers

/-- **The numbers for an even scale factor** (Supplement `def:two-run-step`, in the case without
content): no sequence of domains has an even scale factor, so the conditions on the numbers alone
are left. -/
theorem exists_twoRunNumbers_of_even {N : ℕ} [NeZero N] (L : ℕ) (hL : 2 ≤ L) (heven : Even L)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) (c ε C₂ C₃ : ℝ) (hc : 0 < c) (hε : 0 < ε) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (mw : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ ν : TwoRunNumbers, ν.IsChosenFor L mw β κ 1 ∧ ν.IsLinearisingFor N c ε C₂ C₃ ∧
      (∃ m₀ : ℕ, ν.IsBlockExponent m₀) ∧ IsEmpty (TwoRunGeometry ν) := by
  obtain ⟨ρ, hρ, H⟩ :=
    TwoRunNumbers.exists_linearising_radius N L (by omega) ε C₂ C₃ 1 hε hC₂ hC₃ le_rfl
  let ν : TwoRunNumbers :=
    { L := L, mw := mw, RW := 200 * L, RX := 50 * L
      β := β, β_pos := hβ, β_lt_one := hβ'
      κ := κ, κ_nonneg := hκ, κfam := κ + 1, κ_lt_κfam := lt_add_one κ
      B := 1, δ := 1, θ := 1, θ_pos := one_pos
      ccube := c, cE := 1, γ := Real.exp (-(112 * (κ + 1))), a₃ := ρ, a₅ := 1
      c₁₂ := 1, c₁₂_pos := one_pos, C₁₉ := 1, Bs := 1
      Cfam := 1, δfam := 1, δfam_pos := one_pos }
  refine ⟨ν, ?_, H ν c rfl rfl ⟨hc.le, le_rfl⟩ le_rfl, ν.exists_isBlockExponent hL one_pos,
    ⟨fun Γ ↦ Nat.not_even_iff_odd.2 Γ.A.L_odd (Γ.L_eq ▸ heven)⟩⟩
  exact
    { L_eq := rfl
      mw_eq := rfl
      RX_eq := rfl
      RW_eq := rfl
      β_eq := rfl
      κ_eq := rfl
      Bs_le := by rw [one_mul]; exact Real.one_le_exp (by positivity)
      δ_pos := one_pos
      ccube_pos := hc
      cE_pos := one_pos
      γ_pos := Real.exp_pos _
      γ_le := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      a₃_pos := hρ
      a₅_pos := one_pos }

end CoreLean.WilsonLoop
