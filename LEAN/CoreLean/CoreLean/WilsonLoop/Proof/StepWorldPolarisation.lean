module

public import CoreLean.WilsonLoop.Core.SameNumbers
public import CoreLean.WilsonLoop.Core.StepWorld

/-!
# The pair setting of a step is one of `prop:polarisation`

Core `prop:polarisation` holds for the pair settings with the numbers `P₀` of the derived
configurations, a layer number `ϱ` above that of `P₀`, a block size `M ≥ 2(27 + L)M_c`, a Hölder
exponent `β_d ≤ β_b`, and a rate `κ` above `2⁹(6 log 2 + 1) + 2`.  This file reads these conditions
off the common numbers `StepWorld` of the steps of a frame `Φ`, for its pair setting `Φ.Q₀`.

## Main statements

* `RetainedSmallField.DerivedConstants.SameNumbers.ϱ_eq`, `βb_eq`: constants with the same numbers
  have the same `ϱ` and `β_b`.
* `WilsonLoop.StepWorld.ϱ_le_layer`, `blockSize_le`, `βd_le_βb`, `polarisation_rate_le`: the
  conditions of `prop:polarisation`.  The first, the equality of the numbers, is
  `𝒲.numbers.P_eq`, and that of the blocking factors `𝒲.L_eq`.

## References

* Core `prop:polarisation`, `def:derived-minimiser`, `def:block-size`, `thm:step-density`.
-/

@[expose] public section

namespace CoreLean

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace WilsonLoop.StepWorld

variable [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

/-- The number `ϱ` of the derived configurations is at most that of the layers. -/
theorem ϱ_le_layer (𝒲 : StepWorld Φ) : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
  rw [𝒲.numbers.P_eq.ϱ_eq, 𝒲.numbers.layer_eq]
  exact 𝒲.ϱ_le

/-- The blocks are large with respect to those of the derived configurations:
`2(27 + L)M_c ≤ M`. -/
theorem blockSize_le (𝒲 : StepWorld Φ) : 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM := by
  rw [𝒲.numbers.mc_eq]
  exact 𝒲.block_le

/-- The Hölder exponent of the pair setting is at most that of the derived configurations. -/
theorem βd_le_βb (𝒲 : StepWorld Φ) : Φ.Q₀.βd ≤ Φ.Q₀.P.βb := by
  rw [𝒲.numbers.P_eq.βb_eq, 𝒲.numbers.βd_eq]
  exact 𝒲.βd_le

/-- The rate `κ` is above the threshold of `prop:polarisation`. -/
theorem polarisation_rate_le (𝒲 : StepWorld Φ) :
    2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ Φ.c.κ := by
  have h₁ := 𝒲.classes.rate
  have h₂ := Real.log_pos one_lt_two
  have h₃ := 𝒲.κ_nonneg
  linarith only [h₁, h₂, h₃]

end WilsonLoop.StepWorld

end CoreLean
