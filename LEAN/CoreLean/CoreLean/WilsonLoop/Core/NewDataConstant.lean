module

public import CoreLean.WilsonLoop.Core.OldTests

@[expose] public section

/-!
# The constant `ε' = 2L²(1 + κ_s)ε̂` of `lem:old-tests`

Core `lem:old-tests`(ii) states the regularity of the data of the new sequence with the constant
`ε' = 2L²(1 + κ_s)ε̂` (`HistoryTests.newDataConstant`, `Core/OldTests.lean`), and the later
sections (`def:step-setting`(iii), `thm:fluctuation-coordinates`, `lem:step-term`) bound `ε'`
above and below.  This file gives the arithmetic of `ε̂ ↦ ε'`: it is multiplication by the factor
`2L²(1 + κ_s)` (`HistoryTests.newDataFactor`), which is positive for `1 + κ_s > 0`, and then
`ε̂ ↦ ε'` is a strictly monotone bijection of `ℝ`.

## Main definitions

* `HistoryTests.newDataFactor`: the factor `2L²(1 + κ_s)` of `ε'`.

## Main statements

* `HistoryTests.newDataConstant_eq_mul`: `ε' = 2L²(1 + κ_s) ε̂`; `HistoryTests.newDataFactor_pos`:
  `2L²(1 + κ_s) > 0`.
* `HistoryTests.newDataConstant_nonneg`, `HistoryTests.newDataConstant_pos`: `ε' ≥ 0` and `ε' > 0`
  for `ε̂ ≥ 0` and `ε̂ > 0`, with the converses (`newDataConstant_nonneg_iff`,
  `newDataConstant_pos_iff`).
* `HistoryTests.newDataConstant_mono`, `HistoryTests.newDataConstant_strictMono`: `ε̂ ↦ ε'` is
  (strictly) monotone, with `newDataConstant_le_newDataConstant`,
  `newDataConstant_lt_newDataConstant`, `newDataConstant_injective` and `newDataConstant_inj`.
* `HistoryTests.newDataConstant_le_iff_le_div`, `HistoryTests.le_newDataConstant_iff_div_le`:
  `ε' ≤ a` and `a ≤ ε'` as bounds on `ε̂`.
* `HistoryTests.newDataConstant_div_eq`, `HistoryTests.newDataConstant_surjective`: `ε'` takes
  every value, at `ε̂ = ε/(2L²(1 + κ_s))`.

## Implementation notes

* **The hypothesis `1 + κ_s > 0`.**  The lemmas take what the arithmetic needs.  The Core takes
  `0 < κ_s ≤ 1/4` (`HistoryTests.OldTestsNumbers.κs_pos`), and the settings of the later sections
  carry `κ_s ≥ 0` (`HistoryTests.BoundaryChangeStep.IsLocalisationSetting.κs_nonneg`), from which
  `1 + κ_s > 0` follows by `linarith`.
* **The place.**  The definition of `ε'` stays in `Core/OldTests.lean`, which has some fifty
  downstream modules; its API is in this light module, imported where it is used.

## References

* Core (`BALABAN_CORE.tex`): `lem:old-tests`(ii), `def:step-setting`(iii),
  `thm:fluctuation-coordinates`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} (H : HistoryTests C G)

/-- **The factor `2L²(1 + κ_s)` of the constant `ε' = 2L²(1 + κ_s)ε̂`** of `lem:old-tests`
(`newDataConstant_eq_mul`). -/
def newDataFactor : ℝ :=
  2 * C.L ^ 2 * (1 + H.κs)

/-- `ε' = 2L²(1 + κ_s) ε̂`: `newDataConstant` is multiplication by `newDataFactor`. -/
theorem newDataConstant_eq_mul (ε : ℝ) : H.newDataConstant ε = H.newDataFactor * ε :=
  rfl

/-- `ε' = 0` at `ε̂ = 0`. -/
@[simp]
theorem newDataConstant_zero : H.newDataConstant 0 = 0 :=
  mul_zero _

variable (hκ : 0 < 1 + H.κs)
include hκ

/-- **The factor `2L²(1 + κ_s)` of `ε'` is positive**, for `1 + κ_s > 0`. -/
theorem newDataFactor_pos : 0 < H.newDataFactor := by
  have : (0 : ℝ) < C.L := by exact_mod_cast C.odd_L.pos
  unfold newDataFactor
  positivity

/-- **`ε̂ ↦ ε'` is strictly monotone**, for `1 + κ_s > 0`. -/
theorem newDataConstant_strictMono : StrictMono H.newDataConstant :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left h (H.newDataFactor_pos hκ)

/-- **`ε̂ ↦ ε'` is monotone**, for `1 + κ_s > 0`. -/
theorem newDataConstant_mono : Monotone H.newDataConstant :=
  (H.newDataConstant_strictMono hκ).monotone

/-- `ε̂ ↦ ε'` is injective, for `1 + κ_s > 0`. -/
theorem newDataConstant_injective : Function.Injective H.newDataConstant :=
  (H.newDataConstant_strictMono hκ).injective

/-- `ε'` is monotone in `ε̂` in the form of an iff, for `1 + κ_s > 0`. -/
theorem newDataConstant_le_newDataConstant {ε ε₂ : ℝ} :
    H.newDataConstant ε ≤ H.newDataConstant ε₂ ↔ ε ≤ ε₂ :=
  (H.newDataConstant_strictMono hκ).le_iff_le

/-- `ε'` is strictly monotone in `ε̂` in the form of an iff, for `1 + κ_s > 0`. -/
theorem newDataConstant_lt_newDataConstant {ε ε₂ : ℝ} :
    H.newDataConstant ε < H.newDataConstant ε₂ ↔ ε < ε₂ :=
  (H.newDataConstant_strictMono hκ).lt_iff_lt

/-- `ε'` determines `ε̂`, for `1 + κ_s > 0`. -/
theorem newDataConstant_inj {ε ε₂ : ℝ} : H.newDataConstant ε = H.newDataConstant ε₂ ↔ ε = ε₂ :=
  (H.newDataConstant_injective hκ).eq_iff

/-- `ε' ≥ 0` exactly when `ε̂ ≥ 0`, for `1 + κ_s > 0`. -/
theorem newDataConstant_nonneg_iff {ε : ℝ} : 0 ≤ H.newDataConstant ε ↔ 0 ≤ ε := by
  simpa using H.newDataConstant_le_newDataConstant hκ (ε := 0) (ε₂ := ε)

/-- `ε' > 0` exactly when `ε̂ > 0`, for `1 + κ_s > 0`. -/
theorem newDataConstant_pos_iff {ε : ℝ} : 0 < H.newDataConstant ε ↔ 0 < ε := by
  simpa using H.newDataConstant_lt_newDataConstant hκ (ε := 0) (ε₂ := ε)

/-- **`ε' ≥ 0` for `ε̂ ≥ 0`**, for `1 + κ_s > 0`. -/
theorem newDataConstant_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ H.newDataConstant ε :=
  (H.newDataConstant_nonneg_iff hκ).2 hε

/-- **`ε' > 0` for `ε̂ > 0`**, for `1 + κ_s > 0`. -/
theorem newDataConstant_pos {ε : ℝ} (hε : 0 < ε) : 0 < H.newDataConstant ε :=
  (H.newDataConstant_pos_iff hκ).2 hε

/-- **`ε'` takes every value**: at `ε̂ = ε/(2L²(1 + κ_s))`, for `1 + κ_s > 0`. -/
theorem newDataConstant_div_eq (ε : ℝ) : H.newDataConstant (ε / H.newDataFactor) = ε :=
  mul_div_cancel₀ ε (H.newDataFactor_pos hκ).ne'

/-- `ε̂ ↦ ε'` is surjective, for `1 + κ_s > 0` (`newDataConstant_div_eq`). -/
theorem newDataConstant_surjective : Function.Surjective H.newDataConstant :=
  fun ε ↦ ⟨_, H.newDataConstant_div_eq hκ ε⟩

/-- **`ε' ≤ a` is the bound `ε̂ ≤ a/(2L²(1 + κ_s))`**, for `1 + κ_s > 0`. -/
theorem newDataConstant_le_iff_le_div {ε a : ℝ} :
    H.newDataConstant ε ≤ a ↔ ε ≤ a / H.newDataFactor := by
  conv_lhs => rw [← H.newDataConstant_div_eq hκ a]
  exact H.newDataConstant_le_newDataConstant hκ

/-- **`a ≤ ε'` is the bound `a/(2L²(1 + κ_s)) ≤ ε̂`**, for `1 + κ_s > 0`. -/
theorem le_newDataConstant_iff_div_le {ε a : ℝ} :
    a ≤ H.newDataConstant ε ↔ a / H.newDataFactor ≤ ε := by
  conv_lhs => rw [← H.newDataConstant_div_eq hκ a]
  exact H.newDataConstant_le_newDataConstant hκ

end HistoryTests

end WilsonLoop

end CoreLean
