module

public import CoreLean.OldTestsArith
public import CoreLean.WilsonLoop.Core.OldTestsHolds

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
* `HistoryTests.self_le_newDataConstant`: `ε̂ ≤ ε'` for `ε̂ ≥ 0`.
* `HistoryTests.newDataConstant_mono`, `HistoryTests.newDataConstant_strictMono`: `ε̂ ↦ ε'` is
  (strictly) monotone, with `newDataConstant_le_newDataConstant`,
  `newDataConstant_lt_newDataConstant`, `newDataConstant_injective` and `newDataConstant_inj`.
* `HistoryTests.newDataConstant_le_iff_le_div`, `HistoryTests.le_newDataConstant_iff_div_le`:
  `ε' ≤ a` and `a ≤ ε'` as bounds on `ε̂`.
* `HistoryTests.newDataConstant_div_eq`, `HistoryTests.newDataConstant_surjective`: `ε'` takes
  every value, at `ε̂ = ε/(2L²(1 + κ_s))`.
* `HistoryTests.OldTestsParams.newDataConstant_le`: `ε' ≤ 3 L² c₈` under the hypotheses of
  `lem:old-tests`(ii), (iii); `HistoryTests.OldTestsParams.two_mul_ε_succ_le_newDataConstant`:
  `2 (1 + κ_s) ε_{n+1} ≤ ε'`, the bound of the plaquettes of the layer `n + 1` in the first
  assertion of (ii); `MinimiserConstants.IsC₈Choice.four_mul_B₃_mul_newDataConstant_le`,
  `IsC₈Choice.newDataConstant_le_a₁v`: `4 B₃ ε' ≤ a^v_1` and `ε' ≤ a^v_1` at the Core's choice of
  `c₈`, by which `thm:minimiser` applies to the data of the new sequence.

## Implementation notes

* **The hypothesis `1 + κ_s > 0`.**  The lemmas take what the arithmetic needs.  The Core takes
  `0 < κ_s ≤ 1/4` (`HistoryTests.OldTestsNumbers.κs_pos`), and the settings of the later sections
  carry `κ_s ≥ 0` (`HistoryTests.BoundaryChangeStep.IsLocalisationSetting.κs_nonneg`), from which
  `1 + κ_s > 0` follows by `linarith`.
* **The place.**  The definition of `ε'` stays in `Core/OldTests.lean`, which has some fifty
  downstream modules; its API is in this light module, imported where it is used.

## References

* Core (`BALABAN_CORE.tex`): `lem:old-tests`(ii) and its proof, `def:step-setting`(iii),
  `thm:fluctuation-coordinates`, the proof of `prop:boundary-change`(i).
-/

@[expose] public section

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

omit hκ in
/-- **`ε̂ ≤ ε'` for `ε̂ ≥ 0`**, for `κ_s ≥ 0`: the factor `2L²(1 + κ_s)` is at least one. -/
theorem self_le_newDataConstant (hκs : 0 ≤ H.κs) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ≤ H.newDataConstant ε := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  exact le_mul_of_one_le_left hε (by nlinarith)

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

omit hκ

/-! ### `ε'` under the hypotheses of `lem:old-tests` -/

variable {H} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k}
  {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- The constant `ε' = 2 L² (1 + κ_s) ε̂` of the regularity is nonnegative under the hypotheses
of `lem:old-tests`(ii), (iii). -/
theorem OldTestsParams.newDataConstant_nonneg (hnum : H.OldTestsNumbers O n)
    (h : H.OldTestsParams O ℓ σ hLR W ε) : 0 ≤ H.newDataConstant ε :=
  H.newDataConstant_nonneg (by linarith [hnum.κs_pos]) (h.pos hnum).le

/-- **`ε' ≤ 3 L² c₈`** (Core, the proof of `prop:boundary-change`(i)): the constant
`ε' = 2 L² (1 + κ_s) ε̂` of the regularity is at most `3 L² c₈`, by `κ_s ≤ ¼` and `ε̂ ≤ c₈`. -/
theorem OldTestsParams.newDataConstant_le (hnum : H.OldTestsNumbers O n)
    (h : H.OldTestsParams O ℓ σ hLR W ε) : H.newDataConstant ε ≤ 3 * C.L ^ 2 * O.c₈ := by
  have hκ := hnum.κs_le
  have : (0 : ℝ) ≤ C.L ^ 2 * O.c₈ := by have := O.c₈_pos; positivity
  calc H.newDataConstant ε ≤ H.newDataConstant O.c₈ :=
        H.newDataConstant_mono (by linarith [hnum.κs_pos]) h.le_c₈
    _ ≤ 3 * C.L ^ 2 * O.c₈ := by rw [newDataConstant]; nlinarith

/-- **`2 (1 + κ_s) ε_{n+1} ≤ ε'`** (Core, the proof of `lem:old-tests`(ii), "The data";
upstream's `OldTestsArith.new_data`): `ε_{n+1} ≤ 2 ε_n ≤ L² ε_n` and `ε_n ≤ ε̂`. -/
theorem OldTestsParams.two_mul_ε_succ_le_newDataConstant {O' : OldTestsConstants}
    (hnum : H.OldTestsNumbers O' n) (h : H.OldTestsParams O ℓ σ hLR W ε) :
    2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) ≤ H.newDataConstant ε := by
  have hε₀ := h.pos hnum
  have hεn : (H.ε n).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε₀.le h.ε_le
  have hsucc : (H.ε (n + 1)).toReal ≤ 2 * (H.ε n).toReal := by
    rw [← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hnum.ε_ne_top)
      hnum.ε_succ_le
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hκ := hnum.κs_pos.le
  have h1 := OldTestsArith.new_data hκ hL hsucc ENNReal.toReal_nonneg
  have h2 : 2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * (H.ε n).toReal ≤
      2 * (C.L : ℝ) ^ 2 * (1 + H.κs) * ε :=
    mul_le_mul_of_nonneg_left hεn (by positivity)
  rw [HistoryTests.newDataConstant]
  linarith

end HistoryTests

namespace MinimiserConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants} {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- **`4 B₃ ε' ≤ a^v_1` at the choice of `c₈`** (Core, the proofs of `lem:old-tests`(ii), (iii)
and `prop:boundary-change`(i)): for the tests of a cube system with the scale factor `L`, under the
hypotheses of (ii) and (iii) on the numbers and the parameters, the constant
`ε' = 2 L² (1 + κ_s) ε̂` of the regularity has `4 B₃ ε' ≤ 10 B₃ L² c₈ ≤ a^v_1`. -/
theorem IsC₈Choice.four_mul_B₃_mul_newDataConstant_le (h : K.IsC₈Choice hr hG eMc O)
    (hL : C.L = L) (hnum : H.OldTestsNumbers O n) (hP : H.OldTestsParams O ℓ σ hLR W ε) :
    4 * K.B₃ * H.newDataConstant ε ≤ K.a₁v := by
  refine le_trans ?_ h.ten_mul_B₃_mul_le
  have hB : 0 ≤ K.B₃ := zero_le_one.trans K.one_le_B₃
  have hκ := hnum.κs_le
  have h3 : H.newDataConstant ε ≤ H.newDataConstant O.c₈ :=
    H.newDataConstant_mono (by linarith [hnum.κs_pos]) hP.le_c₈
  have : (0 : ℝ) ≤ K.B₃ * C.L ^ 2 * O.c₈ := by have := O.c₈_pos; positivity
  unfold HistoryTests.newDataConstant at h3 ⊢
  subst hL
  nlinarith [mul_le_mul_of_nonneg_left h3 hB, mul_le_mul_of_nonneg_left hκ this]

/-- **`ε' ≤ a^v_1` at the choice of `c₈`**: `4 B₃ ε' ≤ a^v_1` with `B₃ ≥ 1` and `ε' ≥ 0`. -/
theorem IsC₈Choice.newDataConstant_le_a₁v (h : K.IsC₈Choice hr hG eMc O) (hL : C.L = L)
    (hnum : H.OldTestsNumbers O n) (hP : H.OldTestsParams O ℓ σ hLR W ε) :
    H.newDataConstant ε ≤ K.a₁v := by
  have h4 := h.four_mul_B₃_mul_newDataConstant_le hL hnum hP
  have h0 := hP.newDataConstant_nonneg hnum
  nlinarith [K.one_le_B₃]

end MinimiserConstants

end WilsonLoop

end CoreLean
