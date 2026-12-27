module

public import CoreLean.SummationBound

/-!
# The numbers `c₁` and `r₁` of the summation lemma — `lem:summation`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:summation` (`eq:summation`) bounds the sums
over the cubes of a sequence of scale factor `L` by the numbers
`c₁(α, δ) = 2²¹L⁸e^{2αδ}(αδ)⁻⁴` and `r₁(α, δ) = max{1, (16 log L + 4)/(αδ)}`; upstream defines them
for its sequences (`Summation.ContSeq.c1`, `Summation.ContSeq.r1`).  They depend on `L` only, and
the statements which choose thresholds before the sequence is given use them as functions of `L`.

## Main definitions

* `summationC1 L α δ`, `summationR1 L α δ`: the numbers `c₁(α, δ)` and `r₁(α, δ)` for the scale
  factor `L` (`summationC1_eq_c1`, `summationR1_eq_r1`).

## Main statements

* `summationC1_pos`, `summationC1_nonneg`: `c₁ > 0` for `αδ > 0`, and `c₁ ≥ 0`.
* `Summation.ContSeq.r1_anti_of_mul_le`: `r₁(α, δ)` decreases in `αδ` (upstream's `r1_anti`
  states it in `δ` for the sequences of a `SeqDom`).
* `eventually_summationR1_le_mul_pow`: the condition `r₁(α, δ) ≤ R M_c` on the block size holds for
  all large block sizes `M_c = L^e`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **The number `c₁(α, δ) = 2²¹L⁸e^{2αδ}(αδ)⁻⁴` of Core `lem:summation`** (`eq:summation`), for
the scale factor `L`: the number `Summation.ContSeq.c1` of every sequence with this `L`
(`summationC1_eq_c1`). -/
def summationC1 (L : ℕ) (α δ : ℝ) : ℝ :=
  2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (α * δ)) * (α * δ)⁻¹ ^ 4

/-- `summationC1` is the number `c₁` of `lem:summation` (`Summation.ContSeq.c1`) for every sequence
with this `L`. -/
theorem summationC1_eq_c1 {p : ℝ} [Fact (0 < p)] (S : Summation.ContSeq p) (α δ : ℝ) :
    summationC1 S.L α δ = S.c1 α δ :=
  rfl

/-- `c₁(α, δ) > 0` for `αδ > 0` and `L ≥ 1`. -/
theorem summationC1_pos {L : ℕ} (hL : 1 ≤ L) {α δ : ℝ} (h : 0 < α * δ) :
    0 < summationC1 L α δ := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  unfold summationC1
  positivity

/-- `c₁(α, δ) ≥ 0`. -/
theorem summationC1_nonneg (L : ℕ) (α δ : ℝ) : 0 ≤ summationC1 L α δ := by
  unfold summationC1
  positivity

/-- **The number `r₁(α, δ) = max{1, (16 log L + 4)/(αδ)}` of Core `lem:summation`**, for the
scale factor `L`: the number `Summation.ContSeq.r1` of every sequence with this `L`
(`summationR1_eq_r1`). -/
def summationR1 (L : ℕ) (α δ : ℝ) : ℝ :=
  max 1 ((16 * Real.log L + 4) / (α * δ))

/-- `summationR1` is the number `r₁` of `lem:summation` (`Summation.ContSeq.r1`) for every sequence
with this `L`. -/
theorem summationR1_eq_r1 {p : ℝ} (S : Summation.ContSeq p) (α δ : ℝ) :
    summationR1 S.L α δ = S.r1 α δ :=
  rfl

/-- **`r₁(α, δ)` decreases in `αδ`.** -/
theorem summationR1_anti_of_mul_le {L : ℕ} (hL : 1 ≤ L) {α δ α' δ' : ℝ} (h₀ : 0 < α * δ)
    (h : α * δ ≤ α' * δ') : summationR1 L α' δ' ≤ summationR1 L α δ := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast hL)
  exact max_le_max le_rfl (div_le_div_of_nonneg_left (by positivity) h₀ h)

/-- **The condition of `lem:summation` on the block size** (Core, `eq:summation`): for fixed
`L ≥ 2`, `α`, `δ` and `R > 0`, `r₁(α, δ) ≤ R M_c` holds for all large `M_c = L^e`. -/
theorem eventually_summationR1_le_mul_pow {L : ℕ} (hL : 2 ≤ L) (α δ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ e : ℕ in Filter.atTop, summationR1 L α δ ≤ R * (L : ℝ) ^ e :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)).const_mul_atTop
    hR).eventually_ge_atTop _

end WilsonLoop

/-- **`r₁(α, δ)` decreases in `αδ`** (`lem:summation`; upstream's `r1_anti` states it in `δ` for
the sequences of a `SeqDom`). -/
theorem Summation.ContSeq.r1_anti_of_mul_le {p : ℝ} (C : Summation.ContSeq p) {α δ α' δ' : ℝ}
    (h₀ : 0 < α * δ) (h : α * δ ≤ α' * δ') : C.r1 α' δ' ≤ C.r1 α δ :=
  WilsonLoop.summationR1_anti_of_mul_le (by have := C.three_le_L; omega) h₀ h

end CoreLean
