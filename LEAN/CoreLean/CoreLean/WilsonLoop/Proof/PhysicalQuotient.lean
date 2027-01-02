module

public import BakerCampbellHausdorff.ExpBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.InvSMul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.PSeries
public import CoreLean.WilsonLoop.Proof.Reduction
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The physical quotient: the comparison of two cutoffs from the bounds on two runs

[WL] §11.2 ("The Physical Quotient") ends the proof of the comparison of two cutoffs,
`thm:cauchy`, by an argument of real analysis.  Run A is the construction for the cutoff `K` and
run B the one for `K + 1`.  Write `Z_X > 0` and `N_X` for the mass and the numerator of run `X`,
both divided by the constant of the trivial label of that run, with the constant loop exponent of
run A in both numerators, so that `W_K = N_A / Z_A` and `W_{K+1} = e^{E^B - E^A} N_B / Z_B`.  The
earlier sections give

* `|N_X| ≤ C Z_X` (`lem:term-bound`, `prop:large-field-weight`, `cor:remainder-sum`);
* `|Z_B - Z_A| + |N_B - N_A| ≤ C a_K (Z_A + Z_B)` (`lem:old-component`, `cor:unmatched-old`,
  `thm:lf-comparison`, `prop:stopping-shells`, Supplement `S-prop:dressed-loops-two-runs`);
* `|E^B_const - E^A_const| ≤ C x^W_K` (Supplement `S-eq:loop-numbers`,
  `S-prop:dressed-loops-two-runs`).

The identity
`(Z_A + Z_B)(N_B / Z_B - N_A / Z_A) = 2(N_B - N_A) - (N_A / Z_A + N_B / Z_B)(Z_B - Z_A)`
and `eq:constant-swap` turn these into `|W_{K+1} - W_K| ≤ C' a_K`, and the sequence `a_K` of
`eq:cauchy-sequence` is summable.  This file proves both steps.

## Main definitions

* `CoreLean.WilsonLoop.PhysicalQuotient W W' C ε η`: a presentation of two numbers `W`, `W'` as
  the quotients of two runs, with the bounds above (relative two-run bound `ε`, bound `η` of the
  difference of the constant exponents).
* `CoreLean.WilsonLoop.ComparisonScales`: the exponents of Supplement `S-def:close-densities` and
  `S-eq:comparison-scales`, with the scales `H = ⌊K^α / 8⌋` (`intervalLength`),
  `m = ⌊H/2⌋` (`youngDepth` of [WL] `eq:young-old`),
  `Λ = (1 + log (K + 2))^c` (`logFactor`), `w = Λ K^{1 - a_*}` (`comparisonRate`), the number
  `x^W_K` of `S-eq:loop-numbers` (`loopNumber`), and the sequence of `eq:cauchy-sequence`
  (`cauchyRate`).
* `CoreLean.WilsonLoop.TwoRunBounds W`: physical quotients for the consecutive terms of a
  sequence `W`, from some index on, with the rates of `eq:cauchy-sequence`.
* `CoreLean.WilsonLoop.RGConstruction.HasTwoRunBounds`: the two-run bounds for the renormalised
  expectations of an RG construction.

## Main statements

* `CoreLean.WilsonLoop.PhysicalQuotient.sub_eq`: [WL] `eq:constant-swap`.
* `CoreLean.WilsonLoop.PhysicalQuotient.norm_sub_le`: the bound of `W' - W`, from the identity of
  the physical quotient and the bound of the difference of two quotients
  (`add_smul_inv_smul_sub_inv_smul`, `norm_inv_smul_sub_inv_smul_le_of_le`, in
  `ForMathlib/Analysis/Normed/Module/InvSMul.lean`).
* `CoreLean.WilsonLoop.PhysicalQuotient.of_norm_le`: the converse, a presentation with one term.
* `CoreLean.WilsonLoop.ComparisonScales.youngDepth_eq` gives the depth `m = ⌊H / 2⌋` of
  `eq:young-old`.
* `CoreLean.WilsonLoop.ComparisonScales.rpow_div_le_of_intervalLength_lt_two_mul` gives
  `K^α / 16 ≤ n` for `H < 2n`. In particular,
  `CoreLean.WilsonLoop.ComparisonScales.rpow_div_le_intervalLength` gives
  `K^α / 16 ≤ H` when `H > 0`.
* `CoreLean.WilsonLoop.ComparisonScales.summable_cauchyRate`: the sequence of
  `eq:cauchy-sequence` is summable (with `summable_one_add_log_rpow_mul_rpow`, in
  `ForMathlib/Analysis/PSeries.lean`).
* `CoreLean.WilsonLoop.TwoRunBounds.exists_norm_sub_le_mul_cauchyRate`: **[WL] `thm:cauchy`**
  with the sequence of `eq:cauchy-sequence`, from the two-run bounds.
* `CoreLean.WilsonLoop.RGConstruction.HasTwoRunBounds.cutoffComparison`: the two-run bounds give
  `RGConstruction.CutoffComparison`.

## Implementation notes

* The densities of the two runs are not yet defined in Lean, so the masses and numerators of a
  `PhysicalQuotient` are existential, as the terms of a `StoppingCombination` are: a presentation
  with `Z_A = Z_B = 1` and `E^B - E^A = 0` exists whenever `‖W'‖, ‖W‖ ≤ C` and
  `‖W' - W‖ ≤ 2ε` (`PhysicalQuotient.of_norm_le`).  `TwoRunBounds` is therefore in effect
  `thm:cauchy` with the sequence of `eq:cauchy-sequence` together with an eventual bound of `W`.
  The form with the matched labelled terms of the two runs is `TwoRunTerms` and
  `TwoRunTermBounds` (`Proof/TwoRunTerms.lean`), whose presentations are
  `TwoRunTerms.toPhysicalQuotient`; it is tied to the terms of the construction once the
  densities are defined.
* The geometric terms `λ_K` (`eq:leading-word-difference`) and `b^{(S)}_K` (`eq:stopping-shells`)
  of `eq:cauchy-sequence` are both constants times `L^{-κ_h K'}`, `K' = K - j_q`, with `j_q` fixed;
  `cauchyRate` has a geometric term `ρ^K` in their place, whose constant is absorbed in `C`.
* The exponents are real numbers subject to the conditions of `S-def:close-densities`.  The
  summability uses `1 - a_* + 2α < -1` and its consequences with `α a_* > a_* - 1` and `α > 0`,
  namely `a_* > 2` and `α (a_* - 2) > 1`; `α < 1` is not used.  The power `c` of `Λ` is any real
  number.
* The values of `W` at the finitely many cutoffs before the index of `TwoRunBounds` are not
  bounded through the uniform bound, as in [WL]: `CutoffComparison` asks only for some summable
  sequence, and the norms of the differences themselves are one
  (`HasTwoRunBounds.cutoffComparison`).
* The numerators take values in a complex normed space; the masses are real.

## References

* [WL] §11.1–§11.2: `thm:cauchy`, `eq:coupling-differences`, `eq:recursion-solution`,
  `eq:leading-word-difference`, `eq:cauchy-sequence`, `eq:constant-swap`.
* Supplement: `S-def:close-densities`, `S-eq:comparison-scales`, `S-lem:young-constants`,
  `S-eq:loop-numbers`, `S-prop:dressed-loops-two-runs`.
-/

@[expose] public section

noncomputable section

open Filter

namespace CoreLean

namespace WilsonLoop

/-! ### Physical quotients -/

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A presentation of two numbers as the physical quotients of two runs** ([WL] §11.2, proof of
`thm:cauchy`): masses `Z_A, Z_B > 0` and numerators `N_A`, `N_B`, both with the constant loop
exponent of run A, and the difference `E^B_const - E^A_const` of the constant exponents, with
`W = N_A / Z_A` and `W' = e^{E^B - E^A} N_B / Z_B`, the bounds `|N_X| ≤ C Z_X`, the two-run bound
`|Z_B - Z_A| + |N_B - N_A| ≤ ε (Z_A + Z_B)` and `|E^B_const - E^A_const| ≤ η`.

In [WL], `W = W_K(𝒞)`, `W' = W_{K+1}(𝒞)`, `ε = C a_K` and `η = C x^W_K`.  The presentation is
existential data, not tied to the terms of the two runs (see the module docstring); the
presentation from the matched labelled terms of two runs is `TwoRunTerms.toPhysicalQuotient`. -/
structure PhysicalQuotient (W W' : E) (C ε η : ℝ) where
  /-- The mass `Z_A` of run A, relative to the constant of its trivial label. -/
  massA : ℝ
  /-- The mass `Z_B` of run B, relative to the constant of its trivial label. -/
  massB : ℝ
  /-- The numerator `N_A` of run A. -/
  numA : E
  /-- The numerator `N_B` of run B, with the constant loop exponent of run A. -/
  numB : E
  /-- The difference `E^B_const - E^A_const` of the constant loop exponents. -/
  constSwap : ℂ
  /-- `Z_A > 0`. -/
  massA_pos : 0 < massA
  /-- `Z_B > 0`. -/
  massB_pos : 0 < massB
  /-- `W = N_A / Z_A`. -/
  left_eq : W = massA⁻¹ • numA
  /-- `W' = e^{E^B - E^A} N_B / Z_B`: the constant exponent of run B restored. -/
  right_eq : W' = Complex.exp constSwap • massB⁻¹ • numB
  /-- `|N_A| ≤ C Z_A` ([WL] `lem:term-bound`, `prop:large-field-weight`). -/
  norm_numA_le : ‖numA‖ ≤ C * massA
  /-- `|N_B| ≤ C Z_B` ([WL] `lem:term-bound`, `prop:large-field-weight`). -/
  norm_numB_le : ‖numB‖ ≤ C * massB
  /-- The two-run bound `|Z_B - Z_A| + |N_B - N_A| ≤ ε (Z_A + Z_B)` ([WL] §11.2). -/
  abs_sub_add_norm_sub_le : |massB - massA| + ‖numB - numA‖ ≤ ε * (massA + massB)
  /-- The bound of the difference of the constant exponents (Supplement `S-eq:loop-numbers`,
  `S-prop:dressed-loops-two-runs`). -/
  norm_constSwap_le : ‖constSwap‖ ≤ η

namespace PhysicalQuotient

variable {W W' : E} {C ε η : ℝ} (p : PhysicalQuotient W W' C ε η)

include p in
/-- The constant of the numerator bounds is nonnegative. -/
theorem const_nonneg : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans p.norm_numA_le) p.massA_pos

/-- **[WL] `eq:constant-swap`**: `W' - W = (N_B / Z_B - N_A / Z_A) + (e^{E^B - E^A} - 1) N_B / Z_B`.
-/
theorem sub_eq : W' - W = (p.massB⁻¹ • p.numB - p.massA⁻¹ • p.numA) +
    (Complex.exp p.constSwap - 1) • p.massB⁻¹ • p.numB := by
  calc W' - W = Complex.exp p.constSwap • p.massB⁻¹ • p.numB - p.massA⁻¹ • p.numA := by
        rw [← p.left_eq, ← p.right_eq]
    _ = _ := by rw [sub_smul, one_smul]; abel

include p in
/-- **The bound of the physical quotient** ([WL] §11.2, proof of `thm:cauchy`):
`|W' - W| ≤ 2 max(1, C) ε + C (e^η - 1)`. -/
theorem norm_sub_le : ‖W' - W‖ ≤ 2 * max 1 C * ε + C * (Real.exp η - 1) := by
  rw [p.sub_eq]
  refine (norm_add_le _ _).trans (add_le_add (norm_inv_smul_sub_inv_smul_le_of_le p.massA_pos
    p.massB_pos p.norm_numA_le p.norm_numB_le p.abs_sub_add_norm_sub_le) ?_)
  rw [norm_smul, mul_comm]
  have hexp : ‖Complex.exp p.constSwap - 1‖ ≤ Real.exp η - 1 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans
      (by gcongr; exact p.norm_constSwap_le)
  exact mul_le_mul (norm_inv_smul_le_of_norm_le_mul p.massB_pos p.norm_numB_le) hexp
    (norm_nonneg _) p.const_nonneg

/-- A physical quotient with larger constants. -/
def mono {C' ε' η' : ℝ} (hC : C ≤ C') (hε : ε ≤ ε') (hη : η ≤ η') :
    PhysicalQuotient W W' C' ε' η' where
  __ := p
  norm_numA_le := p.norm_numA_le.trans (mul_le_mul_of_nonneg_right hC p.massA_pos.le)
  norm_numB_le := p.norm_numB_le.trans (mul_le_mul_of_nonneg_right hC p.massB_pos.le)
  abs_sub_add_norm_sub_le := p.abs_sub_add_norm_sub_le.trans
    (mul_le_mul_of_nonneg_right hε (add_pos p.massA_pos p.massB_pos).le)
  norm_constSwap_le := p.norm_constSwap_le.trans hη

/-- **The presentation with one term**: two numbers `W`, `W'` with `‖W‖, ‖W'‖ ≤ C` and
`‖W' - W‖ ≤ 2ε` are physical quotients with `Z_A = Z_B = 1` and `E^B - E^A = 0`, for every
`η ≥ 0`.  Up to the bounds of `W` and `W'`, a `PhysicalQuotient` is thus equivalent to the
conclusion of `norm_sub_le`. -/
theorem of_norm_le (hW : ‖W‖ ≤ C) (hW' : ‖W'‖ ≤ C) (h : ‖W' - W‖ ≤ 2 * ε) (hη : 0 ≤ η) :
    Nonempty (PhysicalQuotient W W' C ε η) :=
  ⟨{ massA := 1, massB := 1, numA := W, numB := W', constSwap := 0,
     massA_pos := one_pos, massB_pos := one_pos,
     left_eq := by simp, right_eq := by simp,
     norm_numA_le := by simpa using hW, norm_numB_le := by simpa using hW',
     abs_sub_add_norm_sub_le := by simp; linarith,
     norm_constSwap_le := by simpa using hη }⟩

end PhysicalQuotient

/-! ### The scales of the comparison -/

/-- **The exponents of the comparison of two cutoffs** (Supplement `S-def:close-densities`,
`S-eq:comparison-scales`): the exponent `κ₀` of the construction, through `a_* = (κ₀ - 4) / 2`,
an exponent `0 < α < 1` with `α a_* > a_* - 1` and `1 - a_* + 2α < -1` (`α = 19/20` at
`κ₀ = 13`), and the power `c` of the logarithmic factor `Λ = (1 + log (K + 2))^c`. -/
structure ComparisonScales where
  /-- The exponent `κ₀` of the construction. -/
  κ₀ : ℝ
  /-- The exponent `α` of `H = ⌊K^α / 8⌋`. -/
  α : ℝ
  /-- The power `c` of the logarithmic factor `Λ = (1 + log (K + 2))^c`. -/
  logPower : ℝ
  /-- `0 < α`. -/
  α_pos : 0 < α
  /-- `α < 1`. -/
  α_lt_one : α < 1
  /-- `α a_* > a_* - 1`. -/
  sub_one_lt_mul : (κ₀ - 4) / 2 - 1 < α * ((κ₀ - 4) / 2)
  /-- `1 - a_* + 2α < -1`. -/
  one_sub_add_two_mul_lt : 1 - (κ₀ - 4) / 2 + 2 * α < -1

namespace ComparisonScales

/-- The exponents of [WL] at `κ₀ = 13`: `a_* = 9/2` and `α = 19/20` (Supplement
`S-def:close-densities`), with the power `c` of the logarithmic factor. -/
def atKappaThirteen (c : ℝ) : ComparisonScales where
  κ₀ := 13
  α := 19 / 20
  logPower := c
  α_pos := by norm_num
  α_lt_one := by norm_num
  sub_one_lt_mul := by norm_num
  one_sub_add_two_mul_lt := by norm_num

variable (S : ComparisonScales)

/-- `a_* = (κ₀ - 4) / 2` (Supplement `S-def:close-densities`). -/
def aStar : ℝ := (S.κ₀ - 4) / 2

/-- The length `H = ⌊K^α / 8⌋` of the retained intervals (Supplement `S-def:close-densities`,
[WL] `eq:young-old`). -/
def intervalLength (K : ℕ) : ℕ := ⌊(K : ℝ) ^ S.α / 8⌋₊

/-- The depth `m = ⌊H/2⌋` of [WL] `eq:young-old`. Supplement `S-def:close-densities`
sets `H = ⌊K^α/8⌋` at the cutoff `K`, with the exponent `S.α` of `intervalLength`.
The same cutoff enters `w` in `S-eq:comparison-scales`. The stopping step `K' = K - j_q`
enters the birth threshold `K' - m`. -/
def youngDepth (K : ℕ) : ℕ := S.intervalLength K / 2

/-- The young birth cutoff uses half the retained interval in [WL] `eq:young-old`. -/
theorem youngDepth_eq (K : ℕ) : S.youngDepth K = S.intervalLength K / 2 := rfl

/-- The logarithmic factor `Λ = (1 + log (K + 2))^c` (Supplement `S-eq:comparison-scales`). -/
def logFactor (K : ℕ) : ℝ := (1 + Real.log (K + 2)) ^ S.logPower

/-- The rate `w = Λ K^{1 - a_*}` (Supplement `S-eq:comparison-scales`). -/
def comparisonRate (K : ℕ) : ℝ := S.logFactor K * (K : ℝ) ^ (1 - S.aStar)

/-- The number `x^W_K = ((1 + H)^2 + (1 + log K)^4) w + (K + 2)^{-2}` (Supplement
`S-eq:loop-numbers`), which bounds the difference of the constant exponents of the two runs. -/
def loopNumber (K : ℕ) : ℝ :=
  ((1 + (S.intervalLength K : ℝ)) ^ 2 + (1 + Real.log K) ^ 4) * S.comparisonRate K +
    1 / ((K : ℝ) + 2) ^ 2

/-- **The sequence of [WL] `eq:cauchy-sequence`**, without its constant `C`:
`ρ^K + e^{-cH} + H^{2 - a_*} + x^W_K`, with the geometric term `ρ^K` in the place of
`λ_K + b^{(S)}_K` (module docstring).  The term `H^{2 - a_*}` is meant for `H ≥ 1`, which holds
for `K` large; at `H = 0` it is `0` (`Real.zero_rpow`, `a_* ≠ 2`). -/
def cauchyRate (c ρ : ℝ) (K : ℕ) : ℝ :=
  ρ ^ K + Real.exp (-(c * S.intervalLength K)) + (S.intervalLength K : ℝ) ^ (2 - S.aStar) +
    S.loopNumber K

/-- Decreasing the decay constant in [WL] `eq:cauchy-sequence` increases the rate. -/
theorem cauchyRate_antitone (ρ : ℝ) (K : ℕ) :
    Antitone fun c ↦ S.cauchyRate c ρ K := by
  intro c d h
  dsimp only [cauchyRate]
  gcongr

/-- `a_* > 2`: it follows from `1 - a_* + 2α < -1` and `α > 0`. -/
theorem two_lt_aStar : 2 < S.aStar := by
  have := S.one_sub_add_two_mul_lt
  have := S.α_pos
  rw [aStar]
  linarith

/-- The exponent of the polynomial bound of `H^{2 - a_*}` is less than `-1`:
`α (a_* - 2) > 1` follows from the two conditions on `α`. -/
theorem one_lt_mul_aStar_sub_two : 1 < S.α * (S.aStar - 2) := by
  have h1 := S.sub_one_lt_mul
  have h2 := S.one_sub_add_two_mul_lt
  rw [aStar, mul_sub]
  linarith

/-- `Λ ≥ 0`. -/
theorem logFactor_nonneg (K : ℕ) : 0 ≤ S.logFactor K :=
  Real.rpow_nonneg (by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ K + 2 by linarith [K.cast_nonneg (α := ℝ)])]) _

/-- `w ≥ 0`. -/
theorem comparisonRate_nonneg (K : ℕ) : 0 ≤ S.comparisonRate K :=
  mul_nonneg (S.logFactor_nonneg K) (Real.rpow_nonneg K.cast_nonneg _)

/-- `x^W_K ≥ 0`. -/
theorem loopNumber_nonneg (K : ℕ) : 0 ≤ S.loopNumber K := by
  unfold loopNumber
  have := S.comparisonRate_nonneg K
  positivity

/-- `x^W_K` is one of the terms of `eq:cauchy-sequence`. -/
theorem loopNumber_le_cauchyRate {c ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) :
    S.loopNumber K ≤ S.cauchyRate c ρ K := by
  unfold cauchyRate
  have : 0 ≤ (S.intervalLength K : ℝ) ^ (2 - S.aStar) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have : 0 ≤ ρ ^ K := pow_nonneg hρ K
  have := Real.exp_pos (-(c * S.intervalLength K))
  linarith

/-- The terms of `eq:cauchy-sequence` are nonnegative for `ρ ≥ 0`. -/
theorem cauchyRate_nonneg {c ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) : 0 ≤ S.cauchyRate c ρ K :=
  (S.loopNumber_nonneg K).trans (S.loopNumber_le_cauchyRate hρ K)

/-- `K^α / 8 < H + 1`. -/
theorem lt_intervalLength_add_one (K : ℕ) : (K : ℝ) ^ S.α / 8 < S.intervalLength K + 1 :=
  Nat.lt_floor_add_one _

/-- `H ≤ K^α / 8`. -/
theorem intervalLength_le (K : ℕ) : (S.intervalLength K : ℝ) ≤ (K : ℝ) ^ S.α / 8 :=
  Nat.floor_le (by positivity)

/-- An integer above half the interval length in Supplement `def:close-densities`
also bounds `K^α / 16`, including when the interval is empty. -/
theorem rpow_div_le_of_intervalLength_lt_two_mul {K n : ℕ} (h : S.intervalLength K < 2 * n) :
    (K : ℝ) ^ S.α / 16 ≤ n := by
  have h' : (S.intervalLength K : ℝ) + 1 ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt h
  linarith only [h', S.lt_intervalLength_add_one K]

/-- Once positive, the length in Supplement `def:close-densities` is at least `K^α / 16`. -/
theorem rpow_div_le_intervalLength {K : ℕ} (h : 0 < S.intervalLength K) :
    (K : ℝ) ^ S.α / 16 ≤ S.intervalLength K :=
  S.rpow_div_le_of_intervalLength_lt_two_mul (lt_two_mul_self h)

/-- `∑_K e^{-cH} < ∞` for `c > 0`. -/
theorem summable_exp_neg_mul_intervalLength {c : ℝ} (hc : 0 < c) :
    Summable fun K ↦ Real.exp (-(c * S.intervalLength K)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 ≤ S.α * n :=
    ⟨⌈2 / S.α⌉₊, by rw [mul_comm, ← div_le_iff₀ S.α_pos]; exact Nat.le_ceil _⟩
  refine summable_of_le_rpow_of_one_le (A := Real.exp c * n.factorial / (c / 8) ^ n) (q := -2)
    (by norm_num) (fun K ↦ (Real.exp_pos _).le) fun K hK ↦ ?_
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  set y := c / 8 * (K : ℝ) ^ S.α with hy_def
  have hy : 0 < y := by positivity
  have h1 : Real.exp (-(c * S.intervalLength K)) ≤ Real.exp c * Real.exp (-y) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (S.lt_intervalLength_add_one K).le hc.le
    rw [hy_def]
    linarith
  have h2 : Real.exp (-y) ≤ n.factorial / y ^ n := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity), one_mul]
    have := Real.pow_div_factorial_le_exp (x := y) hy.le n
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h3 : (c / 8) ^ n * (K : ℝ) ^ (2 : ℝ) ≤ y ^ n := by
    rw [hy_def, mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ S.α) n, ← Real.rpow_mul hK0.le]
    gcongr
  calc Real.exp (-(c * S.intervalLength K)) ≤ Real.exp c * (n.factorial / y ^ n) :=
        h1.trans (by gcongr)
    _ ≤ Real.exp c * (n.factorial / ((c / 8) ^ n * (K : ℝ) ^ (2 : ℝ))) := by gcongr
    _ = Real.exp c * n.factorial / (c / 8) ^ n * (K : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hK0.le]
        field_simp

/-- `∑_K H^{2 - a_*} < ∞`. -/
theorem summable_intervalLength_rpow :
    Summable fun K ↦ (S.intervalLength K : ℝ) ^ (2 - S.aStar) := by
  have ha := S.two_lt_aStar
  have hq : S.α * (2 - S.aStar) = -(S.α * (S.aStar - 2)) := by ring
  refine summable_of_le_rpow_of_one_le (A := 16 ^ (S.aStar - 2)) (q := S.α * (2 - S.aStar))
    (by linarith [S.one_lt_mul_aStar_sub_two]) (fun K ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    fun K hK ↦ ?_
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rcases Nat.eq_zero_or_pos (S.intervalLength K) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith)]
    positivity
  calc (S.intervalLength K : ℝ) ^ (2 - S.aStar) ≤ ((K : ℝ) ^ S.α / 16) ^ (2 - S.aStar) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (S.rpow_div_le_intervalLength hpos)
          (by linarith)
    _ = 16 ^ (S.aStar - 2) * (K : ℝ) ^ (S.α * (2 - S.aStar)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hK0.le, div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]

/-- `∑_K x^W_K < ∞`. -/
theorem summable_loopNumber : Summable S.loopNumber := by
  have ha := S.two_lt_aStar
  have hα := S.α_pos
  have hlog : ∀ K : ℕ, 0 < 1 + Real.log (K + 2) := fun K ↦ by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ K + 2 by linarith [K.cast_nonneg (α := ℝ)])]
  have hw := S.comparisonRate_nonneg
  -- `(1 + H)^2 w ≤ 4 Λ K^{1 - a_* + 2α}`
  have h1 : Summable fun K : ℕ ↦ (1 + (S.intervalLength K : ℝ)) ^ 2 * S.comparisonRate K := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_one_add_log_rpow_mul_rpow S.logPower S.one_sub_add_two_mul_lt).mul_left 4)
      (eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw K))]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
    have hH : 1 + (S.intervalLength K : ℝ) ≤ 2 * (K : ℝ) ^ S.α := by
      linarith [S.intervalLength_le K, Real.one_le_rpow hK1 hα.le]
    have := hw K
    calc (1 + (S.intervalLength K : ℝ)) ^ 2 * S.comparisonRate K
        ≤ (2 * (K : ℝ) ^ S.α) ^ 2 * S.comparisonRate K := by gcongr
      _ = 4 * (S.logFactor K * ((K : ℝ) ^ (1 - S.aStar) * (K : ℝ) ^ S.α * (K : ℝ) ^ S.α)) := by
        rw [comparisonRate]
        ring
      _ = 4 * ((1 + Real.log (K + 2)) ^ S.logPower *
          (K : ℝ) ^ (1 - (S.κ₀ - 4) / 2 + 2 * S.α)) := by
        rw [← Real.rpow_add hK0, ← Real.rpow_add hK0, logFactor, aStar]
        ring_nf
  -- `(1 + log K)^4 w ≤ (1 + log (K + 2))^{c + 4} K^{1 - a_*}`
  have h2 : Summable fun K : ℕ ↦ (1 + Real.log K) ^ 4 * S.comparisonRate K := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_one_add_log_rpow_mul_rpow (S.logPower + 4) (q := 1 - S.aStar) (by linarith))
      (eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw K))]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have := hw K
    calc (1 + Real.log K) ^ 4 * S.comparisonRate K
        ≤ (1 + Real.log (K + 2)) ^ 4 * S.comparisonRate K := by
          gcongr
          linarith [Real.log_nonneg hK1]
      _ = (1 + Real.log (K + 2)) ^ (S.logPower + 4) * (K : ℝ) ^ (1 - S.aStar) := by
          rw [comparisonRate, logFactor, Real.rpow_add (hlog K), Real.rpow_ofNat]
          ring
  -- `(K + 2)^{-2} ≤ K^{-2}`
  have h3 : Summable fun K : ℕ ↦ 1 / ((K : ℝ) + 2) ^ 2 := by
    refine summable_of_le_rpow_of_one_le (A := 1) (q := -2) (by norm_num) (fun K ↦ by positivity)
      fun K hK ↦ ?_
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    rw [one_mul, Real.rpow_neg hK0.le, Real.rpow_ofNat, ← one_div]
    gcongr
    linarith
  have h : S.loopNumber = fun K ↦ (1 + (S.intervalLength K : ℝ)) ^ 2 * S.comparisonRate K +
      (1 + Real.log K) ^ 4 * S.comparisonRate K + 1 / ((K : ℝ) + 2) ^ 2 := by
    funext K
    rw [loopNumber, add_mul]
  rw [h]
  exact (h1.add h2).add h3

/-- **The sequence of [WL] `eq:cauchy-sequence` is summable** (the end of the proof of
`thm:cauchy`): its polynomial terms are `O(K^{-α(a_* - 2)})` and `O(Λ K^{1 - a_* + 2α})`, both of
exponent less than `-1`, and the others decay faster. -/
theorem summable_cauchyRate {c ρ : ℝ} (hc : 0 < c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (S.cauchyRate c ρ) :=
  (((summable_geometric_of_lt_one hρ0 hρ1).add (S.summable_exp_neg_mul_intervalLength hc)).add
    S.summable_intervalLength_rpow).add S.summable_loopNumber

end ComparisonScales

/-! ### The comparison of two cutoffs from the bounds on two runs -/

/-- **The bounds on two runs** ([WL] §11.2, proof of `thm:cauchy`) for a sequence `W K`, the
renormalised expectations `W_K(𝒞)`: the exponents of the comparison (`ComparisonScales`),
constants `C` and `c > 0`, a ratio `0 ≤ ρ < 1` of the geometric terms, and an index from which the
consecutive terms are physical quotients (`PhysicalQuotient`) with the two-run bound
`ε = C · cauchyRate K`, the sequence `a_K` of `eq:cauchy-sequence`, and the bound `η = C x^W_K`
of the constant exponents.

The fields are the inputs of the proof of `thm:cauchy` in [WL] §11.2: the two-run bound comes from
`lem:old-component`, `cor:unmatched-old`, `thm:lf-comparison` (Supplement
`S-prop:two-run-stopping`, `S-lem:young-constants`, `S-lem:affine-two-runs` through
`eq:coupling-differences` and `eq:recursion-solution`), `prop:stopping-shells`, and Supplement
`S-prop:dressed-loops-two-runs` with `eq:leading-word-difference`; the numerator bounds from
`lem:term-bound` and `prop:large-field-weight`; the bound of the constant exponents from Supplement
`S-eq:loop-numbers` and `S-prop:dressed-loops-two-runs`.

The presentations are existential (see `PhysicalQuotient`): by `PhysicalQuotient.of_norm_le`,
`TwoRunBounds` is in effect [WL] `thm:cauchy` with the sequence `a_K` of `eq:cauchy-sequence`
(`TwoRunBounds.exists_norm_sub_le_mul_cauchyRate`) together with a bound of `W_K` for `K` large.
The form with the matched labelled terms of the two runs is `TwoRunTermBounds`, from which it
follows (`TwoRunTermBounds.toTwoRunBounds`). -/
structure TwoRunBounds (W : ℕ → E) where
  /-- The exponents of the comparison. -/
  scales : ComparisonScales
  /-- The constant `C` of `eq:cauchy-sequence`. -/
  const : ℝ
  /-- The constant `c` of the term `e^{-cH}` of `eq:cauchy-sequence`. -/
  decay : ℝ
  /-- The ratio `ρ` of the geometric terms `λ_K + b^{(S)}_K ≤ C ρ^K`. -/
  ratio : ℝ
  /-- The index from which the bounds hold ("for `K` large"). -/
  start : ℕ
  /-- `c > 0`. -/
  decay_pos : 0 < decay
  /-- `ρ ≥ 0`. -/
  ratio_nonneg : 0 ≤ ratio
  /-- `ρ < 1`. -/
  ratio_lt_one : ratio < 1
  /-- From the index `start` on, `W_K` and `W_{K+1}` are the physical quotients of two runs. -/
  physicalQuotient : ∀ K, start ≤ K → Nonempty (PhysicalQuotient (W K) (W (K + 1)) const
    (const * scales.cauchyRate decay ratio K) (const * scales.loopNumber K))

namespace TwoRunBounds

variable {W : ℕ → E} (B : TwoRunBounds W)

/-- The sequence `a_K / C` of the two-run bounds is summable. -/
theorem summable_cauchyRate : Summable (B.scales.cauchyRate B.decay B.ratio) :=
  B.scales.summable_cauchyRate B.decay_pos B.ratio_nonneg B.ratio_lt_one

/-- **[WL] `thm:cauchy` with the sequence of `eq:cauchy-sequence`**, from the bounds on two runs:
there is `C'` with `|W_{K+1} - W_K| ≤ C' a_K` for every `K` from the index of the bounds on. -/
theorem exists_norm_sub_le_mul_cauchyRate : ∃ C' : ℝ, ∀ K, B.start ≤ K →
    ‖W (K + 1) - W K‖ ≤ C' * B.scales.cauchyRate B.decay B.ratio K := by
  set r := B.scales.cauchyRate B.decay B.ratio
  set C := B.const
  set M := ∑' K, r K
  have hr0 : ∀ K, 0 ≤ r K := B.scales.cauchyRate_nonneg B.ratio_nonneg
  have hrM : ∀ K, r K ≤ M := fun K ↦ B.summable_cauchyRate.le_tsum K fun j _ ↦ hr0 j
  refine ⟨2 * max 1 C * C + C * (C * Real.exp (C * M)), fun K hK ↦ ?_⟩
  obtain ⟨p⟩ := B.physicalQuotient K hK
  have hC := p.const_nonneg
  have hx := B.scales.loopNumber_le_cauchyRate (c := B.decay) B.ratio_nonneg K
  have hx0 := B.scales.loopNumber_nonneg K
  have hexp : Real.exp (C * B.scales.loopNumber K) - 1 ≤ C * Real.exp (C * M) * r K :=
    calc Real.exp (C * B.scales.loopNumber K) - 1
        ≤ C * B.scales.loopNumber K * Real.exp (C * B.scales.loopNumber K) := by
          -- `e^x - 1 ≤ x e^x`, from `1 - x ≤ e^{-x}`
          have h := Real.add_one_le_exp (-(C * B.scales.loopNumber K))
          have h' : Real.exp (-(C * B.scales.loopNumber K)) * Real.exp (C * B.scales.loopNumber K)
              = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          nlinarith [Real.exp_pos (C * B.scales.loopNumber K)]
      _ ≤ C * r K * Real.exp (C * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx hC)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hx.trans (hrM K)) hC))
            (Real.exp_pos _).le (mul_nonneg hC (hr0 K))
      _ = C * Real.exp (C * M) * r K := by ring
  calc ‖W (K + 1) - W K‖
      ≤ 2 * max 1 C * (C * r K) + C * (Real.exp (C * B.scales.loopNumber K) - 1) :=
        p.norm_sub_le
    _ ≤ 2 * max 1 C * (C * r K) + C * (C * Real.exp (C * M) * r K) := by gcongr
    _ = (2 * max 1 C * C + C * (C * Real.exp (C * M))) * r K := by ring

include B in
/-- The differences of a sequence with bounds on two runs are summable. -/
theorem summable_norm_sub : Summable fun K ↦ ‖W (K + 1) - W K‖ := by
  obtain ⟨C', hC'⟩ := B.exists_norm_sub_le_mul_cauchyRate
  exact Summable.of_norm_bounded_eventually_nat (B.summable_cauchyRate.mul_left C')
    (eventually_atTop.2 ⟨B.start, fun K hK ↦ by rw [norm_norm]; exact hC' K hK⟩)

end TwoRunBounds

namespace RGConstruction

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} (rg : RGConstruction G L) [NeZero L]
  [CompactSpace G.carrier]

/-- **The bounds on two runs for an RG construction** ([WL] §9–§11.2): for an ensemble `𝒞` at a
level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops, the renormalised expectations `W_K(𝒞)` have bounds
on two runs (`TwoRunBounds`).

Since the presentations of `TwoRunBounds` are existential, this is in effect [WL] `thm:cauchy`
with the sequence `a_K` of `eq:cauchy-sequence` and a bound of `W_K(𝒞)` for `K` large; it implies
`CutoffComparison` (`HasTwoRunBounds.cutoffComparison`).  The form with the matched labelled terms
of the two runs is `HasTwoRunTermBounds`, from which it follows
(`HasTwoRunTermBounds.hasTwoRunBounds`, `Proof/TwoRunTerms.lean`). -/
def HasTwoRunBounds (Λstar : ℝ) : Prop :=
  ∀ (mT : ℕ) (gbar : ℝ), 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ q : ℕ, 1 ≤ mT + q →
    ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
      rg.constants.qsharp E.repConst gbar ≤ q →
      Nonempty (TwoRunBounds (rg.renormExpect mT q gbar E))

variable {rg} {Λstar : ℝ}

/-- **[WL] `thm:cauchy` from the bounds on two runs**: the comparison of two cutoffs
(`CutoffComparison`) follows from the physical quotient of [WL] §11.2 (`TwoRunBounds`). -/
theorem HasTwoRunBounds.cutoffComparison (h : rg.HasTwoRunBounds Λstar) :
    rg.CutoffComparison Λstar := by
  intro mT gbar hg hg' q hq E hE hlevel
  obtain ⟨B⟩ := h mT gbar hg hg' q hq E hE hlevel
  have hs := (summable_nat_add_iff (rg.stoppingIndex gbar q + 1)).2 B.summable_norm_sub
  refine ⟨_, hs, fun K ↦ le_of_eq ?_⟩
  rw [Nat.add_comm K]

end RGConstruction

end WilsonLoop

end CoreLean
