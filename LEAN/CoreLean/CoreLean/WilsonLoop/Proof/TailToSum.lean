module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.ByParts
public import CoreLean.WilsonLoop.Proof.DeviationQuantity

/-!
# From the tails to the sum — [WL] `lem:tail-to-sum`, `eq:tail-weights`

[WL] bounds the insertions of the deviation species of a dressed loop in two forms: each insertion
by the deviation of the background in its comparison region (`eq:per-insertion`), and the
coefficients of these bounds, summed over the groups which reach beyond the radius `R_t`, by the
tail `W_t = Σ_{t' ≥ t} w_{t'}` of the tail weights (`eq:tail-clause`).  `lem:tail-to-sum` recovers
from them the bound of the sum by the deviation `δ*_𝔫(U)`, by a summation by parts.

This file specialises the summation by parts against the tails (`tsum_mul_le_of_tail_le`,
`ForMathlib/Topology/Algebra/InfiniteSum/ByParts.lean`) to the deviation
(`tsum_mul_deviationLevel_le`).

## Main definitions

* `CoreLean.WilsonLoop.tailSum`: the tail `W_t = Σ_{t' ≥ t} w_{t'}` of the tail weights.
* `CoreLean.WilsonLoop.deviationLevel`: `m_t = max{|U(∂p) - 1| : p ∈ 𝒫_t(𝔫)}` for `t ≥ 1`,
  `m_0 = 0`.

## Main statements

* `tailSum_eq_add_tailSum_succ`: `W_t = w_t + W_{t+1}`.
* `deviationQuantity_eq_tsum_deviationLevel`: `δ*_𝔫(U) = L^{2k} Σ_t w_t m_t`.
* `tsum_mul_deviationLevel_le`: **[WL] `lem:tail-to-sum`**, its summation: from the tail bounds,
  `Σ_W β_W m_{t(W)} ≤ A δ*_𝔫(U)`.

## References

* [WL] `lem:tail-to-sum`, `eq:tail-weights`, `eq:deviation-quantity`, `eq:tail-clause`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The tails of the tail weights -/

/-- **The tail of the tail weights** `W_t = Σ_{t' ≥ t} w_{t'}` ([WL] `eq:tail-weights`). -/
def tailSum (η : ℝ) (t : ℕ) : ℝ := ∑' u, {u | t ≤ u}.indicator (tailWeight η) u

theorem tailSum_nonneg (η : ℝ) (t : ℕ) : 0 ≤ tailSum η t :=
  tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ tailWeight_nonneg _ _) _

/-- **`W_t = w_t + W_{t+1}`** ([WL], the proof of `lem:tail-to-sum`: `W_t - W_{t+1} = w_t`). -/
theorem tailSum_eq_add_tailSum_succ {η : ℝ} (hη : 0 < η) (t : ℕ) :
    tailSum η t = tailWeight η t + tailSum η (t + 1) := by
  have h (u : ℕ) : {u | t ≤ u}.indicator (tailWeight η) u =
      (if u = t then tailWeight η t else 0) + {u | t + 1 ≤ u}.indicator (tailWeight η) u := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> first | omega | simp_all
  rw [tailSum, tsum_congr h, Summable.tsum_add (hasSum_ite_eq t _).summable
    ((summable_tailWeight hη).indicator _), tsum_ite_eq, tailSum]

/-- The tails decrease. -/
theorem tailSum_antitone {η : ℝ} (hη : 0 < η) : Antitone (tailSum η) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [tailSum_eq_add_tailSum_succ hη t]
    exact le_add_of_nonneg_left (tailWeight_nonneg _ _)

/-- **The tails are positive** for a positive rate: `W_t ≥ w_t > 0`. -/
theorem tailSum_pos {η : ℝ} (hη : 0 < η) (t : ℕ) : 0 < tailSum η t := by
  rw [tailSum_eq_add_tailSum_succ hη t]
  exact add_pos_of_pos_of_nonneg (by unfold tailWeight; positivity) (tailSum_nonneg _ _)

/-! ### The deviation by levels -/

variable {N n : ℕ} {G : GaugeGroup N} [NeZero n]

/-- **The deviation at the level `t`** ([WL], the proof of `lem:tail-to-sum`):
`m_t = max{|U(∂p) - 1| : p ∈ 𝒫_t(𝔫)}` for `t ≥ 1`, with the plaquettes `𝒫_t(𝔫)` of `Ω` within
the fine distance `R₀ (t + 1) s` of the sites `S` of the traversal (`nearPlaquettes`), and
`m_0 = 0`. -/
def deviationLevel (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) (t : ℕ) : ℝ :=
  if t = 0 then 0 else maxPlaqDev U (nearPlaquettes Ω S (R₀ * (t + 1) * s))

@[simp]
theorem deviationLevel_zero (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) :
    deviationLevel Ω S s R₀ U 0 = 0 := by
  simp [deviationLevel]

theorem deviationLevel_of_ne_zero (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) {t : ℕ}
    (ht : t ≠ 0) :
    deviationLevel Ω S s R₀ U t = maxPlaqDev U (nearPlaquettes Ω S (R₀ * (t + 1) * s)) := by
  simp [deviationLevel, ht]

/-- **The deviation by levels is nondecreasing**: the sets `𝒫_t(𝔫)` increase with `t`. -/
theorem monotone_deviationLevel (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) :
    Monotone (deviationLevel Ω S s R₀ U) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [deviationLevel_zero, zero_add, deviationLevel_of_ne_zero _ _ _ _ _ one_ne_zero]
    exact maxPlaqDev_nonneg U _
  rw [deviationLevel_of_ne_zero _ _ _ _ _ ht, deviationLevel_of_ne_zero _ _ _ _ _ t.succ_ne_zero]
  exact maxPlaqDev_mono U (nearPlaquettes_mono le_rfl le_rfl (by gcongr; omega))

/-- The deviation at every level is at most the largest deviation of a plaquette. -/
theorem deviationLevel_le (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) (t : ℕ) :
    deviationLevel Ω S s R₀ U t ≤ maxPlaqDev U (plaquettesIn univ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using maxPlaqDev_nonneg U _
  rw [deviationLevel_of_ne_zero _ _ _ _ _ ht]
  exact maxPlaqDev_mono U (nearPlaquettes_subset _ _ _)

theorem deviationLevel_nonneg (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) (t : ℕ) :
    0 ≤ deviationLevel Ω S s R₀ U t := by
  simpa using monotone_deviationLevel Ω S s R₀ U (Nat.zero_le t)

theorem summable_tailWeight_mul_deviationLevel {η : ℝ} (hη : 0 < η) (Ω S : Finset (Site n))
    (s R₀ : ℕ) (U : GField G n) :
    Summable fun t ↦ tailWeight η t * deviationLevel Ω S s R₀ U t :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (tailWeight_nonneg η t)
    (deviationLevel_nonneg Ω S s R₀ U t))
    (fun t ↦ mul_le_mul_of_nonneg_left (deviationLevel_le Ω S s R₀ U t) (tailWeight_nonneg η t))
    ((summable_tailWeight hη).mul_right _)

/-- **The deviation by levels** ([WL] `eq:deviation-quantity`): `δ*_𝔫(U) = s² Σ_t w_t m_t`. -/
theorem deviationQuantity_eq_tsum_deviationLevel {η : ℝ} (hη : 0 < η) (Ω S : Finset (Site n))
    (s R₀ : ℕ) (U : GField G n) :
    deviationQuantity η Ω S s R₀ U =
      (s : ℝ) ^ 2 * ∑' t, tailWeight η t * deviationLevel Ω S s R₀ U t := by
  rw [deviationQuantity,
    (summable_tailWeight_mul_deviationLevel hη Ω S s R₀ U).tsum_eq_zero_add,
    deviationLevel_zero, mul_zero, zero_add]
  congr 1

/-- **[WL] `lem:tail-to-sum`, the summation**: for the groups `i` with nonnegative summable
coefficients `β_i`, which reach the level `τ i`, if for every `t ≥ 1` the coefficients of the
groups with `τ i ≥ t` sum to at most `A s² W_t`, then `Σ_i β_i m_{τ i} ≤ A δ*_𝔫(U)`. -/
theorem tsum_mul_deviationLevel_le {ι : Type*} {β : ι → ℝ} {τ : ι → ℕ} {A η : ℝ} (hη : 0 < η)
    (hβ : 0 ≤ β) (hsβ : Summable β) (hA : 0 ≤ A) (Ω S : Finset (Site n)) (s R₀ : ℕ)
    (U : GField G n)
    (h : ∀ t, 1 ≤ t → ∑' i, {i | t ≤ τ i}.indicator β i ≤ A * (s : ℝ) ^ 2 * tailSum η t) :
    ∑' i, β i * deviationLevel Ω S s R₀ U (τ i) ≤ A * deviationQuantity η Ω S s R₀ U := by
  rw [deviationQuantity_eq_tsum_deviationLevel hη, ← mul_assoc]
  exact tsum_mul_le_of_tail_le hβ hsβ (tailWeight_nonneg η) (summable_tailWeight hη)
    (monotone_deviationLevel Ω S s R₀ U) (deviationLevel_zero _ _ _ _ _)
    (summable_tailWeight_mul_deviationLevel hη Ω S s R₀ U) (by positivity) h

end CoreLean.WilsonLoop
