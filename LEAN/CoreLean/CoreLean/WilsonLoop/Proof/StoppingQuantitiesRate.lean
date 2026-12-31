module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.PowerBounds
public import CoreLean.WilsonLoop.GaugeGroup.RepConstCharacter
public import CoreLean.WilsonLoop.Proof.LoopLengths
public import CoreLean.WilsonLoop.Proof.StepRemainder
public import CoreLean.WilsonLoop.Proof.StoppingEstimates

/-!
# Quantities of the stopping step from factors and rates

The quantities `B_E(𝒞)` and `I_*(𝒞)` of [WL] `eq:nonvanishing-quantities` are functions of the data
of the ensemble (`EnsembleData`): of the characters, the isolation ratios and the perimeters of its
loops.  The bounds proved for them on a run have the form `F(c_𝒞) h(ḡ) P_q(𝒞)`, with
`h(ḡ) = B ḡ^k (1 + log ḡ⁻²)^p`.  This file reads `c_𝒞` and `P_q(𝒞)` off the data, shows that `h` is
a rate, and forms the quantities of the stopping step whose `B_E(𝒞)` is such a bound and whose
`I_*(𝒞)` is such a bound plus `2 B_E(𝒞)`, as the term `ℓ₀` needs them
(`ZeroCouplingSetting.WLConstruction.HasTrivialTermBounds`).

## Main definitions

* `EnsembleData.repConst`, `EnsembleData.perimeterSum`: `c_𝒞` and `P_q(𝒞)` as functions of the data.
* `logPowerRate`: the rate `|ḡ^k (1 + log ḡ⁻²)^p|`.
* `RGConstruction.StoppingQuantities.ofRates`: the quantities.

## Main statements

* `Ensemble.repConst_data`, `Ensemble.perimeterSum_data`.
* `RGConstruction.StoppingQuantities.ofRates_remainderSum`,
  `RGConstruction.StoppingQuantities.ofRates_insertionTotal`: `B_E(𝒞)` and `I(𝒞)` of the
  quantities.
* `isStoppingRate_logPowerRate`: a monotone factor and `B |ḡ^k (1 + log ḡ⁻²)^p|` are a factor and
  a rate.

## References

* [WL] `eq:nonvanishing-quantities`, `eq:representation-constant`, `eq:insertion-total`,
  `cor:remainder-sum`, `prop:nonvanishing`.
-/

@[expose] public section

noncomputable section

open Filter Set

open scoped Topology

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The numbers of an ensemble from its data -/

namespace EnsembleData

/-- **`c_𝒞` from the data of the ensemble** ([WL] `eq:representation-constant`): the largest of the
numbers `c_π`, which are functions of the characters (`Irrep.repConst_eq_of_character_eq`). -/
def repConst (d : EnsembleData G) : ℝ :=
  (d.map fun p ↦ Function.extend Irrep.character Irrep.repConst 0 p.1).foldr max 0

theorem repConst_nonneg (d : EnsembleData G) : 0 ≤ d.repConst := by
  unfold repConst
  induction d with
  | nil => exact le_rfl
  | cons a l ih => exact ih.trans (le_max_right _ _)

/-- **`P_q(𝒞)` from the data of the ensemble**: the sum of the perimeters. -/
def perimeterSum (d : EnsembleData G) : ℕ :=
  (d.map fun p ↦ p.2.2).sum

end EnsembleData

namespace Ensemble

variable {n : ℕ} (E : Ensemble n G)

@[simp]
theorem repConst_data [CompactSpace G.carrier] : EnsembleData.repConst E.data = E.repConst := by
  have h : Function.FactorsThrough (Irrep.repConst (G := G)) Irrep.character :=
    fun _ _ h ↦ Irrep.repConst_eq_of_character_eq h
  simp only [EnsembleData.repConst, data, repConst, List.map_map, Function.comp_def,
    h.extend_apply]

@[simp]
theorem perimeterSum_data : EnsembleData.perimeterSum E.data = E.perimeterSum := by
  simp only [EnsembleData.perimeterSum, data, perimeterSum, List.map_map, Function.comp_def]

/-- The perimeter `P_q(𝒞)` as a sum of real numbers. -/
theorem perimeterSum_eq_sum :
    (E.perimeterSum : ℝ) = (E.loops.map fun p ↦ (p.1.perimeter : ℝ)).sum := by
  simp only [perimeterSum, Nat.cast_list_sum, List.map_map, Function.comp_def]

end Ensemble

/-! ### The rates -/

/-- **The rate `ḡ^k (1 + log ḡ⁻²)^p`** of the amplitudes of the steps against the coupling `ḡ`
([WL] `eq:amplitude-bound`, `eq:nonvanishing-quantities`), with the absolute value, so that it is
nonnegative for every `ḡ`. -/
def logPowerRate (k : ℕ) (p g : ℝ) : ℝ :=
  |g ^ k * (1 + Real.log (g ^ (-2 : ℤ))) ^ p|

theorem logPowerRate_nonneg (k : ℕ) (p g : ℝ) : 0 ≤ logPowerRate k p g :=
  abs_nonneg _

/-- The absolute value can be left out for `0 < ḡ ≤ 1`. -/
theorem logPowerRate_eq (k : ℕ) (p : ℝ) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    logPowerRate k p g = g ^ k * (1 + Real.log (g ^ (-2 : ℤ))) ^ p := by
  have := Real.log_zpow_neg_two_nonneg hg hg1
  exact abs_of_nonneg (by positivity)

theorem tendsto_logPowerRate {k : ℕ} (hk : k ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (logPowerRate k p) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_one_add_log_rpow hk hp).abs
  rwa [abs_zero] at h

/-- **A nonnegative monotone factor and `B ḡ^k (1 + log ḡ⁻²)^p` are a factor and a rate** of [WL]
`eq:nonvanishing-quantities`. -/
theorem isStoppingRate_logPowerRate {F : ℝ → ℝ} (hF : ∀ c, 0 ≤ F c) (hmono : MonotoneOn F (Ici 0))
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : k ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    IsStoppingRate F fun g ↦ B * logPowerRate k p g where
  factor_nonneg c _ := hF c
  monotoneOn_factor := hmono
  rate_nonneg g := mul_nonneg hB (logPowerRate_nonneg k p g)
  tendsto_rate := by simpa only [mul_zero] using (tendsto_logPowerRate hk hp).const_mul B

/-! ### The quantities -/

namespace RGConstruction.StoppingQuantities

variable [CompactSpace G.carrier] {L : ℕ} [NeZero L] {rg : RGConstruction G L} {Λstar : ℝ}
  {mT q : ℕ}

/-- **The quantities of the stopping step for the term `ℓ₀`, from factors and rates** ([WL]
`eq:nonvanishing-quantities`): `B_E(𝒞) = F_E(c_𝒞) h_E(ḡ) P_q(𝒞)`,
`I(𝒞) = F_I(c_𝒞) h_I(ḡ) P_q(𝒞) + 2 B_E(𝒞)`, the rate `h_y` of the leading words with its threshold
`m_G`, and no bound of the terms with large fields (`δ̄_LF = 0`).  The number `2 B_E(𝒞)` in `I(𝒞)`
is that of `ZeroCouplingSetting.WLConstruction.HasTrivialTermBounds`. -/
@[simps remainderSum insertionTotal]
def ofRates {FE hE FI hI hy : ℝ → ℝ} (HE : IsStoppingRate FE hE) (HI : IsStoppingRate FI hI)
    (hy_nonneg : ∀ g, 0 ≤ hy g) (hy_tendsto : Tendsto hy (𝓝[>] 0) (𝓝 0)) {mG : ℝ} (hmG : 0 < mG) :
    rg.StoppingQuantities Λstar mT q where
  remainderSum g d := FE d.repConst * hE g * d.perimeterSum
  insertionTotal g d := FI d.repConst * hI g * d.perimeterSum +
    2 * (FE d.repConst * hE g * d.perimeterSum)
  largeFieldWeight _ := 0
  remainderFactor := FE
  insertionFactor := FI + (FE + FE)
  remainderRate := hE
  insertionRate := hI + (hE + hE)
  flatRate := hy
  flatThreshold := mG
  remainderSum_nonneg g d := mul_nonneg (mul_nonneg (HE.factor_nonneg _ d.repConst_nonneg)
    (HE.rate_nonneg g)) (Nat.cast_nonneg _)
  insertionTotal_nonneg g d := add_nonneg
    (mul_nonneg (mul_nonneg (HI.factor_nonneg _ d.repConst_nonneg) (HI.rate_nonneg g))
      (Nat.cast_nonneg _))
    (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (HE.factor_nonneg _ d.repConst_nonneg)
      (HE.rate_nonneg g)) (Nat.cast_nonneg _)))
  largeFieldWeight_nonneg _ := le_rfl
  isStoppingRate_remainder := HE
  isStoppingRate_insertion := HI.add (HE.add HE)
  flatRate_nonneg := hy_nonneg
  tendsto_largeFieldWeight := tendsto_const_nhds
  tendsto_flatRate := hy_tendsto
  flatThreshold_pos := hmG
  remainderSum_le g _ _ E _ _ := by
    have h := mul_nonneg (HE.factor_nonneg _ E.repConst_nonneg) (HE.rate_nonneg g)
    rw [E.repConst_data, E.perimeterSum_data, E.perimeterSum_eq_sum]
    exact mul_le_mul_of_nonneg_left (List.sum_le_sum fun p _ ↦
      le_add_of_nonneg_left p.1.isolationRatio_nonneg) h
  insertionTotal_le g _ _ E _ _ := by
    have hP : (0 : ℝ) ≤ E.perimeterSum := Nat.cast_nonneg _
    have hc := E.repConst_nonneg
    have h₁ := HE.add_mul_le HE hc g hP
    have h₂ := HI.add_mul_le (HE.add HE) hc g hP
    rw [E.repConst_data, E.perimeterSum_data, ← E.perimeterSum_eq_sum]
    linarith

end RGConstruction.StoppingQuantities

end CoreLean.WilsonLoop
