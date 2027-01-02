module

public import CoreLean.WilsonLoop.Proof.BackwardCoupling
public import CoreLean.WilsonLoop.Proof.TwoRunGaugeWeight
import CoreLean.WilsonLoop.ForMathlib.Analysis.PowerBounds
import CoreLean.WilsonLoop.Proof.ComparisonDecay

/-!
# The coupling cost of the local constants — Supplement `eq:stopped-density`

In the proof of Supplement `prop:two-run-stopping` the local constants of the two runs differ at
the order `j` by at most `C (ĝ_j² + ε_j²) |δ_j|` per position, where `δ_j` is the difference of the
inverse squared couplings and `ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}`. The backward sum
`eq:coupling-backward` and `lem:young-constants` give `|δ_j| ≤ C w / ĝ_j` at the late orders, and
the remaining factor `ĝ_j` absorbs the logarithms of `ε_j²`. Thus each position costs at most `C w`.

This file proves the scalar estimate and applies it to the normalisations `z(g, ε)` of the gauge
fixing (Core, `def:gauge-fixing`), summed over the positions of the orders.

## Main statements

* `IsCouplingSlope.exists_sq_add_sq_mul_abs_le`: the bounds `|δ| ≤ C B w / ĝ_n` and
  `(ĝ_n² + ε_n²) |δ| ≤ C B w`.
* `abs_haarBondConstant_sub_le`: the difference of the constant `dim 𝔤 log g + log σ₀` of a bond.
* `sum_le_of_le_mul_volume` sums the costs per position against the volume bound.
* `sum_mul_abs_log_gaugeNormalisation_sub_le` applies this estimate to the change of `log z`
  for all real thresholds, using `abs_log_gaugeNormalisation_sub_le`.
* `IsCouplingSlope.exists_sum_log_gaugeNormalisation_le`: the sum over the orders of the
  differences of `log z(g, ε)`, with multiplicities bounded by volumes.
* `ComparisonScales.exists_eventually_sq_add_sq_mul_abs_le`,
  `ComparisonScales.exists_eventually_sum_log_gaugeNormalisation_le`: the same two estimates at
  the rate `w` of `eq:comparison-scales` for the orders `K ≤ 4 n`, from the backward sum.
* `ComparisonScales.exists_eventually_sum_le_of_le_mul_positionCost`: the sum over the late orders
  of any quantity bounded at each order by a count times the cost of one position.

## Implementation notes

Besides `log z(g, ε)`, the coupling enters the local constants only through `dim 𝔤 log g` per bond
(`haarBondConstant`): in the step numbers of Core `eq:step-numbers`, and in the box
constants `c_X` of Core `eq:box-denominator` (`Label.Formation.boxConstant`).
The module `StepNumberPair` uses `abs_haarBondConstant_sub_le` to sum over the bonds in the
step numbers and in a single box, and `BoxConstantPair` sums over the boxes.
Geometric counts and missing domains remain separate.

## References

Supplement `eq:comparison-scales`, `lem:young-constants`, `eq:coupling-backward`,
`prop:two-run-stopping`; Core `def:admissible`, `def:gauge-fixing`, `def:local-density`.
-/

public section

namespace CoreLean.WilsonLoop

open Filter Finset

open scoped Matrix.Norms.L2Operator

/-! ### The cost per position -/

/-- **The cost of a coupling difference per position** (Supplement, proof of
`prop:two-run-stopping`: `|δ_j| ≤ C w / ĝ_j`, and "the loss `ℓ_j^{2p₀}` in `ε_j²` is absorbed by
`ĝ_j`"). Here `ε_n = A ĝ_n (log ĝ_n⁻²)^p`. The bound on `δ` in terms of the distance from `K` is
assumed here (expected from `eq:coupling-backward` and `lem:young-constants`), with a geometric
part `x ≤ w`. The constant depends only on `c`, `A` and `p`. -/
theorem IsCouplingSlope.exists_sq_add_sq_mul_abs_le {c p : ℝ} (hc : 0 < c) (A : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K n : ℕ} {G : ℕ → ℝ} {gbar B x w δ : ℝ},
      IsCouplingSlope G K c gbar → n ≤ K → 0 ≤ B → 0 ≤ w → x ≤ w →
      |δ| ≤ B * (x + (1 + √(((K : ℝ) - n) / c)) * w) →
      |δ| ≤ C * B * (w / G n) ∧
        (G n ^ 2 + couplingThreshold A p (G n) ^ 2) * |δ| ≤ C * B * w := by
  obtain ⟨M, hM₀, hM⟩ :=
    Real.exists_one_add_log_rpow_mul_rpow_le (mul_nonneg hp zero_le_two) one_pos
  have hD : 0 ≤ 2 + 1 / c := by positivity
  refine ⟨(2 + 1 / c) * (1 + A ^ 2 * M), by positivity, ?_⟩
  intro K n G gbar B x w δ h hn hB hw hx hδ
  have hg := h.pos n hn
  have hg₁ : G n ≤ 1 := (h.le_bound n hn).trans h.bound_le_one
  have hl := Real.log_zpow_neg_two_nonneg hg hg₁
  have hlog : Real.log (G n ^ (-2 : ℤ)) ^ (p * 2) * G n ≤ M := by
    refine le_trans ?_ (hM (G n) hg hg₁)
    rw [Real.rpow_one]
    gcongr
    linarith
  -- The slope gives `√((K - n) / c) ≤ 1 / (c ĝ_n)`.
  have hroot : 2 + √(((K : ℝ) - n) / c) ≤ (2 + 1 / c) / G n := by
    rw [le_div_iff₀ hg]
    linarith [h.mul_sqrt_le hn]
  have hδ' : |δ| ≤ (2 + 1 / c) * B * (w / G n) := by
    calc |δ| ≤ B * ((2 + √(((K : ℝ) - n) / c)) * w) :=
          hδ.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      _ ≤ B * ((2 + 1 / c) / G n * w) := by gcongr
      _ = _ := by ring
  have hfactor : G n + A ^ 2 * (Real.log (G n ^ (-2 : ℤ)) ^ (p * 2) * G n) ≤ 1 + A ^ 2 * M := by
    gcongr
  refine ⟨hδ'.trans ?_, ?_⟩
  · have : 1 ≤ 1 + A ^ 2 * M := le_add_of_nonneg_right (by positivity)
    gcongr
    exact le_mul_of_one_le_right hD this
  · calc _ ≤ (G n ^ 2 + couplingThreshold A p (G n) ^ 2) * ((2 + 1 / c) * B * (w / G n)) := by
          gcongr
      _ = (2 + 1 / c) * B * w *
            (G n + A ^ 2 * (Real.log (G n ^ (-2 : ℤ)) ^ (p * 2) * G n)) := by
          rw [couplingThreshold, Real.rpow_mul hl, Real.rpow_two]
          field_simp
      _ ≤ (2 + 1 / c) * B * w * (1 + A ^ 2 * M) := by gcongr
      _ = _ := by ring

/-! ### The constant of a bond -/

/-- The change of `log g` in terms of the inverse squared coupling: for `a², b² ≤ 2 c` it is at most
`c |b⁻² - a⁻²|`. -/
theorem abs_log_sub_log_le_mul_abs_one_div_sq_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ^ 2 ≤ 2 * c) (hb' : b ^ 2 ≤ 2 * c) :
    |Real.log b - Real.log a| ≤ c * |1 / b ^ 2 - 1 / a ^ 2| := by
  have key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b ^ 2 ≤ 2 * c) :
      Real.log b - Real.log a ≤ c * |1 / b ^ 2 - 1 / a ^ 2| := by
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < b ^ 2 / a ^ 2 by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h₁
    have h₂ : b ^ 2 / a ^ 2 - 1 ≤ 2 * c * |1 / b ^ 2 - 1 / a ^ 2| := by
      calc b ^ 2 / a ^ 2 - 1 = b ^ 2 * (1 / a ^ 2 - 1 / b ^ 2) := by field_simp
        _ ≤ b ^ 2 * |1 / b ^ 2 - 1 / a ^ 2| := by
            rw [abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg b)
        _ ≤ _ := by gcongr
    push_cast at h₁
    linarith
  refine abs_sub_le_iff.2 ⟨key ha hb hb', ?_⟩
  rw [abs_sub_comm]
  exact key hb ha ha'

/-- **The change of the constant of a bond with the coupling** (Core `eq:step-numbers`,
`eq:box-denominator`; Supplement, the constants in the proof of `prop:two-run-stopping`): the
constants `dim 𝔤 log g + log σ₀` at two couplings with `g_A², g_B² ≤ (3/2) ĝ²`, as in Core
`def:admissible`(i), differ by at most `dim 𝔤 ĝ² |g_B⁻² - g_A⁻²|`. -/
theorem abs_haarBondConstant_sub_le {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
    (hG : G.LieInput) {gA gB g : ℝ} (hA : 0 < gA) (hB : 0 < gB) (hA' : gA ^ 2 ≤ 3 / 2 * g ^ 2)
    (hB' : gB ^ 2 ≤ 3 / 2 * g ^ 2) :
    |haarBondConstant hG gB - haarBondConstant hG gA| ≤
      Module.finrank ℝ (GaugeGroup.LieSpace hG) * (g ^ 2 * |1 / gB ^ 2 - 1 / gA ^ 2|) := by
  rw [haarBondConstant, haarBondConstant, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    Nat.abs_cast]
  gcongr
  have hg := sq_nonneg g
  exact abs_log_sub_log_le_mul_abs_one_div_sq_sub hA hB (c := g ^ 2) (by linarith) (by linarith)

/-! ### Summing the cost per position -/

/-- The volume estimate in the proof of Supplement `prop:two-run-stopping`. A cost at most
`D mᵢ` at each order sums to at most `D A V` given the counts `mᵢ ≤ A volᵢ` and total volume
at most `V`. -/
theorem sum_le_of_le_mul_volume {ι : Type*} {s : Finset ι} {f m vol : ι → ℝ} {D A V : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hvol : ∀ i ∈ s, m i ≤ A * vol i)
    (hV : ∑ i ∈ s, vol i ≤ V) (hf : ∀ i ∈ s, f i ≤ D * m i) :
    ∑ i ∈ s, f i ≤ D * A * V := by
  calc
    _ ≤ ∑ i ∈ s, D * (A * vol i) := sum_le_sum fun i hi ↦
      (hf i hi).trans (mul_le_mul_of_nonneg_left (hvol i hi) hD)
    _ = D * A * ∑ i ∈ s, vol i := by rw [← mul_sum, ← mul_sum, mul_assoc]
    _ ≤ _ := by gcongr

/-! ### The normalisations of the gauge fixing -/

section GaugeNormalisation

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

/-- The differences of `log z(g, ε)` between two runs, summed with multiplicities `m_i ≤ A vol_i`:
if each `ε_i² |g_B⁻² - g_A⁻²|` is at most `D`, the sum is at most `D A V`, for a total volume at
most `V` (Supplement, the constants in the proof of `prop:two-run-stopping`). -/
theorem sum_mul_abs_log_gaugeNormalisation_sub_le {ι : Type*} {s : Finset ι}
    {gA gB ε m vol : ι → ℝ} {D A V : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hvol : ∀ i ∈ s, m i ≤ A * vol i) (hV : ∑ i ∈ s, vol i ≤ V)
    (h : ∀ i ∈ s, ε i ^ 2 * |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤ D) :
    ∑ i ∈ s, m i * |Real.log (gaugeNormalisation G (gB i) (ε i)) -
      Real.log (gaugeNormalisation G (gA i) (ε i))| ≤ D * A * V := by
  refine sum_le_of_le_mul_volume hD hA hvol hV fun i hi ↦ ?_
  rw [mul_comm D]
  apply mul_le_mul_of_nonneg_left _ (hm i hi)
  refine (abs_log_gaugeNormalisation_sub_le G (gA i) (gB i) (ε i)).trans (le_trans ?_ (h i hi))
  exact mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) (abs_nonneg _)

end GaugeNormalisation

/-- **The cost of the normalisations of the gauge fixing** (Supplement, the constants in the proof
of `prop:two-run-stopping`; Core `def:gauge-fixing`): the differences of `log z(g, ε_i)` at the
couplings `g^A_i`, `g^B_i` of the two runs and the common `ε_i = A₀ ĝ_i (log ĝ_i⁻²)^p`, with
multiplicities `m_i ≤ A vol_i`, sum to at most `C B A V w`. The bounds of the coupling differences
are assumed here as in `IsCouplingSlope.exists_sq_add_sq_mul_abs_le`, and so is the count of
the positions by the volumes. The constant depends only on `c`, `A₀` and `p`. -/
theorem IsCouplingSlope.exists_sum_log_gaugeNormalisation_le {c p : ℝ} (hc : 0 < c) (A₀ : ℝ)
    (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
      {K l n : ℕ} {g gA gB x m vol : ℕ → ℝ} {gbar B w A V : ℝ},
      IsCouplingSlope g K c gbar → n ≤ K + 1 → 0 ≤ B → 0 ≤ w →
      (∀ i ∈ Ico l n, x i ≤ w) →
      (∀ i ∈ Ico l n, |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤
        B * (x i + (1 + √(((K : ℝ) - i) / c)) * w)) →
      0 ≤ A → (∀ i ∈ Ico l n, 0 ≤ m i) → (∀ i ∈ Ico l n, m i ≤ A * vol i) →
      ∑ i ∈ Ico l n, vol i ≤ V →
      ∑ i ∈ Ico l n, m i *
        |Real.log (gaugeNormalisation G (gB i) (couplingThreshold A₀ p (g i))) -
          Real.log (gaugeNormalisation G (gA i) (couplingThreshold A₀ p (g i)))| ≤
        C * B * A * V * w := by
  obtain ⟨C, hC, hcost⟩ := exists_sq_add_sq_mul_abs_le hc A₀ hp
  refine ⟨C, hC, ?_⟩
  intro N _ G _ K l n g gA gB x m vol gbar B w A V h hn hB hw hx hδ hA hm hvol hV
  refine (sum_mul_abs_log_gaugeNormalisation_sub_le G (D := C * B * w) (by positivity) hA hm hvol
    hV fun i hi ↦ ?_).trans_eq (by ring)
  have hiK : i ≤ K := by have := (mem_Ico.1 hi).2; omega
  refine le_trans ?_ (hcost h hiK hB hw (hx i hi) (hδ i hi)).2
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)

/-! ### At the rate of the comparison -/

namespace ComparisonScales

variable (S : ComparisonScales)

/-- **The coupling differences at the late orders** (Supplement, proof of
`prop:two-run-stopping`): for large `K` and all orders `n ≤ K` with `K ≤ 4 n`, in particular for
`n ≥ l - 1`, the backward sum gives `|δ_n| ≤ C (1 + E + Z) w / ĝ_n` and
`(ĝ_n² + ε_n²) |δ_n| ≤ C (1 + E + Z) w`, with `ε_n = A ĝ_n (log ĝ_n⁻²)^p`.

Assumed here are the backward sum (expected from `eq:coupling-backward`), the bounds
`e_i ≤ E m_i` and `z_j^pol ≤ Z w` (expected from `lem:young-constants`), and the individual bounds
`HasSecondComparisonBounds`. The constant and the threshold for `K` precede the couplings, the
orders and the trial constants `E`, `Z`. -/
theorem exists_eventually_sq_add_sq_mul_abs_le (hS : 0 ≤ S.logPower) {c p t Cu Cz Cδ E₀ : ℝ}
    (hc : 0 < c) (A : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J : ℕ} {G : ℕ → ℝ} {gbar : ℝ} {u z e δ : ℕ → ℝ},
      IsCouplingSlope G K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds G J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) G i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ n ≤ K, |δ n| ≤ Cδ * ∑ i ∈ Ioc n K, (E₀ * e i + u i * z i)) →
      ∀ n ≤ K, K ≤ 4 * n →
        |δ n| ≤ C * (1 + E + Z) * (S.comparisonRate K / G n) ∧
        (G n ^ 2 + couplingThreshold A p (G n) ^ 2) * |δ n| ≤
          C * (1 + E + Z) * S.comparisonRate K := by
  obtain ⟨B, hB, hback⟩ :=
    exists_abs_coupling_sub_le_of_secondBounds hc S.two_lt_aStar ht ht' hu hz hd h₀
  obtain ⟨C, hC, hcost⟩ := IsCouplingSlope.exists_sq_add_sq_mul_abs_le hc A hp
  refine ⟨C * B, by positivity, ?_⟩
  filter_upwards [S.eventually_logFactor_mul_succ_pow_le_comparisonRate ht.le ht'] with K hK
  intro E Z hE hZ J G gbar u z e δ h hJ hX he hlate hδ n hn hKn
  have hw := S.comparisonRate_nonneg K
  rcases hn.eq_or_lt with rfl | hlt
  · -- At the last common order the backward sum is empty.
    have hzero : |δ n| = 0 := le_antisymm (by simpa using hδ n le_rfl) (abs_nonneg _)
    have hg := h.pos n le_rfl
    rw [hzero, mul_zero]
    constructor <;> positivity
  · have hbound := (hback hE hZ h hJ (S.logFactor_nonneg K) (S.rpow_le_comparisonRate hS K) hX he
      hlate (fun i hi ↦ hδ i hi.le) n hlt).1
    simpa only [mul_assoc] using hcost h hn (by positivity) hw (hK n hKn) hbound

/-- **The late-order sum of a local constant** (Supplement, the constants in the proof of
`prop:two-run-stopping`): a quantity which at each order `l ≤ i < n ≤ K + 1`, `K ≤ 4 l`, is at most
`m_i` times the cost `(ĝ_i² + ε_i²) |δ_i|` of one position sums to at most `B (1 + E + Z) A V w`
for large `K`. Here `δ_i = 1 / (g^B_i)² - 1 / (g^A_i)²`, and the counts satisfy `m_i ≤ A vol_i` with
total volume at most `V` (assumed here, expected from the geometry in `prop:two-run-stopping`).
The assumptions on `δ` are those of `exists_eventually_sq_add_sq_mul_abs_le`. The constant and the
threshold for `K` precede the quantity, the couplings, the counts and the trial constants. -/
theorem exists_eventually_sum_le_of_le_mul_positionCost (hS : 0 ≤ S.logPower)
    {c p t Cu Cz Cδ E₀ : ℝ} (hc : 0 < c) (A₀ : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J l n : ℕ} {g gA gB u z e m vol : ℕ → ℝ} {gbar A V : ℝ} (f : Ico l n → ℝ),
      IsCouplingSlope g K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds g J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) g i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ i ≤ K, |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤
        Cδ * ∑ j ∈ Ioc i K, (E₀ * e j + u j * z j)) →
      K ≤ 4 * l → n ≤ K + 1 →
      0 ≤ A → (∀ i ∈ Ico l n, 0 ≤ m i) → (∀ i ∈ Ico l n, m i ≤ A * vol i) →
      ∑ i ∈ Ico l n, vol i ≤ V →
      (∀ i : Ico l n, f i ≤ m i * ((g i ^ 2 + couplingThreshold A₀ p (g i) ^ 2) *
        |1 / gB i ^ 2 - 1 / gA i ^ 2|)) →
      ∑ i, f i ≤ B * (1 + E + Z) * A * V * S.comparisonRate K := by
  obtain ⟨B, hB, hcost⟩ :=
    S.exists_eventually_sq_add_sq_mul_abs_le hS hc A₀ hp ht ht' hu hz hd h₀
  refine ⟨B, hB, ?_⟩
  filter_upwards [hcost] with K hK
  intro E Z hE hZ J l n g gA gB u z e m vol gbar A V f h hJ hX he hlate hδ hl hn hA hm
    hvol hV hf
  have hw := S.comparisonRate_nonneg K
  refine (sum_le_of_le_mul_volume (m := fun i : Ico l n ↦ m i) (vol := fun i ↦ vol i)
    (D := B * (1 + E + Z) * S.comparisonRate K) (by positivity) hA
    (fun i _ ↦ hvol i i.2) ((sum_coe_sort _ vol).trans_le hV) fun i _ ↦ ?_).trans_eq
    (by ring)
  obtain ⟨hli, hin⟩ := mem_Ico.1 i.2
  refine (hf i).trans ?_
  rw [mul_comm (B * _ * _)]
  exact mul_le_mul_of_nonneg_left (hK hE hZ h hJ hX he hlate hδ i (by omega) (by omega)).2
    (hm i i.2)

/-- **The normalisations of the gauge fixing at the late orders** (Supplement, the constants in the
proof of `prop:two-run-stopping`): for large `K` the differences of `log z(g, ε_i)` of the two runs
at the orders `l ≤ i < n ≤ K + 1`, `K ≤ 4 l`, sum to at most `C (1 + E + Z) A V w`. The
multiplicities are at most `A vol_i`, with total volume at most `V`. Here `i` is the order of the
coupling: the source charges the step to the order `i + 1`, with the coupling of the order `i`, to
`|Z_{i+1}|_{i+1}`, so for its orders from `l` on take the lower end `l - 1` and
`vol i = |Z_{i+1}|_{i+1}`. The assumptions on the
coupling differences `1 / (g^B_i)² - 1 / (g^A_i)²` are those of
`exists_eventually_sq_add_sq_mul_abs_le`. -/
theorem exists_eventually_sum_log_gaugeNormalisation_le (hS : 0 ≤ S.logPower)
    {c p t Cu Cz Cδ E₀ : ℝ} (hc : 0 < c) (A₀ : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
      {J l n : ℕ} {g gA gB u z e m vol : ℕ → ℝ} {gbar A V : ℝ},
      IsCouplingSlope g K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds g J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) g i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ i ≤ K, |1 / gB i ^ 2 - 1 / gA i ^ 2| ≤
        Cδ * ∑ j ∈ Ioc i K, (E₀ * e j + u j * z j)) →
      K ≤ 4 * l → n ≤ K + 1 →
      0 ≤ A → (∀ i ∈ Ico l n, 0 ≤ m i) → (∀ i ∈ Ico l n, m i ≤ A * vol i) →
      ∑ i ∈ Ico l n, vol i ≤ V →
      ∑ i ∈ Ico l n, m i *
        |Real.log (gaugeNormalisation G (gB i) (couplingThreshold A₀ p (g i))) -
          Real.log (gaugeNormalisation G (gA i) (couplingThreshold A₀ p (g i)))| ≤
        C * (1 + E + Z) * A * V * S.comparisonRate K := by
  obtain ⟨C, hC, hsum⟩ :=
    S.exists_eventually_sum_le_of_le_mul_positionCost hS hc A₀ hp ht ht' hu hz hd h₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsum] with K hK
  intro E Z hE hZ N _ G _ J l n g gA gB u z e m vol gbar A V h hJ hX he hlate hδ hl hn hA hm
    hvol hV
  rw [← sum_coe_sort]
  refine hK hE hZ _ h hJ hX he hlate hδ hl hn hA hm hvol hV fun i ↦
    mul_le_mul_of_nonneg_left ?_ (hm i i.2)
  refine (abs_log_gaugeNormalisation_sub_le G (gA i) (gB i) _).trans
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact (half_le_self (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))

end ComparisonScales

end CoreLean.WilsonLoop
