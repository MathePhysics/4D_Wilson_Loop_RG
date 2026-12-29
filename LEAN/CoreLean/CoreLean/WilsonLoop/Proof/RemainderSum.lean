module

public import CoreLean.WilsonLoop.Proof.CornerCount
public import CoreLean.WilsonLoop.Proof.Separation
public import CoreLean.WilsonLoop.Proof.StoppingRates

/-!
# The sum of the remainders of the steps — [WL] `cor:remainder-sum`

[WL] `cor:remainder-sum` bounds the sum `Σ_{j ≤ K'} ε_j(𝒞, T)` of the remainders
`eq:step-remainder`, the bound of the constant `E_const` of a dressed loop (`eq:scalar-bounds`), by
`B_E(𝒞) = Σ_i (P(C_i)/r(C_i) + P_q(C_i)) (C'_E 𝔞̄ + C''_E S^𝐑(ḡ))`, with `C'_E`, `C''_E`
nondecreasing in `c_𝒞`, `𝔞̄ → 0` and `S^𝐑(ḡ) → 0`.  Here the sum up to any step `n` is at most a
constant times `P_q(𝒞)` times the maximum over the steps `1 ≤ j ≤ n` of

`(C^𝒦_E + C̄_Z + C_cr) 𝔞_j + (C^R_E + C^{𝐑×}_E) R_j³ 𝔢̄(g_j)`,

where the constant depends on the rates of the class (`ν` among them), on `Λ`, `L` and `M` only.
By `eq:sup-amplitudes` (`Proof/StoppingRates.lean`) this is at most
`F(c) B ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)` along a history, with an explicit factor `F(c)` of the
constants of the class, which is nondecreasing in them (`DressedRunConstants.remainderFactor`).
The bound `F(c) B ḡ P_q(𝒞)`, of the form of `eq:nonvanishing-quantities`, follows as well.

## Main definitions

* `StepRemainderData.IsScaled`: the numbers of a step as they are for an ensemble of a given
  perimeter and corner isolation.
* `DressedRunConstants.remainderFactor`: the factor `F(c)`.

## Main statements

* `ParameterConstants.TubeSetting.isScaled_stepRemainderData`: the numbers of a step of a run are.
* `exists_stepRemainder_le`: the remainder of a step is at most a constant times
  `P(𝒞) / a_j`, times the amplitudes `𝔞_j` and `R_j³ 𝔢̄(g_j)`.
* `ParameterConstants.TubeSetting.exists_constBound_runBounds_le_perimeterSum_mul_of_le`:
  **[WL] `cor:remainder-sum`**.
* `ParameterConstants.TubeSetting.exists_constBound_runBounds_le_sq_mul_log`: its form with the
  rate `ḡ² (1 + log ḡ⁻²)^{6p₀}`, the size of `𝔞̄` in `eq:amplitude-bound`.
* `ParameterConstants.TubeSetting.exists_constBound_runBounds_le`: the linear form, a rate of
  `B_E(𝒞)` in `eq:nonvanishing-quantities`.

## Implementation notes

* **The sum over the steps.**  Every term of `eq:step-remainder` has a factor `e^{-δ a_j}` (in the
  corner terms by `r(𝒞) ≥ 3/8`, in the torus terms by `ι_{T,j} ≥ a_j/4`), with a rate `δ` which is a
  constant, or a constant over `R_j`.  With `a e^{-δ a} ≤ 2 δ⁻² a⁻¹` the terms sum as
  `Σ_j L^{-(j₀ - j)} ≤ 2`, and the powers of `R_j` are absorbed by `𝔢̄(g_j)`.  [WL] splits the sum
  into the corner, torus, cross and `𝐑` parts, and sums the first three by `lem:scale-sums`
  (`Proof/ScaleSums.lean`) and the last by `S^𝐑(ḡ)`, which gives better constants.
* The bound holds for every number of steps and every ensemble.  [WL] takes `γ_q` small for the
  condition `ν_× a_{K'} / M ≥ 1` of its sum of the cross part; `a e^{-δ a} ≤ 2 δ⁻² a⁻¹` holds
  without it.
* **The maximum over the steps.**  Since the factors `a_j⁻¹` are kept and summed, the amplitudes
  enter by their maximum, also those of the `𝐑`-steps, for which [WL] has the sum `S^𝐑(ḡ)`.  The
  price is a third power of `R_j` where `S^𝐑(ḡ)` has the second.
* The lengths enter through `P_q(𝒞)` alone, as `P(C)/r(C) ≤ 8 P(C)/3`.

## References

* [WL] `cor:remainder-sum`, `eq:step-remainder`, `eq:scalar-bounds`, `eq:torus-margin`,
  `eq:nonvanishing-quantities`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The remainder of a step -/

/-- The first line of `eq:step-remainder`, the remainder of the flat part of a step, against the
scale `a` of the step: `y₁`, `y₂`, `y₃` are the exponents of its corner, torus and cross terms. -/
theorem flatRemainder_le {CEK CZ Ccr δ₁ δ₂ δ₃ L P K a y₁ y₂ y₃ : ℝ} (hCEK : 0 ≤ CEK)
    (hCZ : 0 ≤ CZ) (hCcr : 0 ≤ Ccr) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hL : 1 ≤ L)
    (hP : 0 ≤ P) (hKP : K ≤ P) (ha : 1 ≤ a) (h₁ : δ₁ * a ≤ y₁) (h₂ : δ₂ * a ≤ y₂)
    (h₃ : δ₃ * a ≤ y₃) :
    CEK * (P * (L * a) + K) * Real.exp (-y₁) +
        P * (L * a) * (3 * CZ * Real.exp (-y₂) + Ccr * Real.exp (-y₃)) ≤
      (CEK + CZ + Ccr) *
        (L * (2 * (2 / δ₁ ^ 2) + 3 * (2 / δ₂ ^ 2) + 2 / δ₃ ^ 2) * (P * a⁻¹)) := by
  have ha0 : 0 < a := by linarith
  have e₁ := Real.mul_exp_neg_le_inv ha0 hδ₁ h₁
  have e₂ := Real.mul_exp_neg_le_inv ha0 hδ₂ h₂
  have e₃ := Real.mul_exp_neg_le_inv ha0 hδ₃ h₃
  have hK : P * (L * a) + K ≤ 2 * P * (L * a) := by
    nlinarith [mul_nonneg hP (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le hL ha))]
  have hq : 0 ≤ L * (P * a⁻¹) := by positivity
  have t₁ : 0 ≤ 2 / δ₁ ^ 2 := by positivity
  have t₂ : 0 ≤ 2 / δ₂ ^ 2 := by positivity
  have t₃ : 0 ≤ 2 / δ₃ ^ 2 := by positivity
  generalize 2 / δ₁ ^ 2 = b₁ at *
  generalize 2 / δ₂ ^ 2 = b₂ at *
  generalize 2 / δ₃ ^ 2 = b₃ at *
  calc _ ≤ CEK * (2 * P * (L * a)) * Real.exp (-y₁) +
        P * (L * a) * (3 * CZ * Real.exp (-y₂) + Ccr * Real.exp (-y₃)) := by gcongr
    _ = CEK * (2 * L * P * (a * Real.exp (-y₁))) + CZ * (3 * L * P * (a * Real.exp (-y₂))) +
        Ccr * (L * P * (a * Real.exp (-y₃))) := by ring
    _ ≤ CEK * (2 * L * P * (b₁ * a⁻¹)) + CZ * (3 * L * P * (b₂ * a⁻¹)) +
        Ccr * (L * P * (b₃ * a⁻¹)) := by gcongr
    _ = CEK * (2 * b₁ * (L * (P * a⁻¹))) + CZ * (3 * b₂ * (L * (P * a⁻¹))) +
        Ccr * (b₃ * (L * (P * a⁻¹))) := by ring
    _ ≤ CEK * ((2 * b₁ + 3 * b₂ + b₃) * (L * (P * a⁻¹))) +
        CZ * ((2 * b₁ + 3 * b₂ + b₃) * (L * (P * a⁻¹))) +
        Ccr * ((2 * b₁ + 3 * b₂ + b₃) * (L * (P * a⁻¹))) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- The two lines of `eq:step-remainder` of an `𝐑`-step against the scale `a` of the step: `y₄`,
`y₅`, `y₆` are the exponents of the corner, torus and cross terms, the rates of the first two are
constants over the cube size `R`. -/
theorem operationRemainder_le {CER CERx δ₄ δ₅ δ₆ M R e P K a y₄ y₅ y₆ : ℝ} (hCER : 0 ≤ CER)
    (hCERx : 0 ≤ CERx) (hδ₄ : 0 < δ₄) (hδ₅ : 0 < δ₅) (hδ₆ : 0 < δ₆) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (he : 0 ≤ e) (hP : 0 ≤ P) (hKP : K ≤ P) (ha : 1 ≤ a) (h₄ : δ₄ / R * a ≤ y₄)
    (h₅ : δ₅ / R * a ≤ y₅) (h₆ : δ₆ * a ≤ y₆) :
    CER * M * R * e * ((P * a + K) * Real.exp (-y₄) + P * a * Real.exp (-y₅)) +
        CERx * (P * a) * e * Real.exp (-y₆) ≤
      (CER + CERx) * (R ^ 3 * e) *
        ((M * (2 * (2 / δ₄ ^ 2) + 2 / δ₅ ^ 2) + 2 / δ₆ ^ 2) * (P * a⁻¹)) := by
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := by linarith
  have e₄ := Real.mul_exp_neg_le_inv ha0 (div_pos hδ₄ hR0) h₄
  have e₅ := Real.mul_exp_neg_le_inv ha0 (div_pos hδ₅ hR0) h₅
  have e₆ := Real.mul_exp_neg_le_inv ha0 hδ₆ h₆
  have hR2 : ∀ δ : ℝ, 2 / (δ / R) ^ 2 = R ^ 2 * (2 / δ ^ 2) := fun δ ↦ by
    rw [div_pow, div_div_eq_mul_div]
    ring
  rw [hR2] at e₄ e₅
  have hK : P * a + K ≤ 2 * P * a := by nlinarith
  have hq : 0 ≤ P * a⁻¹ := by positivity
  have t₄ : 0 ≤ 2 / δ₄ ^ 2 := by positivity
  have t₅ : 0 ≤ 2 / δ₅ ^ 2 := by positivity
  have t₆ : 0 ≤ 2 / δ₆ ^ 2 := by positivity
  generalize 2 / δ₄ ^ 2 = b₄ at *
  generalize 2 / δ₅ ^ 2 = b₅ at *
  generalize 2 / δ₆ ^ 2 = b₆ at *
  have hRe : 0 ≤ R ^ 3 * e := by positivity
  have hb : 0 ≤ M * (2 * b₄ + b₅) := by positivity
  calc _ ≤ CER * M * R * e * (2 * P * a * Real.exp (-y₄) + P * a * Real.exp (-y₅)) +
        CERx * (P * a) * e * Real.exp (-y₆) := by gcongr
    _ = CER * M * R * e * P * (2 * (a * Real.exp (-y₄)) + a * Real.exp (-y₅)) +
        CERx * (1 * e) * (P * (a * Real.exp (-y₆))) := by ring
    _ ≤ CER * M * R * e * P * (2 * (R ^ 2 * b₄ * a⁻¹) + R ^ 2 * b₅ * a⁻¹) +
        CERx * (R ^ 3 * e) * (P * (b₆ * a⁻¹)) := by
        gcongr
        exact one_le_pow₀ hR
    _ = CER * (R ^ 3 * e) * (M * (2 * b₄ + b₅) * (P * a⁻¹)) +
        CERx * (R ^ 3 * e) * (b₆ * (P * a⁻¹)) := by ring
    _ ≤ CER * (R ^ 3 * e) * ((M * (2 * b₄ + b₅) + b₆) * (P * a⁻¹)) +
        CERx * (R ^ 3 * e) * ((M * (2 * b₄ + b₅) + b₆) * (P * a⁻¹)) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- The numbers of a step as they are for an ensemble of perimeter `P` and corner isolation `r` on
the coarse lattice: the perimeters `P a` and `P L a` at the scale `a ≥ 1`, at most `P` corners, the
corner isolations `r a` and `r L a` with `r ≥ 3/8`, the torus margin at least `a/4`, the block size
`M` and the cube size `R ≥ 1`.  If `P = 0`, nothing is asked of `r` (the ensemble without loops). -/
structure StepRemainderData.IsScaled (d : StepRemainderData) (P r M L : ℝ) : Prop where
  perimeter_nonneg : 0 ≤ P
  one_le_scale : 1 ≤ d.scale
  perimeter_eq : d.perimeter = P * d.scale
  perimeterPrev_eq : d.perimeterPrev = P * (L * d.scale)
  corners_nonneg : 0 ≤ d.corners
  corners_le : d.corners ≤ P
  isolation_eq : d.isolation = r * d.scale
  isolationPrev_eq : d.isolationPrev = r * (L * d.scale)
  le_isolation : P ≠ 0 → 3 / 8 ≤ r
  le_margin : d.scale / 4 ≤ d.margin
  blockSize_eq : d.blockSize = M
  one_le_cubeSize : 1 ≤ d.cubeSize
  rIndicator_nonneg : 0 ≤ d.rIndicator
  rIndicator_le_one : d.rIndicator ≤ 1
  amplitude_nonneg : 0 ≤ d.amplitude
  rAmplitude_nonneg : 0 ≤ d.rAmplitude

/-- The first line of `eq:step-remainder`, uniformly in the constants with the rates of `c₁`. -/
theorem exists_flatRemainder_le (c₁ : StepRemainderConstants) {M L : ℝ} (hM : 0 < M)
    (hL : 1 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : StepRemainderConstants, c₁ ≤ c → ∀ (d : StepRemainderData)
      {P r : ℝ}, d.IsScaled P r M L → P ≠ 0 →
      c.CEK * (d.perimeterPrev + d.corners) * Real.exp (-(2 * c.cET * d.isolationPrev)) +
          d.perimeterPrev * (3 * c.CZ * Real.exp (-(c.cZ * d.margin)) +
            c.Ccr * Real.exp (-(c.νx * d.scale / d.blockSize))) ≤
        (c.CEK + c.CZ + c.Ccr) * (B * (P * d.scale⁻¹)) := by
  have hcET := c₁.cET_pos
  have hcZ := c₁.cZ_pos
  have hνx := c₁.νx_pos
  refine ⟨L * (2 * (2 / (3 / 4 * c₁.cET) ^ 2) + 3 * (2 / (c₁.cZ / 4) ^ 2) + 2 / (c₁.νx / M) ^ 2),
    by positivity, fun c hc d P r h hP ↦ ?_⟩
  have ha0 : 0 < d.scale := zero_lt_one.trans_le h.one_le_scale
  have hiso : 3 / 8 * d.scale ≤ d.isolationPrev := by
    rw [h.isolationPrev_eq]
    exact mul_le_mul (h.le_isolation hP) (le_mul_of_one_le_left ha0.le hL) ha0.le
      (by linarith [h.le_isolation hP])
  rw [h.perimeterPrev_eq]
  refine flatRemainder_le c.CEK_nonneg c.CZ_nonneg c.Ccr_nonneg (by positivity) (by positivity)
    (by positivity) hL h.perimeter_nonneg h.corners_le h.one_le_scale ?_ ?_ (le_of_eq ?_)
  · rw [← hc.cET_eq]
    linarith [mul_le_mul_of_nonneg_left hiso (mul_nonneg zero_le_two hcET.le)]
  · rw [← hc.cZ_eq]
    linarith [mul_le_mul_of_nonneg_left h.le_margin hcZ.le]
  · rw [← hc.νx_eq, h.blockSize_eq]
    ring

/-- The two lines of `eq:step-remainder` of an `𝐑`-step, uniformly in the constants with the rates
of `c₁`. -/
theorem exists_operationRemainder_le (c₁ : StepRemainderConstants) {ν uStar M L : ℝ} (hν : 0 < ν)
    (hu : 0 < uStar) (hM : 0 < M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : StepRemainderConstants, c₁ ≤ c → ∀ (d : StepRemainderData)
      {P r : ℝ}, d.IsScaled P r M L → P ≠ 0 →
      c.CER * d.blockSize * d.cubeSize * d.rAmplitude *
            ((d.perimeter + d.corners) *
                Real.exp (-(c.cER * d.isolation / (d.blockSize * d.cubeSize))) +
              d.perimeter * Real.exp (-(c.cER * d.margin / (d.blockSize * d.cubeSize)))) +
          c.CERx * d.perimeter * d.rAmplitude *
            Real.exp (-(ν * d.scale / (4 * uStar * d.blockSize))) ≤
        (c.CER + c.CERx) * (d.cubeSize ^ 3 * d.rAmplitude) * (B * (P * d.scale⁻¹)) := by
  have hcER := c₁.cER_pos
  refine ⟨M * (2 * (2 / (3 / 8 * c₁.cER / M) ^ 2) + 2 / (c₁.cER / 4 / M) ^ 2) +
    2 / (ν / (4 * uStar * M)) ^ 2, by positivity, fun c hc d P r h hP ↦ ?_⟩
  have ha0 : 0 < d.scale := zero_lt_one.trans_le h.one_le_scale
  have hR0 : 0 < d.cubeSize := zero_lt_one.trans_le h.one_le_cubeSize
  have hiso : 3 / 8 * d.scale ≤ d.isolation := by
    rw [h.isolation_eq]
    exact mul_le_mul_of_nonneg_right (h.le_isolation hP) ha0.le
  have hquot : ∀ δ y : ℝ, δ * d.scale ≤ y →
      c₁.cER * δ / M / d.cubeSize * d.scale ≤ c₁.cER * y / (M * d.cubeSize) := fun δ y hy ↦ by
    rw [div_div, div_mul_eq_mul_div, mul_assoc]
    gcongr
  rw [h.perimeter_eq, h.blockSize_eq, ← hc.cER_eq]
  refine operationRemainder_le c.CER_nonneg c.CERx_nonneg (by positivity) (by positivity)
    (by positivity) hM.le h.one_le_cubeSize h.rAmplitude_nonneg h.perimeter_nonneg h.corners_le
    h.one_le_scale ?_ ?_ (le_of_eq (by ring))
  · rw [mul_comm (3 / 8 : ℝ)]
    exact hquot _ _ hiso
  · rw [div_eq_mul_one_div c₁.cER]
    exact hquot _ _ (by linarith [h.le_margin])

/-- **The remainder of a step against its scale** ([WL] `eq:step-remainder`): there is `B ≥ 0`,
which depends on the rates of `c₁`, on `ν`, `u_⋆`, `M` and `L`, such that for all constants `c ≥ c₁`
(the same rates, larger amplitudes) and the numbers of a step of the scale `a` for an ensemble of
perimeter `P`,

`ε ≤ [(C^𝒦_E + C̄_Z + C_cr) 𝔞 + (C^R_E + C^{𝐑×}_E) R³ 𝔢̄] B P / a`. -/
theorem exists_stepRemainder_le (c₁ : StepRemainderConstants) {ν uStar M L : ℝ} (hν : 0 < ν)
    (hu : 0 < uStar) (hM : 0 < M) (hL : 1 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : StepRemainderConstants, c₁ ≤ c → ∀ (d : StepRemainderData)
      {P r : ℝ}, d.IsScaled P r M L →
      stepRemainder c ν uStar d ≤
        ((c.CEK + c.CZ + c.Ccr) * d.amplitude +
          (c.CER + c.CERx) * (d.cubeSize ^ 3 * d.rAmplitude)) * (B * P * d.scale⁻¹) := by
  obtain ⟨B₁, h₁, hB₁⟩ := exists_flatRemainder_le c₁ hM hL
  obtain ⟨B₂, h₂, hB₂⟩ := exists_operationRemainder_le c₁ (L := L) hν hu hM
  refine ⟨B₁ + B₂, by positivity, fun c hc d P r h ↦ ?_⟩
  by_cases hP : P = 0
  · have hK0 : d.corners = 0 := le_antisymm (h.corners_le.trans hP.le) h.corners_nonneg
    simp [stepRemainder, h.perimeter_eq, h.perimeterPrev_eq, hK0, hP]
  have l₁ := hB₁ c hc d h hP
  have l₂ := hB₂ c hc d h hP
  have hq : 0 ≤ P * d.scale⁻¹ :=
    mul_nonneg h.perimeter_nonneg (inv_nonneg.2 (zero_le_one.trans h.one_le_scale))
  have hF₁ : 0 ≤ (c.CEK + c.CZ + c.Ccr) * d.amplitude := mul_nonneg
    (add_nonneg (add_nonneg c.CEK_nonneg c.CZ_nonneg) c.Ccr_nonneg) h.amplitude_nonneg
  have hF₂ : 0 ≤ (c.CER + c.CERx) * (d.cubeSize ^ 3 * d.rAmplitude) :=
    mul_nonneg (add_nonneg c.CER_nonneg c.CERx_nonneg) (mul_nonneg
      (pow_nonneg (zero_le_one.trans h.one_le_cubeSize) _) h.rAmplitude_nonneg)
  have m₁ := mul_le_mul_of_nonneg_left l₁ h.amplitude_nonneg
  have m₂ := (mul_le_mul_of_nonneg_left l₂ h.rIndicator_nonneg).trans
    (mul_le_of_le_one_left (mul_nonneg hF₂ (mul_nonneg h₂ hq)) h.rIndicator_le_one)
  have m₃ := mul_nonneg hF₁ (mul_nonneg h₂ hq)
  have m₄ := mul_nonneg hF₂ (mul_nonneg h₁ hq)
  unfold stepRemainder
  linear_combination m₁ + m₂ + m₃ + m₄

/-! ### The lengths of an ensemble -/

variable {N : ℕ} {G : GaugeGroup N}

namespace Ensemble

variable {n : ℕ} (E : Ensemble n G)

/-- `|𝒦(𝒞)| ≤ P(𝒞)`: a segment has at least one bond ([WL] `eq:chord-arc-bounds`). -/
theorem cornerCount_le_perimeterSum : E.cornerCount ≤ E.perimeterSum :=
  List.sum_le_sum fun p _ ↦ (Nat.le_mul_of_pos_right _ p.1.shortestSegment_pos).trans
    p.1.length_corners_mul_le

/-- `r(𝒞) ≥ 3/8` for an ensemble with a loop (`Loop.three_eighths_le_cornerIsolation`). -/
theorem three_eighths_le_minIsolation [NeZero n] (h : E.perimeterSum ≠ 0) :
    3 / 8 ≤ E.minIsolation := by
  have : Nonempty (Fin E.loops.length) := by
    refine Fin.pos_iff_nonempty.1 (List.length_pos_iff.2 fun h0 ↦ h ?_)
    simp [perimeterSum, h0]
  exact le_ciInf fun i ↦ Loop.three_eighths_le_cornerIsolation _

end Ensemble

/-! ### The sum over the steps -/

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ}

/-- **The factor `F(c)` of the constants of the class in the bound of `B_E(𝒞)`** ([WL]
`cor:remainder-sum`: "`C'_E` and `C''_E`" are nondecreasing in `c_𝒞`):
`(C_τ² + C_ρ)(C^𝒦_E + C̄_Z + C_cr) + C^R_E + C^{𝐑×}_E`. -/
def remainderFactor (c : DressedRunConstants Λ A₁ p₀) : ℝ :=
  (c.params.Cτ ^ 2 + c.params.Cρ) * (c.remainder.CEK + c.remainder.CZ + c.remainder.Ccr) +
    (c.remainder.CER + c.remainder.CERx)

theorem remainderFactor_nonneg (c : DressedRunConstants Λ A₁ p₀) : 0 ≤ c.remainderFactor := by
  have := c.params.Cρ_nonneg
  have := c.remainder.CEK_nonneg
  have := c.remainder.CZ_nonneg
  have := c.remainder.Ccr_nonneg
  have := c.remainder.CER_nonneg
  have := c.remainder.CERx_nonneg
  unfold remainderFactor
  positivity

theorem monotone_remainderFactor :
    Monotone (remainderFactor : DressedRunConstants Λ A₁ p₀ → ℝ) := fun c c' h ↦ by
  have := c'.params.Cρ_nonneg
  have := c.params.Cτ_nonneg
  have := c.remainder.CEK_nonneg
  have := c.remainder.CZ_nonneg
  have := c.remainder.Ccr_nonneg
  unfold remainderFactor
  gcongr
  exacts [h.params_le.Cτ_le, h.params_le.Cρ_le, h.remainder_le.CEK_le, h.remainder_le.CZ_le,
    h.remainder_le.Ccr_le, h.remainder_le.CER_le, h.remainder_le.CERx_le]

end DressedRunConstants

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- The lattice of the order `j ≤ j₀` has at least `L^{j₀ - j}` sites per side. -/
theorem pow_sub_le_cellNum (S : PC.TubeSetting) {j j₀ : ℕ} (hj₀ : j₀ ≤ S.mT + S.k) :
    L ^ (j₀ - j) ≤ S.cubeSystem.cellNum j :=
  (Nat.pow_le_pow_right S.cubeSystem.L_pos (by omega : j₀ - j ≤ S.mT + S.k - j)).trans
    (Nat.le_mul_of_pos_left _ two_pos)

/-- The numbers of the step `j ≤ j₀` of a run for an ensemble on the lattice of the order `j₀`. -/
theorem isScaled_stepRemainderData (S : PC.TubeSetting) {Λ : ℝ}
    (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) {j₀ : ℕ}
    (E : Ensemble (S.cubeSystem.cellNum j₀) G) (hj₀ : j₀ ≤ S.mT + S.k) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ j₀) :
    (S.stepRemainderData c x E j).IsScaled E.perimeterSum E.minIsolation ((L : ℝ) ^ PC.m) L := by
  have : NeZero (S.cubeSystem.cellNum j₀) := ⟨by
    have := S.cubeSystem.two_le_cellNum j₀
    omega⟩
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) PC.three_le_L
  have hpow : (L : ℝ) ^ (j₀ - (j - 1)) = L * (L : ℝ) ^ (j₀ - j) := by
    rw [show j₀ - (j - 1) = (j₀ - j) + 1 by omega, pow_succ, mul_comm]
  exact
    { perimeter_nonneg := Nat.cast_nonneg _
      one_le_scale := one_le_pow₀ hL
      perimeter_eq := rfl
      perimeterPrev_eq := congrArg _ hpow
      corners_nonneg := Nat.cast_nonneg _
      corners_le := Nat.cast_le.2 E.cornerCount_le_perimeterSum
      isolation_eq := rfl
      isolationPrev_eq := congrArg _ hpow
      le_isolation := fun h ↦ E.three_eighths_le_minIsolation (Nat.cast_ne_zero.1 h)
      le_margin := by
        have : ((L ^ (j₀ - j) : ℕ) : ℝ) ≤ S.cubeSystem.cellNum j :=
          Nat.cast_le.2 (S.pow_sub_le_cellNum hj₀)
        simp only [stepRemainderData]
        push_cast at this
        gcongr
      blockSize_eq := by simp [stepRemainderData, CubeSystem.M]
      one_le_cubeSize := Nat.one_le_cast.2 (pow_pos S.cubeSystem.L_pos _)
      rIndicator_nonneg := S.rIndicator_stepRemainderData_nonneg c x E j
      rIndicator_le_one := by
        simp only [stepRemainderData]
        split_ifs <;> norm_num
      amplitude_nonneg := c.params.amplitude_nonneg _ _
      rAmplitude_nonneg := rAmplitude_nonneg _ _ _ }

/-- **[WL] `cor:remainder-sum`**: for constants `c₁` of the class there is `B ≥ 0`, which depends on
`c₁`, `Λ`, `L` and `M`, such that for all constants `c ≥ c₁` of the class (the same rates, larger
amplitudes), on every tube setting and for all couplings, for every ensemble `𝒞` on the lattice of
the order `j₀ ≤ m_T + k` and every step `n ≤ j₀`,

`Σ_{1 ≤ j ≤ n} ε_j(𝒞, T) ≤ B P_q(𝒞) max_{1 ≤ j ≤ n} [(C^𝒦_E + C̄_Z + C_cr) 𝔞_j
  + (C^R_E + C^{𝐑×}_E) R_j³ 𝔢̄(g_j)]`,

the maximum given by an upper bound `m ≥ 0`.  In [WL] the first term is `C'_E 𝔞̄`, with
`𝔞̄ = sup_j 𝔞_j`, and the second is `C''_E S^𝐑(ḡ)`, with the sum `Σ_j (M R_j)² 𝔢̄(g_j)` instead of
the maximum of `R_j³ 𝔢̄(g_j)`. -/
theorem exists_constBound_runBounds_le_perimeterSum_mul_of_le {Λ : ℝ} (hΛ : 0 < Λ)
    (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (S : PC.TubeSetting) (x : ℕ → ℝ) {j₀ : ℕ}, j₀ ≤ S.mT + S.k → ∀ {n : ℕ}, n ≤ j₀ →
      ∀ (E : Ensemble (S.cubeSystem.cellNum j₀) G) {m : ℝ}, 0 ≤ m →
        (∀ j ∈ Icc 1 n,
          (c.remainder.CEK + c.remainder.CZ + c.remainder.Ccr) *
              c.params.amplitude (S.parameterSystem x).coupling j +
            (c.remainder.CER + c.remainder.CERx) * ((S.cubeSystem.R j : ℝ) ^ 3 *
              rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
                ((S.parameterSystem x).coupling j)) ≤ m) →
        (S.runBounds c x E n).constBound ≤ B * E.perimeterSum * m := by
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) PC.three_le_L
  obtain ⟨B, hB0, hB⟩ := exists_stepRemainder_le c₁.remainder (M := (L : ℝ) ^ PC.m) (L := (L : ℝ))
    c₁.ν_pos (unitConstant_pos hΛ) (by positivity) (by linarith)
  refine ⟨2 * B, by positivity, fun c hc S x j₀ hj₀ n hnj E m hm hmax ↦ ?_⟩
  have hν : c.ν = c₁.ν := by rw [← hc.toDressedLoopConstants_eq]
  have hstep : ∀ j ∈ Icc 1 n, stepRemainder c.remainder c.ν (unitConstant Λ)
      (S.stepRemainderData c x E j) ≤
      m * (B * E.perimeterSum * ((L : ℝ) ^ (j₀ - j))⁻¹) := by
    intro j hj
    obtain ⟨hj1, hjn⟩ := mem_Icc.1 hj
    rw [hν]
    refine (hB c.remainder hc.remainder_le (S.stepRemainderData c x E j)
      (S.isScaled_stepRemainderData c x E hj₀ hj1 (hjn.trans hnj))).trans ?_
    exact mul_le_mul_of_nonneg_right (hmax j hj) (by simp only [stepRemainderData]; positivity)
  calc (S.runBounds c x E n).constBound
      ≤ ∑ j ∈ Icc 1 n, m * (B * E.perimeterSum * ((L : ℝ) ^ (j₀ - j))⁻¹) := sum_le_sum hstep
    _ = m * (B * E.perimeterSum * ∑ j ∈ Icc 1 n, ((L : ℝ) ^ (j₀ - j))⁻¹) := by
        rw [← mul_sum, ← mul_sum]
    _ ≤ m * (B * E.perimeterSum * 2) := by
        gcongr
        exact Real.sum_Icc_inv_pow_sub_le hL hnj
    _ = _ := by ring

/-- **`B_E(𝒞)` from one bound of the amplitudes**, a form of `cor:remainder-sum`: for `B` of
`exists_constBound_runBounds_le_perimeterSum_mul_of_le`, if `𝔞_j ≤ (C_τ² + C_ρ) v` and
`R_j³ 𝔢̄(g_j) ≤ v` at the steps `1 ≤ j ≤ n`, then `Σ_{1 ≤ j ≤ n} ε_j(𝒞, T) ≤ F(c) B v P_q(𝒞)`. -/
theorem exists_constBound_runBounds_le_remainderFactor_mul {Λ : ℝ} (hΛ : 0 < Λ)
    (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (S : PC.TubeSetting) (x : ℕ → ℝ) {j₀ : ℕ}, j₀ ≤ S.mT + S.k → ∀ {n : ℕ}, n ≤ j₀ →
      ∀ (E : Ensemble (S.cubeSystem.cellNum j₀) G) {v : ℝ}, 0 ≤ v →
        (∀ j ∈ Icc 1 n, c.params.amplitude (S.parameterSystem x).coupling j ≤
            (c.params.Cτ ^ 2 + c.params.Cρ) * v ∧
          (S.cubeSystem.R j : ℝ) ^ 3 * rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
            ((S.parameterSystem x).coupling j) ≤ v) →
        (S.runBounds c x E n).constBound ≤ c.remainderFactor * (B * v) * E.perimeterSum := by
  obtain ⟨B, hB0, hB⟩ := exists_constBound_runBounds_le_perimeterSum_mul_of_le (G := G) hΛ c₁
  refine ⟨B, hB0, fun c hc S x j₀ hj₀ n hnj E v hv hle ↦ ?_⟩
  have hF := c.remainderFactor_nonneg
  refine (hB c hc S x hj₀ hnj E (m := c.remainderFactor * v) (by positivity)
    fun j hj ↦ ?_).trans_eq (by ring)
  have hCEK := c.remainder.CEK_nonneg
  have hCZ := c.remainder.CZ_nonneg
  have hCcr := c.remainder.Ccr_nonneg
  have hCER := c.remainder.CER_nonneg
  have hCERx := c.remainder.CERx_nonneg
  calc _ ≤ (c.remainder.CEK + c.remainder.CZ + c.remainder.Ccr) *
        ((c.params.Cτ ^ 2 + c.params.Cρ) * v) + (c.remainder.CER + c.remainder.CERx) * v :=
        add_le_add (mul_le_mul_of_nonneg_left (hle j hj).1 (by positivity))
          (mul_le_mul_of_nonneg_left (hle j hj).2 (by positivity))
    _ = _ := by rw [DressedRunConstants.remainderFactor]; ring

/-- **[WL] `cor:remainder-sum` with the size of `𝔞̄`** (`eq:amplitude-bound`,
`exists_run_amplitudes_le_sq_mul_log` at `u = ḡ`): for the constants of the construction with the
conditions of stage 0 and constants `c₁` of the class there is `B ≥ 0` such that for all constants
`c ≥ c₁` of the class (the same rates, larger amplitudes), on every tube setting and history, for
every ensemble `𝒞` on the lattice of the order `j₀` and every step `n ≤ min(k, j₀)`,

`Σ_{1 ≤ j ≤ n} ε_j(𝒞, T) ≤ F(c) B ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)`,

with the factor `F(c)` of `DressedRunConstants.remainderFactor`. -/
theorem exists_constBound_runBounds_le_sq_mul_log (hPC : PC.toConstructionExponents.IsStageZero)
    {Λ : ℝ} (hΛ : 0 < Λ) (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (S : PC.TubeSetting) {x : ℕ → ℝ}, S.tube.IsHistory S.K S.k x →
      ∀ {j₀ : ℕ}, j₀ ≤ S.mT + S.k → ∀ {n : ℕ}, n ≤ S.k → n ≤ j₀ →
      ∀ E : Ensemble (S.cubeSystem.cellNum j₀) G,
        (S.runBounds c x E n).constBound ≤ c.remainderFactor * (B * (S.tube.gbar ^ 2 *
          (1 + Real.log (S.tube.gbar ^ (-2 : ℤ))) ^ (6 * PC.p₀))) * E.perimeterSum := by
  obtain ⟨A, hA0, hA⟩ :=
    exists_run_amplitudes_le_sq_mul_log hPC c₁.params.cτ_pos c₁.remainder.cstar_pos
  obtain ⟨B, hB0, hB⟩ := exists_constBound_runBounds_le_remainderFactor_mul (G := G) hΛ c₁
  refine ⟨B * A, by positivity, fun c hc S x hx j₀ hj₀ n hn hnj E ↦ ?_⟩
  have hl := Real.log_zpow_neg_two_nonneg S.tube.gbar_pos S.gbar_lt_one.le
  have hp : 0 ≤ 6 * PC.p₀ := by linarith [hPC.thirtySeven_div_two_lt_p₀]
  refine (hB c hc S x hj₀ hnj E (v := A * (S.tube.gbar ^ 2 *
    (1 + Real.log (S.tube.gbar ^ (-2 : ℤ))) ^ (6 * PC.p₀))) (by positivity)
    fun j hj ↦ ?_).trans_eq (by ring)
  obtain ⟨hamp, hR⟩ := hA S hx hn (S.tube.ref_le_gbar _) S.gbar_lt_one.le j (mem_Icc.1 hj).2
  rw [hc.remainder_le.cstar_eq] at hR
  refine ⟨(hamp c.params hc.params_le.cτ_eq.symm).2.2, hR.trans ?_⟩
  gcongr
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) hp)

/-- **The rate of `B_E(𝒞)` in [WL] `eq:nonvanishing-quantities`, in the linear form**
`Σ_{1 ≤ j ≤ n} ε_j(𝒞, T) ≤ F(c) B ḡ P_q(𝒞)`, a corollary of `cor:remainder-sum`
(`exists_constBound_runBounds_le_perimeterSum_mul_of_le`) and of the linear bound
`exists_run_amplitudes_le` of the amplitudes.  The quantifiers and the factor `F(c)` are those of
`exists_constBound_runBounds_le_sq_mul_log`, which has the better power of `ḡ`;
`eq:nonvanishing-quantities` asks for a function of `ḡ` which tends to `0`. -/
theorem exists_constBound_runBounds_le (hPC : PC.toConstructionExponents.IsStageZero) {Λ : ℝ}
    (hΛ : 0 < Λ) (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (S : PC.TubeSetting) {x : ℕ → ℝ}, S.tube.IsHistory S.K S.k x →
      ∀ {j₀ : ℕ}, j₀ ≤ S.mT + S.k → ∀ {n : ℕ}, n ≤ S.k → n ≤ j₀ →
      ∀ E : Ensemble (S.cubeSystem.cellNum j₀) G,
        (S.runBounds c x E n).constBound ≤
          c.remainderFactor * (B * S.tube.gbar) * E.perimeterSum := by
  obtain ⟨A, hA0, hA⟩ := exists_run_amplitudes_le hPC c₁.params.cτ_pos c₁.remainder.cstar_pos
  obtain ⟨B, hB0, hB⟩ := exists_constBound_runBounds_le_remainderFactor_mul (G := G) hΛ c₁
  refine ⟨B * A, by positivity, fun c hc S x hx j₀ hj₀ n hn hnj E ↦ ?_⟩
  have hg := S.tube.gbar_pos
  refine (hB c hc S x hj₀ hnj E (v := A * S.tube.gbar) (by positivity) fun j hj ↦ ?_).trans_eq
    (by ring)
  obtain ⟨hamp, hR⟩ := hA S hx hn j (mem_Icc.1 hj).2
  rw [hc.remainder_le.cstar_eq] at hR
  have hu : A * S.ref n ≤ A * S.tube.gbar := by
    gcongr
    exact S.tube.ref_le_gbar _
  have hCρ := c.params.Cρ_nonneg
  exact ⟨(hamp c.params hc.params_le.cτ_eq.symm).2.trans (by gcongr), hR.trans hu⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
