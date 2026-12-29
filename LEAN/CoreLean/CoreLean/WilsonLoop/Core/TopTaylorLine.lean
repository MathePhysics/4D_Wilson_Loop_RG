module

public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyLinearTests
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# Uniform Taylor estimates for the fine field and current

## Main definitions

* `IsTopTaylorLine` gives the disc and coefficient estimates in the units of the top torus.
  The norms are supremum norms over the fine bonds. For the gradient the estimate holds
  for each field component, uniformly in the component.

## Main statements

* `vectorBlockSpacing_levelSeqDom_top` identifies the weights on the single layer.
* `exists_isTopTaylorLine` gives a common disc for each bound on the input on all tori
  at all steps. The order `k` estimates are for the derivatives, hence the factor `k!`.

## References

Supplement `S-lem:top-taylor` (i), Core `thm:background-field` (ii),
`lem:current-expansion`, `eq:current-remainder`.
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open RelativeAverage WalkLocal _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n m : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "topSeq" P:max n:max m:max => levelSeqDom P n m n le_rfl
local notation "a₀" P:max n:max m:max => PairConcrete.aC (topSeq P n m)
local notation "fine" P:max n:max m:max => Form1 N (SequenceAverages.N0 (topSeq P n m))

/-- The weight of every bond is one in the units of the single top layer
(`S-lem:top-taylor` (i)). -/
theorem vectorBlockSpacing_levelSeqDom_top (x : Site (SequenceAverages.N0 (topSeq P n m))) :
    vectorBlockSpacing (topSeq P n m) x = 1 := by
  rw [vectorBlockSpacing_eq_top _ (mem_toDomSeq_Ω_levelSeqDom_top x)]
  exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr P.odd_L.pos.ne'))

/-- The current of the fine configuration on the complex line of `S-lem:top-taylor` (i). -/
def landauLineCurrent (P : ZeroCouplingSetting G L) (n m : ℕ)
    (A : ℂ → fine P n m) (z : ℂ) : fine P n m :=
  current (a₀ P n m) lie (AverageHolo.moveC oneC (a₀ P n m • A z))

/-- A common disc for the field and its current with the estimates of `S-lem:top-taylor` (i).
The coefficients of the field and current are the displayed derivatives divided by `k!`. -/
structure IsTopTaylorLine (P : ZeroCouplingSetting G L) (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie)
    (ρ B₆ ε : ℝ) (A : ℂ → fine P n m) : Prop extends P.IsLandauLine n m B ρ B₆ A where
  /-- Supremum bound on the disc. -/
  field_le : ∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ ε
  /-- Holomorphy of the current. -/
  analyticOnNhd_current : AnalyticOnNhd ℂ (P.landauLineCurrent n m A) (ball 0 ρ)
  /-- The current remainder estimate on the disc. -/
  current_le : ∀ z ∈ ball (0 : ℂ) ρ,
    ‖P.landauLineCurrent n m A z‖ ≤ ε + 512 * N * (2 * ε ^ 2 + ε ^ 3)
  /-- The fine field coefficients, in particular at orders one and two. -/
  field_deriv_le (k : ℕ) : ‖iteratedDeriv k A 0‖ ≤ k.factorial * ε / ρ ^ k
  /-- The forward differences of the fine field coefficients. -/
  gradient_deriv_le (k : ℕ) (μ : Fin 4) :
    ‖D0 (a₀ P n m) oneC (iteratedDeriv k A 0 μ)‖ ≤ k.factorial * ε / ρ ^ k
  /-- The linearised current of the fine field coefficients. -/
  dStarD_deriv_le (k : ℕ) :
    ‖dStarD (a₀ P n m) oneC (iteratedDeriv k A 0)‖ ≤ k.factorial * ε / ρ ^ k
  /-- The current coefficients, including the nonlinear remainder. -/
  current_deriv_le (k : ℕ) : ‖iteratedDeriv k (P.landauLineCurrent n m A) 0‖ ≤
    k.factorial * (ε + 512 * N * (2 * ε ^ 2 + ε ^ 3)) / ρ ^ k

variable {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace}
  {ρ B₆ ε : ℝ} {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}

namespace IsLandauLine

variable (h : P.IsLandauLine n m B ρ B₆ A) {z : ℂ}

include h

/-- Supremum norm of the fine field in top units (`S-lem:top-taylor` (i)). -/
theorem norm_field_le (hε : 0 ≤ ε) (hz : z ∈ ball (0 : ℂ) ρ)
    (hb : B₆ * ‖z‖ * ‖B‖ ≤ ε) : ‖A z‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg hε).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg hε).2 fun x ↦ ?_
  have hw := vectorBlockSpacing_mul_norm_le_landauFieldNorm oneC (A z) μ x
  rw [vectorBlockSpacing_levelSeqDom_top, one_mul] at hw
  exact (hw.trans (RetainedVariational.landauFieldNorm_le_backgroundFieldNorm _ _)).trans
    ((h.norm_le z hz).trans hb)

/-- Supremum norm of each forward gradient in top units (`S-lem:top-taylor` (i)). -/
theorem norm_D0_le (hε : 0 ≤ ε) (hz : z ∈ ball (0 : ℂ) ρ)
    (hb : B₆ * ‖z‖ * ‖B‖ ≤ ε) (μ : Fin 4) : ‖D0 (a₀ P n m) oneC (A z μ)‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg hε).2 fun ν ↦
    (pi_norm_le_iff_of_nonneg hε).2 fun x ↦ ?_
  have hw := vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm oneC (A z) ν μ x
  rw [vectorBlockSpacing_levelSeqDom_top, one_pow, one_mul] at hw
  exact (hw.trans (RetainedVariational.landauFieldNorm_le_backgroundFieldNorm _ _)).trans
    ((h.norm_le z hz).trans hb)

/-- Supremum norm of the linearised current in top units (`S-lem:top-taylor` (i)). -/
theorem norm_dStarD_le (hε : 0 ≤ ε) (hz : z ∈ ball (0 : ℂ) ρ)
    (hb : B₆ * ‖z‖ * ‖B‖ ≤ ε) : ‖dStarD (a₀ P n m) oneC (A z)‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg hε).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg hε).2 fun x ↦ ?_
  have hw := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := topSeq P n m)
    3 (dStarD (a₀ P n m) oneC (A z)) μ x
  rw [vectorBlockSpacing_levelSeqDom_top, one_pow, one_mul] at hw
  exact (hw.trans
    (RetainedVariational.landauValueNorm_Ds2_D1_le_backgroundFieldNorm oneC (A z))).trans
    ((h.norm_le z hz).trans hb)

/-- Holomorphy of the current in `S-lem:top-taylor` (i). -/
theorem analyticOnNhd_current : AnalyticOnNhd ℂ (P.landauLineCurrent n m A) (ball 0 ρ) := by
  intro z hz
  apply analyticAt_current
  exact fun μ x ↦ AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const)
    ((h.analyticOnNhd z hz).fun_const_smul (c := _)) μ x

/-- Supremum norm of the current with the remainder of Core `lem:current-expansion`. -/
theorem norm_current_le (hε : 0 ≤ ε) (hc : ε ≤ 1 / (48 * Real.sqrt N))
    (hz : z ∈ ball (0 : ℂ) ρ) (hb : B₆ * ‖z‖ * ‖B‖ ≤ ε) :
    ‖P.landauLineCurrent n m A z‖ ≤ ε + 512 * N * (2 * ε ^ 2 + ε ^ 3) := by
  have hw := RetainedUnit.landauValueNorm_current_moveC_oneC_le (S := topSeq P n m)
    lie (h.mem_lieForms z hz) (W := 1) (fun x ↦ (vectorBlockSpacing_levelSeqDom_top x).le)
    (fun μ x ↦ by
      rw [one_mul]
      exact (Form1.norm_apply_le _ μ x).trans (h.norm_field_le hε hz hb))
    (fun ν μ x ↦ by
      rw [one_pow, one_mul]
      exact (Form1.norm_apply_le (D0 (a₀ P n m) oneC (A z μ)) ν x).trans
        (h.norm_D0_le hε hz hb μ))
    (fun μ x ↦ by
      rw [vectorBlockSpacing_levelSeqDom_top, one_pow, one_mul]
      exact (Form1.norm_apply_le (dStarD (a₀ P n m) oneC (A z)) μ x).trans
        (h.norm_dStarD_le hε hz hb)) hc
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
  have hJ := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := topSeq P n m)
    3 (P.landauLineCurrent n m A z) μ x
  rw [vectorBlockSpacing_levelSeqDom_top, one_pow, one_mul] at hJ
  exact hJ.trans hw

end IsLandauLine

/-- Cauchy's estimates on the single layer of `S-lem:top-taylor` (i). The differences are
taken before applying Cauchy's estimate, so their inverse spacings cost no powers of the
level. -/
theorem IsLandauLine.isTopTaylorLine (h : P.IsLandauLine n m B ρ B₆ A) (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hc : ε ≤ 1 / (48 * Real.sqrt N))
    (hb : ∀ z ∈ ball (0 : ℂ) ρ, B₆ * ‖z‖ * ‖B‖ ≤ ε) :
    P.IsTopTaylorLine n m B ρ B₆ ε A := by
  have ha := fun z hz ↦ h.norm_field_le hε hz (hb z hz)
  have hd := fun z hz ↦ h.norm_dStarD_le hε hz (hb z hz)
  have hJ := fun z hz ↦ h.norm_current_le hε hc hz (hb z hz)
  let D (μ : Fin 4) : fine P n m →L[ℂ] fine P n m :=
    (LinearMap.toContinuousLinearMap (SequenceOperators.D0L (a₀ P n m) oneC)).comp
      (ContinuousLinearMap.proj μ)
  exact {
    toIsLandauLine := h
    field_le := ha
    analyticOnNhd_current := h.analyticOnNhd_current
    current_le := hJ
    field_deriv_le k := h.analyticOnNhd.norm_apply_iteratedDeriv_le_of_ball hρ
      (ContinuousLinearMap.id ℂ _) ha k
    gradient_deriv_le k μ := h.analyticOnNhd.norm_apply_iteratedDeriv_le_of_ball hρ
      (D μ) (fun z hz ↦ h.norm_D0_le hε hz (hb z hz) μ) k
    dStarD_deriv_le k := h.analyticOnNhd.norm_apply_iteratedDeriv_le_of_ball hρ
      (dStarD (a₀ P n m) oneC) hd k
    current_deriv_le k :=
      h.analyticOnNhd_current.norm_apply_iteratedDeriv_le_of_ball hρ
        (ContinuousLinearMap.id ℂ _) hJ k }

/-- Rescaling the direction rescales the disc inversely, as in `S-lem:top-taylor` (i). -/
theorem IsLandauLine.rescale {R : ℝ} (hR : 0 < R)
    (h : P.IsLandauLine n m (R⁻¹ • B) ρ B₆ A) :
    P.IsLandauLine n m B (ρ / R) B₆ (fun z ↦ A (z * R)) := by
  have hm (z : ℂ) (hz : z ∈ ball (0 : ℂ) (ρ / R)) : z * R ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (lt_div_iff₀ hR).mp (mem_ball_zero_iff.mp hz)
  refine {
    analyticOnNhd := fun z hz ↦
      (h.analyticOnNhd _ (hm z hz)).comp (f := fun z : ℂ ↦ z * R)
        (analyticAt_id.mul analyticAt_const)
    map_zero := by simpa using h.map_zero
    mem_lieForms := fun z hz ↦ h.mem_lieForms _ (hm z hz)
    inLandauGauge := fun z hz ↦ h.inLandauGauge _ (hm z hz)
    norm_le := fun z hz ↦ (h.norm_le _ (hm z hz)).trans_eq ?_
    eventually_chainLandauConfig_eq := ?_ }
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le]
    field_simp
  · have ht : Tendsto (fun t : ℝ ↦ t * R) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0 : ℝ))).tendsto.mul_const R
    filter_upwards [ht.eventually h.eventually_chainLandauConfig_eq] with t he
    simpa only [smul_smul, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one, Complex.ofReal_mul]
      using he

/-- A common disc of `S-lem:top-taylor` (i) for the fine field and the current.
For a real wave of amplitude `b` one may take `R = 2 ‖b‖` when `b ≠ 0`. The derivative
bounds of order `k` then contain `(2 ‖b‖ / ρ)^k`, independently of the level and torus.
The zero datum is allowed for every positive `R`. -/
theorem exists_isTopTaylorLine [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (48 * Real.sqrt N) →
      ∃ ρ > (0 : ℝ), ∃ B₆ ≥ (0 : ℝ), ∀ R > (0 : ℝ), ∀ n m : ℕ,
        ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie,
          ‖B‖ ≤ R → ∃ A, P.IsTopTaylorLine n m B (ρ / R) B₆ ε A := by
  obtain ⟨r, hr, b, hb, h⟩ := exists_isLandauLine (G := G) (L := L)
  filter_upwards [h] with P hP ε hε hc
  have hr' : 0 < min r (ε / (b + 1)) := lt_min hr (by positivity)
  refine ⟨_, hr', b, hb, fun R hR n m B hB ↦ ?_⟩
  obtain ⟨A, hA⟩ := hP n m (R⁻¹ • B) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_one]
    exact hB)
  refine ⟨_, ((hA.mono (min_le_left _ _) le_rfl).rescale hR).isTopTaylorLine
    (div_pos hr' hR) hε.le hc ?_⟩
  intro z hz
  rw [mul_assoc]
  have hz' := (lt_div_iff₀ hR).mp (mem_ball_zero_iff.mp hz)
  calc b * (‖z‖ * ‖B‖) ≤ (b + 1) * (ε / (b + 1)) := by
         refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
         exact (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans
           (hz'.le.trans (min_le_right _ _))
       _ = ε := by field_simp

end CoreLean.WilsonLoop.ZeroCouplingSetting
