module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.CascadeFactor
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The factors of the cascade along the tubes for small `γ` — Core `lem:cascade-factor`

Core `lem:cascade-factor`(ii) has the bounds `eq:cascade-factor-bounds` at the orders `n` at which
an operation can act.  For an admissible system they hold at every order with `2 N(n) ≤ y_n²`,
`y_n = log ĝ_n⁻² ≥ 1` (`ParameterSystem.IsAdmissible.cascadeFactorBounds`).  Along the tubes of the
construction this condition holds for all small `γ`, uniformly in the tube, the torus and the order:
`L^{N(n)} ≤ 4 L⁴ (L + 1)² y_n^ν` ([WL] `lem:depth`(ii)), so that `N(n)` is at most a logarithm of
`y_n`.

This file proves it, with the other conditions of Core `prop:history-regular` on small `γ` which
read the depth, the cube sizes `R_n` and the factor of the cascade.

## Main statements

* `ParameterConstants.TubeSetting.pow_depth_cubeSystem_le`: `L^{N_j} ≤ 4 L⁴ (L + 1)² y_j^ν` for the
  depth of the Core at every order `j ≤ k`.
* `ParameterConstants.TubeSetting.cascadeFactorBounds`: **Core `lem:cascade-factor`(ii)** along a
  tube, at an order with `2 N ≤ y_n²`.
* `PreCouplingConstants.eventually_mul_depth_le_rpow`: `a N_j ≤ y_j^q` for small `γ`.
* `PreCouplingConstants.eventually_cascadeFactorBounds`: **Core `lem:cascade-factor`(ii)** along the
  tubes for small `γ`.
* `PreCouplingConstants.eventually_cascadeBackgroundThreshold_ref`: `ε̄_j` is small.
* `PreCouplingConstants.eventually_mul_R_mul_couplingThreshold_ref`: a threshold times `R_j` is
  small.
* `PreCouplingConstants.eventually_le_cascadeFactor`: the factor of the cascade is large.
* `PreCouplingConstants.eventually_mul_rpow_depth_mul_exp_mul_le`: the tail `N_n^q e^{-δ x}` with
  `x ≥ ½ y_n` against the ratio `ε̄_n / ε_n` (`eq:join-room`).

## Implementation notes

* The depth of the Core at an order `j` is at most that of [WL] `def:depth`, with equality where
  `N₀(j) ≤ j + 1` (`depth_cubeSystem`); where `N₀(j)` does not exist in the system the depth of the
  Core is `max {1, N'}`.

## References

* Core, `lem:cascade-factor`, `eq:cascade-factor-bounds`, `def:treated-components`,
  `prop:history-regular`, `eq:join-room`, `eq:box-smallness`, `eq:relic-data-room`.
* [WL] `def:depth`, `lem:depth`, `lem:tube-cubes`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **`L^{N_j} ≤ 4 L⁴ (L + 1)² (log ĝ_j⁻²)^ν`** for the depth of the Core at the orders `j ≤ k`
([WL] `lem:depth`(ii)), with `ν = p₀ + q₁ + 7 r + 1`. -/
theorem pow_depth_cubeSystem_le {j : ℕ} (hj : j ≤ S.k) :
    (L : ℝ) ^ S.cubeSystem.depth PC.admissibleConstants S.ref j ≤
      4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 * Real.log (S.ref j ^ (-2 : ℤ)) ^ PC.ν := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast PC.odd_L.pos
  rw [S.ref_zpow]
  refine (pow_le_pow_right₀ hL (S.depth_cubeSystem_le hj)).trans ?_
  exact StoppingData.pow_depth_le (D := PC.stoppingDataOf S.tube) S.tube.gbar_pos
    S.gbar_lt_one.le PC.three_le_L PC.β₀_pos.le PC.toTubeClass.β₀_le_one
    S.one_le_cubeExp PC.two_mul_r_le_ν _
    (one_le_two.trans (S.two_le_log_upper _)) (S.r_le_mul_log_upper _) (S.b'_mul_le_upper _)

/-! ### Core `lem:cascade-factor`(ii) -/

/-- **Core `lem:cascade-factor`(ii) along a tube**
(`ParameterSystem.IsAdmissible.cascadeFactorBounds`): the bounds `eq:cascade-factor-bounds` at an
order `n ≤ k` at which some component can be small and old, for the depth `N` and the start depth
`N₀` of an operation with `2 N ≤ (log ĝ_n⁻²)²`.  For the depth `N(n)` of the construction the
condition holds for small `γ` (`PreCouplingConstants.eventually_cascadeFactorBounds`). -/
theorem cascadeFactorBounds (hL : 4 ≤ L) {κs : ℝ} (hκ : κs ≤ 1) {n : ℕ} (hn : n ≤ S.k)
    {P : OperationParams} (hP : P.IsActive S.cubeSystem n)
    (hN : 2 * (P.depth : ℝ) ≤ Real.log (S.ref n ^ (-2 : ℤ)) ^ 2) :
    PC.admissibleConstants.CascadeFactorBounds L S.ref κs P.depth (P.startDepth S.cubeSystem n) n :=
  S.isAdmissible_upper.cascadeFactorBounds hL hκ PC.p₀_nonneg hn
    (one_le_two.trans (S.two_le_log_ref n)) hP hN

end ParameterConstants.TubeSetting

/-! ### The conditions which hold for small `γ` -/

namespace PreCouplingConstants

open ParameterConstants.TubeSetting

variable {L : ℕ} (C : PreCouplingConstants L)

/-- **`a N_j ≤ (log ĝ_j⁻²)^q` for small `γ`**, for every real `a`, every `q > 0` and the depth of
the operation at all orders `j ≤ k` of all tube settings of constants chosen before `γ` (Core, the
proof of `lem:cascade-factor`(ii)). Apply `AdmissibleConstants.eventually_mul_depth_le_rpow`
to the admissible system of the upper history, whose depth is the depth of the tube system. -/
theorem eventually_mul_depth_le_rpow (a : ℝ) {q : ℝ} (hq : 0 < q) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ j ≤ S.k,
      a * (S.cubeSystem.depth PC.admissibleConstants S.ref j : ℝ) ≤
        Real.log (S.ref j ^ (-2 : ℤ)) ^ q := by
  obtain ⟨γ₀, h₀⟩ := C.eventually_isSmallCoupling.exists
  let A := (C.toParameterConstants γ₀ h₀).admissibleConstants
  have hL : 1 < L := by have := C.three_le_L; omega
  filter_upwards [A.eventually_mul_depth_le_rpow hL a hq,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds h₀.γ_pos)] with γ h hle hγ S
  -- Only the upper bound on the reference coupling varies with γ.
  have hadm : (S.parameterSystem fun j ↦ S.tube.upper (S.K - j)).IsAdmissible A S.ref :=
    { S.isAdmissible_upper with ref_k_le_gamma := S.isAdmissible_upper.ref_k_le_gamma.trans hle }
  exact h hadm S.isAdmissible_upper.ref_k_le_gamma rfl

/-- **Core `lem:cascade-factor`(ii) along the tubes for small `γ`**: the bounds
`eq:cascade-factor-bounds` hold for all small `γ`, for all tube settings of constants chosen before
`γ`, all orders `n ≤ k` at which some component can be small and old, `κ_s ≤ 1` and the depth `N(n)`
of the construction (`CubeSystem.depth`).  The bound `L ≥ 4` gives `r_F ≤ r`; the Core has
`L ≥ 28`. -/
theorem eventually_cascadeFactorBounds :
    C.EventuallyForallTubeSettings fun PC S ↦ 4 ≤ L → ∀ κs ≤ (1 : ℝ), ∀ n ≤ S.k,
      ∀ P : OperationParams, P.IsActive S.cubeSystem n →
        P.depth = S.cubeSystem.depth PC.admissibleConstants S.ref n →
          PC.admissibleConstants.CascadeFactorBounds L S.ref κs P.depth
            (P.startDepth S.cubeSystem n) n := by
  refine (C.eventually_mul_depth_le_rpow 2 two_pos).mono ?_
  intro γ hγ S h hL κs hκ n hn P hP hN
  refine S.cascadeFactorBounds hL hκ hn hP ?_
  rw [hN, ← Real.rpow_two]
  exact h n hn

/-- **The bounds `ε̄_j` of the backgrounds of the data with a history are small for small `γ`**
(Core `lem:cascade-factor`, the first condition of `eq:join-room`): as
`eventually_cascadeThreshold_ref`, with the exponent `p₀ + r_F + 1`. -/
theorem eventually_cascadeBackgroundThreshold_ref {Q : ℝ → Prop} (hQ : ∀ᶠ x in 𝓝 0, Q x) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ j : ℕ,
      Q (PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j) := by
  refine ((eventually_couplingThreshold_ref (C.cascadeCoeff * C.A₀)
    (C.p₀ + C.cascadeExponent + 1) hQ).atConstants C).mono ?_
  intro γ hγ S h j
  rw [AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (S.ref_pos j)
    (S.ref_lt_one j)]
  exact h j

/-- **A threshold times the cube size is small for small `γ`**: `a R_j c ĝ_j (log ĝ_j⁻²)^p ≤ b` for
`a, c ≥ 0` and `b > 0`, since `R_j ≤ L (log ĝ_j⁻²)^r` (Core `eq:box-smallness`, with `a = M⁵`). -/
theorem eventually_mul_R_mul_couplingThreshold_ref (p : ℝ) {a c b : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : 0 < b) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ j : ℕ,
      a * S.cubeSystem.R j * couplingThreshold c p (S.ref j) ≤ b :=
  ((eventually_forall_ref (eventually_mul_R_mul_couplingThreshold_le (L : ℝ) (C.r : ℝ) p ha hc
    hb)).atConstants C).mono fun _ _ S h j ↦ h j _ (S.R_le_mul_log_rpow j)

/-- **The factor `2^{7+r} L² (log ĝ_j⁻²)^{r_F}` of the cascade is large for small `γ`** (Core
`eq:relic-data-room`), since `r_F > 0`. -/
theorem eventually_le_cascadeFactor (b : ℝ) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ j : ℕ,
      b ≤ PC.admissibleConstants.cascadeFactor L S.ref j := by
  refine ((eventually_forall_log_ref
    ((tendsto_rpow_atTop C.cascadeExponent_pos).eventually_ge_atTop b)).atConstants C).mono ?_
  intro γ hγ S h j
  exact (h j).trans (le_mul_of_one_le_left
    (Real.rpow_nonneg (zero_le_two.trans (S.two_le_log_ref j)) _) C.one_le_cascadeCoeff)

/-- **A tail `N_n^q e^{-δ x}` with `x ≥ ½ log ĝ_n⁻²` beats the ratio `ε̄_n / ε_n` for small `γ`**
(the third condition of Core `eq:join-room`, with `q = 5/2`, `δ = δ₂/4` and `x = M R_n`): for
`δ > 0`, `q ≥ 0` and all real `a`, `a N_n^q e^{-δ x} ε̄_n ≤ ε_n` at the orders `n ≤ k` of all tube
settings of constants chosen before `γ`.  By `N_n ≤ (log ĝ_n⁻²)²` the left side is at most
`|a| (log ĝ_n⁻²)^{2q + 1} e^{-δ x}` times the factor of the cascade times `ε_n`. -/
theorem eventually_mul_rpow_depth_mul_exp_mul_le (a : ℝ) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ n ≤ S.k, ∀ x : ℝ,
      Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * x →
      a * (S.cubeSystem.depth PC.admissibleConstants S.ref n : ℝ) ^ q *
          Real.exp (-(δ * x)) *
          PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n ≤
        couplingThreshold C.A₀ C.p₀ (S.ref n) := by
  have htail := (eventually_exp_mul_log_rpow_le (2 * q + 1 + C.cascadeExponent)
    (a := |a| * C.cascadeCoeff)
    (mul_nonneg (abs_nonneg a) (zero_le_one.trans C.one_le_cascadeCoeff)) hδ one_pos).atConstants C
  refine ((C.eventually_mul_depth_le_rpow 1 two_pos).and htail).mono ?_
  intro γ hγ S h n hn x hx
  have hN := h.1 n hn
  have h := h.2 n x hx
  let PC := C.toParameterConstants γ hγ
  have hε := (S.couplingThreshold_ref_pos C.A₀_pos C.p₀ n).le
  have hy : 0 < Real.log (S.ref n ^ (-2 : ℤ)) := two_pos.trans_le (S.two_le_log_ref n)
  set y := Real.log (S.ref n ^ (-2 : ℤ))
  set N := S.cubeSystem.depth PC.admissibleConstants S.ref n
  have hNq : (N : ℝ) ^ q ≤ y ^ (2 * q) := by
    rw [Real.rpow_mul hy.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg N) (by rwa [one_mul] at hN) hq
  have hδε : 0 ≤ PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n :=
    mul_nonneg hy.le (AdmissibleConstants.cascadeThreshold_pos C.odd_L.pos (S.ref_pos n)
      (S.ref_lt_one n)).le
  calc a * (N : ℝ) ^ q * Real.exp (-(δ * x)) *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n
      ≤ |a| * y ^ (2 * q) * Real.exp (-(δ * x)) *
        PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n := by
        gcongr
        exact le_abs_self a
    _ = |a| * C.cascadeCoeff * Real.exp (-(δ * x)) * y ^ (2 * q + 1 + C.cascadeExponent) *
          couplingThreshold C.A₀ C.p₀ (S.ref n) := by
        rw [Real.rpow_add hy, Real.rpow_add_one hy.ne',
          AdmissibleConstants.cascadeBackgroundThreshold, AdmissibleConstants.cascadeThreshold,
          C.admissibleConstants_cascadeFactor hγ]
        simp only [PC, ParameterConstants.admissibleConstants_A₀,
          ParameterConstants.admissibleConstants_p₀, toParameterConstants_toPreCouplingConstants]
        ring
    _ ≤ couplingThreshold C.A₀ C.p₀ (S.ref n) := mul_le_of_le_one_left hε h

end PreCouplingConstants

end WilsonLoop

end CoreLean
