module

public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# The factors of the cascade — `lem:cascade-factor`(ii)

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:cascade-factor`(ii) has, for an admissible
system of parameters, the bounds `eq:cascade-factor-bounds`

`2 e^{κ_s} L² 4^{N₀} ε_l ≤ δ̄_l`,  `δ̄_n ≤ ε̄_l`,  `(1 + β₀) N^{1/2} ≤ log ĝ_l⁻²`,
for `n - N ≤ l ≤ n`,

at the orders `n` at which an operation can act, with its depth `N` and its start depth `N₀`.  With
`y_l = log ĝ_l⁻²`, all three follow from the one condition `2 N ≤ y_n²`:

* the third bound, since `(1 + β₀)² ≤ 2` and `y_n ≤ y_l`;
* the second, by `ĝ_n ≤ (1 + β₀) (n - l)^{1/2} ĝ_l` (`def:admissible`(ii)) and the third;
* the first: `L^{N₀-1} = R_{n'} ≤ L y_{n'}^r` at `n' = n - N₀ + 1 ≥ n - N`, so that
  `4^{N₀} ≤ 16 y_{n'}^{r_F}`, and `y_{n'} ≤ 2 y_n ≤ 2 y_l`, since
  `ĝ_n² ≤ 2 (n - n') ĝ_{n'}² ≤ y_n² ĝ_{n'}² ≤ e^{y_n} ĝ_{n'}² = ĝ_n⁻² ĝ_{n'}²`.

## Main statements

* `ParameterSystem.IsAdmissible.four_pow_startDepth_le`: `4^{N₀} ≤ 16 (2 y_n)^{r_F}`.
* `ParameterSystem.IsAdmissible.mul_couplingThreshold_le_cascadeThreshold`,
  `.cascadeThreshold_le_cascadeBackgroundThreshold`, `.one_add_mul_sqrt_le_log_ref`: the three
  bounds.
* `ParameterSystem.IsAdmissible.cascadeFactorBounds`: **`lem:cascade-factor`(ii)** at an order with
  `y_n ≥ 1` and `2 N ≤ y_n²`.

Part (i) of the lemma, the comparisons within one family, is in `Core/AdmissibleSystem.lean`
(`AdmissibleConstants.cascadeThreshold_le_cascadeThreshold`).  The upstream file
`CoreLean/CascadeFactor.lean` has its monotonicity `Cascade.mono_xlog`, for exponents `p ≥ 0`;
`couplingThreshold_le_couplingThreshold` is the form for thresholds and every real `p`.

## Implementation notes

* The Core's condition `γ ≤ γ_Φ` is replaced by the two inequalities on `y_n` which its proof takes
  from it.  For the depth `N(n)` of `def:admissible` they hold for small `γ`, `N(n)` being at most a
  multiple of `log y_n` (Core, proof of (ii); proved here for the tubes): with them the bounds hold
  along the tubes of the construction for small `γ`, uniformly in the tube
  (`PreCouplingConstants.eventually_cascadeFactorBounds`, `Proof/CascadeSmallness.lean`).
* The Core compares `y_{n'}` with `y_l` by `y_{n'} ≤ y_l + 1 + log (2 + r log y_{n'})`; the
  comparison with `y_n` here needs no bound of `N₀` by `log y_{n'}`.

## References

* Core, `def:admissible`, `def:treated-components`, `lem:cascade-factor`,
  `eq:cascade-factor-bounds`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Admissible systems -/

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ} (h : P.IsAdmissible a ĝ)
include h

variable {n : ℕ} {O : OperationParams}

/-- **`4^{N₀} ≤ 16 (2 log ĝ_n⁻²)^{r_F}`** for the start depth `N₀` of an operation at an order
`n ≤ k` at which some component can be small and old, with `log ĝ_n⁻² ≥ 1` and a depth `N` with
`2 N ≤ (log ĝ_n⁻²)²` (Core, the proof of `lem:cascade-factor`(ii)): at `n' = n - N₀ + 1`,
`L^{N₀-1} = R_{n'} ≤ L (log ĝ_{n'}⁻²)^r`, and `log ĝ_{n'}⁻² ≤ 2 log ĝ_n⁻²` since `n - n' ≤ N`. -/
theorem four_pow_startDepth_le (hn : n ≤ P.k) (hy : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ)))
    (hO : O.IsActive P.toCubeSystem n)
    (hN : 2 * (O.depth : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ 2) :
    (4 : ℝ) ^ O.startDepth P.toCubeSystem n ≤
      16 * (2 * Real.log (ĝ n ^ (-2 : ℤ))) ^ a.cascadeExponent P.L := by
  obtain ⟨h2, hlt, hR⟩ := hO.isStartDepth
  have hdepth := hO.depth_lt
  set N₀ := O.startDepth P.toCubeSystem n
  have hn' : n - N₀ + 1 ≤ n := by omega
  have hx : 1 ≤ Real.log (ĝ (n - N₀ + 1) ^ (-2 : ℤ)) := hy.trans (h.log_ref_anti hn' hn)
  have hxy : Real.log (ĝ (n - N₀ + 1) ^ (-2 : ℤ)) ≤ 2 * Real.log (ĝ n ^ (-2 : ℤ)) := by
    refine h.isCouplingSequence_ref.log_le_two_mul_log a.β₀_pos.le a.β₀_le hn' hn
      (h.ref_pos (hn'.trans hn)) (h.ref_pos hn) (zero_le_one.trans hy) (le_trans ?_ hN)
    gcongr
    omega
  have h4 : (4 : ℝ) ^ (N₀ - 1) ≤
      4 * Real.log (ĝ (n - N₀ + 1) ^ (-2 : ℤ)) ^ a.cascadeExponent P.L := by
    refine a.four_pow_le P.one_lt_L (zero_le_one.trans hx) ?_
    have hle := h.R_le_mul_log_rpow (hn'.trans hn)
      (Real.one_le_rpow hx (zero_le_two.trans a.two_le_r))
    rwa [← hR, Nat.cast_pow] at hle
  have hF : 0 ≤ a.cascadeExponent P.L := AdmissibleConstants.cascadeExponent_nonneg _
  calc (4 : ℝ) ^ N₀ = 4 * 4 ^ (N₀ - 1) := by
        rw [← pow_succ']
        congr 1
        omega
    _ ≤ 4 * (4 * (2 * Real.log (ĝ n ^ (-2 : ℤ))) ^ a.cascadeExponent P.L) := by
        gcongr
        exact h4.trans (by gcongr)
    _ = 16 * (2 * Real.log (ĝ n ^ (-2 : ℤ))) ^ a.cascadeExponent P.L := by ring

/-- **`(1 + β₀) N^{1/2} ≤ log ĝ_l⁻²`** for `l ≤ n ≤ k` and a number `N` with
`2 N ≤ (log ĝ_n⁻²)²` (Core `lem:cascade-factor`(ii), the third bound of
`eq:cascade-factor-bounds`): `(1 + β₀)² ≤ 2`, and `log ĝ_n⁻² ≤ log ĝ_l⁻²`. -/
theorem one_add_mul_sqrt_le_log_ref {l N : ℕ} (hln : l ≤ n) (hn : n ≤ P.k)
    (hy : 0 ≤ Real.log (ĝ n ^ (-2 : ℤ)))
    (hN : 2 * (N : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ 2) :
    (1 + a.β₀) * √(N : ℝ) ≤ Real.log (ĝ l ^ (-2 : ℤ)) :=
  calc (1 + a.β₀) * √(N : ℝ) ≤ √2 * √(N : ℝ) := by
        gcongr
        linarith [a.β₀_le]
    _ = √(2 * N) := (Real.sqrt_mul zero_le_two _).symm
    _ ≤ Real.log (ĝ n ^ (-2 : ℤ)) := Real.sqrt_le_iff.2 ⟨hy, hN⟩
    _ ≤ Real.log (ĝ l ^ (-2 : ℤ)) := h.log_ref_anti hln hn

/-- **`2 e^{κ_s} L² 4^{N₀} ε_l ≤ δ̄_l`** for `l ≤ n ≤ k` (Core `lem:cascade-factor`(ii), the first
bound of `eq:cascade-factor-bounds`): `4^{N₀} ≤ 16 (2 log ĝ_l⁻²)^{r_F}` (`four_pow_startDepth_le`),
`r_F ≤ r` and `e^{κ_s} ≤ 4`. -/
theorem mul_couplingThreshold_le_cascadeThreshold (hL : 4 ≤ P.L) {κs : ℝ} (hκ : κs ≤ 1) {l : ℕ}
    (hln : l ≤ n) (hn : n ≤ P.k) (hy : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ)))
    (hO : O.IsActive P.toCubeSystem n)
    (hN : 2 * (O.depth : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ 2) :
    2 * Real.exp κs * (P.L : ℝ) ^ 2 * 4 ^ O.startDepth P.toCubeSystem n *
      couplingThreshold a.A₀ a.p₀ (ĝ l) ≤ a.cascadeThreshold P.L ĝ l := by
  have hF : 0 ≤ a.cascadeExponent P.L := AdmissibleConstants.cascadeExponent_nonneg _
  have hle := h.log_ref_anti hln hn
  have hyl : 0 ≤ Real.log (ĝ l ^ (-2 : ℤ)) := zero_le_one.trans (hy.trans hle)
  have hexp : Real.exp κs ≤ 4 :=
    (Real.exp_le_exp.2 hκ).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h4 : (4 : ℝ) ^ O.startDepth P.toCubeSystem n ≤
      16 * (2 ^ a.r * Real.log (ĝ l ^ (-2 : ℤ)) ^ a.cascadeExponent P.L) :=
    calc (4 : ℝ) ^ O.startDepth P.toCubeSystem n
        ≤ 16 * (2 * Real.log (ĝ n ^ (-2 : ℤ))) ^ a.cascadeExponent P.L :=
          h.four_pow_startDepth_le hn hy hO hN
      _ ≤ 16 * (2 * Real.log (ĝ l ^ (-2 : ℤ))) ^ a.cascadeExponent P.L := by gcongr
      _ = 16 * (2 ^ a.cascadeExponent P.L *
            Real.log (ĝ l ^ (-2 : ℤ)) ^ a.cascadeExponent P.L) := by
          rw [Real.mul_rpow zero_le_two hyl]
      _ ≤ 16 * (2 ^ a.r * Real.log (ĝ l ^ (-2 : ℤ)) ^ a.cascadeExponent P.L) := by
          gcongr
          · exact one_le_two
          · exact AdmissibleConstants.cascadeExponent_le hL
  rw [AdmissibleConstants.cascadeThreshold]
  refine mul_le_mul_of_nonneg_right ?_
    (couplingThreshold_nonneg a.A₀_pos.le (h.ref_pos (hln.trans hn)).le hyl)
  calc 2 * Real.exp κs * (P.L : ℝ) ^ 2 * 4 ^ O.startDepth P.toCubeSystem n
      ≤ 2 * 4 * (P.L : ℝ) ^ 2 *
          (16 * (2 ^ a.r * Real.log (ĝ l ^ (-2 : ℤ)) ^ a.cascadeExponent P.L)) := by gcongr
    _ = a.cascadeFactor P.L ĝ l := by
        rw [AdmissibleConstants.cascadeFactor, AdmissibleConstants.cascadeCoeff,
          cascadeCoeff, Real.rpow_add two_pos]
        norm_num
        ring

/-- **`δ̄_n ≤ ε̄_l`** for `n - N ≤ l ≤ n ≤ k` and a number `N` with `2 N ≤ (log ĝ_n⁻²)²` (Core
`lem:cascade-factor`(ii), the second bound of `eq:cascade-factor-bounds`): the threshold `δ̄` grows
at most by the factor `(1 + β₀) (n - l)^{1/2} ≤ log ĝ_l⁻²` from `l` to `n`
(`IsCouplingSequence.couplingThreshold_le_mul_sqrt`, `one_add_mul_sqrt_le_log_ref`). -/
theorem cascadeThreshold_le_cascadeBackgroundThreshold (hp₀ : 0 ≤ a.p₀) {l N : ℕ}
    (hl : n - N ≤ l) (hln : l ≤ n) (hn : n ≤ P.k) (hy : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ)))
    (hN : 2 * (N : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ 2) :
    a.cascadeThreshold P.L ĝ n ≤ a.cascadeBackgroundThreshold P.L ĝ l := by
  rcases hln.eq_or_lt with rfl | hlt
  · exact AdmissibleConstants.cascadeThreshold_le_cascadeBackgroundThreshold P.L_pos
      (h.ref_pos hn) hy
  have hF : 0 ≤ a.cascadeExponent P.L := AdmissibleConstants.cascadeExponent_nonneg _
  have hgl := h.ref_pos (hln.trans hn)
  have hyl : 1 ≤ Real.log (ĝ l ^ (-2 : ℤ)) := hy.trans (h.log_ref_anti hln hn)
  have hlt_one {j : ℕ} (hg : 0 < ĝ j) (hj : 1 ≤ Real.log (ĝ j ^ (-2 : ℤ))) : ĝ j < 1 := by
    rw [Real.log_zpow_neg_two] at hj
    exact (Real.log_neg_iff hg).1 (by linarith)
  have hc : 0 ≤ a.cascadeCoeff P.L * a.A₀ :=
    mul_nonneg (zero_le_one.trans (a.one_le_cascadeCoeff P.L_pos)) a.A₀_pos.le
  rw [AdmissibleConstants.cascadeBackgroundThreshold,
    AdmissibleConstants.cascadeThreshold_eq_couplingThreshold (h.ref_pos hn)
      (hlt_one (h.ref_pos hn) hy),
    AdmissibleConstants.cascadeThreshold_eq_couplingThreshold hgl (hlt_one hgl hyl)]
  refine (h.isCouplingSequence_ref.couplingThreshold_le_mul_sqrt a.β₀_pos.le hc
    (add_nonneg hp₀ hF) hlt hn hgl (h.ref_mono hln hn) (zero_le_one.trans hy)).trans
      (mul_le_mul_of_nonneg_right ?_ (couplingThreshold_nonneg hc hgl.le (zero_le_one.trans hyl)))
  refine le_trans ?_ (h.one_add_mul_sqrt_le_log_ref hln hn (zero_le_one.trans hy) hN)
  have := a.β₀_pos
  rw [← Nat.cast_sub hln]
  gcongr
  omega

/-- **Core `lem:cascade-factor`(ii)**: the bounds `eq:cascade-factor-bounds` for an admissible
system with `p₀ ≥ 0`, at an order `n ≤ k` at which some component can be small and old
(`OperationParams.IsActive`: `n - N ≥ 1` and `N₀` is defined), for the depth `N` and the start depth
`N₀` of the operation and `κ_s ≤ 1`.  The conditions `log ĝ_n⁻² ≥ 1` and `2 N ≤ (log ĝ_n⁻²)²` take
the place of `γ ≤ γ_Φ`.  The bound `L ≥ 4` gives `r_F ≤ r`; the Core has `L ≥ 28`. -/
theorem cascadeFactorBounds (hL : 4 ≤ P.L) {κs : ℝ} (hκ : κs ≤ 1) (hp₀ : 0 ≤ a.p₀) (hn : n ≤ P.k)
    (hy : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ))) (hO : O.IsActive P.toCubeSystem n)
    (hN : 2 * (O.depth : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ 2) :
    a.CascadeFactorBounds P.L ĝ κs O.depth (O.startDepth P.toCubeSystem n) n where
  mul_couplingThreshold_le _ _ hln :=
    h.mul_couplingThreshold_le_cascadeThreshold hL hκ hln hn hy hO hN
  cascadeThreshold_le _ hl hln :=
    h.cascadeThreshold_le_cascadeBackgroundThreshold hp₀ hl hln hn hy hN
  sqrt_depth_le _ _ hln := h.one_add_mul_sqrt_le_log_ref hln hn (zero_le_one.trans hy) hN

end ParameterSystem.IsAdmissible

end WilsonLoop

end CoreLean
