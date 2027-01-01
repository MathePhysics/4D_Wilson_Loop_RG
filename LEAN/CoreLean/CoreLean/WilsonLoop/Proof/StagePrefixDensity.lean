module

public import CoreLean.WilsonLoop.Core.StageVolume

/-!
# The density and the coordinate volume of the first stages of a component

In the volume estimate in the proof of Supplement `eq:excess-tests` the change of variables of
Core `eq:stage-jacobian` is made in increasing order of the stages and stops at the marked stage.
The density of the coordinates `B_i` of a stage has the factor `g_i ^ (𝖽 #D*_i)`, `𝖽 = dim 𝔤`, and
the coordinates lie in balls of the radius `a_8 / g_i`, so that the powers of the coupling cancel.
This file makes this cancellation at every prefix `h, …, h + d - 1` of the stages of a component,
with the volumes of the balls written out. The user can thus replace the volume at the marked
stage by that of a shell.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.stageStepWeight_le`: the explicit bound of
  the density of a stage, uniform in the data and the variables.
* `CoreLean.WilsonLoop.coupling_pow_mul_volume_pow_le_stageBondConst_pow`: the cancellation of the
  powers of the coupling.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.exists_stageStepWeight_mul_box_le`: a
  bound of the density of a prefix, whose product with the volume of the coordinates is at most a
  constant per bond.

## Implementation notes

* The density is that in the coordinates `B_i`. The physical coordinates of Supplement
  `eq:stage-jac` are `P_i = g_i B_i`; the change to them is the factor `g_i ^ (𝖽 #D*_i)`.
* `MinimiserConstants.IsStageNumbers.exists_stageChainWeight_mul_volume_le` is the bound for all
  the stages together, with the measure of the box of the coordinates.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:stage-jac`, `eq:excess-tests` and its proof.
* Core (`BALABAN_CORE.tex`), `lem:stage-coordinates`, `eq:stage-jacobian`, `lem:component-cost`.
-/

public section

open Finset MeasureTheory Module

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The powers of the coupling cancel** (Supplement, the proof of `eq:excess-tests`; Core, the
proof of `lem:component-cost`): the bound `g ^ (s 𝖽) σ̄ ^ s J ^ t` of the density of a stage with
`s` coordinates and `t` averages, `J = L ^ (3𝖽) e ^ (𝖽/3)`, times the volume `((a_8 / g) ^ 𝖽 ω) ^ s`
of the coordinates, is at most a constant per bond. -/
theorem coupling_pow_mul_volume_pow_le_stageBondConst_pow (hG : G.LieInput) {r g : ℝ} {L : ℕ}
    (ha : 0 ≤ fluctCoordRadius r L) (hg : 0 < g) {s t q : ℕ} (hs : s ≤ q) (ht : t ≤ q) :
    g ^ (s * finrank ℝ (LieSpace hG)) *
        (haarDensitySup hG (fluctCoordRadius r L) ^ s *
          ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) *
            Real.exp (finrank ℝ (LieSpace hG) / 3)) ^ t) *
        ((fluctCoordRadius r L / g) ^ finrank ℝ (LieSpace hG) *
          volume.real (Metric.ball (0 : LieSpace hG) 1)) ^ s ≤
      stageBondConst hG r L ^ q := by
  have hσ := haarDensitySup_nonneg hG (fluctCoordRadius r L)
  have hω : 0 ≤ volume.real (Metric.ball (0 : LieSpace hG) 1) := measureReal_nonneg
  rw [stageBondConst, ← measureReal_def]
  generalize fluctCoordRadius r L = a at *
  generalize haarDensitySup hG a = σ at *
  generalize volume.real (Metric.ball (0 : LieSpace hG) 1) = ω at *
  generalize finrank ℝ (LieSpace hG) = l
  have hJ : 0 ≤ (L : ℝ) ^ (3 * l) * Real.exp (l / 3) := by positivity
  generalize (L : ℝ) ^ (3 * l) * Real.exp (l / 3) = J at *
  have hpow {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : m ≤ q) : x ^ m ≤ max 1 x ^ q :=
    (pow_le_pow_left₀ hx (le_max_right _ _) m).trans (pow_le_pow_right₀ (le_max_left _ _) hm)
  calc g ^ (s * l) * (σ ^ s * J ^ t) * ((a / g) ^ l * ω) ^ s
      = (σ * (g * (a / g)) ^ l * ω) ^ s * J ^ t := by ring
    _ = (σ * a ^ l * ω) ^ s * J ^ t := by rw [mul_div_cancel₀ _ hg.ne']
    _ ≤ max 1 (σ * a ^ l * ω) ^ q * max 1 J ^ q :=
        mul_le_mul (hpow (by positivity) hs) (hpow hJ ht) (by positivity) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

namespace MinimiserConstants

open Label

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The explicit bound of the density of a stage on the variables of the chain** (Supplement
`eq:stage-jac`, Core `eq:stage-jacobian`), uniform in the data and the variables: that of
`IsStageNumbers.stageDensity_le` on the domain of the coordinates, the density being zero off it. -/
theorem IsStageNumbers.stageStepWeight_le (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {k : ℕ} (hk : P.oldOrder n + k < n) (V₀ : Data G C.toScales)
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (k + 1))) :
    hX.stageStepWeight hL 𝔫 V₀ k x ≤ ENNReal.ofReal
      (𝔫.g (P.oldOrder n + k) ^ (#(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + k) hk) *
          finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
        (haarDensitySup 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L) ^
            #(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + k) hk) *
          ((C.L : ℝ) ^ (3 * finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
              Real.exp (finrank ℝ (LieSpace 𝔫.cubeTest.hG) / 3)) ^
            #(ℓ.stageCoarseBonds P.toOperationParams X (P.oldOrder n + k) hk))) := by
  classical
  rw [hX.stageStepWeight_of_lt hL 𝔫 V₀ hk, Function.comp_apply]
  simp only [Function.uncurry, IsSmallOld.stageStepDensity, Function.curry_apply, Set.piecewise]
  split_ifs with hdom
  · exact ENNReal.ofReal_le_ofReal (hN.stageDensity_le hc hX hL hk hdom)
  · exact zero_le

/-- **The density of the first `d` stages times the volume of their coordinates** (Supplement, the
volume estimate in the proof of `eq:excess-tests`, by `eq:stage-jac` and Core
`eq:stage-jacobian`): the product of the densities of the stages `h, …, h + d - 1`, `h` the old
order, has a bound `M`, uniform in the data and the variables of every stage, whose product with
the volumes `((a_8 / g_i) ^ 𝖽 ω) ^ #D*_i` is at most a constant per bond. Here `𝖽 = dim 𝔤`, `ω` is
the volume of the unit ball of `𝔤`, and the bonds of the stage `i` number at most
`8 (100 L M R_{i+1})⁴` of each kind. -/
theorem IsStageNumbers.exists_stageStepWeight_mul_box_le
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (d : ℕ)
    (hd : P.oldOrder n + d ≤ n) :
    ∃ M : ℝ≥0∞,
      (∀ (V₀ : ℕ → Data G C.toScales)
        (x : ∀ k : ℕ, ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
          (P.oldOrder n + (k + 1))),
        ∏ k ∈ range d, hX.stageStepWeight hL 𝔫 (V₀ k) k (x k) ≤ M) ∧
      M * ∏ k ∈ range d, ENNReal.ofReal
          ((fluctCoordRadius 𝔫.cubeTest.r C.L / 𝔫.g (P.oldOrder n + k)) ^
              finrank ℝ (LieSpace 𝔫.cubeTest.hG) *
            volume.real (Metric.ball (0 : LieSpace 𝔫.cubeTest.hG) 1)) ^
          #(ℓ.stageChainStars P.toOperationParams X (P.oldOrder n + d) (P.oldOrder n + k)) ≤
        ∏ i ∈ Ico (P.oldOrder n) (P.oldOrder n + d),
          ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^
            (8 * (100 ^ 4 * (C.L * (C.M * C.R (i + 1))) ^ 4)) := by
  have ha := (fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos).le
  -- each stage has a bound of its density in which the powers of the coupling cancel
  have hstage : ∀ k < d, ∃ m : ℝ≥0∞, (∀ V₀ x, hX.stageStepWeight hL 𝔫 V₀ k x ≤ m) ∧
      m * ENNReal.ofReal
          ((fluctCoordRadius 𝔫.cubeTest.r C.L / 𝔫.g (P.oldOrder n + k)) ^
              finrank ℝ (LieSpace 𝔫.cubeTest.hG) *
            volume.real (Metric.ball (0 : LieSpace 𝔫.cubeTest.hG) 1)) ^
          #(ℓ.stageChainStars P.toOperationParams X (P.oldOrder n + d) (P.oldOrder n + k)) ≤
        ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^
          (8 * (100 ^ 4 * (C.L * (C.M * C.R (P.oldOrder n + k + 1))) ^ 4)) := fun k hk ↦ by
    have hkn : P.oldOrder n + k < n := by omega
    have hg := hN.g_pos hkn
    refine ⟨_, hN.stageStepWeight_le hc hX hL hkn, ?_⟩
    rw [stageChainStars, dite_eq_left ⟨Nat.le_add_right _ _, by omega, hkn⟩,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul' (by positivity),
      ← ENNReal.ofReal_pow (zero_le_one.trans (one_le_stageBondConst _ _ _))]
    exact ENNReal.ofReal_le_ofReal <| coupling_pow_mul_volume_pow_le_stageBondConst_pow _ ha hg
      (hX.card_stageStarBonds_le (Nat.le_add_right _ k) hkn)
      (hX.card_stageCoarseBonds_le' (Nat.le_add_right _ k) hkn)
  choose! m hm hmv using hstage
  refine ⟨∏ k ∈ range d, m k, fun V₀ x ↦
    prod_le_prod fun k hk ↦ hm k (mem_range.1 hk) _ _, ?_⟩
  rw [← prod_mul_distrib, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  exact prod_le_prod fun k hk ↦ hmv k (mem_range.1 hk)

end MinimiserConstants

end CoreLean.WilsonLoop
