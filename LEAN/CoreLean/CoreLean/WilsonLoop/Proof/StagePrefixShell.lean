module

public import CoreLean.WilsonLoop.Proof.StageLogPeak
public import CoreLean.WilsonLoop.Proof.StagePrefixDensity
import CoreLean.WilsonLoop.Proof.StageShellMeasure

/-!
# The shell of the largest logarithm at a marked stage

In the volume estimate in the proof of Supplement `eq:excess-tests` the change of variables of Core
`eq:stage-jacobian` is made in increasing order of the stages and stops at the marked stage `i`. The
variables are then those of the level `i + 1` of the chain (`Label.stageChainIndex`): gauge fields
with their Haar measures, and the coordinates `B_k` of the stages `h ≤ k ≤ i`, `h` the old order.
This file bounds the integral of a function of these variables which is at most the product of the
densities of the stages `h, …, i` and vanishes unless the coordinates lie in their balls and the
largest logarithm of the stage `i` lies in the shell `[δ, δ + η]`. The bound is
`#D*_i 𝖽 (η / δ)`, `𝖽 = dim 𝔤`, times a constant per bond of these stages.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_mem_mul_norm_stageCoordinate_eq_stageLogPeak`: a
  positive largest logarithm is `g_i ‖B_i(b)‖` at a bond `b` of `D*_i`.
* `CoreLean.WilsonLoop.Label.prod_volume_opClosedBall_stageChainStars_ne_le`: the volume of the
  balls of the coordinates before the marked stage.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.lintegral_stageLogPeak_prefix_le`: the
  integral over the shell at the marked stage.

## Implementation notes

* The integrand is any function with the stated support, and need not be measurable. The data and
  the variables of the stages which enter the bound by the densities may depend on the point of
  integration, since the bound of `IsStageNumbers.exists_stageStepWeight_mul_box_le` is uniform in
  them.
* The fixed bonds of the changes of variables are parameters of the data `V`, in which the estimate
  is uniform. That the integral of the operation has the form considered here is for its user to
  show.
* Nothing is assumed about the tests or the charts of the stages after the marked one.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:stage-jac`, `eq:excess-tests` and its proof.
* Core (`BALABAN_CORE.tex`), `def:preparatory-tests`, `lem:stage-coordinates`, `eq:stage-jacobian`,
  `lem:r-decomposition`.
-/

public section

open Finset MeasureTheory Module

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n}

namespace Label

/-! ### The maximising coordinate -/

/-- **A maximising coordinate at a positive level** (Core, `def:preparatory-tests`(v); Supplement,
the proof of `eq:excess-tests`): if `0 < r ≤ stageLogPeak`, then the largest logarithm of the stage
`i` is `g_i ‖B_i(b)‖` at a bond `b` of `D*_i`. -/
theorem IsSmallOld.exists_mem_mul_norm_stageCoordinate_eq_stageLogPeak {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {m : ℕ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales}
    (hg : 0 < 𝔫.g (P.oldOrder n + m)) {r : ℝ} (hr : 0 < r)
    (hrW : r ≤ hX.stageLogPeak hL 𝔫 m hm W) :
    ∃ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm,
      𝔫.g (P.oldOrder n + m) * ‖hX.stageCoordinate hL 𝔫 m hm W b‖ =
        hX.stageLogPeak hL 𝔫 m hm W := by
  obtain ⟨htest, b, hb, hpeak⟩ := exists_mem_norm_bondLog_eq_stageLogPeak hr hrW
  have hreg := not_imp_comm.1 (hX.stageDeviationTest_of_not_isStageRegular hL 𝔫) htest
  refine ⟨b, hb, ?_⟩
  rw [stageCoordinate, ite_eq_left hreg, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hg.le, mul_inv_cancel_left₀ hg.ne', hpeak]

/-! ### The coordinates before the marked stage -/

/-- **The volume of the balls of the coordinates before the marked stage** (Supplement, the proof of
`eq:excess-tests`): at the level `h + m + 1`, `h` the old order, the stages other than `h + m` with
coordinates are `h, …, h + m - 1`, and the ball of the radius `a / g_k` has the volume at most
`(a / g_k) ^ 𝖽 ω`, `𝖽 = dim 𝔤` and `ω` the volume of the unit ball of `𝔤`. -/
theorem prod_volume_opClosedBall_stageChainStars_ne_le {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hG : G.LieInput) {a : ℝ} (ha : 0 < a) {g : ℕ → ℝ} {m : ℕ}
    (hm : P.oldOrder n + m < n) (hg : ∀ k < m, 0 < g (P.oldOrder n + k)) :
    ∏ i ∈ range n with i ≠ P.oldOrder n + m,
        volume (opClosedBall hG (a / |g i|)) ^
          #(ℓ.stageChainStars P X (P.oldOrder n + m + 1) i) ≤
      ∏ k ∈ range m, ENNReal.ofReal ((a / g (P.oldOrder n + k)) ^ finrank ℝ (LieSpace hG) *
          volume.real (Metric.ball (0 : LieSpace hG) 1)) ^
        #(ℓ.stageChainStars P X (P.oldOrder n + m + 1) (P.oldOrder n + k)) := by
  have hsub : Ico (P.oldOrder n) (P.oldOrder n + m) ⊆ {i ∈ range n | i ≠ P.oldOrder n + m} :=
    fun i hi ↦ by
      have := mem_Ico.1 hi
      exact mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
  rw [← prod_subset hsub fun i hi hi' ↦ ?_, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  · exact prod_le_prod fun k hk ↦
      pow_le_pow_left' (volume_opClosedBall_div_le ha (hg k (mem_range.1 hk))) _
  · have := (mem_filter.1 hi).2
    rw [mem_Ico] at hi'
    rw [stageChainStars, dite_eq_right (by omega), card_empty, pow_zero]

end Label

/-! ### The integral over the shell -/

namespace MinimiserConstants

open Label

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The integral over the shell of the largest logarithm at the marked stage** (Supplement, the
volume estimate in the proof of `eq:excess-tests`, by `eq:stage-jac` and Core `eq:stage-jacobian`):
let `w` be a function of the variables of the level `i + 1` of the chain, `i = h + m` and `h` the
old order, such that where `w ≠ 0`

* `w` is at most a product of the densities of the stages `h, …, i`, at some data and variables;
* the coordinates lie in the balls `‖B_k(b)‖ ≤ a_8 / |g_k|`;
* the largest logarithm of the stage `i` at the data `V` lies in `[δ, δ + η]`;
* the coordinates `B_i` of the data `V` on `D*_i` are the variables of integration.

Then the integral of `w` is at most `#D*_i 𝖽 (η / δ)`, `𝖽 = dim 𝔤`, times a constant per bond of the
stages `h, …, i`, uniformly in `V` and `w`. The function need not be measurable. -/
theorem IsStageNumbers.lintegral_stageLogPeak_prefix_le
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (m : ℕ)
    (hm : P.oldOrder n + m < n)
    (V : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m + 1) →
      Data G C.toScales)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (hR : δ + η ≤ fluctCoordRadius 𝔫.cubeTest.r C.L)
    (w : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m + 1) → ℝ≥0∞)
    (hw : ∀ o, w o ≠ 0 →
      (∃ (V₀ : ℕ → Data G C.toScales)
        (x : ∀ k : ℕ, ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
          (P.oldOrder n + (k + 1))),
        w o ≤ ∏ k ∈ range (m + 1), hX.stageStepWeight hL 𝔫 (V₀ k) k (x k)) ∧
      (∀ k, o k ∈ fieldOrCoordBall G 𝔫.cubeTest.hG
        (fun b : C.toScales.Bond ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|) k.1) ∧
      hX.stageLogPeak hL 𝔫 m hm (V o) ∈ Set.Icc δ (δ + η) ∧
      ∀ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm, ∀ h,
        hX.stageCoordinate hL 𝔫 m hm (V o) b =
          val (G := G) (hG := 𝔫.cubeTest.hG) (o ⟨Sum.inr ⟨P.oldOrder n + m, b⟩, h⟩)) :
    ∫⁻ o, w o ∂(ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + m + 1)) ≤
      ENNReal.ofReal ((#(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) : ℝ) *
          (finrank ℝ (LieSpace 𝔫.cubeTest.hG) : ℝ) * (η / δ)) *
        ∏ k ∈ Ico (P.oldOrder n) (P.oldOrder n + m + 1),
          ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^
            (8 * (100 ^ 4 * (C.L * (C.M * C.R (k + 1))) ^ 4)) := by
  classical
  have ha := fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos
  have hg := hN.g_pos hm
  have hstars : ℓ.stageChainStars P.toOperationParams X (P.oldOrder n + m + 1) (P.oldOrder n + m) =
      ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm :=
    dite_eq_left ⟨Nat.le_add_right _ _, Nat.lt_succ_self _, hm⟩
  -- the cap `M` of the densities, and its product with the volume of all the coordinates
  obtain ⟨M, hM, hMvol⟩ := hN.exists_stageStepWeight_mul_box_le hc hX hL (m + 1) hm
  -- the maximising bond gives a coordinate in the shell
  have hshell := lintegral_fieldOrCoord_le_of_exists_mem_shell
    (ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n + m + 1))
    ((ℓ.stageChainStars P.toOperationParams X (P.oldOrder n + m + 1) (P.oldOrder n + m)).map
      (C.bondMk (P.oldOrder n + m)))
    (fun b hb ↦ by
      obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      exact inr_mk_mem_stageChainIndex.2 hb')
    (fun b ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|) δ η _ (𝔫.g (P.oldOrder n + m))
    hδ hη hR hg (fun b hb ↦ by obtain ⟨b, -, rfl⟩ := mem_map.1 hb; simp [abs_of_pos hg]) M w
    fun o ho ↦ by
      obtain ⟨⟨V₀, x, hle⟩, hball, hpeak, hcoord⟩ := hw o ho
      obtain ⟨b, hb, hbpeak⟩ :=
        IsSmallOld.exists_mem_mul_norm_stageCoordinate_eq_stageLogPeak hg hδ hpeak.1
      have hb' := hstars.symm ▸ hb
      rw [hcoord b hb (inr_mk_mem_stageChainIndex.2 hb')] at hbpeak
      exact ⟨hle.trans (hM V₀ x), hball, ⟨_, b⟩, mem_map_of_mem _ hb',
        hbpeak ▸ hpeak.1, hbpeak ▸ hpeak.2⟩
  rw [prod_fieldOrCoordMeasure_stageChainIndex_ne 𝔫.cubeTest.hG
    (fun i ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g i|), card_map,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ← measureReal_def] at hshell
  refine hshell.trans ?_
  grw [prod_volume_opClosedBall_stageChainStars_ne_le 𝔫.cubeTest.hG ha hm
    fun k hk ↦ hN.g_pos (by omega)]
  -- the volume at the marked stage completes the product over the stages `h, …, i`
  rw [prod_range_succ, ← add_assoc (P.oldOrder n) m 1] at hMvol
  rw [← hstars]
  refine le_of_eq_of_le ?_ (mul_le_mul_right hMvol _)
  ring

end MinimiserConstants

end CoreLean.WilsonLoop
