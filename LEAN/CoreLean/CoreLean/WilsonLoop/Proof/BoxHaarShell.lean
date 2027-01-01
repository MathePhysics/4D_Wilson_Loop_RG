module

public import CoreLean.WilsonLoop.Core.StageMeasure
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiExistsMemIntegral
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Conj
public import CoreLean.WilsonLoop.GaugeGroup.HaarChartVolume
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceShell
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The logarithmic shell of the box under translated product Haar measure

In the proof of Supplement `eq:excess-tests` the sharp box test of Core
`def:box-fluctuation`(iv) can change at a bond where the logarithm of the relative field
lies in the closed shell `[δ, δ + η]` in operator norm. In that proof, conditioning on the
exterior field and the tree bonds fixes the endpoint gauges and the reference field.
Here we assume product Haar measure on the nontree bonds with fixed left and right
multipliers. The right multiplier includes the inverse reference field.

## Main statements

* `haar_image_expChart_opShell_le` bounds the Haar measure of the exponential image of the
  operator shell by its relative thickness times a constant on a fixed chart ball.
* `haar_setOf_log_mem_shell_le` applies this bound to one logarithm near the identity.
* `lintegral_haar_le_of_exists_log_mem_shell` sums over the possible marked bonds of the box.

## Implementation notes

The application must derive the product law by conditioning, bound the weight by one
and locate a bond in the shell using the displacement of the sharp test. We sum over
all possible positions. The other bonds have total mass one. The lower integral needs
no measurability of the weight.

The logarithm radius `r` ensures that the series gives a Lie algebra coordinate.
The separate bound `δ + η ≤ a < log 2` keeps that coordinate in the injectivity ball
of the Haar chart. Only the marked bond uses the density bound.

## References

* Supplement, the proof of `eq:excess-tests`, for `prop:two-run-density-operation` and
  `prop:two-run-stopping`.
* Core, `lem:logarithm`, `lem:haar-density`, `lem:reduced-regions`, `def:box-fluctuation`
  and `eq:operation-factors`.
-/

public section

open MeasureTheory Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {r δ η a : ℝ}

local notation "mat[" g "]" => (((g : G.carrier) :
  (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)

/-! ### From the matrix logarithm to the shell in the Lie algebra -/

variable (hG : G.LieInput) in
/-- On the logarithm ball of Core `lem:logarithm`(ii), a two-sided bound on the logarithm
places the group element in the exponential image of the corresponding operator shell.
Both boundary spheres are included, as in Supplement `eq:excess-tests`. -/
theorem mem_image_expChart_opShell_of_log_mem_Icc (hr : G.IsLogRadius r) {W : G.carrier}
    (hW : ‖mat[W] - 1‖ ≤ r) (hlog : ‖LogM mat[W]‖ ∈ Set.Icc δ a) :
    W ∈ expChart '' (opClosedBall hG a \ opBall hG δ) := by
  refine ⟨logChart hG W, ?_, expChart_logChart hG hr hW⟩
  rw [Set.mem_sdiff, mem_opClosedBall, mem_opBall, not_lt,
    val_logChart_eq_smul_logM hr hW, norm_smul_logM]
  exact ⟨hlog.2, hlog.1⟩

/-! ### The Haar measure of a shell -/

variable [CompactSpace G.carrier] (hG : G.LieInput)

/-- The density supremum on a closed operator ball inside the chart bounds the Haar
measure of the image of any Borel subset by its real volume times that supremum
(Core `lem:haar-density`, Supplement `eq:excess-tests`). -/
theorem haar_image_expChart_le_of_subset_opClosedBall {S : Set (LieSpace hG)}
    (hS : MeasurableSet S) (hSa : S ⊆ opClosedBall hG a) (ha : a < Real.log 2) :
    haar G (expChart '' S) ≤ ENNReal.ofReal (haarDensitySup hG a * volume.real S) := by
  have hchart : S ⊆ chartBall hG := fun _ hX ↦
    (mem_chartBall hG).2 ((mem_opClosedBall.1 (hSa hX)).trans_lt ha)
  have hfin : volume S ≠ ⊤ :=
    measure_ne_top_of_subset hSa (volume_opClosedBall_lt_top a).ne
  rw [ENNReal.ofReal_mul (haarDensitySup_nonneg hG a), ofReal_measureReal hfin]
  exact haar_image_expChart_le hS hchart fun X hX ↦
    haarDensity_le_haarDensitySup ha (mem_opClosedBall.1 (hSa hX))

/-- The Haar measure of the exponential image of the operator shell of width `η`
is at most `d (η / δ)` times the volume of the enclosing ball times the density
supremum there, where `d = dim 𝔤` (Supplement, the proof of `eq:excess-tests`).
This includes zero width and dimension zero. -/
theorem haar_image_expChart_opShell_le (hδ : 0 < δ) (hη : 0 ≤ η) (hle : δ + η ≤ a)
    (ha : a < Real.log 2) :
    haar G (expChart '' (opClosedBall hG (δ + η) \ opBall hG δ)) ≤
      ENNReal.ofReal (haarDensitySup hG a * (finrank ℝ (LieSpace hG) : ℝ) *
        (η / δ) * volume.real (opClosedBall hG a)) := by
  have hsub : opClosedBall hG (δ + η) \ opBall hG δ ⊆ opClosedBall hG a :=
    fun _ hX ↦ mem_opClosedBall.2 ((mem_opClosedBall.1 hX.1).trans hle)
  refine (haar_image_expChart_le_of_subset_opClosedBall hG
    (measurableSet_opClosedBall.diff measurableSet_opBall) hsub ha).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (haarDensitySup hG a) _ (η / δ), mul_assoc (haarDensitySup hG a)]
  exact mul_le_mul_of_nonneg_left
    (volumeReal_opClosedBall_sdiff_opBall_le_div δ η a hδ hη hle) (haarDensitySup_nonneg hG a)

/-- The one-bond estimate for the sharp test of Core `def:box-fluctuation`(iv)
(Supplement, the proof of `eq:excess-tests`). Only group elements in the prescribed
logarithm ball are counted. The radius `a` controls the density independently of `r`. -/
theorem haar_setOf_log_mem_shell_le (hr : G.IsLogRadius r) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hle : δ + η ≤ a) (ha : a < Real.log 2) :
    haar G {W | ‖mat[W] - 1‖ ≤ r ∧ ‖LogM mat[W]‖ ∈ Set.Icc δ (δ + η)} ≤
      ENNReal.ofReal (haarDensitySup hG a * (finrank ℝ (LieSpace hG) : ℝ) *
        (η / δ) * volume.real (opClosedBall hG a)) := by
  refine (measure_mono ?_).trans (haar_image_expChart_opShell_le hG hδ hη hle ha)
  exact fun _ hW ↦ mem_image_expChart_opShell_of_log_mem_Icc hG hr hW.1 hW.2

/-! ### The integral over the nontree bonds -/

variable {ι : Type*} [Fintype ι]

/-- **The box shell under translated product Haar measure** (Supplement, the proof of
`eq:excess-tests`). We assume product Haar measure on the nontree bonds and fixed
multipliers `u` and `v`. Wherever `w z ≠ 0`, we assume both `w z ≤ 1` and the existence
of a translated bond `u i * z i * v i` in the logarithm ball of radius `r` with logarithm
norm in the closed shell `[δ, δ + η]`. The lower integral is at most the one-bond bound
times the number of possible positions. The other bonds are unrestricted. -/
theorem lintegral_haar_le_of_exists_log_mem_shell (r δ η a : ℝ) (u v : ι → G.carrier)
    (hr : G.IsLogRadius r) (hδ : 0 < δ) (hη : 0 ≤ η) (hle : δ + η ≤ a) (ha : a < Real.log 2)
    (w : (ι → G.carrier) → ℝ≥0∞)
    (hw : ∀ z, w z ≠ 0 → w z ≤ 1 ∧ ∃ i, ‖mat[u i * z i * v i] - 1‖ ≤ r ∧
      ‖LogM mat[u i * z i * v i]‖ ∈ Set.Icc δ (δ + η)) :
    ∫⁻ z, w z ∂(Measure.pi fun _ ↦ haar G) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * haarDensitySup hG a *
        (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) * volume.real (opClosedBall hG a)) := by
  have htrans := measurePreserving_pi_mul_mul (haar G) u v
  let S : Set G.carrier := {W | ‖mat[W] - 1‖ ≤ r ∧ ‖LogM mat[W]‖ ∈ Set.Icc δ (δ + η)}
  calc
    ∫⁻ z, w z ∂(Measure.pi fun _ ↦ haar G)
        ≤ Fintype.card ι * haar G S := htrans.lintegral_le_of_exists_mem_pi S w hw
    _ ≤ Fintype.card ι * ENNReal.ofReal (haarDensitySup hG a *
          (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) * volume.real (opClosedBall hG a)) :=
        mul_le_mul_of_nonneg_left (haar_setOf_log_mem_shell_le hG hr hδ hη hle ha)
          (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp only [mul_assoc]

end CoreLean.GaugeGroup.LieSpace
