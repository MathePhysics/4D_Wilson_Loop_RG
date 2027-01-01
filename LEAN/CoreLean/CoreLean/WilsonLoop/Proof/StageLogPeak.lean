module

public import CoreLean.WilsonLoop.Core.StageTests

/-!
# The largest logarithm of a stage, and the sharp coordinate test as a cutoff

In Supplement `sec:two-run-density-operation` (the integration on the excess, before and after
`eq:excess-tests`), the sharp coordinate test `χ'^{(j)}` of a stage (Core,
`def:preparatory-tests`(v)) is compared between two runs through the largest physical logarithm
`‖P_j‖_∞ = max_{b ∈ D*_j} ‖g_j B_j(b)‖`: where the soft deviation test `χ'_j` does not vanish,
`χ'^{(j)} = 1` iff this maximum is `< δ'_j`, and the change of the test between the runs lies in
the shell `δ'_j ≤ ‖P_j‖_∞ ≤ δ'_j + η`, at a maximising bond of `D*_j`.  This file writes the stage
factor `ψ_j = χ'_j χ^{(j)}_cpl χ'^{(j)}` of `eq:stage-factors` as the indicator of the sharp set
`{‖P_j‖_∞ < δ'_j}` times its soft part `χ'_j χ^{(j)}_cpl`, and the stage average `θ̄_j` of
`def:r-operation`(i) as the integral of `𝗀_j χ'_j χ^{(j)}_cpl` over that set.

## Main definitions

* `CoreLean.WilsonLoop.bondsLogNorm`: `max_{b ∈ B} ‖(1/i) log(V(b) W(b)⁻¹)‖` on a finite set `B`
  of bonds (`0` on the empty set), the logarithmic analogue of `bondsDeviation`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageLogPeak`: the largest logarithm
  `max_{b ∈ D*_j} ‖g_j B_j(b)‖` of the stage, set to `0` where `χ'_j = 0`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageSoftFactor`: the soft part `χ'_j χ^{(j)}_cpl` of
  `ψ_j`.

## Main results

* `CoreLean.WilsonLoop.bondsLogNorm_lt_iff`, `.exists_mem_norm_bondLog_eq_bondsLogNorm`,
  `.measurable_bondsLogNorm`: the strict threshold, a maximising bond, measurability.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageCoordinateTest_eq`: `χ'^{(j)}` is the indicator of
  `χ'_j ≠ 0` and `stageLogPeak < δ'_j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageTestFactor_eq_indicator`: `ψ_j` is the indicator of
  `{stageLogPeak < δ'_j}` times `χ'_j χ^{(j)}_cpl`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageGaugeAverage_eq_setIntegral`:
  `θ̄_j` is the integral of `𝗀_j(V^u) χ'_j(V^u) χ^{(j)}_cpl(A'_j)` over
  `{u ∈ 𝒢_j | stageLogPeak(V^u) < δ'_j}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_mem_norm_bondLog_eq_stageLogPeak`: at a positive
  level `r ≤ stageLogPeak`, `χ'_j ≠ 0` and a bond of `D*_j` attains the maximum, which is what
  licenses the chart at the marked stage.
* `CoreLean.WilsonLoop.Label.IsSmallOld.measurable_stageLogPeak` and the three functions of the
  integrand on the orbit of `𝒢_j` (`measurable_stageLogPeak_stageGaugeTransform`,
  `.measurable_stageSoftFactor_stageGaugeTransform`,
  `CoreLean.WilsonLoop.Label.measurable_stageGaugeFixing_stageGaugeTransform`).

## Implementation notes

* **The physical variable.**  The peak is read in the variable `g_j B_j(b)` of `bondLog`, as the
  test `χ'^{(j)}` is (`stageCoordinateTest`), without dividing by `g_j`.
* **The sharp boundary.**  The threshold is strict, as in `def:preparatory-tests`(v); no continuity
  of the boundary is used, and an atom at a lower level `r` of a shell is kept
  (`exists_mem_norm_bondLog_eq_stageLogPeak` assumes `r ≤ stageLogPeak`).

## References

* Supplement, `sec:two-run-density-operation`, `eq:excess-tests`.
* Core, `def:preparatory-tests`, `eq:stage-factors`, `def:r-operation`(i).
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The largest logarithm on a set of bonds -/

/-- **The largest logarithm of the deviation of a field `V` from a field `W` on a set `B` of
bonds**: `max_{b ∈ B} ‖(1/i) log(V(b) W(b)⁻¹)‖` (`bondLog`), and `0` on the empty set (Core,
`def:preparatory-tests`(v): `max_{b ∈ D*_j} g_j‖B_j(b)‖`; Supplement,
`sec:two-run-density-operation`: `‖P_j‖_∞`). -/
def bondsLogNorm {m : ℕ} (B : Finset (Fin 4 × Site m)) (V W : GField G m) : ℝ≥0 :=
  B.sup fun b ↦ ‖bondLog V W b‖₊

section BondsLogNorm

omit [CompactSpace G.carrier]

variable {m : ℕ} {B : Finset (Fin 4 × Site m)} {V W : GField G m}

/-- The logarithm at a bond of `B` is at most the largest logarithm on `B`. -/
theorem norm_bondLog_le_bondsLogNorm {b : Fin 4 × Site m} (hb : b ∈ B) :
    ‖bondLog V W b‖ ≤ bondsLogNorm B V W :=
  NNReal.coe_le_coe.2 (Finset.le_sup (f := fun b ↦ ‖bondLog V W b‖₊) hb)

/-- **The strict threshold**: for `t > 0`, the largest logarithm on `B` is `< t` iff the
logarithm at every bond of `B` is. -/
theorem bondsLogNorm_lt_iff {t : ℝ} (ht : 0 < t) :
    (bondsLogNorm B V W : ℝ) < t ↔ ∀ b ∈ B, ‖bondLog V W b‖ < t := by
  lift t to ℝ≥0 using ht.le
  simp only [NNReal.coe_lt_coe, bondsLogNorm, ← coe_nnNorm]
  exact Finset.sup_lt_iff (NNReal.coe_pos.1 ht)

/-- **A maximising bond**: on a nonempty set of bonds the largest logarithm is attained. -/
theorem exists_mem_norm_bondLog_eq_bondsLogNorm (hB : B.Nonempty) :
    ∃ b ∈ B, ‖bondLog V W b‖ = bondsLogNorm B V W := by
  obtain ⟨b, hb, h⟩ := Finset.exists_mem_eq_sup B hB fun b ↦ ‖bondLog V W b‖₊
  exact ⟨b, hb, by rw [bondsLogNorm, h, coe_nnNorm]⟩

@[simp]
theorem bondsLogNorm_empty : bondsLogNorm ∅ V W = 0 :=
  Finset.sup_empty

@[simp]
theorem bondsLogNorm_self : bondsLogNorm B V V = 0 := by
  simp [bondsLogNorm]

/-- **The largest logarithm is a Borel function of the two fields** (`measurable_bondLog`). -/
theorem measurable_bondsLogNorm {α : Type*} [MeasurableSpace α] [NeZero m]
    {V W : α → GField G m} (hV : Measurable V) (hW : Measurable W) (B : Finset (Fin 4 × Site m)) :
    Measurable fun x ↦ bondsLogNorm B (V x) (W x) :=
  Finset.measurable_sup_apply fun b _ ↦ (hV.bondLog hW b).nnNorm

end BondsLogNorm

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The orbit of `𝒢_j` -/

omit [CompactSpace G.carrier] in
/-- The orbit `u ↦ W^u` of a datum under `𝒢_j` is a Borel function of `u`
(`measurable_stageGaugeTransform`). -/
theorem measurable_stageGaugeTransform_apply {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (j : ℕ) (hj : j < n) (W : Data G C.toScales) :
    Measurable fun u : ℓ.stageGaugeSites P X j hj → G.carrier ↦
      ℓ.stageGaugeTransform P X j hj u W := by
  -- elaborated without the expected type: unifying with it unfolds the action
  have h := (measurable_stageGaugeTransform (ℓ := ℓ) (P := P) (X := X) (G := G) j hj).comp
    (measurable_id.prodMk (measurable_const (a := W)))
  exact h

/-- `𝗀_j(W^u)` is a Borel function of `u ∈ 𝒢_j`. -/
theorem measurable_stageGaugeFixing_stageGaugeTransform {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (𝔫 : StageNumbers C G) (j : ℕ) (hj : j < n)
    (W : Data G C.toScales) :
    Measurable fun u : ℓ.stageGaugeSites P X j hj → G.carrier ↦
      ℓ.stageGaugeFixing P X 𝔫 j hj (ℓ.stageGaugeTransform P X j hj u W) :=
  (measurable_stageGaugeFixing j hj).comp (measurable_stageGaugeTransform_apply j hj W)

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-! ### The largest logarithm of a stage -/

open Classical in
/-- **The largest logarithm `max_{b ∈ D*_j} ‖g_j B_j(b)‖` of the stage** (Core,
`def:preparatory-tests`(v); Supplement, `sec:two-run-density-operation`: `‖P_j‖_∞`), at the data
`W = V^{(m)}`: the largest logarithm `bondsLogNorm` of `V^{(m)}_j` from the reference field
`V^{(j)}_X` on `D*_j`, where `χ'_j ≠ 0`, and `0` where `χ'_j = 0` (where the coordinates are not
read). -/
def stageLogPeak (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) : ℝ :=
  if hX.stageDeviationTest hL 𝔫 m hm W = 0 then 0 else
    bondsLogNorm (ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
      (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W)

variable {hX hL 𝔫} {m : ℕ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales}

theorem stageLogPeak_of_eq_zero (h : hX.stageDeviationTest hL 𝔫 m hm W = 0) :
    hX.stageLogPeak hL 𝔫 m hm W = 0 := by
  simp [stageLogPeak, h]

theorem stageLogPeak_of_ne_zero (h : hX.stageDeviationTest hL 𝔫 m hm W ≠ 0) :
    hX.stageLogPeak hL 𝔫 m hm W =
      bondsLogNorm (ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
        (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) := by
  simp [stageLogPeak, h]

theorem stageLogPeak_nonneg : 0 ≤ hX.stageLogPeak hL 𝔫 m hm W := by
  unfold stageLogPeak
  split_ifs <;> positivity

/-- Where `χ'_j ≠ 0`, the logarithm at each bond of `D*_j` is at most the largest one. -/
theorem norm_bondLog_le_stageLogPeak (h : hX.stageDeviationTest hL 𝔫 m hm W ≠ 0)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    ‖bondLog (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b‖ ≤
      hX.stageLogPeak hL 𝔫 m hm W := by
  rw [stageLogPeak_of_ne_zero h]
  exact norm_bondLog_le_bondsLogNorm hb

/-- **The sharp threshold** (Core, `def:preparatory-tests`(v)): where `χ'_j ≠ 0`, the largest
logarithm is `< δ'_j` iff `g_j‖B_j(b)‖ < δ'_j` for all `b ∈ D*_j`. -/
theorem stageLogPeak_lt_iff (h : hX.stageDeviationTest hL 𝔫 m hm W ≠ 0) :
    hX.stageLogPeak hL 𝔫 m hm W < P.δ' (P.oldOrder n + m) ↔
      ∀ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm,
        ‖bondLog (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b‖ <
          P.δ' (P.oldOrder n + m) := by
  rw [stageLogPeak_of_ne_zero h]
  exact bondsLogNorm_lt_iff (P.δ'_pos _)

/-- **A maximising bond at a positive level** (Supplement, `sec:two-run-density-operation`, the
shells `δ'_j ≤ ‖P_j‖_∞ ≤ δ'_j + η`): if `0 < r ≤ stageLogPeak`, then `χ'_j ≠ 0` and the largest
logarithm is attained at a bond of `D*_j`. -/
theorem exists_mem_norm_bondLog_eq_stageLogPeak {r : ℝ} (hr : 0 < r)
    (hrW : r ≤ hX.stageLogPeak hL 𝔫 m hm W) :
    hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 ∧
      ∃ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm,
        ‖bondLog (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b‖ =
          hX.stageLogPeak hL 𝔫 m hm W := by
  have h : hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 := fun h ↦ by
    rw [stageLogPeak_of_eq_zero h] at hrW
    exact hrW.not_gt hr
  refine ⟨h, ?_⟩
  rw [stageLogPeak_of_ne_zero h] at hrW ⊢
  refine exists_mem_norm_bondLog_eq_bondsLogNorm (Finset.nonempty_iff_ne_empty.2 fun hB ↦ ?_)
  rw [hB, bondsLogNorm_empty, NNReal.coe_zero] at hrW
  exact hrW.not_gt hr

/-! ### The sharp test as a cutoff -/

open Classical in
/-- **`χ'^{(j)}` is the indicator of `χ'_j ≠ 0` and of `max_{b ∈ D*_j} g_j‖B_j(b)‖ < δ'_j`**
(Core, `def:preparatory-tests`(v)). -/
theorem stageCoordinateTest_eq :
    hX.stageCoordinateTest hL 𝔫 m hm W =
      if hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 ∧
          hX.stageLogPeak hL 𝔫 m hm W < P.δ' (P.oldOrder n + m) then 1 else 0 := by
  rw [stageCoordinateTest]
  exact if_congr (and_congr_right stageLogPeak_lt_iff).symm rfl rfl

variable (hX hL 𝔫 m hm) in
/-- **The soft part `χ'_j χ^{(j)}_cpl` of the stage factor** (Core, `eq:stage-factors`): the factor
`ψ_j` without its sharp test `χ'^{(j)}`. -/
def stageSoftFactor (W : Data G C.toScales) (A : Form1 N (C.cellNum (P.oldOrder n + m))) : ℝ :=
  hX.stageDeviationTest hL 𝔫 m hm W * ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm A

/-- **`ψ_j` is the indicator of the sharp set `{max_{b ∈ D*_j} g_j‖B_j(b)‖ < δ'_j}` times its soft
part `χ'_j χ^{(j)}_cpl`** (Core, `eq:stage-factors`, `def:preparatory-tests`(v)). -/
theorem stageTestFactor_eq_indicator (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    hX.stageTestFactor hL 𝔫 m hm W A =
      {Y | hX.stageLogPeak hL 𝔫 m hm Y < P.δ' (P.oldOrder n + m)}.indicator
        (hX.stageSoftFactor hL 𝔫 m hm · A) W := by
  classical
  by_cases h : hX.stageDeviationTest hL 𝔫 m hm W = 0
  · simp [stageTestFactor, stageSoftFactor, Set.indicator_apply, h]
  · simp only [stageTestFactor, stageCoordinateTest_eq, Set.indicator_apply, Set.mem_ofPred_eq,
      ne_eq, h, not_false_eq_true, true_and, stageSoftFactor]
    split_ifs <;> simp

/-! ### Measurability -/

variable (hX hL 𝔫 m hm)

/-- **The largest logarithm of the stage is a Borel function of the data `V^{(m)}`.** -/
theorem measurable_stageLogPeak : Measurable (hX.stageLogPeak hL 𝔫 m hm) := by
  classical
  refine Measurable.ite ((hX.measurable_stageDeviationTest hL 𝔫 m hm)
    (measurableSet_singleton 0)) measurable_const ?_
  exact measurable_coe_nnreal_real.comp (measurable_bondsLogNorm
    (m := C.cellNum (P.oldOrder n + m)) (measurable_pi_apply (P.oldOrder n + m))
    (hX.measurable_stageReferenceField hL 𝔫 m hm) _)

/-- The largest logarithm `stageLogPeak(W^u)` is a Borel function of `u ∈ 𝒢_j`. -/
theorem measurable_stageLogPeak_stageGaugeTransform (W : Data G C.toScales) :
    Measurable fun u : ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm →
        G.carrier ↦
      hX.stageLogPeak hL 𝔫 m hm
        (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W) :=
  (hX.measurable_stageLogPeak hL 𝔫 m hm).comp (measurable_stageGaugeTransform_apply _ hm W)

/-- The soft part `χ'_j(W^u) χ^{(j)}_cpl(A'_j)` is a Borel function of `u ∈ 𝒢_j`. -/
theorem measurable_stageSoftFactor_stageGaugeTransform (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Measurable fun u : ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm →
        G.carrier ↦
      hX.stageSoftFactor hL 𝔫 m hm
        (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W) A :=
  ((hX.measurable_stageDeviationTest hL 𝔫 m hm).comp
    (measurable_stageGaugeTransform_apply _ hm W)).mul_const _

/-! ### The stage average over the sharp set -/

/-- **The stage average over the sharp set** (Core, `def:r-operation`(i), `eq:stage-factors`;
Supplement, `sec:two-run-density-operation`): `θ̄_j` is the integral of
`𝗀_j(W^u) χ'_j(W^u) χ^{(j)}_cpl(A'_j)` over the set of `u ∈ 𝒢_j` where
`max_{b ∈ D*_j} g_j‖B_j(b)‖ < δ'_j` at `W^u`. -/
theorem stageGaugeAverage_eq_setIntegral (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    hX.stageGaugeAverage hL 𝔫 m hm W A =
      ∫ u in {u | hX.stageLogPeak hL 𝔫 m hm
          (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W) <
            P.δ' (P.oldOrder n + m)},
        ℓ.stageGaugeFixing P.toOperationParams X 𝔫 (P.oldOrder n + m) hm
            (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W) *
          hX.stageSoftFactor hL 𝔫 m hm
            (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W) A
        ∂(Measure.pi fun _ ↦ haar G) := by
  rw [← integral_indicator (measurableSet_lt
    (hX.measurable_stageLogPeak_stageGaugeTransform hL 𝔫 m hm W) measurable_const)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [stageWeight, stageTestFactor_eq_indicator, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
