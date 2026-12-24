module

public import CoreLean.WilsonLoop.Core.FieldAverageAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

@[expose] public section

/-!
# The lifts of the fields of `T^{(n+1)}` to the levels

Supplement `S-lem:level-lift` reads the functionals of the levels `j ≤ k` at the configuration
`U_k(e^{iB})` through the lifts `B_j(B) = (1/i) log M^j(e^{ia₀ℋ_k(B)})` of the field `B` of
`T^{(k)}` to the level `j`, bond by bond on `T^{(j)}`, with the background field `ℋ_k(B)` of Core
`thm:background-field` (`U_k(e^{iB}) = (e^{ia₀ℋ_k(B)})^{w_B}`, `eq:moved-minimiser`).  This file
defines the lifts at the levels `j + 1 ≤ n + 1` of the tori of the chain for the step `n + 1`, from
the moved minimiser itself:

`B'_{j+1}(B) = (1/i) log M^{j+1}(U_{n+1}(e^{iB}))`,

and proves that they vanish at `0` and are analytic there (the first assertions of
`S-lem:level-lift`(i)).  The moved minimiser is read as a gauge field,
`ZeroCouplingSetting.chainMinimiserField` (`Core/ZeroCoupling.lean`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelLift P n m j B`: the lift `B'_{j+1}(B)`, a field of
  `T^{(j+1)}` with values in `𝔤`.

## Main statements

* `levelLift_zero`: `B'_{j+1}(0) = 0`.
* `analyticAt_levelLift`: `B'_{j+1}` is analytic at `0`, from the analyticity of the moved
  minimiser (`analyticAt_levelMinimiser`, Core `thm:background-field`(iii)), of the averages
  (`analyticAt_fieldAverage_apply`) and of the logarithm (`analyticAt_logChart_comp`).

## Implementation notes

* **The lift from the moved minimiser.**  The source's `B_j` lifts the minimal configuration
  `e^{ia₀ℋ_k(B)}` of the data `e^{iB}`; the Lean `B'_{j+1}` lifts its transform
  `U_{n+1}(e^{iB}) = (e^{ia₀ℋ_k(B)})^{w_B}` in the axial gauge, because `ℋ_k` (Core
  `thm:background-field`) is not defined in Lean.  The averages are covariant under the gauge
  transformations, `M^j(U^w) = M^j(U)^{w|T^{(j)}}` (Core `lem:average`), so
  `e^{iB'_j(B)} = (e^{iB_j(B)})^{w_B|T^{(j)}}`, and at first order the derivative of `B'_j` at `0`
  differs from that of `B_j` by the gradient of the derivative of `(1/i) log w_B`.  The
  polarisations of the levels vanish on the gradients (`VanishesOnGradients`), and their forms do
  not see them (`polarisationForm_add_bondGradient`), so the reading of the polarisations of
  `S-lem:level-lift`(iv) is the same.
* **Real fields.**  The fields `B` are real, with values in `𝔤`; the statements are real
  analyticity, which the source's holomorphy implies (as in `Core/ZeroCouplingAnalytic.lean`).

## References

* Supplement `S-lem:level-lift`(i), its first assertions.
* Core `thm:background-field`, `eq:moved-minimiser`, `lem:average`,
  `prop:relative-average-order`(i), `lem:logarithm`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- The levels `j + 1 ≤ n + 1` are orders of averages of the torus of the step `n + 1`. -/
theorem succ_le_chainScales_k {n : ℕ} (m : ℕ) (j : Fin (n + 1)) :
    (j : ℕ) + 1 ≤ (P.chainScales n m).k :=
  Nat.succ_le_succ j.is_le

/-- **The lift `B'_{j+1}` of a field of `T^{(n+1)}` to the level `j + 1`** (Supplement
`S-lem:level-lift`, `B_j(B) = (1/i) log M^j(e^{ia₀ℋ_k(B)})`, here from the moved minimiser): on the
torus `𝕋_m` of the chain for the step `n + 1`, `B'_{j+1}(B)(c) = (1/i) log M^{j+1}(U)(c)` at the
bonds `c` of `T^{(j+1)}`, for the gauge field `U = U_{n+1}(e^{iB})` (`chainMinimiserField`), the
average `M^{j+1}` of the order `j + 1` (`fieldAverage`) and the logarithm `logChart` with values in
`𝔤`.  It differs from the source's lift by the transformation `w_B` of `eq:moved-minimiser` (see
the implementation notes of the file). -/
def levelLift (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace :=
  fun c ↦ LieSpace.logChart G.lieInput_of_compactSpace
    (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (P.succ_le_chainScales_k m j)
      (P.chainMinimiserField n m B) c.1 c.2)

theorem levelLift_apply (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1))) :
    P.levelLift n m j B c = LieSpace.logChart G.lieInput_of_compactSpace
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (P.succ_le_chainScales_k m j)
        (P.chainMinimiserField n m B) c.1 c.2) :=
  rfl

/-- **`B'_{j+1}(0) = 0`** (the first assertions of Supplement `S-lem:level-lift`(i)), on every
torus of the chain which admits the step: `U_{n+1}(e^{i0}) = 1` (`chainMinimiserField_zero`),
whose averages are trivial (`fieldAverage_one`). -/
theorem levelLift_zero {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (j : Fin (n + 1)) : P.levelLift n m j 0 = 0 := by
  funext c
  rw [levelLift_apply, P.chainMinimiserField_zero h, fieldAverage_one]
  exact LieSpace.logChart_one _

end ZeroCouplingSetting

/-- **The lifts are analytic at `0`** (the first assertions of Supplement `S-lem:level-lift`(i)),
in the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step
`n + 1`: the moved minimiser `U_{n+1}(e^{iB})` is analytic in `B` at `0` with
`U_{n+1}(e^{i0}) = 1` (`ZeroCouplingSetting.analyticAt_levelMinimiser`, Core
`thm:background-field`(iii)), the averages are analytic along such families
(`analyticAt_fieldAverage_apply`, Core `prop:relative-average-order`(i)), and so is the logarithm
(`LieSpace.analyticAt_logChart_comp`, Core `lem:logarithm`). -/
theorem analyticAt_levelLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j : Fin (n + 1), AnalyticAt ℝ (P.levelLift n m j) 0 := by
  filter_upwards [ZeroCouplingSetting.analyticAt_levelMinimiser] with P hU n m h j
  have h1 := P.chainMinimiserField_zero h
  refine analyticAt_pi_iff.2 fun c ↦ LieSpace.analyticAt_logChart_comp_of_eq_one _ P.isLogRadius
    (analyticAt_fieldAverage_apply _ P.isLogRadius (fun σ w ↦ hU n m h n le_rfl σ w) h1 _ c.1
      c.2) ?_
  simp [h1]

end CoreLean.WilsonLoop
