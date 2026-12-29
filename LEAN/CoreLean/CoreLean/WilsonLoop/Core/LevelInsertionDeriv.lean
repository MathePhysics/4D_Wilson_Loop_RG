module

public import CoreLean.WilsonLoop.Core.RegularGaugeParameterOne
public import CoreLean.WilsonLoop.Core.StepOperatorsWithAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.InnerApply

/-!
# The derivatives of the step operator of a level in the current

The step operator `Γ^{(j)}(1, c)` (Supplement `S-prop:current-terms`(b)) is analytic in the current
`c` near `0`, on all the star bonds, and its two derivatives at `0` are the insertions of
`Core/LevelInsertion.lean`.  They are computed for the operator `Γ̃^{(j)}(1, c)` built with the
regular gauge parameter `φ̃`, which is the same (`levelRegularGamma_eq_levelStepGamma`).

## Main statements

* `ZeroCouplingSetting.inner_levelStarFormOperator`: the matrix elements of `Cᵀ M_β C`.
* `ZeroCouplingSetting.analyticAt_levelRegularGamma`,
  `ZeroCouplingSetting.fderiv_levelRegularGamma`,
  `ZeroCouplingSetting.fderiv_fderiv_levelRegularGamma`: `Γ̃^{(j)}(1, c)` is analytic, and its two
  derivatives are the insertions.
* `ZeroCouplingSetting.analyticAt_levelStepGamma_one`,
  `ZeroCouplingSetting.fderiv_levelStepGamma_one`,
  `ZeroCouplingSetting.fderiv_fderiv_levelStepGamma_one`: the same for `Γ^{(j)}(1, c)`.
* `ZeroCouplingSetting.fderiv_inner_levelStepGamma_one`,
  `ZeroCouplingSetting.fderiv_fderiv_inner_levelStepGamma_one`: its matrix elements.

## Implementation notes

The insertions are defined on all fields, so that their products with the inverse of
`Γ^{(j)}(1, 0)` need no projection to the blocks.

At `U = 1` the gauge parameters `φ` and `φ̃` are equal on the torus, so that the insertions are
those of `Γ^{(j)}(1, c)` on all fields, not only on the blocks `𝒪 ≠ ℤp`.  They are written with `φ̃`
because `φ` jumps in the configuration `U`, on the constant modes: with `φ` the family in `(U, c)`
is regular only on the blocks `𝒪 ≠ ℤp`, and the insertions with `φ̃` serve this family and `U ≠ 1`
too.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(c), (d), `S-eq:theta-trace`.
-/

@[expose] public section

open Filter Representation
open LinearMap (BilinForm)
open scoped Topology InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)

/-! ### The matrix elements of the insertions -/

/-- The matrix elements of the operator of a form at `U = 1`. -/
theorem inner_levelStarFormOperator
    (β : BilinForm ℂ (Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))))
    (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace) :
    ⟪P.levelStarFormOperator n m j hj β x, y⟫ =
      (β ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ x.ofLp))
        ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ y.ofLp))).re := by
  exact UnitFormData.inner_starFormOperator (d := P.levelUnitData n m j hj 1)
    (P.isRealUnitAverage_levelUnitData_one n m j hj) β x y

/-- At `U = 1` and the current `0` the compressed operators built with the regular gauge parameter
are invertible. -/
private theorem regInvertible_one : (P.levelUnitData n m j hj 1).pair.RegInvertible
    G.lieInput_of_compactSpace 0 :=
  (eventually_regInvertible_levelUnitData (E := ℝ) (p₀ := 0) (U := fun _ ↦ 1) (c := fun _ ↦ 0) hj
    (fun _ _ ↦ analyticAt_const) rfl analyticAt_const rfl).self_of_nhds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (κ : X →L[ℝ] P.LevelCurrents n m j hj)
  (x y : PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦ LieSpace G.lieInput_of_compactSpace)

variable [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
/-- The form of the step at the current `κ c`, with its argument in terms of
`levelCurrentForm ∘ₗ κ`, as in the general statements on the derivatives in the current. -/
private theorem levelRegularForm_comp (c : X) : P.levelRegularForm n m j hj (κ c) =
    unitFormWith (P.levelUnitData n m j hj 1)
      (PairConcrete.blockOperatorOf G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1).S
        (P.levelUnitData n m j hj 1).pair
        ((P.levelUnitData n m j hj 1).pair.stepG1With G.lieInput_of_compactSpace
          ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
          ((P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) c)))
      ((P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
        (P.levelUnitData n m j hj 1).J)
      ((P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) c) :=
  rfl

omit [FiniteDimensional ℝ X] in
/-- The part linear in the current, as in `levelRegularForm_comp`. -/
private theorem levelVertexForm_comp (c : X) : P.levelVertexForm n m j hj (κ c) =
    stepVertexForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
      ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
      ((P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
        (P.levelUnitData n m j hj 1).J)
      ((P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) c) :=
  rfl

omit [FiniteDimensional ℝ X] in
/-- The two insertions of the current, as in `levelRegularForm_comp`. -/
private theorem levelVertexForm₂_comp (c c' : X) : P.levelVertexForm₂ n m j hj (κ c) (κ c') =
    stepVertexForm₂ G.lieInput_of_compactSpace (P.levelUnitData n m j hj 1)
      ((P.levelUnitData n m j hj 1).pair.gaugeParameterReg G.lieInput_of_compactSpace)
      ((P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) c)
      ((P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) c') :=
  rfl

private theorem analyticAt_levelRegularForm
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    AnalyticAt ℝ (fun c ↦ P.levelRegularForm n m j hj (κ c) B B') 0 := by
  have h := analyticAt_unitFormWith_stepG1With_current (d := P.levelUnitData n m j hj 1)
    (H₁ := (P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J)
    (regInvertible_one hj).isUnit_stepG1InvWith
    (regInvertible_one hj).isUnit_qseq_stepG1With_qseqStar
    (P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) B B'
  simpa only [levelRegularForm_comp] using h

/-- The first derivative in the current of the matrix elements of the step operator. -/
private theorem fderiv_levelRegularForm (u : X)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    fderiv ℝ (fun c ↦ P.levelRegularForm n m j hj (κ c) B B') 0 u =
      P.levelVertexForm n m j hj (κ u) B B' := by
  have h := fderiv_unitFormWith_stepG1With_current (d := P.levelUnitData n m j hj 1)
    (H₁ := (P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J) (P.innerLandauInvertible_levelUnitData_one n m j hj)
    (regInvertible_one hj).isUnit_stepG1InvWith
    (regInvertible_one hj).isUnit_qseq_stepG1With_qseqStar
    (P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) B B' u
  simpa only [levelRegularForm_comp, levelVertexForm_comp] using h

private theorem fderiv_fderiv_levelRegularForm (u v : X)
    (B B' : Form1 N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) :
    fderiv ℝ (fderiv ℝ fun c ↦ P.levelRegularForm n m j hj (κ c) B B') 0 u v =
      -P.levelVertexForm₂ n m j hj (κ u) (κ v) B B' -
        P.levelVertexForm₂ n m j hj (κ v) (κ u) B B' := by
  have h := fderiv_fderiv_unitFormWith_stepG1With_current (d := P.levelUnitData n m j hj 1)
    (H₁ := (P.levelUnitData n m j hj 1).pair.stepH1 G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj 1).J) (P.innerLandauInvertible_levelUnitData_one n m j hj)
    (regInvertible_one hj).isUnit_stepG1InvWith
    (regInvertible_one hj).isUnit_qseq_stepG1With_qseqStar
    (P.levelCurrentForm n m j hj ∘ₗ (κ : X →ₗ[ℝ] P.LevelCurrents n m j hj)) B B' u v
  simpa only [levelRegularForm_comp, levelVertexForm₂_comp] using h

omit [FiniteDimensional ℝ X] in
/-- The derivatives of the real part of an analytic function. -/
private theorem fderiv_re {f : X → ℂ} (hf : AnalyticAt ℝ f 0) (u v : X) :
    fderiv ℝ (fun x ↦ (f x).re) 0 u = (fderiv ℝ f 0 u).re ∧
      fderiv ℝ (fderiv ℝ fun x ↦ (f x).re) 0 u v = (fderiv ℝ (fderiv ℝ f) 0 u v).re := by
  exact ⟨Complex.reCLM.fderiv_comp_left_apply hf.differentiableAt u,
    Complex.reCLM.fderiv_fderiv_comp_left_apply hf.contDiffAt u v⟩

/-- **`Γ̃^{(j)}(1, c)` is analytic in the current at `0`**, along any linear family of currents
(Supplement `S-prop:current-terms`(b)). -/
theorem analyticAt_levelRegularGamma :
    AnalyticAt ℝ (fun c ↦ LinearMap.toContinuousLinearMap
      (P.levelRegularGamma n m j hj (κ c))) 0 := by
  refine analyticAt_toContinuousLinearMap_iff_inner.2 fun v w ↦ ?_
  refine ((Complex.reCLM.analyticAt _).comp (analyticAt_levelRegularForm hj κ
    ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ v.ofLp))
    ((P.levelUnitData n m j hj 1).proj (lieForm G.lieInput_of_compactSpace _ w.ofLp)))).congr
    (.of_forall fun c ↦ ?_)
  exact ((real_inner_comm _ _).trans (inner_levelStarFormOperator hj _ v w)).symm

/-- **The derivative of `Γ̃^{(j)}(1, c)` in the current is the insertion of the current**
(Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`). -/
theorem fderiv_levelRegularGamma (c : X) :
    fderiv ℝ (fun c ↦ LinearMap.toContinuousLinearMap (P.levelRegularGamma n m j hj (κ c))) 0 c =
      LinearMap.toContinuousLinearMap (P.levelInsertion n m j hj (κ c)) := by
  refine fderiv_eq_of_inner (analyticAt_levelRegularGamma hj κ).differentiableAt fun v w ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', levelRegularGamma, levelInsertion,
    inner_levelStarFormOperator]
  rw [(fderiv_re (analyticAt_levelRegularForm hj κ _ _) c c).1, fderiv_levelRegularForm]

/-- **The second derivative of `Γ̃^{(j)}(1, c)` in the current** is minus the sum of the two orders
of the two insertions (Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`). -/
theorem fderiv_fderiv_levelRegularGamma (c c' : X) :
    fderiv ℝ (fderiv ℝ fun c ↦ LinearMap.toContinuousLinearMap
        (P.levelRegularGamma n m j hj (κ c))) 0 c c' =
      LinearMap.toContinuousLinearMap (-(P.levelInsertion₂ n m j hj (κ c) (κ c') +
        P.levelInsertion₂ n m j hj (κ c') (κ c))) := by
  refine fderiv_fderiv_eq_of_inner (analyticAt_levelRegularGamma hj κ).contDiffAt fun v w ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', levelRegularGamma, levelInsertion₂,
    LinearMap.neg_apply, LinearMap.add_apply, inner_neg_left, inner_add_left,
    inner_levelStarFormOperator]
  rw [(fderiv_re (analyticAt_levelRegularForm hj κ _ _) c c').2, fderiv_fderiv_levelRegularForm,
    Complex.sub_re, Complex.neg_re, neg_add']

/-! ### The derivatives of the step operator -/

/-- **`Γ^{(j)}(1, c)` is analytic in the current at `0`**, on all the star bonds and along any
linear family of currents (Supplement `S-prop:current-terms`(b)). -/
theorem analyticAt_levelStepGamma_one :
    AnalyticAt ℝ (fun c ↦ LinearMap.toContinuousLinearMap
      (P.levelStepGamma n m j hj 1 (κ c))) 0 := by
  simpa only [levelRegularGamma_eq_levelStepGamma] using analyticAt_levelRegularGamma hj κ

/-- **The derivative of `Γ^{(j)}(1, c)` in the current is the insertion of the current**
(Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`). -/
theorem fderiv_levelStepGamma_one (c : X) :
    fderiv ℝ (fun c ↦ LinearMap.toContinuousLinearMap (P.levelStepGamma n m j hj 1 (κ c))) 0 c =
      LinearMap.toContinuousLinearMap (P.levelInsertion n m j hj (κ c)) := by
  simpa only [levelRegularGamma_eq_levelStepGamma] using fderiv_levelRegularGamma hj κ c

/-- **The second derivative of `Γ^{(j)}(1, c)` in the current** is minus the sum of the two orders
of the two insertions (Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`). -/
theorem fderiv_fderiv_levelStepGamma_one (c c' : X) :
    fderiv ℝ (fderiv ℝ fun c ↦ LinearMap.toContinuousLinearMap
        (P.levelStepGamma n m j hj 1 (κ c))) 0 c c' =
      LinearMap.toContinuousLinearMap (-(P.levelInsertion₂ n m j hj (κ c) (κ c') +
        P.levelInsertion₂ n m j hj (κ c') (κ c))) := by
  simpa only [levelRegularGamma_eq_levelStepGamma] using fderiv_fderiv_levelRegularGamma hj κ c c'

/-- The derivative in the current of the matrix elements of the step operator at `U = 1`
(`fderiv_levelStepGamma_one`). -/
theorem fderiv_inner_levelStepGamma_one (c : X) :
    fderiv ℝ (fun c ↦ ⟪P.levelStepGamma n m j hj 1 (κ c) x, y⟫) 0 c =
      ⟪P.levelInsertion n m j hj (κ c) x, y⟫ := by
  have h := fderiv_inner_clm_apply (analyticAt_levelStepGamma_one hj κ).differentiableAt x y c
  rwa [fderiv_levelStepGamma_one] at h

/-- The second derivative in the current of the matrix elements of the step operator at `U = 1`
(`fderiv_fderiv_levelStepGamma_one`). -/
theorem fderiv_fderiv_inner_levelStepGamma_one (c c' : X) :
    fderiv ℝ (fderiv ℝ fun c ↦ ⟪P.levelStepGamma n m j hj 1 (κ c) x, y⟫) 0 c c' =
      ⟪(-(P.levelInsertion₂ n m j hj (κ c) (κ c') +
        P.levelInsertion₂ n m j hj (κ c') (κ c))) x, y⟫ := by
  have h := fderiv_fderiv_inner_clm_apply (analyticAt_levelStepGamma_one hj κ).contDiffAt x y c c'
  rwa [fderiv_fderiv_levelStepGamma_one] at h

end ZeroCouplingSetting

end CoreLean.WilsonLoop
