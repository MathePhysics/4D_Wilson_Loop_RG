module

public import CoreLean.WilsonLoop.Core.BareMapFamilyLinear
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.ReFormL2OperatorLinear
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# The operators of the forms of a step at the fine configurations

Core `def:unit-form`(ii), `eq:unit-form`, `eq:unit-gauge-fixing`; Supplement `S-sec:symbols`
("Symbols"): for every family `β` of bilinear forms of the data of the unit lattice (the form `Δ`
of the unit lattice, the sum `β` of its terms, or one of the three terms of `eq:unit-form`), the
operator `M_β(V)` of the real part of `β` of the data of the step `j + 1` at a fine configuration
`V` on the `𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`ZeroCouplingSetting.levelReFormOperatorAt`).
It is real linear in `β`, and the operator of the transposed forms is the transpose
(`reFormL2Operator_add`, `reFormL2Operator_flip`), so that

`M_Δ = ½ (M_β + M_βᵀ)`, `M_β = M_block - 2 M_current + M_gauge`

(`levelReFormOperatorAt_unitForm`, `levelReFormOperatorAt_unitFormSum`).  At the trivial
configuration the current of the data vanishes (`current_one`), and with it the operator of the
second term (`levelReFormOperatorAt_unitFormCurrent_one`).

## Main definitions

* `UnitFormData.FormFamily`: the families of forms of the data of the unit lattices.
* `ZeroCouplingSetting.levelUnitDataAt`: the data of the step at a fine configuration.
* `ZeroCouplingSetting.levelReFormOperatorAt`: the operator `M_β` of the real part of a family `β`
  of forms of the data, at the fine configurations.
* `ZeroCouplingSetting.levelFormOperatorAt`: the operator `M_Δ` of `Re Δ^{(j)}`.

## Main statements

* `ZeroCouplingSetting.levelReFormOperatorAt_add`, `_sub`, `_ofReal_smul`, `_flip`: `β ↦ M_β` is
  real linear and carries the transposes to the transposes.
* `ZeroCouplingSetting.levelReFormOperatorAt_unitForm`,
  `ZeroCouplingSetting.levelReFormOperatorAt_unitFormSum`: the two instances above.
* `analyticAt_reFormL2Operator`: the operators of the real parts of an analytic family of forms
  are analytic.
* `ZeroCouplingSetting.analyticAt_bareMapFamily_levelReFormOperatorAt`: the bare operators of a
  form analytic along the configurations `e^{iz}` are analytic at `0`.
* `UnitFormData.unitFormCurrent_eq_zero_of_J_eq_zero`,
  `ZeroCouplingSetting.levelReFormOperatorAt_unitFormCurrent_one`: the second term vanishes at the
  current `0`, so `M_current(1) = 0`.

## References

* Core `def:unit-form`(ii), `eq:unit-form`, `eq:unit-gauge-fixing`; Supplement `S-sec:symbols`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

namespace UnitFormData

variable (N) in
/-- **A family of forms of the data of the unit lattices**: for every data `d` of a unit lattice of
side `L m`, a complex bilinear form on the `1`-forms of the lattice; the form `Δ` of the unit
lattice (`unitForm`), the sum `β` of its terms (`unitFormSum`), and each of the three terms
(`unitFormBlock`, `unitFormCurrent`, `unitFormGauge`). -/
abbrev FormFamily : Type :=
  ∀ {L m : ℕ} [NeZero (L * m)], UnitFormData N L m → LinearMap.BilinForm ℂ (Form1 N (L * m))

/-! ### The second term at the current `0` -/

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  {d : UnitFormData N L m}

/-- **At the current `0` the second term of the form vanishes** (Core `eq:unit-form`): it pairs
`H₁ h C̃^{(2)}(B, B')` with the current `𝐉` of the data. -/
theorem unitFormCurrent_eq_zero_of_J_eq_zero (h : d.J = 0) : unitFormCurrent hG d = 0 := by
  ext B B'
  simp [unitFormCurrent_apply, h]

end UnitFormData

/-! ### The operators of analytic families of forms -/

section Analytic

open scoped RealInnerProductSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- **The operators of the real parts of an analytic family of forms are analytic**: the matrix
elements of `M_{β_t}` are the real parts `Re β_t(f, f')` of the values of the forms
(`inner_reFormL2Operator_apply`, `analyticAt_toContinuousLinearMap_iff_inner`). -/
theorem analyticAt_reFormL2Operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : E → LinearMap.BilinForm ℂ (Form1 N n)} {t₀ : E}
    (hβ : ∀ X X', AnalyticAt ℝ (fun t ↦ β t X X') t₀) :
    AnalyticAt ℝ (fun t ↦ LinearMap.toContinuousLinearMap (reFormL2Operator hG (β t))) t₀ := by
  refine analyticAt_toContinuousLinearMap_iff_inner.2 fun f f' ↦ ?_
  simp only [real_inner_comm _ f', inner_reFormL2Operator_apply]
  exact (Complex.reCLM.analyticAt _).comp (hβ _ _)

end Analytic

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-! ### The data of a step at the fine configurations -/

/-- **The data of the step `j + 1` at a fine configuration `V`**, read on the lattice `T^{(0)}`
of the tower: the data of the step (`levelUnitData`) at `V` read on the fine lattice of the torus
(`levelUnitDataAt_towerConfig`). -/
def levelUnitDataAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    UnitFormData N (P.chainScales n m).L ((P.chainScales n m).cellNum (j + 1)) :=
  P.levelUnitData n m j hj (V.cast (P.chainScales n m).size_eq_nn.symm)

theorem levelUnitDataAt_eq (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    P.levelUnitDataAt n m j hj V =
      P.levelUnitData n m j hj (V.cast (P.chainScales n m).size_eq_nn.symm) :=
  rfl

/-- The data at a configuration of the fine lattice of the chain read on `T^{(0)}` are the data of
the step at it. -/
@[simp]
theorem levelUnitDataAt_towerConfig (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    P.levelUnitDataAt n m j hj (P.towerConfig n m U) = P.levelUnitData n m j hj U := by
  rw [levelUnitDataAt, towerConfig, Config.cast_cast, Config.cast_rfl]

/-- **The current of the data at the trivial configuration vanishes** (`current_one`). -/
theorem J_levelUnitDataAt_one (n m j : ℕ) (hj : j ≤ n) : (P.levelUnitDataAt n m j hj 1).J = 0 := by
  rw [levelUnitDataAt, Config.cast_one]
  refine (DomainSeq.stepData_J _ _ _ _ _ _).trans ?_
  rw [current_one]
  exact (Form1.castₗ _).map_zero

/-! ### The operators of the forms -/

/-- **The operator `M_β` of a family `β` of forms of the data of the steps at a fine configuration
`V`** (Core `def:unit-form`(ii)): the operator of the real part of the form `β` of the data of the
step `j + 1` at `V` (`levelUnitDataAt`) on the `𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}`
(`reFormL2Operator`).  For `β` the form `Δ` of the unit lattice it is the operator `M_Δ` of
`Re Δ^{(j)}` (`levelFormOperatorAt`); for the sum of the terms of `eq:unit-form` and for each
term it is the operator of that term. -/
irreducible_def levelReFormOperatorAt (β : UnitFormData.FormFamily N) (n m j : ℕ) (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelFineSize n m j))) :=
  reFormL2Operator G.lieInput_of_compactSpace (β (P.levelUnitDataAt n m j hj V))

/-- **The operator `M_Δ` of the step `j + 1` at a fine configuration `V`**: the operator of the
real part `Re Δ^{(j)}` of the form of the unit lattice of the data of the step at `V` on the
`𝔤`-valued `ℓ²` `1`-forms of `T^{(j)}` (`levelReFormOperatorAt` at `unitForm`). -/
abbrev levelFormOperatorAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelFineSize n m j))) :=
  P.levelReFormOperatorAt (unitForm G.lieInput_of_compactSpace) n m j hj V

variable {β β' : UnitFormData.FormFamily N}

/-- The operator depends on the forms only. -/
theorem levelReFormOperatorAt_congr
    (hβ : ∀ {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m), β d = β' d) (n m j : ℕ)
    (hj : j ≤ n) : P.levelReFormOperatorAt β n m j hj = P.levelReFormOperatorAt β' n m j hj := by
  funext V
  simp only [levelReFormOperatorAt_def, hβ]

variable (n m j : ℕ) (hj : j ≤ n)

/-- **`M_{β + β'} = M_β + M_{β'}`** (`reFormL2Operator_add`). -/
theorem levelReFormOperatorAt_add :
    P.levelReFormOperatorAt (fun d ↦ β d + β' d) n m j hj =
      P.levelReFormOperatorAt β n m j hj + P.levelReFormOperatorAt β' n m j hj := by
  funext V
  simp only [levelReFormOperatorAt_def, Pi.add_apply, reFormL2Operator_add]

/-- **`M_{β - β'} = M_β - M_{β'}`** (`reFormL2Operator_sub`). -/
theorem levelReFormOperatorAt_sub :
    P.levelReFormOperatorAt (fun d ↦ β d - β' d) n m j hj =
      P.levelReFormOperatorAt β n m j hj - P.levelReFormOperatorAt β' n m j hj := by
  funext V
  simp only [levelReFormOperatorAt_def, Pi.sub_apply, reFormL2Operator_sub]

/-- **`M_{r β} = r M_β` for a real `r`** (`reFormL2Operator_ofReal_smul`). -/
theorem levelReFormOperatorAt_ofReal_smul (r : ℝ) :
    P.levelReFormOperatorAt (fun d ↦ (r : ℂ) • β d) n m j hj =
      r • P.levelReFormOperatorAt β n m j hj := by
  funext V
  simp only [levelReFormOperatorAt_def, Pi.smul_apply, reFormL2Operator_ofReal_smul]

/-- **`M_{βᵀ} = M_βᵀ`** (`reFormL2Operator_flip`). -/
theorem levelReFormOperatorAt_flip :
    P.levelReFormOperatorAt (fun d ↦ (β d).flip) n m j hj =
      fun V ↦ (P.levelReFormOperatorAt β n m j hj V).adjoint := by
  funext V
  simp only [levelReFormOperatorAt_def, reFormL2Operator_flip]

/-- **`M_β = M_block - 2 M_current + M_gauge`** (Core `eq:unit-form`): the operator of the sum of
the terms of `Δ^{(j)}` is the combination of the operators of the terms
(`UnitFormData.reFormL2Operator_unitFormSum`). -/
theorem levelReFormOperatorAt_unitFormSum :
    P.levelReFormOperatorAt (unitFormSum G.lieInput_of_compactSpace) n m j hj =
      P.levelReFormOperatorAt (unitFormBlock G.lieInput_of_compactSpace) n m j hj -
        (2 : ℝ) • P.levelReFormOperatorAt (unitFormCurrent G.lieInput_of_compactSpace) n m j hj +
        P.levelReFormOperatorAt unitFormGauge n m j hj := by
  funext V
  simp only [levelReFormOperatorAt_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    UnitFormData.reFormL2Operator_unitFormSum]

/-- **`M_Δ = ½(M_β + M_βᵀ)`** (Core `def:unit-form`(ii)): the operator of the form of the step is
the symmetrisation of that of the sum of its terms (`UnitFormData.reFormL2Operator_unitForm`). -/
theorem levelReFormOperatorAt_unitForm (V : Config N (P.levelSize n m 0)) :
    P.levelFormOperatorAt n m j hj V = (2 : ℝ)⁻¹ •
      (P.levelReFormOperatorAt (unitFormSum G.lieInput_of_compactSpace) n m j hj V +
        (P.levelReFormOperatorAt (unitFormSum G.lieInput_of_compactSpace) n m j hj V).adjoint) := by
  simp only [levelReFormOperatorAt_def, UnitFormData.reFormL2Operator_unitForm]

/-- **`M_current(1) = 0`**: at the trivial configuration the current of the data vanishes
(`J_levelUnitDataAt_one`), and with it the second term of the form
(`UnitFormData.unitFormCurrent_eq_zero_of_J_eq_zero`). -/
theorem levelReFormOperatorAt_unitFormCurrent_one :
    P.levelReFormOperatorAt (unitFormCurrent G.lieInput_of_compactSpace) n m j hj 1 = 0 := by
  rw [levelReFormOperatorAt_def,
    UnitFormData.unitFormCurrent_eq_zero_of_J_eq_zero _ (P.J_levelUnitDataAt_one n m j hj),
    reFormL2Operator_zero]

/-- **The bare operators of a form analytic along the configurations `e^{iz}` are analytic at `0`**
(`analyticAt_reFormL2Operator`): if the values `β(e^{iz})(B, B')` of the forms of the data of the
step at the configurations `e^{iz}` of the fine lattice are real analytic at `z = 0`, so is the
family `z ↦ M_β(e^{iz})` (`bareMapFamily`). -/
theorem analyticAt_bareMapFamily_levelReFormOperatorAt
    (hβ : ∀ B B', AnalyticAt ℝ (fun z ↦ β (P.levelUnitDataAt n m j hj
      (expField G.lieInput_of_compactSpace 1 z).toConfig) B B') 0) :
    AnalyticAt ℝ
      (bareMapFamily G.lieInput_of_compactSpace (P.levelReFormOperatorAt β n m j hj)) 0 := by
  unfold bareMapFamily
  simp only [levelReFormOperatorAt_def]
  exact analyticAt_reFormL2Operator _ hβ

end ZeroCouplingSetting

end CoreLean.WilsonLoop
