module

public import CoreLean.WilsonLoop.Core.LevelBlochFunctional
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The unit lattice of a level of the chain is the lattice `T^{(j)}` of the tower

On the torus `𝕋_m` of the chain for the step `n + 1`, the form of the step `j + 1 ≤ n + 1` lives on
the unit lattice of the data of the level (`levelUnitData`), the lattice with `L` times as many
sites per side as `T^{(j+1)}`, `Site (L * cellNum (j + 1))`, and the operators of the level
(`chainLevelGaugeAction`, `chainLevelStep`, `chainLevelGaugeAverage`) live on the lattice `T^{(j)}`
of upstream's tower, `Site (levelSize n m j)`.  The two are the same lattice, with sizes equal
only propositionally (`levelSize_eq_L_mul_cellNum`).  This file transports the `𝔤`-valued `ℓ²`
forms between them (`levelUnitL2`, `levelUnitForm1L2`, linear isometries) and shows that the
configuration of the data of the level is the averaged configuration `M^j(U)` of the tower
(`levelUnitData_config`), so that the coarse gauge action `D̄_j` of the level is the covariant
derivative of the unit lattice at that configuration, transported
(`levelUnitForm1L2_symm_chainLevelGaugeAction`).  These are the bridges through which the gauge
fixing of the unit lattice (`unitGaugeFixingMap`) acts on the gauge directions `D̄_j ω` of the
level (Supplement `S-prop:current-terms`(b)).

## Main definitions

* `ZeroCouplingSetting.levelFineSize`: the side `N_j = L N_{j+1}` of the fine lattice of a step.
* `ZeroCouplingSetting.levelUnitL2`, `ZeroCouplingSetting.levelUnitForm1L2`: the transports of the
  `𝔤`-valued `ℓ²` `0`-forms and `1`-forms of the unit lattice of the level `j` to the lattice
  `T^{(j)}` of the tower (`LieSpace.castL2`, `LieSpace.castForm1L2`, whose `simp` lemmas give
  their values, inverses and composites).

## Main statements

* `ZeroCouplingSetting.levelSize_eq_L_mul_cellNum`: `T^{(j)}` has `L` times as many sites per
  side as `T^{(j+1)}`.
* `ZeroCouplingSetting.levelUnitData_config`: the configuration `V^{(j)}` of the data of the level
  is `M^j(U)`, read on the unit lattice.
* `ZeroCouplingSetting.levelUnitForm1L2_symm_chainLevelGaugeAction`: `D̄_j` is the covariant
  derivative of the unit lattice at `V^{(j)}`, at the spacing `L^j`, transported.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-sec:symbols` ("The operators").
* Core `def:unit-form`, `def:differences`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) (n m j : ℕ)

/-- **The side `N_j = L N_{j+1}` of the fine lattice `T^{(j)}` of the step `j + 1`** on the torus
`𝕋_m` of the chain for the step `n + 1`: the lattice of the data of the step
(`levelUnitData`), the level `j` of the tower read along `levelSize_eq_L_mul_cellNum`. -/
abbrev levelFineSize : ℕ :=
  (P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)

/-- **The lattice `T^{(j)}` of the tower is the unit lattice of the level `j`**: it has `L` times
as many sites per side as `T^{(j+1)}` (the identification `UnitFormData.nn_eq` of the data of the
level, `levelUnitData`). -/
theorem levelSize_eq_L_mul_cellNum (hj : j ≤ n) :
    P.levelSize n m j = (P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1) :=
  (P.levelUnitData n m j hj 1).nn_eq

/-- **The `𝔤`-valued `ℓ²` `0`-forms of the unit lattice of the level `j` as those of `T^{(j)}`**,
the gauge parameters of the level: the linear isometry `LieSpace.castL2` along
`levelSize_eq_L_mul_cellNum`. -/
abbrev levelUnitL2 (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace
        (Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) ≃ₗᵢ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  LieSpace.castL2 _ (P.levelSize_eq_L_mul_cellNum n m j hj).symm

/-- **The `𝔤`-valued `ℓ²` `1`-forms of the unit lattice of the level `j` as those of `T^{(j)}`**,
the fields of the level: the linear isometry `LieSpace.castForm1L2` along
`levelSize_eq_L_mul_cellNum`. -/
abbrev levelUnitForm1L2 (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace
        (Fin 4 × Site ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))) ≃ₗᵢ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  LieSpace.castForm1L2 _ (P.levelSize_eq_L_mul_cellNum n m j hj).symm

/-- **The configuration of the data of the level is the averaged configuration `M^j(U)`** of the
tower (Core `def:unit-form`: "`V^{(n)} ≔ M^n(𝐔)`"), read on the unit lattice along
`levelSize_eq_L_mul_cellNum`. -/
theorem levelUnitData_config (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).config =
      (MultiscaleAverages.Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k (Average.InBall P.r) Average.logU (P.towerConfig n m U) j).cast
        (P.levelSize_eq_L_mul_cellNum n m j hj) :=
  rfl

/-- **The coarse gauge action of the level is the covariant derivative of its unit lattice**
(Supplement `S-sec:symbols`, "The operators"; Core `def:differences`): `D̄_j ω`, read on the unit
lattice of the level, is the covariant derivative at the configuration `V^{(j)} = M^j(U)` of the
data of the level, at the spacing `L^j` of `T^{(j)}`, of `ω` read on the unit lattice
(`covariantDerivative_cast`, `levelUnitData_config`). -/
theorem levelUnitForm1L2_symm_chainLevelGaugeAction (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size)
    (ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    (P.levelUnitForm1L2 n m j hj).symm (P.chainLevelGaugeAction n m U j ω) =
      covariantDerivative G.lieInput_of_compactSpace ((L : ℂ) ^ j)
        (P.levelUnitData n m j hj U).config ((P.levelUnitL2 n m j hj).symm ω) := by
  rw [show (L : ℂ) = ((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) from
      congrArg Nat.cast (P.chainScales n m).L_eq_two_mul_blockRadius_add_one,
    levelUnitData_config, covariantDerivative_cast, LinearEquiv.arrowCongr_apply]
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    LieSpace.castForm1L2_symm, levelUnitL2, LieSpace.castL2_symm _
      (P.levelSize_eq_L_mul_cellNum n m j hj).symm, LinearIsometryEquiv.symm_apply_apply,
    chainLevelGaugeAction, levelGaugeAction]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
