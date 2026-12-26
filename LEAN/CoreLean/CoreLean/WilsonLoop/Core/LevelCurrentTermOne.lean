module

public import CoreLean.WilsonLoop.Core.LevelBlockTermOne
public import CoreLean.WilsonLoop.Core.UnitSecondOrder

/-!
# The current term of the step at the trivial configuration

The second term `⟨B, B'⟩ ↦ ⟨H₁ h C̃^{(2)}(B, B'), c⟩` of the form of the unit lattice (Core
`eq:unit-form`) at `U = 1` in a free current `c` (Supplement `S-prop:current-terms`(b)), as an
operator on the `𝔤`-valued forms of the unit lattice of the level, linear in `c`.

## Main definitions

* `ZeroCouplingSetting.levelCurrentTermOne`: the operator.

## Main statements

* `ZeroCouplingSetting.inner_levelCurrentTermOne`: the form of the operator.

## References

Core `def:unit-average`(i), (ii), `eq:unit-form`.  Supplement `S-prop:current-terms`(b), (d).
-/

@[expose] public section

open Filter Representation
open scoped RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

variable (n m j) in
/-- **The operator of the current term `⟨H₁ h C̃^{(2)}(B, B'), c⟩`** of Core `eq:unit-form` at the
trivial configuration in a free current `c` (Supplement `S-prop:current-terms`(b)).  The factor
`a₀⁴ a_j⁻¹` comes from the pairing of the fine forms and from the embedding of the forms of the
unit lattice in the layer. -/
def levelCurrentTermOne (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  ((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
    LinearMap.adjoint ((unitSecondOrderL2 P.r (P.chainScales n m).L 1 h𝔤).pairingOperator
      ((P.levelMinimiserOne n m j hj).adjoint c))

theorem inner_levelCurrentTermOne (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (B B' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :
    ⟪P.levelCurrentTermOne n m j hj c B, B'⟫ =
      (P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹ *
        ⟪P.levelMinimiserOne n m j hj (unitSecondOrderL2 P.r (P.chainScales n m).L 1 h𝔤 B B'),
          c⟫ := by
  rw [levelCurrentTermOne, LinearMap.smul_apply, real_inner_smul_left,
    LinearMap.adjoint_inner_left, real_inner_comm, LinearMap.inner_pairingOperator_left,
    LinearMap.adjoint_inner_left, real_inner_comm]

/-- **The reading of the forms of `T^{(j)}` on the unit lattice of the level has the symbol `1`**
(Supplement `S-sec:symbols`, "Symbols"). -/
theorem hasFibreSymbol_levelUnitForm1L2_symm (hj : j ≤ n) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
        (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
          (P.levelUnitForm1L2 n m j hj).symm.toLinearMap) fun _ ↦ LinearMap.id :=
  .of_forall fun m q ↦ by
    have h : (P.levelUnitForm1L2 n m j hj).symm.toLinearMap = LieSpace.funLeftL2 h𝔤
        (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm := by
      rw [levelUnitForm1L2, LieSpace.castForm1L2_symm]
      rfl
    beta_reduce
    rw [h, extendHom_funLeftL2]
    refine blochFibre_funLeft_of_equiv (τ := id) _ fun a d ↦ ?_
    rw [P.levelBondChart_eq_map_towerBondChart n m j hj]
    exact Equiv.symm_apply_apply _ _

/-- The reading of the forms of `T^{(j)}` on the unit lattice of the level commutes with the
translations of the top lattice. -/
theorem isIntertwiningMap_levelUnitForm1L2_symm (hj : j ≤ n) :
    (P.levelBondRep n m (.id _) j).IsIntertwiningMap (P.levelFineBondRep n m j)
      (P.levelUnitForm1L2 n m j hj).symm.toLinearMap := by
  rw [levelUnitForm1L2, LieSpace.castForm1L2_symm]
  exact P.isIntertwiningMap_castForm1L2_levelBondRep n m j hj

end CoreLean.WilsonLoop.ZeroCouplingSetting
