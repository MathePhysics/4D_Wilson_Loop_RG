module

public import CoreLean.WilsonLoop.Core.LevelCurrentTermOne
public import CoreLean.WilsonLoop.Core.LevelNormalisationVertices

/-!
# The form of a step at the trivial configuration in a free current

The three terms of Core `eq:unit-form` at the trivial configuration and a free current `c`
(Supplement `S-prop:current-terms`(b)): the operator
`M(c) = [(Q G₁(1, c) Q^*)⁻¹ - 𝖺] - 2 ⟨H₁ h C̃^{(2)}, c⟩ + 𝐆^{(2)}` on the forms of the unit lattice
of a level, and `Γ(1, c) = Cᵀ ½(M(c) + M(c)ᵀ) C` on the star bonds.

## Main definitions

* `ZeroCouplingSetting.levelUnitFormOne`: the operator `M(c)`.
* `ZeroCouplingSetting.levelGammaOne`: the operator `Γ(1, c)`.

## References

Core `def:unit-form`, `eq:unit-form`, `def:unit-walks`(iii); Supplement `S-prop:current-terms`(b),
(d), `S-eq:step-form`.
-/

@[expose] public section

open Filter Representation
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **The operator of the sum of the three terms** of Core `eq:unit-form` at the trivial
configuration and a free current `c` (Supplement `S-prop:current-terms`(b)), not symmetrised. -/
def levelUnitFormOne (n m j : ℕ) (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  P.levelBlockTermOne n m j hj c - (2 : ℝ) • P.levelCurrentTermOne n m j hj c +
    P.levelReFormOperatorAt unitFormGauge n m j hj 1

/-- **`Γ(1, c)`**, the operator of the form of the step on the star bonds (Core
`def:unit-walks`(iii)) at the trivial configuration and a free current `c` (Supplement
`S-prop:current-terms`(b)): the form is symmetrised. -/
def levelGammaOne (n m j : ℕ) (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds) :=
  (P.levelStarProjAt n m j hj 1).adjoint ∘ₗ
    ((2 : ℝ)⁻¹ • (P.levelUnitFormOne n m j hj c + (P.levelUnitFormOne n m j hj c).adjoint)) ∘ₗ
      P.levelStarProjAt n m j hj 1

end CoreLean.WilsonLoop.ZeroCouplingSetting
