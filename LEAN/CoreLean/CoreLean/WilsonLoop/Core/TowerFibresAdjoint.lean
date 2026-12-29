module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.TowerFibres
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationTranslation

/-!
# The fibres of the transposes of the operators of the levels

Supplement `S-sec:symbols`, "Symbols": the fibres at `U = 1` of the operators of the levels are
their infinite-volume symbols, and the symbol of a transpose is the conjugate transpose of the
symbol (`HasFibreSymbol.adjoint`).  The transpose `D̄_j(1)ᵀ` of the coarse gauge action commutes
with the translations of `T^{(n+1)}`, as its complex extension does; its symbol, explicit, is in
`Core/TowerGradientSymbol.lean`.  The transposes of the vertex families, such as `Q_j(U(B))ᵀ`, are
handled generically (`IsVertexFamilyAlong.adjoint`).

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one`: the
  extension of `D̄_j(1)ᵀ` commutes with the translations of `T^{(n+1)}`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-! ### The transposes commute with the translations -/

section Translations

variable {n m : ℕ}

/-- **The complex extension of `D̄_j(1)ᵀ` commutes with the translations of `T^{(n+1)}`**: the
transpose of an operator commuting with unitary translations commutes with them
(`IsIntertwiningMap.extendHom_adjoint_translationL2`), and so does its complex extension. -/
theorem isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one {j : ℕ}
    (hj : j ≤ n + 1) :
    (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j))).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Site (P.levelSize n m j)))
      ((cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom (cellForm (Site (P.levelSize n m j)))
        (P.chainLevelGaugeAction n m 1 j).adjoint) :=
  (P.isIntertwiningMap_chainLevelGaugeAction_one (AddMonoidHom.id _)
    hj).extendHom_adjoint_translationL2 _ _

end Translations

end ZeroCouplingSetting

end CoreLean.WilsonLoop
