module

public import CoreLean.WilsonLoop.Core.LevelSecondOrderPairing

/-!
# The second correction of the step by a free current

The operator `Δ^{(2)}(V, c)` of Core `def:landau-operators`(iii) is the symmetric operator of the
form `2⟨H 𝖢^{(2)}(V)(A), c⟩`, linear in the current `c`.  On the real `1`-forms of the fine lattice
it is `S(V, Hᵀ c) + S(V, Hᵀ c)ᵀ`, with `S` the pairing of the second-order part of the averages with
a field on the bonds of the level (`levelSecondOrderPairing`).  It is defined here for every linear
map `H` from the fields of the level to the fine `1`-forms.

## Main definitions

* `ZeroCouplingSetting.levelSecondCorrection`: `Δ^{(2)}_H(V, c)`.

## Main statements

* `ZeroCouplingSetting.inner_levelSecondCorrection`,
  `ZeroCouplingSetting.inner_levelSecondCorrection_self`: the form.

## References

Core `def:landau-operators`(iii).  Supplement `S-eq:g-one-inverse`, `S-prop:current-terms`(d),
`S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

attribute [local instance] AddAction.prodSnd

namespace ZeroCouplingSetting

open scoped TowerAction LevelAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2
local notation "fieldForm" D => RealForm.pi fun _ : D ↦ LieSpace.realForm h𝔤

variable (n m j) in
/-- **The second correction `Δ^{(2)}_H(V, c)` of the step by a current** (Core
`def:landau-operators`(iii), Supplement `S-eq:g-one-inverse`), for a linear map `H` from the fields
on the bonds of the level to the fine `1`-forms: the symmetric operator of the form
`2⟨H 𝖢^{(2)}(V)(A), c⟩` (`inner_levelSecondCorrection_self`). -/
def levelSecondCorrection (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  P.levelSecondOrderPairing n m j hj V (H.adjoint c) +
    (P.levelSecondOrderPairing n m j hj V (H.adjoint c)).adjoint

section Form

variable (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
  (H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))

/-- **The form of `Δ^{(2)}_H(V, c)`** (Core `def:landau-operators`(iii)). -/
theorem inner_levelSecondCorrection
    (c A' A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    ⟪A', P.levelSecondCorrection n m j hj V H c A⟫ =
      ⟪H (P.levelSecondOrderAt n m j hj V A' A), c⟫ +
        ⟪H (P.levelSecondOrderAt n m j hj V A A'), c⟫ := by
  rw [levelSecondCorrection, LinearMap.add_apply, inner_add_right, LinearMap.adjoint_inner_right,
    inner_levelSecondOrderPairing, real_inner_comm, inner_levelSecondOrderPairing,
    LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, real_inner_comm c,
    real_inner_comm c]

/-- **`⟨A, Δ^{(2)}_H(V, c) A⟩ = 2⟨H 𝖢^{(2)}(V)(A), c⟩`** (Core `def:landau-operators`(iii)). -/
theorem inner_levelSecondCorrection_self
    (c A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    ⟪A, P.levelSecondCorrection n m j hj V H c A⟫ =
      2 * ⟪H (P.levelSecondOrderAt n m j hj V A A), c⟫ := by
  rw [inner_levelSecondCorrection, two_mul]

end Form

end ZeroCouplingSetting

end CoreLean.WilsonLoop
