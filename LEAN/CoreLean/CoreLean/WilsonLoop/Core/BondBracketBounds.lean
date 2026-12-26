module

public import CoreLean.WilsonLoop.Core.BondBracketVertices
public import CoreLean.WilsonLoop.Core.LevelCurrentField

/-!
# The bracket with the current of a coarse field is a one-loop vertex family

The multiplication operator `c ↦ ½ ⁅c, ·⁆` acts pointwise (`pointwiseMul`).  At the current
`c = Qᵀ B` of a field of the top lattice it is a one-loop vertex family of the degree `0`, with a
constant which depends on the group only, since the symbol of `Qᵀ` is bounded in the norm of the
supremum (`isBoundedFieldSymbol_levelCurrentSymbol`).

## Main definitions

* `ZeroCouplingSetting.halfBracketC`: the bilinear map `½ ⁅·, ·⁆` on the complexified Lie algebra.

## Main statements

* `ZeroCouplingSetting.isOneLoopVertexFamily_halfLieL2_currentAverageField`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:hessian-defect`, `S-eq:current-leg`,
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup

open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable (G) in
/-- **Half the bracket of the complexified Lie algebra**, as a bounded bilinear map. -/
def halfBracketC : (𝔤ᵣ).WithInner →L[ℂ] (𝔤ᵣ).WithInner →L[ℂ] (𝔤ᵣ).WithInner :=
  (𝔤ᵣ).valueL₂ 𝔤ᵣ 𝔤ᵣ (complexDerivMap 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (LieSpace.halfAdL h𝔤))

/-- **The bracket with the current of a field of the top lattice is a one-loop vertex family**
(Supplement `S-prop:current-terms`(d), `S-eq:current-leg`): the operators
`B ↦ ½ ⁅Qᵀ B, ·⁆` on the `1`-forms of the fine lattice have the degree `0` and the cost `0` of an
insertion, with a constant which depends on `G` only. -/
theorem isOneLoopVertexFamily_halfLieL2_currentAverageField (n : ℕ) :
    IsOneLoopVertexFamily Filter.atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m _ B ↦ LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))
        (WithLp.toLp 2 (P.currentAverageField n m B))) 0 0 (8 * ‖halfBracketC G‖) := by
  have h := (P.isBoundedFieldSymbol_levelCurrentSymbol n
    (Nat.zero_le (n + 1))).isOneLoopVertexFamily_pointwiseMul (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ)
    (β := fun _ ↦ LieSpace.halfAdL h𝔤) (norm_nonneg (halfBracketC G)) (fun _ ↦ le_rfl)
    (T := fun m ↦ P.currentAverageField n m)
    (fun m ↦ P.isIntertwiningMap_levelCurrentField n m (Nat.zero_le _))
    (P.hasFibreSymbol_levelCurrentField n (Nat.zero_le _))
  rw [mul_comm]
  exact h.congr fun _ _ _ ↦ rfl

end CoreLean.WilsonLoop.ZeroCouplingSetting
