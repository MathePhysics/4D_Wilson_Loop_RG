module

public import CoreLean.WilsonLoop.Core.BlochVertexFamily
public import CoreLean.WilsonLoop.Core.BondStencilCovariance
public import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
public import CoreLean.WilsonLoop.Core.LevelSecondOrderPairing

/-!
# The vertices of the second-order part of the averages paired with a field

The operators `S(e^{iz}, w)` of `Core/LevelSecondOrderPairing.lean`, with
`⟨S(V, w) A, A'⟩ = ⟨w, 𝖢^{(2)}(V)(A', A)⟩`, are a Bloch vertex family in the pair `(z, w)` of fields
on the fine bonds (Supplement `S-sec:symbols`, `S-eq:vertex-symbols`), and in every field `b` from
which the pair is read bond by bond by a linear map, for instance in `w` alone at `U = 1`.

## Main statements

* `ZeroCouplingSetting.analyticAt_levelSecondOrderFamily`.
* `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_levelSecondOrderFamily`.

## References

Core `def:landau-operators`(ii)–(iii), `prop:relative-average-order`(i).  Supplement
`S-sec:symbols`, `S-eq:vertex-symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

/-- **`z ↦ 𝖢^{(2)}(e^{iz})(A, A')` is real analytic at `0`** (Core `def:landau-operators`(iii) and
the remark after it). -/
theorem analyticAt_levelSecondOrderAt_expField (n m j : ℕ) (hj : j ≤ n)
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun z ↦ P.levelSecondOrderAt n m j hj (expField h𝔤 1 z).toConfig A A') 0 := by
  have hC := (analyticFamilyAt_expField h𝔤 1 0).analyticAt_c2 (S := P.levelSeq n m j hj)
    ((congrArg GField.toConfig (expField_zero h𝔤 1)).trans GField.toConfig_one)
    P.isLogRadius.pos (LieSpace.valForm1L2 h𝔤 _ A) (LieSpace.valForm1L2 h𝔤 _ A')
  let T := (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
    (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ LieSpace.projL2 h𝔤 _
  exact ((T.toContinuousLinearMap.analyticAt _).comp hC).congr
    (.of_forall fun z ↦ (P.levelSecondOrderAt_eq hj _ A A').symm)

/-- **The family `(z, w) ↦ S(e^{iz}, w)` is real analytic at `0`** (Core `def:landau-operators`(iii)
and the remark after it). -/
theorem analyticAt_levelSecondOrderFamily (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (P.levelSecondOrderFamily n m j hj) 0 := by
  rw [levelSecondOrderFamily_eq]
  exact analyticAt_levelPairingFamily (P.analyticAt_levelSecondOrderAt_expField n m j hj)

@[simp]
theorem levelSecondOrderFamily_zero (n m j : ℕ) (hj : j ≤ n) :
    P.levelSecondOrderFamily n m j hj 0 = 0 := by
  rw [levelSecondOrderFamily_eq, levelPairingFamily_zero]

/-- **The vertices of the second-order part of the averages paired with a field** (Core
`def:landau-operators`(iii), Supplement `S-sec:symbols`, `S-eq:vertex-symbols`): in a field `b` on
the fine bonds from which the pair `(z, w)` is read bond by bond by a linear map `φ`, the operators
`S(e^{iz}, w)` are a Bloch vertex family. -/
theorem exists_isBlochFibreFamilyAlong_levelSecondOrderFamily (n j : ℕ) (hj : j ≤ n)
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E'] (eE : RealForm E E')
    (φ : E →L[ℝ] LieSpace G.lieInput_of_compactSpace × LieSpace G.lieInput_of_compactSpace) :
    ∃ s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) E'
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤) 2)
        (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤) 2)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ eE)
        (fun m ↦ Representation.translation ℝ E (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ b ↦ P.levelSecondOrderFamily n m j hj (φ ∘ b)) s := by
  have hl := P.isLevelLocalBilinear_levelSecondOrderAt n j hj
  obtain ⟨s, hs⟩ := hl.exists_isBlochFibreFamilyAlong
    (Nat.zero_le _) (fun m ↦ P.analyticAt_levelSecondOrderAt_expField n m j hj) eE φ
  simp only [levelSecondOrderFamily_eq]
  exact ⟨s, hs⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
