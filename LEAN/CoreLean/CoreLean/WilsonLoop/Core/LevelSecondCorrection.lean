module

public import CoreLean.WilsonLoop.Core.LevelFineReading
public import CoreLean.WilsonLoop.Core.LevelPairingCurrent
public import CoreLean.WilsonLoop.Core.LevelSecondOrderVertices

/-!
# The second correction of the step by a free current

The operator `Δ^{(2)}(V, c)` of Core `def:landau-operators`(iii) is the symmetric operator of the
form `2⟨H 𝖢^{(2)}(V)(A), c⟩`, linear in the current `c`.  On the real `1`-forms of the fine lattice
it is `S(V, Hᵀ c) + S(V, Hᵀ c)ᵀ`, with `S` the pairing of the second-order part of the averages with
a field on the bonds of the level (`levelSecondOrderPairing`).  It is defined here for every linear
map `H` from the fields of the level to the fine `1`-forms.  If `H` has a fibre symbol, the family
`c ↦ Δ^{(2)}_H(1, c)` in a free current on the fine bonds is a Bloch vertex family.

## Main definitions

* `ZeroCouplingSetting.levelSecondCorrection`: `Δ^{(2)}_H(V, c)`.

## Main statements

* `ZeroCouplingSetting.inner_levelSecondCorrection`,
  `ZeroCouplingSetting.inner_levelSecondCorrection_self`: the form.
* `ZeroCouplingSetting.toContinuousLinearMap_levelSecondOrderPairing_expField`: the pairing at
  `e^{iz}` as a value of the family of the pairs.
* `ZeroCouplingSetting.exists_isBondBondFamily_levelSecondCorrection_one`: the Bloch vertex family.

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

/-- The field `(H R)ᵀ c` on the fine bonds, `R` the reading of the fine bonds at the bonds of the
level, is on the bonds of the level the field `Hᵀ c`. -/
theorem toLp_adjoint_comp_levelFineReading (hj : j ≤ n)
    (H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    (WithLp.toLp 2 fun x ↦ ((H ∘ₗ P.levelFineReading n m j hj).adjoint c).ofLp
      (P.levelFineBond n m j hj x)) = H.adjoint c := by
  refine Eq.trans ?_ (P.levelFineReading_adjoint_apply hj (H.adjoint c))
  rw [LinearMap.adjoint_comp]
  rfl

/-- **The pairing of the second-order part of the averages with a field `w` of the level at `e^{iz}`
is a value of the family of the pairs** `(z, Rᵀw)`: the field `w` is read on the bonds of the
level from its extension `Rᵀ w` by zero (`levelFineReading_adjoint_apply`). -/
theorem toContinuousLinearMap_levelSecondOrderPairing_expField (hj : j ≤ n)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)
    (w : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) :
    LinearMap.toContinuousLinearMap
        (P.levelSecondOrderPairing n m j hj (expField h𝔤 1 z).toConfig w) =
      P.levelSecondOrderFamily n m j hj
        fun x ↦ (z x, ((P.levelFineReading n m j hj).adjoint w).ofLp x) := by
  rw [levelSecondOrderFamily]
  congr 2
  exact (P.levelFineReading_adjoint_apply hj w).symm

/-- The pairing of the second-order part at `U = 1` with the field `Hᵀ c` of the level is a value of
the family of the pairs `(z, w)`, at `z = 0`. -/
theorem levelSecondOrderPairing_one_adjoint_eq (hj : j ≤ n)
    (H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (c : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LinearMap.toContinuousLinearMap
        (P.levelSecondOrderPairing n m j hj 1 (H.adjoint (WithLp.toLp 2 c))) =
      P.levelSecondOrderFamily n m j hj
        (ContinuousLinearMap.inr ℝ (LieSpace G.lieInput_of_compactSpace)
          (LieSpace G.lieInput_of_compactSpace) ∘
            fieldMapL2 G.lieInput_of_compactSpace
              (H ∘ₗ P.levelFineReading n m j hj).adjoint c) := by
  have h1 : (1 : Config N (P.levelSize n m 0)) = (expField h𝔤 1 0).toConfig :=
    ((congrArg GField.toConfig (expField_zero h𝔤 1)).trans GField.toConfig_one).symm
  rw [h1, toContinuousLinearMap_levelSecondOrderPairing_expField, LinearMap.adjoint_comp]
  rfl

/-- **The second correction by a free current is a Bloch vertex family** (Supplement
`S-prop:current-terms`(d), `S-eq:vertex-symbols`; Core `def:landau-operators`(iii)): the family
`c ↦ Δ^{(2)}_H(1, c)`, for operators `H` which commute with the translations and have a periodic
fibre symbol, continuous at `p ≢ 0`.

It is used at `U = 1` for every setting, with `H` the minimiser of the level identified by
`Hpi_levelUnitData_one_valL2` (`Core/LevelSecondCorrectionBridge.lean`) rather than by the general
`Hpi_levelUnitDataAt_valL2` and `levelMinimiserAt_one`, whose hypotheses at `U = 1` are theorems
only in the regime. -/
theorem exists_isBondBondFamily_levelSecondCorrection_one (hj : j ≤ n)
    {H : ∀ m, LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hH : ∀ m, (P.levelFineBondRep n m j).IsIntertwiningMap (P.levelBondRep n m (.id _) 0) (H m))
    {t : EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → G.lieCSubmodule G.lieInput_of_compactSpace)}
    (ht : HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (RealForm.piLp (fun _ : Fin 4 × Site (P.levelFineSize n m j) ↦
          LieSpace.realForm G.lieInput_of_compactSpace) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace) 2) (H m)) t)
    (hp : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, t (p + ℓ) = t p)
    (hc : ContinuousOn t {p | 0 < momentumDist p}) :
    ∃ s, P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
      (P.levelSecondCorrection n m j hj 1 (H m) (WithLp.toLp 2 c))) s := by
  have hr (m : ℕ) := (isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤).isIntertwiningMap_extendHom
      (isComplexification_bondTranslationRep
        (P.levelFineSiteHom n m j) h𝔤) (P.isIntertwiningMap_levelFineReading hj)
  have hHR := (P.hasFibreSymbol_levelFineReading hj).comp ht (.of_forall hr)
  simp only [← RealForm.extendHom_comp] at hHR
  obtain ⟨s, hf⟩ :=
    (P.isLevelLocalBilinear_levelSecondOrderAt n j hj).exists_isBlochVertexFamilyAlong_adjoint
      (Nat.zero_le _) (fun m ↦ P.analyticAt_levelSecondOrderAt_expField n m j hj)
      (H := fun m ↦ H m ∘ₗ P.levelFineReading n m j hj)
      (fun m ↦ (hH m).comp (P.isIntertwiningMap_levelFineReading hj)) hHR
      (fun ℓ hℓ p ↦ by simp only [hp ℓ hℓ p]) (hc.linearMap_comp continuousOn_const)
  have he (m : ℕ) (c : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
      LinearMap.toContinuousLinearMap
          (P.levelSecondCorrection n m j hj 1 (H m) (WithLp.toLp 2 c)) =
        LinearMap.toContinuousLinearMap
            (P.levelSecondOrderPairing n m j hj 1 ((H m).adjoint (WithLp.toLp 2 c))) +
          ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap
            (P.levelSecondOrderPairing n m j hj 1 ((H m).adjoint (WithLp.toLp 2 c)))) := by
    rw [levelSecondCorrection, map_add]
    rfl
  simp only [he, levelSecondOrderPairing_one_adjoint_eq, levelSecondOrderFamily_eq]
  exact ⟨_, hf.add hf.adjoint⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
