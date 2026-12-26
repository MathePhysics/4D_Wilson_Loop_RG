module

public import CoreLean.WilsonLoop.Core.LevelGreenVertices

/-!
# The minimiser `H_1` of a level and its vertices

On the old sequence of a level `j`, at the pair `(V, J(V))`, the operator `H_1` of Core
`def:landau-operators`(iv) is the constrained minimiser of the form of
`G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` under the average.  The vertices of `G_1⁻¹` have symbols at every
pair of labels, and at the trivial configuration `G_1⁻¹` is the Landau operator, so the vertices of
`H_1` have symbols at every pair of labels, as those of the minimiser `H` of `G_π⁻¹`.

## Main definitions

* `ZeroCouplingSetting.levelG1MinimiserAt`: the operator `H_1` at the pair `(V, J(V))`.
* `ZeroCouplingSetting.levelCurrentAlong`: the current `J(e^{iz})` of the fine lattice.

## Main statements

* `ZeroCouplingSetting.levelG1InverseAt_eq_compressForm1L2`: `G_1⁻¹` as one real compression.
* `ZeroCouplingSetting.eventually_exists_isBlochFibreFamilyAlong_bareLevelG1Minimiser`: **the
  vertices of `H_1`**.

## References

Core `def:landau-operators`(i)–(iv).  Supplement `S-sec:symbols` ("Symbols"),
`S-eq:vertex-symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace PairConcrete
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- **The operator `H_1 = G_1 Q^* (Q G_1 Q^*)⁻¹` of the level `j`** (Core
`def:landau-operators`(iv)) at the pair `(V, J(V))`, from the fields on the bonds of the level to
the fine `1`-forms: the minimiser of the form of `G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` with a given
average. -/
def levelG1MinimiserAt (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  LinearMap.constrainedMinimiser (P.levelG1InverseAt n m j hj V) (P.levelLayerAverageAt n m j hj V)

/-- `G_1⁻¹` is the real compression of `Δ_𝖺 - Δ'_π - Δ^{(2)}_π` (Core
`def:landau-operators`(iv)). -/
theorem levelG1InverseAt_eq_compressForm1L2 {n m j : ℕ} (hj : j ≤ n)
    (V : Config N (P.levelSize n m 0)) :
    P.levelG1InverseAt n m j hj V = compressForm1L2 h𝔤
      ((DA (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair -
        DeltaPi (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair -
          Delta2pi (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair).restrictScalars
            ℝ) :=
  P.levelG1InverseTermAt_eq_compressForm1L2
    (fun S d ↦ DA S h𝔤 d - DeltaPi S h𝔤 d - Delta2pi S h𝔤 d) n m j hj V

/-- The current `J(e^{iz})` of the fine lattice at its spacing `a₀`, on the `𝔤`-valued forms. -/
def levelCurrentAlong (n m : ℕ)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 (expField h𝔤 1 z).toConfig)

/-- **The vertices of the operator `H_1 = G_1 Q^* (Q G_1 Q^*)⁻¹`** of the old sequence of the level
`j` at the pair `(V, J(V))` (Core `def:landau-operators`(iv); Supplement `S-sec:symbols`,
`S-eq:vertex-symbols`), in the regime, with symbols at every pair of labels. -/
theorem eventually_exists_isBlochFibreFamilyAlong_bareLevelG1Minimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelG1MinimiserAt n m j hj)) s := by
  filter_upwards [eventually_hasFineBondBlochFibres_bareLevelG1Inverse] with P h n j hj
  exact (h n j hj).exists_isBlochFibreFamilyAlong_constrainedMinimiser hj fun m ↦
    P.levelG1InverseAt_one n m j hj

end CoreLean.WilsonLoop.ZeroCouplingSetting
