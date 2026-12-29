module

public import CoreLean.WilsonLoop.Core.BlochNormalisation
public import CoreLean.WilsonLoop.Core.LevelOperators

/-!
# The functionals of the levels of the chain on the Bloch cosets

Supplement `S-prop:one-loop-window`, Step 1, and `S-sec:symbols`: on the torus `𝕋_m` of the chain
for the step `n + 1`, at a configuration `U` of the fine lattice, the functionals `F_{j,𝒪}` of the
levels on the Bloch cosets (`S-def:level-functionals`) are formed with the operators of the levels
of `Core/LevelOperators.lean` at `U`: the gauge invariant part `h(U)` of the Hessian, the coarse
gauge actions `D̄_j` at `M^j(U)` and the steps `Q̃_j` of the linear parts of the relative averages,
on upstream's tower of lattices `T^{(j)}` of the chain.  The terms of the current
`𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` (`S-eq:current-term`) are formed with the
restrictions `log Z^{(j)}_𝒪` of the normalisations of the levels to the cosets
(`levelBlochLogNormalisation`), and the sum over the levels of `log Z^{(j)}(U)` telescopes.

## Main definitions

* `ZeroCouplingSetting.levelSize P n m j`: the side of the lattice `T^{(j)}` of the chain in
  upstream's tower; `towerConfig`: the fine configuration read on `T^{(0)}`.
* `ZeroCouplingSetting.levelBlochFunctional`: **`F_{j,𝒪}(U)`**, `blochLevelFunctional` at the
  operators of the levels.
* `ZeroCouplingSetting.levelBlochCurrentTerm`: **`𝒥^{(j)}_𝒪(U)`**, `blochCurrentTerm` at the same
  operators and `log Z^{(j)}_𝒪 = levelBlochLogNormalisation`.

## Main statements

* `ZeroCouplingSetting.levelBlochCurrentTerm_eq`:
  `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` at the levels of the chain.

The telescoping `Σ_{j ≤ n} log Z^{(j)} = Σ_{j ≤ n} log Z^{(j)}_{ℤp} + F_{n+1} - F_0 + 𝒥_{n+1}` at
these operators is `sum_log_levelNormalisation_eq_add` (`Core/BlochNormalisation.lean`), at the
configuration of the window in
`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`
(`Core/LevelBlochTranslations.lean`).

## Implementation notes

The translations of the levels enter twice: through `φ j : H →+ Site (cellNum (j + 1))`, the
translations of `T^{(j+1)}` on which the normalisation of the step `j + 1` is restricted
(`levelBlochLogNormalisation`), and through `ψ j : H →+ Site (levelSize j)`, the translations of
`T^{(j)}` with which the functionals `F_j` are restricted.  The telescoping holds for any of them.
In the construction both come from the translations of the top lattice: `ψ j` is `L φ j` read on
`T^{(j)}`, and `L ψ_{j+1} = ψ_j`, under which the operators intertwine the representations
(`isIntertwiningMap_levelStep`) and the terms of the current are the defects of the one-loop
factors (`blochCurrentTerm_eq_sub_log_oneLoopFactor`).

## References

* Supplement `S-prop:one-loop-window` (Step 1), `S-sec:symbols`, `S-def:level-functionals`,
  `S-eq:current-term`, `S-eq:window-identity`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup MultiscaleAverages
open scoped LieSpace

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The side of the lattice `T^{(j)}` of the chain** for the step `n + 1` on the torus `𝕋_m`, in
upstream's tower of lattices (`MultiscaleAverages.nn`): it is `cellNum j` for `j ≤ n + 1`
(`Scales.cellNum_eq_nn`), and the side of the fine lattice at `j = 0` (`Scales.size_eq_nn`). -/
abbrev levelSize (n m j : ℕ) : ℕ :=
  nn (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j

/-- **The configuration of the fine lattice of the chain read on the lattice `T^{(0)}`** of
upstream's tower. -/
abbrev towerConfig (n m : ℕ) (U : Config N (P.chainScales n m).size) :
    Config N (P.levelSize n m 0) :=
  U.cast (P.chainScales n m).size_eq_nn

/-- **The gauge invariant part `h(U)` of the Hessian** on the fine lattice of the chain
(`gaugeInvariantHessian`, Supplement `S-eq:gauge-invariant-hessian`). -/
abbrev chainGaugeInvariantHessian (n m : ℕ) (U : Config N (P.chainScales n m).size) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  gaugeInvariantHessian G.lieInput_of_compactSpace (P.towerConfig n m U)

/-- **The coarse gauge action `D̄_j`** of the level `j` of the chain at `M^j(U)`
(`levelGaugeAction`), with the averages of the setting (`Average.InBall P.r`, `Average.logU`). -/
abbrev chainLevelGaugeAction (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  levelGaugeAction G.lieInput_of_compactSpace (P.chainScales n m).blockRadius
    (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU
    (P.towerConfig n m U) j

/-- **The step `Q̃_j`** from the level `j` of the chain to the level `j + 1` at `M^j(U)`
(`levelStep`), with the averages of the setting. -/
abbrev chainLevelStep (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  levelStep G.lieInput_of_compactSpace (P.chainScales n m).blockRadius
    (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU
    (P.towerConfig n m U) j

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- **The functional `F_{j,𝒪}(U)` of the level `j` of the chain on the Bloch block `O`**
(Supplement `S-def:level-functionals` on the cosets, `S-prop:one-loop-window`, Step 1):
`blochLevelFunctional` at the operators `h(U)`, `Q̃_j`, `D̄_j` of the levels, the translations of
the lattice `T^{(j)}` being indexed by `H` through `ψ j`. -/
def levelBlochFunctional (n m : ℕ) (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size) (j : ℕ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  blochLevelFunctional (fun j ↦ bondTranslationRep (ψ j) G.lieInput_of_compactSpace)
    (fun j ↦ siteTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀
    (P.chainGaugeInvariantHessian n m U) (P.chainLevelGaugeAction n m U) (P.chainLevelStep n m U)
    j O

/-- **The functional of the level `0` of the chain on a Bloch block** (Supplement
`S-def:level-functionals` at `j = 0`) is that of the fine lattice of the tower: at the level `0`
the averages do not enter (`seqComp_zero`), the coarse gauge action is the covariant derivative
`D_U` (`levelGaugeAction_zero`), and only the translations `ψ 0` of the fine lattice are read. -/
theorem levelBlochFunctional_zero (n m : ℕ) (ψ : ∀ j, H →+ Site (P.levelSize n m j))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochFunctional n m ψ ψ₀ U 0 O =
      blochLevelFunctional (fun _ ↦ bondTranslationRep (ψ 0) G.lieInput_of_compactSpace)
        (fun _ ↦ siteTranslationRep (ψ 0) G.lieInput_of_compactSpace) ψ₀
        (gaugeInvariantHessian G.lieInput_of_compactSpace (P.towerConfig n m U))
        (fun _ ↦ covariantDerivative G.lieInput_of_compactSpace 1 (P.towerConfig n m U))
        (fun _ ↦ LinearMap.id) 0 O := by
  simp only [levelBlochFunctional, blochLevelFunctional, seqComp_zero, chainLevelGaugeAction,
    levelGaugeAction_zero]

/-- **The term `𝒥^{(j)}_𝒪(U)` of the current of the level `j` of the chain on the Bloch block `O`**
(Supplement `S-eq:current-term` on the cosets): `log Z^{(j)}_O - (F_{j+1,O} - F_{j,O})`, with the
restriction `log Z^{(j)}_O` of the normalisation of the step `j + 1 ≤ n + 1`
(`levelBlochLogNormalisation`, the translations of `T^{(j+1)}` indexed through `φ j`) and the
functionals `levelBlochFunctional`; `0` stands for `log Z^{(j)}_O` beyond the chain. -/
def levelBlochCurrentTerm (n m : ℕ) (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size) (j : ℕ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  blochCurrentTerm (fun j ↦ bondTranslationRep (ψ j) G.lieInput_of_compactSpace)
    (fun j ↦ siteTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀
    (P.chainGaugeInvariantHessian n m U) (P.chainLevelGaugeAction n m U) (P.chainLevelStep n m U)
    (fun j O ↦ if hj : j ≤ n then P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ U O else 0) j O

/-- `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` at the levels `j ≤ n` of the chain. -/
theorem levelBlochCurrentTerm_eq {n m : ℕ}
    (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size) {j : ℕ} (hj : j ≤ n)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochCurrentTerm n m φ ψ ψ₀ U j O =
      P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ U O -
        (P.levelBlochFunctional n m ψ ψ₀ U (j + 1) O - P.levelBlochFunctional n m ψ ψ₀ U j O) := by
  simp only [levelBlochCurrentTerm, blochCurrentTerm, hj, ↓reduceDIte, levelBlochFunctional]

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
