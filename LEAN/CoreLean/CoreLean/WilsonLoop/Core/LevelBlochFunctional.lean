import CoreLean.WilsonLoop.Core.BlochNormalisation
import CoreLean.WilsonLoop.Core.LevelOperators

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

* `ZeroCouplingSetting.sum_log_levelNormalisation_eq_add_levelBlochFunctional`: **the
  telescoping** `Σ_{j ≤ n} log Z^{(j)}(U) = Σ_{j ≤ n} log Z^{(j)}_{ℤp}(U) + F_{n+1}(U) - F_0(U) +
  𝒥_{n+1}(U)` on the cosets `𝒪 ≠ ℤp`, at a configuration invariant under `T_p`
  (`sum_log_levelNormalisation_eq_add` at the operators of the levels).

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
  gaugeInvariantHessian G.lieInput_of_compactSpace (P.chainScales n m).blockRadius
    (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU
    (P.towerConfig n m U)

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

/-- **The sum over the levels of `log Z^{(j)}(U)` telescopes on the cosets, at the operators of
the levels** (Supplement `S-prop:one-loop-window`, Step 1, the identity behind
`S-eq:window-identity`): at a configuration `U` which satisfies at every level `j + 1 ≤ n + 1` the
hypotheses of `log_levelNormalisation_eq_add_sum` (the translations `φ j` of `T^{(j+1)}` in
`T_p = ker ψ₀` fixing `U`, the regime of the symmetries of `Z^{(j)}`, a real setting with `Γ`
positive definite),
`Σ_{j ≤ n} log Z^{(j)}(U) = Σ_{j ≤ n} log Z^{(j)}_{ℤp}(U) + F_{n+1}(U) - F_0(U) + 𝒥_{n+1}(U)`, with
`F_j = Σ_{𝒪 ≠ ℤp} F_{j,𝒪}` (`levelBlochFunctional`) and `𝒥_{n+1} = Σ_{j ≤ n} Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪`
(`levelBlochCurrentTerm`) formed with `h(U)`, `Q̃_j` and `D̄_j` (`sum_log_levelNormalisation_eq_add`
at these operators). -/
theorem sum_log_levelNormalisation_eq_add_levelBlochFunctional {n m : ℕ}
    (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1)))
    (ψ : ∀ j, H →+ Site (P.levelSize n m j)) (ψ₀ : AddChar H ℂ)
    {U : Config N (P.chainScales n m).size} (hU : LatticeKappa.IsGField G U)
    (hinv : ∀ j : Fin (n + 1), ∀ y ∈ ψ₀.ker, AverageHolo.act (((P.chainScales n m).cells (j + 1)
      (Nat.succ_le_succ j.is_le)).liftSymm (LatticeSymm.translation (φ j y))).bond U = U)
    (hl : ∀ j : Fin (n + 1),
      (P.levelUnitData n m j j.is_le U).config.AvgLoopsLtIn P.r (P.chainScales n m).L)
    (hd : ∀ j : Fin (n + 1), (P.levelUnitData n m j j.is_le U).HasMeanTransports)
    (hV : ∀ j : Fin (n + 1), IsRealUnitAverage G P.r (P.chainScales n m).L
      (P.levelUnitData n m j j.is_le U).config (P.levelSets n m j j.is_le).coarse)
    (hΓ : ∀ j : Fin (n + 1), (unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j j.is_le U) (P.levelSets n m j j.is_le).starBonds).PosDef) :
    ∑ j : Fin (n + 1), Real.log (P.levelNormalisation n m j j.is_le U) =
      ∑ j : Fin (n + 1), P.levelBlochLogNormalisation n m j j.is_le (φ j) ψ₀ U (ψ₀.blochPair 0) +
        (∑ O ∈ ψ₀.nonzeroBlochPairs, P.levelBlochFunctional n m ψ ψ₀ U (n + 1) O -
          ∑ O ∈ ψ₀.nonzeroBlochPairs, P.levelBlochFunctional n m ψ ψ₀ U 0 O +
          ∑ j ∈ range (n + 1), ∑ O ∈ ψ₀.nonzeroBlochPairs,
            P.levelBlochCurrentTerm n m φ ψ ψ₀ U j O) :=
  P.sum_log_levelNormalisation_eq_add φ ψ₀ hU hinv hl hd hV hΓ _ _ _ _ _

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
