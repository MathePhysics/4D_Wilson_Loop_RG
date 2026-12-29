module

public import CoreLean.WilsonLoop.Core.LevelSecondOrderConfig
public import CoreLean.WilsonLoop.Core.LevelSlotBilinear
public import CoreLean.WilsonLoop.Core.RelativeAverageBondLocal

/-!
# The second-order part of the averages of a level at `U = 1`, step by step

The second-order part `𝖢^{(2)}(1)` of the averages of the first `j` levels is, up to the factor
`a₀ L^{-j} / 2`, the second derivative `S_j` of the dimensionless form `B^{(j)}` at `0`.  It
satisfies `S_{j+1}(A, A') = L^{-2j} C(Q̄_j A, Q̄_j A') + L⁻¹ Q̃_j S_j(A, A')`, with `Q̄_j` the
linear average of the first `j` levels, `Q̃_j` that of one step, and `C` the bilinear map of one
step, whose coefficients are the same for all the levels and all the tori.

## Main definitions

* `relLogSecond`: the coefficients of `C`.
* `ZeroCouplingSetting.levelStepSecond`: the bilinear map `C` of one step.
* `ZeroCouplingSetting.levelAverageSecond`: the second derivative `S_j`.

## Main statements

* `ZeroCouplingSetting.levelAverageSecond_succ`: the recursion.
* `ZeroCouplingSetting.levelSecondOrderAt_one`: `𝖢^{(2)}(1)` in terms of `S_j`.

## References

* Core `def:landau-operators`(iii), `prop:relative-average`(viii), `eq:composite-linear-part`.
  Supplement `S-sec:symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace GridMaps LatticePaths Lattices MultiscaleAverages PairConcrete
  RemainderLink SequenceAverages SequenceIndex

section Coefficients

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The coefficients of the second-order part of one step of the averages at `1`** (Core
`prop:relative-average`(viii), `def:landau-operators`(iii)): the second derivative at `0` of the
relative average of the reference torus at the bond in the direction `μ`, on the `𝔤`-valued fields,
projected onto `𝔤`. -/
def relLogSecond (h : ℕ) (μ : Fin 4) :
    (Fin 4 × Site (4 * h + 2) → LieSpace hG) →ₗ[ℝ]
      (Fin 4 × Site (4 * h + 2) → LieSpace hG) →ₗ[ℝ] LieSpace hG :=
  relLogSecondAt hG h 1 μ

end Coefficients

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **The second-order part of one step of the averages** from the level `j` to the level `j + 1`
(Core `prop:relative-average`(viii)): the bilinear map of the coefficients `relLogSecond` on the
bonds of the reference torus, read around the blocks. -/
def levelStepSecond (n m j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  P.levelSlotBilinear Prod.fst
    (fun s ↦ AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2)
    (relLogSecond h𝔤 ((L - 1) / 2)) n m j

/-- The second-order part of one step at `V = 1` has the coefficients `relLogSecond`. -/
theorem levelStepSecondAt_one (n m j : ℕ) :
    P.levelStepSecondAt n m j 1 = P.levelStepSecond n m j := by
  refine LinearMap.ext₂ fun A A' ↦ PiLp.ext fun b ↦ ?_
  rw [levelStepSecondAt, secondDerivL2_apply, LieSpace.ofLp_projForm1L2_apply,
    fderiv_fderiv_Phi_apply (isRealStep_one h𝔤 G.isClosed_mats).anLevel
      (analyticAt_relLogOneCoeff _ _)]
  rfl

/-- **The second derivative `S_j` of `B^{(j)}` at `0`**, on the `𝔤`-valued forms, at `U = 1` (Core
`def:landau-operators`(iii)). -/
def levelAverageSecond (n m j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  P.levelAverageSecondAt n m j 1

@[simp]
theorem levelAverageSecond_zero (n m : ℕ) : P.levelAverageSecond n m 0 = 0 :=
  P.levelAverageSecondAt_zero n m 1

/-- **The steps of the averages at `U = 1` are real.** -/
theorem hasRealSteps_one {n j : ℕ} (m : ℕ) (hj : j ≤ n + 2) : P.HasRealSteps n m j 1 :=
  fun i hi ↦ by
    rw [Mpow_inBall_one (by rw [chainScales_k]; omega)]
    exact isRealStep_one h𝔤 G.isClosed_mats

/-- One step at `U = 1` on the values of a `𝔤`-valued field. -/
theorem valForm1L2_chainLevelStep_one {n j : ℕ} (m : ℕ) (hj : j ≤ n + 1)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    valForm1L2 h𝔤 _ (P.chainLevelStep n m 1 j A) = (L : ℂ) ^ 2 •
      Qstep (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j 1
        (valForm1L2 h𝔤 _ A) := by
  have h := HasRealSteps.valForm1L2_chainLevelStep (P := P) (V := 1) (j := j)
    (by rw [towerConfig_one]; exact P.hasRealSteps_one m (by omega)) A
  rwa [towerConfig_one, Mpow_inBall_one (by rw [chainScales_k]; omega)] at h

/-- **The recursion of the second-order part of the averages at `U = 1`** (Core
`def:landau-operators`(iii), `eq:composite-linear-part`). -/
theorem levelAverageSecond_succ {n j : ℕ} (m : ℕ) (hj : j ≤ n)
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.levelAverageSecond n m (j + 1) A A' =
      ((L : ℝ) ^ (2 * j))⁻¹ • P.levelStepSecond n m j (seqComp (P.chainLevelStep n m 1) j A)
          (seqComp (P.chainLevelStep n m 1) j A') +
        (L : ℝ)⁻¹ • P.chainLevelStep n m 1 j (P.levelAverageSecond n m j A A') := by
  have h := HasRealSteps.levelAverageSecondAt_succ (P := P) (V := 1) (j := j)
    (by rw [towerConfig_one]; exact P.hasRealSteps_one m (by omega)) A A'
  rwa [towerConfig_one, P.chainLevelConfig_one (hj.trans n.le_succ), levelStepSecondAt_one] at h

/-- **The second-order part of the averages of a level at `U = 1`** (Core
`def:landau-operators`(iii)): `𝖢^{(2)}(1) = (a₀ L^{-j} / 2) S_j`, `a₀ = L^{-(n+1)}`, read on the
bonds of the unit lattice of the level. -/
theorem levelSecondOrderAt_one {n j : ℕ} (m : ℕ) (hj : j ≤ n)
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.levelSecondOrderAt n m j hj 1 A A' = (2 * (L : ℝ) ^ (n + 1) * (L : ℝ) ^ j)⁻¹ •
      (P.levelUnitForm1L2 n m j hj).symm (P.levelAverageSecond n m j A A') := by
  rw [P.levelSecondOrderAt_eq_levelAverageSecondAt hj
    (P.hasRealSteps_one m (by omega)).contDiffAt_Bseq]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
