module

public import CoreLean.WilsonLoop.Core.GaugeDefectForm
public import CoreLean.WilsonLoop.Core.HessianDefectAnalytic
public import CoreLean.WilsonLoop.Core.LandauOperatorFamilies
public import CoreLean.WilsonLoop.Core.LevelAverageVertexFamilies
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.LevelOperatorsSpacing
public import CoreLean.WilsonLoop.Core.LevelTopSplit
public import CoreLean.WilsonLoop.Core.UnitFormAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedInverse

/-!
# The four terms of the expansion of the transverse form of a level

Supplement `S-prop:top-level` (b) expands the form `Δ_k` of a level on the transverse fields, up to
the third order in the field `B` of the background `U = U(B)`, as

`(Q G Qᵀ)⁻¹ - 𝖺 - Hᵀ K H - Hᵀ K' C_G K' H`, `K' = K - Δ'_π` (`S-eq:top-expansion`),

with the propagator `G`, the minimiser `H` and the constrained covariance `C_G` of the Landau gauge
(`S-eq:pbg-propagators`), the Hessian difference `K = K(U, J)` (`S-eq:hessian-difference`) and the
current `J = J(U)`.  The proof of `S-eq:top-vertices` bounds the vertices of its first and second
order in four groups.  This file defines the operators of the expansion along the chain and the
four groups, as functions of the configuration, and proves that they are analytic near `U = 1`.

* the *analytic* term `(Q G Qᵀ)⁻¹ - 𝖺`;
* the *current* term `-H₁ᵀ K(1, J) H₁`, with the lifts and the gauge parameter at `U = 1`;
* the *quadratic* term `-H₁ᵀ K'(1, J) C_G K'(1, J) H₁`, with the operators at `U = 1`;
* the *mixed* term `-(Hᵀ K(U, J) H - H₁ᵀ K(1, J) H₁)`.

## Main definitions

* `ZeroCouplingSetting.levelUnitGaugeAction`, `levelUnitCurrent`: `D_U` and `J(U)` on the fine
  lattice in the units of the level `j`.
* `ZeroCouplingSetting.levelLandauCorrection`, `cosetLevelHessianDifference`: `Δ'_π(U, J)` and
  `K(U, J)` with an independent current.
* `ZeroCouplingSetting.levelLandauPrecision`, `levelLandauMinimiser`, `levelLandauCovariance`:
  `G⁻¹`, `H`, and `C_G` at `U = 1`.
* `ZeroCouplingSetting.levelAnalyticTerm`, `cosetLevelCurrentTerm`, `cosetLevelQuadraticTerm`,
  `cosetLevelMixedTerm`: the four terms, on the fields of the level `j`.

## Main statements

* `ZeroCouplingSetting.inner_levelLandauCorrection_self`: `⟨A, Δ'_π A⟩ = ⟨X(A), J⟩`, the form by
  which Core defines `Δ'_π`.
* `ZeroCouplingSetting.levelLandauPrecision_one`, `levelLandauMinimiser_one`: at `U = 1`,
  `G⁻¹ = Δ_𝖺(1)`, and `H` is its minimiser.
* `ZeroCouplingSetting.analyticAt_levelAnalyticTerm_apply`,
  `analyticAt_cosetLevelCurrentTerm_apply`, `analyticAt_cosetLevelQuadraticTerm_apply`,
  `analyticAt_cosetLevelMixedTerm_apply`: the terms are analytic along analytic families of
  configurations through `1`.

## Implementation notes

*Units.*  The operators of the chain act on `ℓ²` spaces without weights, isometric to the weighted
spaces of the source, in the units of the levels, where the fine spacing is `1`.  In the units of
the level `j` the fine spacing is `L^{-j}`, so that `D`, `𝐇` and `J` are `L^j`, `L^{2j}` and
`L^{3j}` times those of the chain.  All four terms are in the units of the level `j`.  They are not
an identity for the form `Δ̃_j` of the chain: that up to the third order in `B`, on the tested
fibres, the vertices of `P_T Δ̃_j P_T` are `L^{-2j}` times those of their sum is the open statement
`ZeroCouplingSetting.eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms`
(`Core/TopTermBounds.lean`).

*The gauge parameter.*  The source's `φ = (DᵀD)⁻¹ Dᵀ` is formed on the cosets `𝒪 ≠ ℤp`.  As in
`Core/LevelCosetOperators.lean` we use `(DᵀD + P₀)⁻¹ Dᵀ`, which agrees with it there and is analytic
near `U = 1`.

*The mixed term.*  The source takes from `Hᵀ K(U, J) H` the part of the first order in `J` and of
the first order in `U` elsewhere.  `K` is linear in `J` and `J(1) = 0`, so this is the second order
of the difference which defines `cosetLevelMixedTerm`, whose first order vanishes.

*Upstream's operators.*  On the complex forms of a pair upstream has `λ_A = G'RD^*A`, `Δ'_π`,
`G = (Δ_𝖺 - Δ'_π)⁻¹` and `H` as `PairConcrete.lamL`, `PairConcrete.DeltaPi` (linear in the current:
`PairConcrete.Data.deltaPiAt`), `PairConcrete.Gpi` and `PairConcrete.Hpi`.  The operators here are
their counterparts on the `𝔤`-valued forms along the chain; only the form of `Δ'_π` is compared
(`inner_levelLandauCorrection_self`).

## References

* Supplement `S-prop:top-level` (b), `S-eq:top-expansion`, `S-eq:top-vertices`,
  `S-eq:pbg-propagators`, `S-eq:hessian-difference`, `S-sec:symbols` ("The operators", "Cosets");
  Core `def:operators`, `def:landau-operators`(i), (ii), `def:current`.
-/

@[expose] public section

open LinearMap
open scoped Matrix.Norms.L2Operator Ring

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages
open SequenceOperators (aseq)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {H : Type*} [AddCommGroup H] [Fintype H]

/-! ### The operators in the units of a level -/

/-- **The covariant derivative `D_U` in the units of the level `j`**: `L^j` times that of the fine
lattice at the spacing `1`. -/
def levelUnitGaugeAction (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 lie (Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  (L : ℝ) ^ j • P.chainLevelGaugeAction n m U 0

/-- **The current `J(U)` in the units of the level `j`** (Core `def:current`(ii)): `L^{3j}` times
that of the fine lattice at the spacing `1`. -/
def levelUnitCurrent (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ j) ^ 3 • LieSpace.projForm1L2 lie _ (current 1 lie (P.towerConfig n m U))

/-- **The gauge parameter `λ = G'RDᵀ` of the Landau gauge** in the units of the level `j` (Core
`def:landau-operators`(i); `landauGaugeParameter`), with the averages `Q'` of the `0`-forms and the
constraint coefficient `𝖺_j`, `𝖺 = 1`. -/
def levelLandauParameter (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 lie (Site (P.levelSize n m 0)) :=
  landauGaugeParameter (P.levelUnitGaugeAction n m U j) (seqComp (P.chainLevelGaugeAverage n m U) j)
    (aseq 1 L j)

/-- **The operator `Δ'_π(U, J)`** with an independent current, in the units of the level `j` (Core
`def:landau-operators`(i)): the operator of the form of the Hessian difference at the gauge
parameter of the Landau gauge (`hessianDifferenceOperator`). -/
def levelLandauCorrection (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ)
    (J : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :=
  hessianDifferenceOperator (P.levelUnitGaugeAction n m U j) (P.levelLandauParameter n m U j)
    (hessianDefect lie (P.towerConfig n m U) J)

/-- **The operator `G⁻¹ = 𝐇 - Δ'_π + D R Dᵀ + QᵀQ`** at `U` and its current, in the units of the
level `j` (Supplement `S-eq:pbg-propagators`, `𝖺 = 1`; `landauOperator`). -/
def levelLandauPrecision (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :=
  landauOperator
    (((L : ℝ) ^ j) ^ 2 • levelHessian lie (P.towerConfig n m U) -
      P.levelLandauCorrection n m U j (P.levelUnitCurrent n m U j))
    (P.levelUnitGaugeAction n m U j) (seqComp (P.chainLevelStep n m U) j)
    (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j) 1

/-- **The minimiser `H = G Qᵀ (Q G Qᵀ)⁻¹`** at `U` (Supplement `S-eq:pbg-propagators`;
`LinearMap.constrainedMinimiser`). -/
def levelLandauMinimiser (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  (P.levelLandauPrecision n m U j).constrainedMinimiser (seqComp (P.chainLevelStep n m U) j)

/-- **The constrained covariance `C_G = G - G Qᵀ (Q G Qᵀ)⁻¹ Q G`** at `U = 1` (Supplement
`S-eq:pbg-propagators`; `LinearMap.constrainedCovariance`). -/
def levelLandauCovariance (n m j : ℕ) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :=
  (P.levelLandauPrecision n m 1 j).constrainedCovariance (seqComp (P.chainLevelStep n m 1) j)

/-- **The gauge parameter `φ = (DᵀD)⁻¹ Dᵀ` of the cosets** in the units of the level `j`, with the
ghost operator `DᵀD + P₀` of the cosets (`chainCosetGhostOperator`). -/
def cosetLevelGaugeParameter (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 lie (Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ j)⁻¹ • (P.chainCosetGhostOperator n m θ ψ₀ U)⁻¹ʳ ∘ₗ
    (P.chainLevelGaugeAction n m U 0).adjoint

/-- **The Hessian difference `K(U, J)` of the cosets** with an independent current, in the units of
the level `j` (Supplement `S-eq:hessian-difference`; `hessianDifferenceOperator` at the gauge
parameter `cosetLevelGaugeParameter`). -/
def cosetLevelHessianDifference (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ)
    (J : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :=
  hessianDifferenceOperator (P.levelUnitGaugeAction n m U j)
    (P.cosetLevelGaugeParameter n m θ ψ₀ U j) (hessianDefect lie (P.towerConfig n m U) J)

/-! ### The four terms -/

/-- **The analytic term** `(Q G Qᵀ)⁻¹ - 𝖺`, `𝖺 = 1`, of `S-eq:top-expansion`, in the units of the
level `j`. -/
def levelAnalyticTerm (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :=
  (P.levelLandauPrecision n m U j).blockFormInverse (seqComp (P.chainLevelStep n m U) j) - 1

/-- **The current term** `-H₁ᵀ K(1, J(U)) H₁` of `S-eq:top-expansion`: the operators at `U = 1`, the
current at `U`, in the units of the level `j`. -/
def cosetLevelCurrentTerm (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :=
  -((P.levelLandauMinimiser n m 1 j).adjoint ∘ₗ
    P.cosetLevelHessianDifference n m θ ψ₀ 1 j (P.levelUnitCurrent n m U j) ∘ₗ
      P.levelLandauMinimiser n m 1 j)

/-- **The operator `K'(1, J) = K(1, J) - Δ'_π(1, J)`** of `S-eq:top-expansion` at `U = 1`, linear in
the current `J`, in the units of the level `j`. -/
def cosetLevelPerturbation (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (j : ℕ) (J : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :=
  P.cosetLevelHessianDifference n m θ ψ₀ 1 j J - P.levelLandauCorrection n m 1 j J

/-- **The quadratic term** `-H₁ᵀ K' C_G K' H₁`, `K' = K'(1, J(U))`, of `S-eq:top-expansion`: the
operators at `U = 1`, the current at `U`, in the units of the level `j`. -/
def cosetLevelQuadraticTerm (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :=
  -((P.levelLandauMinimiser n m 1 j).adjoint ∘ₗ
    P.cosetLevelPerturbation n m θ ψ₀ j (P.levelUnitCurrent n m U j) ∘ₗ
      P.levelLandauCovariance n m j ∘ₗ
        P.cosetLevelPerturbation n m θ ψ₀ j (P.levelUnitCurrent n m U j) ∘ₗ
          P.levelLandauMinimiser n m 1 j)

/-- **The mixed term** `-(Hᵀ K(U, J(U)) H - H₁ᵀ K(1, J(U)) H₁)` of `S-eq:top-expansion`: what
`-Hᵀ K H` has besides the current term.  Since `K` is linear in the current, which vanishes at
`U = 1`, its first order vanishes and its second order is that of the first order in the current
and the first order in the operators `H`, `D`, `φ` and the transports of the defect. -/
def cosetLevelMixedTerm (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :=
  -((P.levelLandauMinimiser n m U j).adjoint ∘ₗ
      P.cosetLevelHessianDifference n m θ ψ₀ U j (P.levelUnitCurrent n m U j) ∘ₗ
        P.levelLandauMinimiser n m U j) - P.cosetLevelCurrentTerm n m θ ψ₀ U j

/-! ### At the trivial configuration -/

section One

variable {P} {n m j : ℕ}

/-- The current vanishes at `U = 1`. -/
@[simp]
theorem levelUnitCurrent_one : P.levelUnitCurrent n m 1 j = 0 := by
  rw [levelUnitCurrent, towerConfig_one, current_one, map_zero, smul_zero]

/-- `Δ'_π(U, 0) = 0`. -/
@[simp]
theorem levelLandauCorrection_zero (U : Config N (P.chainScales n m).size) :
    P.levelLandauCorrection n m U j 0 = 0 := by
  simp [levelLandauCorrection]

/-- **The form of `Δ'_π(U, J)`** (Core `def:landau-operators`(i), `eq:gauge-defect`):
`⟨A, Δ'_π A⟩ = ⟨X(A), J⟩`, with the gauge parameter `λ = G'RDᵀA` (`levelLandauParameter`),
`X(A)(b) = i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)] - i[λ(b_-), (D λ)(b)]`, and the fine spacing
`L^{-j}` in `D`, at the configurations with values in `G`.  The pairing is upstream's at the spacing
`1`, since the spaces here carry no weights.  Upstream defines `PairConcrete.DeltaPi` by this
form. -/
theorem inner_levelLandauCorrection_self {U : Config N (P.chainScales n m).size}
    (hU : LatticeKappa.IsGField G (P.towerConfig n m U))
    (J A : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    inner ℝ A (P.levelLandauCorrection n m U j J A) =
      (pair1 1 (LieSpace.valForm1L2 lie _ J)
        (PairConcrete.defect1 (P.towerConfig n m U)
            (LieSpace.valL2 lie _ (P.levelLandauParameter n m U j A))
            (LieSpace.valForm1L2 lie _ A) +
          PairConcrete.defect3 ((((L : ℝ) ^ j)⁻¹ : ℝ) : ℂ) (P.towerConfig n m U)
            (LieSpace.valL2 lie _ (P.levelLandauParameter n m U j A))
            (LieSpace.valL2 lie _ (P.levelLandauParameter n m U j A)))).re := by
  have hD : P.levelUnitGaugeAction n m U j =
      covariantDerivative lie ((((L : ℝ) ^ j)⁻¹ : ℝ) : ℂ) (P.towerConfig n m U) := by
    rw [covariantDerivative_ofReal_eq_inv_smul, inv_inv, levelUnitGaugeAction]
    congr 1
  rw [levelLandauCorrection, hD]
  exact inner_hessianDifferenceOperator_hessianDefect_self lie hU _ _ J A

/-- `𝖺_j` in the units of the level `j` and in those of the chain. -/
theorem pow_sq_mul_aseq_div (P : ZeroCouplingSetting G L) (j : ℕ) :
    ((L : ℝ) ^ j) ^ 2 * (aseq 1 L j / (L : ℝ) ^ (2 * j)) = aseq 1 L j := by
  rw [← pow_mul, mul_comm j 2, mul_div_cancel₀ _ (P.L_pow_pos _).ne']

/-- `Δ'_𝖺(1)` in the units of the level `j` is `L^{2j}` times that in the units of the chain
(`levelDeltaPOne`). -/
theorem constraintLaplacian_levelUnitGaugeAction_one :
    constraintLaplacian (P.levelUnitGaugeAction n m 1 j)
      (seqComp (P.chainLevelGaugeAverage n m 1) j) (aseq 1 L j) =
      ((L : ℝ) ^ j) ^ 2 • P.levelDeltaPOne n m j := by
  rw [levelDeltaPOne, ← constraintLaplacian_smul, P.pow_sq_mul_aseq_div, levelUnitGaugeAction]

/-- **At `U = 1` the operator `G⁻¹` is `Δ_𝖺(1)`** (Supplement, after `S-eq:pbg-propagators`): the
current and `Δ'_π` vanish, and in the units of the level `j` it is `L^{2j}` times the operator
`levelDeltaAOne` of the chain. -/
theorem levelLandauPrecision_one :
    P.levelLandauPrecision n m 1 j = ((L : ℝ) ^ j) ^ 2 • P.levelDeltaAOne n m j := by
  rw [levelDeltaAOne, ← landauOperator_smul (P.L_pow_pos j).ne', P.pow_sq_mul_aseq_div, ← pow_mul,
    mul_comm j 2, mul_inv_cancel₀ (P.L_pow_pos _).ne', levelLandauPrecision, levelUnitCurrent_one,
    levelLandauCorrection_zero, sub_zero, P.chainGaugeInvariantHessian_one_eq_levelHessian,
    ← pow_mul, mul_comm j 2, levelUnitGaugeAction, towerConfig_one]

/-- **At `U = 1` the minimiser `H` is that of the units of the chain**: it does not see the scale of
the form (`LinearMap.constrainedMinimiser_smul`). -/
theorem levelLandauMinimiser_one :
    P.levelLandauMinimiser n m 1 j =
      (P.levelDeltaAOne n m j).constrainedMinimiser (seqComp (P.chainLevelStep n m 1) j) := by
  rw [levelLandauMinimiser, levelLandauPrecision_one,
    constrainedMinimiser_smul (pow_ne_zero 2 (P.L_pow_pos j).ne')]

/-- `G⁻¹` is invertible at `U = 1`. -/
theorem isUnit_levelLandauPrecision_one (hj : j ≤ n + 1) :
    IsUnit (P.levelLandauPrecision n m 1 j) := by
  rw [levelLandauPrecision_one]
  exact (P.isUnit_levelDeltaAOne hj).smul (Units.mk0 _ (pow_ne_zero 2 (P.L_pow_pos j).ne'))

/-- `Q G Qᵀ` is invertible at `U = 1`. -/
theorem isUnit_averageCovariance_levelLandauPrecision_one (hj : j ≤ n + 1) :
    IsUnit ((P.levelLandauPrecision n m 1 j).averageCovariance
      (seqComp (P.chainLevelStep n m 1) j)) := by
  rw [levelLandauPrecision_one, averageCovariance_smul (pow_ne_zero 2 (P.L_pow_pos j).ne')]
  exact ((P.isPositive_levelDeltaAOne hj).isUnit_averageCovariance (P.isUnit_levelDeltaAOne hj)
    (P.surjective_seqComp_chainLevelStep_one m hj)).smul
      (Units.mk0 _ (inv_ne_zero (pow_ne_zero 2 (P.L_pow_pos j).ne')))

end One

/-! ### Analyticity -/

section Analytic

variable {P} {n m j : ℕ} {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → Config N (P.chainScales n m).size} {p₀ : E} (hV : Config.AnalyticFamilyAt V p₀)

include hV in
/-- **The current is analytic** along analytic families of configurations. -/
theorem analyticAt_levelUnitCurrent :
    AnalyticAt ℝ (fun p ↦ P.levelUnitCurrent n m (V p) j) p₀ :=
  (((LieSpace.projForm1L2 lie _).toContinuousLinearMap.analyticAt _).comp
    (Config.AnalyticFamilyAt.analyticAt_current lie (P.analyticAt_towerConfig_apply hV)
      1)).fun_const_smul (c := ((L : ℝ) ^ j) ^ 3)

variable (h1 : V p₀ = 1)
include hV h1

/-- `D_U` in the units of the level is analytic along analytic families through `1`. -/
theorem analyticAt_levelUnitGaugeAction_apply (f : LieSpace.L2 lie (Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.levelUnitGaugeAction n m (V p) j f) p₀ :=
  (analyticAt_chainLevelGaugeAction_apply hV h1 (Nat.zero_le _) f).fun_const_smul
    (c := (L : ℝ) ^ j)

/-- The averages of the `0`-forms along the chain are analytic along analytic families
through `1`. -/
theorem analyticAt_seqComp_chainLevelGaugeAverage_apply (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ seqComp (P.chainLevelGaugeAverage n m (V p)) j f) p₀ :=
  analyticAt_seqComp_levelGaugeAverage_apply lie P.isLogRadius.pos P.isLogRadius.lt_one.le
    (P.analyticAt_towerConfig_apply hV) (by rw [h1, towerConfig_one]) (P.le_chainScales_k m hj) f

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hV in
private theorem isUnit_constraintLaplacian_of_eq_one :
    IsUnit (constraintLaplacian (P.levelUnitGaugeAction n m (V p₀) j)
      (seqComp (P.chainLevelGaugeAverage n m (V p₀)) j) (aseq 1 L j)) := by
  rw [h1, constraintLaplacian_levelUnitGaugeAction_one]
  exact (P.isUnit_levelDeltaPOne n m j).smul (Units.mk0 _ (pow_ne_zero 2 (P.L_pow_pos j).ne'))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hV in
private theorem surjective_average_of_eq_one (hj : j ≤ n + 1) :
    Function.Surjective (seqComp (P.chainLevelGaugeAverage n m (V p₀)) j) := by
  rw [h1]
  exact P.surjective_seqComp_chainLevelGaugeAverage_one hj

/-- **`Δ'_π(U, J)` is analytic** along analytic families of configurations through `1` and of
currents. -/
theorem analyticAt_levelLandauCorrection_apply (hj : j ≤ n + 1)
    {J : E → LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))} (hJ : AnalyticAt ℝ J p₀)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.levelLandauCorrection n m (V p) j (J p) f) p₀ := by
  refine AnalyticAt.hessianDifferenceOperator_apply (analyticAt_levelUnitGaugeAction_apply hV h1)
    (fun x ↦ ?_) (analyticAt_hessianDefect_apply lie (P.analyticAt_towerConfig_apply hV) hJ) f
  exact AnalyticAt.landauGaugeParameter_apply (analyticAt_levelUnitGaugeAction_apply hV h1)
    (analyticAt_seqComp_chainLevelGaugeAverage_apply hV h1 hj)
    (isUnit_constraintLaplacian_of_eq_one h1) (surjective_average_of_eq_one h1 hj) x

/-- **`G⁻¹` is analytic** along analytic families of configurations through `1`. -/
theorem analyticAt_levelLandauPrecision_apply (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.levelLandauPrecision n m (V p) j f) p₀ :=
  AnalyticAt.landauOperator_apply
    (fun x ↦ ((analyticAt_levelHessian_apply lie (P.analyticAt_towerConfig_apply hV)
      x).fun_const_smul (c := ((L : ℝ) ^ j) ^ 2)).sub
        (analyticAt_levelLandauCorrection_apply hV h1 hj (analyticAt_levelUnitCurrent hV) x))
    (analyticAt_levelUnitGaugeAction_apply hV h1) (analyticAt_seqComp_chainLevelStep_apply hV h1 hj)
    (analyticAt_seqComp_chainLevelGaugeAverage_apply hV h1 hj)
    (isUnit_constraintLaplacian_of_eq_one h1) (surjective_average_of_eq_one h1 hj) f

/-- `(Q G Qᵀ)⁻¹` is analytic along analytic families of configurations through `1`. -/
private theorem analyticAt_blockFormInverse_apply (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ (P.levelLandauPrecision n m (V p) j).blockFormInverse
      (seqComp (P.chainLevelStep n m (V p)) j) f) p₀ := by
  refine AnalyticAt.linearMap_ringInverse (AnalyticAt.linearMap_averageCovariance
    (analyticAt_levelLandauPrecision_apply hV h1 hj)
    (by rw [h1]; exact isUnit_levelLandauPrecision_one hj)
    (analyticAt_seqComp_chainLevelStep_apply hV h1 hj)) ?_ f
  rw [h1]
  exact isUnit_averageCovariance_levelLandauPrecision_one hj

/-- **The minimiser `H` is analytic** along analytic families of configurations through `1`. -/
theorem analyticAt_levelLandauMinimiser_apply (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.levelLandauMinimiser n m (V p) j f) p₀ :=
  AnalyticAt.linearMap_comp (AnalyticAt.linearMap_ringInverse
      (analyticAt_levelLandauPrecision_apply hV h1 hj)
      (by rw [h1]; exact isUnit_levelLandauPrecision_one hj))
    (AnalyticAt.linearMap_comp
      (AnalyticAt.linearMap_adjoint (analyticAt_seqComp_chainLevelStep_apply hV h1 hj))
      (analyticAt_blockFormInverse_apply hV h1 hj)) f

variable (θ ψ₀)

/-- **The gauge parameter `φ` of the cosets is analytic** along analytic families of configurations
through `1`. -/
theorem analyticAt_cosetLevelGaugeParameter_apply
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelGaugeParameter n m θ ψ₀ (V p) j f) p₀ :=
  (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_ringInverse
      (analyticAt_chainCosetGhostOperator_apply θ ψ₀ hV)
      (by rw [h1]; exact isUnit_chainCosetGhostOperator_one θ ψ₀))
    (AnalyticAt.linearMap_adjoint (analyticAt_chainLevelGaugeAction_apply hV h1 (Nat.zero_le _)))
    f).fun_const_smul (c := ((L : ℝ) ^ j)⁻¹)

/-- **`K(U, J)` is analytic** along analytic families of configurations through `1` and of
currents. -/
theorem analyticAt_cosetLevelHessianDifference_apply
    {J : E → LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))} (hJ : AnalyticAt ℝ J p₀)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelHessianDifference n m θ ψ₀ (V p) j (J p) f) p₀ :=
  AnalyticAt.hessianDifferenceOperator_apply (analyticAt_levelUnitGaugeAction_apply hV h1)
    (analyticAt_cosetLevelGaugeParameter_apply θ ψ₀ hV h1)
    (analyticAt_hessianDefect_apply lie (P.analyticAt_towerConfig_apply hV) hJ) f

omit θ ψ₀ in
/-- **The analytic term is analytic** along analytic families of configurations through `1`. -/
theorem analyticAt_levelAnalyticTerm_apply (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.levelAnalyticTerm n m (V p) j f) p₀ :=
  (analyticAt_blockFormInverse_apply hV h1 hj f).sub analyticAt_const

omit h1 in
/-- **The current term is analytic** along analytic families of configurations. -/
theorem analyticAt_cosetLevelCurrentTerm_apply
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelCurrentTerm n m θ ψ₀ (V p) j f) p₀ := by
  have hK : ∀ x, AnalyticAt ℝ (fun p ↦
      P.cosetLevelHessianDifference n m θ ψ₀ 1 j (P.levelUnitCurrent n m (V p) j) x) p₀ :=
    analyticAt_cosetLevelHessianDifference_apply θ ψ₀ (V := fun _ ↦ 1)
      (fun _ _ ↦ analyticAt_const) rfl (analyticAt_levelUnitCurrent hV)
  have hL := AnalyticAt.linearMap_comp hK (g := fun _ ↦ P.levelLandauMinimiser n m 1 j)
    fun _ ↦ analyticAt_const
  have hC := AnalyticAt.linearMap_comp (f := fun _ ↦ (P.levelLandauMinimiser n m 1 j).adjoint)
    (fun _ ↦ analyticAt_const) hL f
  simp only [cosetLevelCurrentTerm, LinearMap.neg_apply]
  refine AnalyticAt.fun_neg ?_
  with_reducible exact hC

omit h1 in
/-- **The quadratic term is analytic** along analytic families of configurations. -/
theorem analyticAt_cosetLevelQuadraticTerm_apply (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelQuadraticTerm n m θ ψ₀ (V p) j f) p₀ := by
  have hK : ∀ x, AnalyticAt ℝ
      (fun p ↦ P.cosetLevelPerturbation n m θ ψ₀ j (P.levelUnitCurrent n m (V p) j) x) p₀ :=
    fun x ↦ (analyticAt_cosetLevelHessianDifference_apply θ ψ₀ (V := fun _ ↦ 1)
      (fun _ _ ↦ analyticAt_const) rfl (analyticAt_levelUnitCurrent hV) x).sub
      (analyticAt_levelLandauCorrection_apply (V := fun _ ↦ 1) (fun _ _ ↦ analyticAt_const) rfl hj
        (analyticAt_levelUnitCurrent hV) x)
  have h₁ := AnalyticAt.linearMap_comp hK (g := fun _ ↦ P.levelLandauMinimiser n m 1 j)
    fun _ ↦ analyticAt_const
  have h₂ := AnalyticAt.linearMap_comp (f := fun _ ↦ P.levelLandauCovariance n m j)
    (fun _ ↦ analyticAt_const) h₁
  have h₃ := AnalyticAt.linearMap_comp (f := fun _ ↦ (P.levelLandauMinimiser n m 1 j).adjoint)
    (fun _ ↦ analyticAt_const) (AnalyticAt.linearMap_comp hK h₂) f
  simp only [cosetLevelQuadraticTerm, LinearMap.neg_apply]
  refine AnalyticAt.fun_neg ?_
  with_reducible exact h₃

/-- **The mixed term is analytic** along analytic families of configurations through `1`. -/
theorem analyticAt_cosetLevelMixedTerm_apply (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelMixedTerm n m θ ψ₀ (V p) j f) p₀ := by
  have hH : ∀ x, AnalyticAt ℝ (fun p ↦ P.levelLandauMinimiser n m (V p) j x) p₀ :=
    analyticAt_levelLandauMinimiser_apply hV h1 hj
  have hK : ∀ x, AnalyticAt ℝ (fun p ↦
      P.cosetLevelHessianDifference n m θ ψ₀ (V p) j (P.levelUnitCurrent n m (V p) j) x) p₀ :=
    analyticAt_cosetLevelHessianDifference_apply θ ψ₀ hV h1 (analyticAt_levelUnitCurrent hV)
  have hC := AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hH)
    (AnalyticAt.linearMap_comp hK hH) f
  have h₁ := analyticAt_cosetLevelCurrentTerm_apply (j := j) θ ψ₀ hV f
  simp only [cosetLevelMixedTerm, LinearMap.sub_apply, LinearMap.neg_apply]
  refine AnalyticAt.fun_sub (AnalyticAt.fun_neg ?_) ?_
  · with_reducible exact hC
  · with_reducible exact h₁

end Analytic

end ZeroCouplingSetting

end CoreLean.WilsonLoop
