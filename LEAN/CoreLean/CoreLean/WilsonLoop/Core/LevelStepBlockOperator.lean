module

public import CoreLean.WilsonLoop.Core.CompressedDrazinReal
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator
public import CoreLean.WilsonLoop.Core.LevelLandauOperatorBlocks
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsNearOne
public import CoreLean.WilsonLoop.Core.StepBlockOperatorRealForm
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.Core.StepG1RealForm
public import CoreLean.WilsonLoop.Core.WindowIdentity
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageCovarianceDrazin

/-!
# The block operator of a step at the current `0` in the operators of the chain

The first term of the form `Δ^{(k)}(U, 0)` of the step `j + 1` at the current `0` (Supplement
`S-prop:current-terms`(b), `S-eq:step-form`; `stepUnitForm`) is `⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B⟩`, with
`G₁ = G₁(U, 0) = (h + D R D^* + 𝖺 Q^*Q)⁻¹` (`PairConcrete.Data.stepG1`, `S-eq:g-one-inverse`) and
the block operator `PairConcrete.blockOperatorOf`, built with the compressed (Drazin) inverses.  On
the `𝔤`-valued `ℓ²` functions on the bonds of the layer `T^{(j)}`, in the units of the levels, it is
`a₀⁻²` times the operator `(Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}` of the chain (`levelBlockOperator`), with
`Δ_𝖺(U) = h(U) + D̄₀ R(U) D̄₀ᵀ + L^{-2j} Q̃ᵀQ̃` (`levelDeltaA`), `Q̃ = Q̃_{j-1}(U) ⋯ Q̃_0(U)` and
`P̃ = P̃_{j-1}(U) ⋯ P̃_0(U)` the composites of the steps and of the coarse gauge averages, and the
Drazin inverses `ᴰ` (`LinearMap.drazinBlockFormInverse`).  This is an algebraic identity: no minimum
and no invertibility enter.  At `U = 1` it is
`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`.

The identity is the composite of three facts:

* the averages of the old sequence are `L^{-2j}` times the composites of the steps of the chain,
  where the steps preserve `𝔤` (`Lattices.SeqDom.IsFull.compressL2_Qseq_eq_seqComp`,
  `Lattices.SeqDom.IsFull.compressL2_Qpseq_eq_seqComp`), which they do near `U = 1`
  (`MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_nhds_one`,
  `MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_nhds_one`), so near `B = 0` at the fields of
  the window (`eventually_preservesLie_levelUnitData_windowConfig`);
* `G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q` has the real form `a₀⁻² Δ_𝖺(U)`
  (`Lattices.SeqDom.IsFull.piFun_stepG1Inv_zero_valL2`);
* on a full sequence `(Q T^♯ Q^*)^♯ - 𝖺` is `(Q̃ T_ℝᴰ Q̃ᵀ)ᴰ - 𝖺 a_j^{-2}` for every operator `T`
  with a real form `T_ℝ` (`Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin`).

The operator `levelBlockOperator` is the form `Δ_j` of the level (`levelForm`) where the operators
of the level are a linear gauge setting (Supplement `S-eq:linear-setting`;
`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`): on the Bloch blocks of the cosets
`𝒪 ≠ ℤp` (`blochBlockMap_levelBlockOperator_eq_levelBlochForm`,
`eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig`).  There the Drazin
inverses are the inverses; the Drazin inverses commute with the blocks
(`blochBlockMap_levelBlockOperator`), so that only the blocks need to be invertible.

## Implementation notes

The source writes `(Q G₁ Q^*)⁻¹` with inverses, and applies `S-lem:top-representation` to it on the
whole torus (Supplement `S-prop:current-terms`(b): "the argument of Lemma `lem:top-representation`
gives `⟨B', Δ^{(k)}(U, 0) B'⟩ = ⟨B', Δ_k B'⟩ + 𝐆^{(2)}(B')`"), and its `𝓕(U, j)` is the logarithm
of a determinant on the whole torus; but it establishes the hypotheses `S-eq:linear-setting` of
the identity only on the blocks `X_𝒪`, `𝒪 ≠ ℤp` (`S-sec:symbols`, "Cosets"): they fail at `U = 1`
on the coset `ℤp`.  Here the inverses are the Drazin inverses, which are the inverses wherever
these exist, and need no invertibility on the whole torus; the identity with `Δ_j` is proved on
the blocks `𝒪 ≠ ℤp`.  On the block `ℤp` at `U(B)` nothing is asserted (see `levelBlockOperator`).

## Main definitions

* `ZeroCouplingSetting.levelDeltaA`, `ZeroCouplingSetting.levelBlockOperator`: `Δ_𝖺(U)` and
  `(Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}` of the level `j` at `U` in the operators of the chain;
  `levelDeltaAOne`, `levelBlockOperatorOne` at `U = 1`.

## Main statements

* `ZeroCouplingSetting.isSymmetric_levelDeltaA`,
  `ZeroCouplingSetting.isSymmetric_levelBlockOperator`: `Δ_𝖺(U)` and the block operator are
  symmetric at every configuration.
* `ZeroCouplingSetting.isKerIntertwining_levelBlockOperator`: the block operator commutes with the
  translations `T_p` at a configuration fixed by them.
* `ZeroCouplingSetting.eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig`:
  **`(Q G₁(U, 0) Q^*)^♯ - 𝖺 = a₀⁻² levelBlockOperator(U)`** on the bonds of `T^{(j)}`, near `B = 0`
  at the fields of the window.
* `ZeroCouplingSetting.eventually_preservesLie_levelUnitData_windowConfig`: near `B = 0` the
  field of the level is a `G`-field with transports, and its steps and block averages preserve `𝔤`.
* `ZeroCouplingSetting.blochBlockMap_levelBlockOperator_eq_levelBlochForm`,
  `ZeroCouplingSetting.eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig`:
  on the blocks `𝒪 ≠ ℤp`, `Δ_{j,O}` is the block of `levelBlockOperator(U)`.

## References

* Supplement `S-lem:top-representation`, `S-prop:current-terms`(b), `S-eq:step-form`,
  `S-eq:g-one-inverse`, `S-eq:linear-setting`, `S-sec:symbols` ("Cosets"); Core `def:operators`(iv),
  `def:landau-operators`(iv), `eq:unit-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace Filter Topology
open Representation SequenceOperators MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **`Δ_𝖺(U) = h(U) + D̄₀ R(U) D̄₀ᵀ + L^{-2j} Q̃ᵀQ̃` of the level `j` at `U`, in the units of the
levels**, in the operators of the chain, with `𝖺 = 1`, the gauge invariant Hessian
`h(U) = (1 - Π_D) 𝐇(U) (1 - Π_D)`, the coarse gauge action `D̄₀(U)` of the level `0` and the
composites `Q̃ = Q̃_{j-1}(U) ⋯ Q̃_0(U)`, `P̃ = P̃_{j-1}(U) ⋯ P̃_0(U)`: the real form of
`G₁(U, 0)⁻¹ = h + D R D^* + 𝖺 Q^*Q` (Supplement `S-eq:g-one-inverse` at `j = 0`, where `X(U, 0)`
vanishes; `S-eq:gauge-invariant-hessian`, `S-prop:current-terms`(b)).  It is built on `h(U)`, not
on the Hessian `Δ(U) = 𝐇 = h + K` of the operator `Δ_𝖺` of Core `def:operators`(iv) (upstream's
`levelLandauPrecision`): the two differ by `K = 𝐇 - h` (`S-eq:hessian-difference`, at the current
`J(U)`), and agree at `U = 1`, where `J(1) = 0` and this is `levelDeltaAOne` (`levelDeltaA_one`). -/
def levelDeltaA (n m j : ℕ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m 0))) :=
  landauOperator (P.chainGaugeInvariantHessian n m U) (P.chainLevelGaugeAction n m U 0)
    (seqComp (P.chainLevelStep n m U) j) (seqComp (P.chainLevelGaugeAverage n m U) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j)) ((L : ℝ) ^ (2 * j))⁻¹

/-- **The block operator `(Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}` of the level `j` at `U`, in the units of the
levels** (Core `eq:unit-form`), in the operators of the chain, with the Drazin inverses `ᴰ`
(`LinearMap.drazinBlockFormInverse`): `a₀⁻²` times it is `(Q G₁(U, 0) Q^*)^♯ - 𝖺` with the
compressed inverses `♯` (`eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig`), and on
the blocks of the cosets `𝒪 ≠ ℤp` it is the form `Δ_j` of the level
(`blochBlockMap_levelBlockOperator_eq_levelBlochForm`).  The Drazin inverses are the inverses
where `Δ_𝖺(U)` and `Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ` are invertible (`LinearMap.drazinBlockFormInverse_of_isUnit`),
as at `U = 1`, where this is `levelBlockOperatorOne` (`levelBlockOperator_one`), and on the blocks
`𝒪 ≠ ℤp` near `U = 1`.  They are taken on the whole torus, where the invertibility is not known
(Supplement `S-sec:symbols`, "Cosets": the linear setting fails on the coset `ℤp`), and commute
with the blocks (`Representation.IsKerIntertwining.blochBlockMap_drazinBlockFormInverse`).

On the block of the coset `ℤp` at `U(B)`, `B ≠ 0`, nothing is asserted: the Drazin inverses there
are generalised inverses, discontinuous where the rank changes.  A later use on that block (the
Supplement's whole-torus determinant `𝓕(U, j)`, `S-prop:current-terms`(b), or its regularity in
the proof of `S-prop:one-loop-window`) has to prove the invertibility there first.  This is a
tentative point about the source, which treats that block as regular. -/
def levelBlockOperator (n m j : ℕ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m j))) :=
  LinearMap.drazinBlockFormInverse (P.levelDeltaA n m j U) (seqComp (P.chainLevelStep n m U) j) -
    ((L : ℝ) ^ (2 * j))⁻¹ • LinearMap.id

theorem levelDeltaA_one (n m j : ℕ) : P.levelDeltaA n m j 1 = P.levelDeltaAOne n m j :=
  rfl

/-- **`Δ_𝖺(U)` is symmetric** at every configuration: `h(U)` is
(`isSymmetric_gaugeInvariantHessian`), and so is the projection `R(U)`
(`isSymmetric_landauProjection`). -/
theorem isSymmetric_levelDeltaA (n m j : ℕ) (U : Config N (P.chainScales n m).size) :
    (P.levelDeltaA n m j U).IsSymmetric :=
  isSymmetric_landauOperator (isSymmetric_gaugeInvariantHessian hG _)

/-- **The block operator `(Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}` is symmetric** at every configuration:
`Δ_𝖺(U)` is (`isSymmetric_levelDeltaA`), and so are the operators `(Q Tᴰ Qᵀ)ᴰ` of symmetric `T`
(`LinearMap.IsSymmetric.drazinBlockFormInverse`); at `U = 1` this is
`isSymmetric_levelBlockOperatorOne`. -/
theorem isSymmetric_levelBlockOperator (n m j : ℕ) (U : Config N (P.chainScales n m).size) :
    (P.levelBlockOperator n m j U).IsSymmetric :=
  ((P.isSymmetric_levelDeltaA n m j U).drazinBlockFormInverse _).sub
    (LinearMap.IsSymmetric.id.smul (conj_trivial _))

/-- **`Δ_𝖺(U)` is the Landau operator of the pair of the level** (`PairConcrete.Data`): of the gauge
invariant Hessian and the gauge action at the configuration of the pair, with the composites of
the steps and of the gauge averages of the old sequence of the level, with `𝖺 = 1`; the real form
of `G₁(U, 0)⁻¹` (`Lattices.SeqDom.IsFull.piFun_stepG1Inv_zero_valL2`). -/
theorem levelDeltaA_eq_landauOperator (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    P.levelDeltaA n m j U =
      landauOperator (gaugeInvariantHessian hG (P.levelUnitData n m j hj U).pair.U)
        (covariantDerivative hG 1 (P.levelUnitData n m j hj U).pair.U)
        (seqComp (levelStep hG (SequenceAverages.hS (P.levelSeq n m j hj))
          (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k (P.levelUnitData n m j hj U).pair.inN
          (P.levelUnitData n m j hj U).pair.log (P.levelUnitData n m j hj U).pair.U) j)
        (seqComp (levelGaugeAverage hG (SequenceAverages.hS (P.levelSeq n m j hj))
          (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k (P.levelUnitData n m j hj U).pair.inN
          (P.levelUnitData n m j hj U).pair.log (P.levelUnitData n m j hj U).pair.U) j)
        (aseq (P.levelUnitData n m j hj U).pair.aa (P.levelSeq n m j hj).L j /
          ((P.levelSeq n m j hj).L : ℝ) ^ (2 * j))
        ((P.levelUnitData n m j hj U).pair.aa / ((P.levelSeq n m j hj).L : ℝ) ^ (2 * j)) := by
  rw [levelDeltaA, chainLevelGaugeAction, levelGaugeAction_zero, ← one_div]
  rfl

/-- At `U = 1` the block operator is `levelBlockOperatorOne`: `Δ_𝖺(1)` is positive definite
(`isPositive_levelDeltaAOne`, `isUnit_levelDeltaAOne`) and `Q̃(1)` is onto, so that the Drazin
inverses are the inverses. -/
theorem levelBlockOperator_one (n m : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    P.levelBlockOperator n m j 1 = P.levelBlockOperatorOne n m j := by
  rw [levelBlockOperator, levelBlockOperatorOne, levelDeltaA_one,
    LinearMap.drazinBlockFormInverse_of_isUnit (P.isUnit_levelDeltaAOne hj)
      ((P.isPositive_levelDeltaAOne hj).isUnit_averageCovariance (P.isUnit_levelDeltaAOne hj)
        (P.surjective_seqComp_chainLevelStep_one m hj))]

variable {P}

/-! ### The step at `U(B)` near `B = 0` -/

open SequenceAverages in
/-- **At `U(B)`, `B` near `0`, the averages of the old sequence of a level preserve `𝔤`** (Core
`def:operators`(i), `eq:block-average`, `prop:relative-average`(i), `lem:average-domain`(ii)): in
the regime, on every torus of the chain, at every level `j ≤ n` and every label `q` of
`T^{(n+1)}`, for `B` near `0` the configuration `U` of the pair of the level at `U(B)`
(`windowConfig`) has its values in `G`, the transports of its averages lie in `G`, and the steps
`Q(M^i(U))` and the block averages `Q'(M^i(U))`, `i < j`, preserve the `𝔤`-valued forms.  `U(B)`
tends to `1` (`eventually_tendsto_chainLandauConfig`), near which these hold
(`SequenceOperators.eventually_hasTransportsIn_nhds_one`,
`MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_nhds_one`,
`MultiscaleAverages.eventually_QpStep_Mpow_mem_lie_nhds_one`). -/
theorem eventually_preservesLie_levelUnitData_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
          LatticeKappa.IsGField G (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U ∧
          HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU
            (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U ∧
          StepsPreserveLie G (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT
            (P.levelSeq n m j hj).k (Average.InBall P.r) Average.logU
            (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U j ∧
          BlockAveragesPreserveLie G (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT
            (P.levelSeq n m j hj).k (Average.InBall P.r) Average.logU
            (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.U j := by
  filter_upwards [eventually_tendsto_chainLandauConfig] with P hT n m j hj q
  have hw : Tendsto (planeWaveAverage (LieSpace hG) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace hG) q).continuous.tendsto 0
  have ht : Tendsto (fun B ↦ (P.windowConfig n m q B).cast (P.size_eq_N0_levelSeq n m j hj))
      (𝓝 0) (𝓝 1) :=
    ((Config.continuous_cast (P.size_eq_N0_levelSeq n m j hj)).tendsto' 1 1
      (Config.cast_one _)).comp ((hT n m).comp hw)
  have hk := (P.isFull_levelSeq n m j hj).le_k
  filter_upwards [hw.eventually (P.eventually_isGField_chainLandauConfig n m),
    ht.eventually (eventually_hasTransportsIn_nhds_one P.isLogRadius (P.levelSeq n m j hj)),
    ht.eventually (eventually_Qstep_Mpow_mem_lie_nhds_one hG P.isLogRadius
      fun _ hi ↦ (P.chainScales n m).four_mul_blockRadius_add_four_le_nn hi),
    ht.eventually (eventually_QpStep_Mpow_mem_lie_nhds_one hG P.isLogRadius _ _ _)]
    with B hV hTr hQ hQp
  have hV' := (LatticeKappa.isGField_cast (P.size_eq_N0_levelSeq n m j hj)).2 hV
  exact ⟨hV', hTr hV', fun i hi ↦ hQ hV' i (hi.trans_le hk),
    fun i hi ↦ hQp hV' i (hi.trans_le hk)⟩

/-- **The block operator of the step at the current `0` in the operators of the chain**
(Supplement `S-lem:top-representation`, `S-prop:current-terms`(b), the first term of
`Δ^{(k)}(U, 0)`): in the regime, on every torus of the chain, at every level `j ≤ n` and every label
`q` of `T^{(n+1)}`, near `B = 0` at `U = U(B)` (`windowConfig`) the operator
`(Q G₁(U, 0) Q^*)^♯ - 𝖺` of the old sequence of the level (`PairConcrete.blockOperatorOf` at
`PairConcrete.Data.stepG1` at the current `0`, with the compressed inverses `♯`), compressed to the
`𝔤`-valued `ℓ²` functions on the bonds of the layer `T^{(j)}`, is `a₀⁻² (Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ -
a₀⁻² L^{-2j}` (`levelBlockOperator`, with the Drazin inverses `ᴰ`).

This is an identity of operators, with no minimum and no invertibility: at `U = 1` it is
`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`.  `G₁(U, 0)⁻¹` has the real
form `a₀⁻² Δ_𝖺(U)` (`Lattices.SeqDom.IsFull.piFun_stepG1Inv_zero_valL2`), with the averages of the
levels the composites of the steps of the chain where these preserve `𝔤`
(`Lattices.SeqDom.IsFull.bondAverageL2_eq_seqComp`,
`Lattices.SeqDom.IsFull.siteAverageL2_eq_seqComp`), which they do near `B = 0`
(`eventually_preservesLie_levelUnitData_windowConfig`); on a full sequence `(Q T^♯ Q^*)^♯ - 𝖺` is
`(Q̃ T_ℝᴰ Q̃ᵀ)ᴰ - 𝖺 a_j^{-2}` for every operator `T` with a real form `T_ℝ`
(`Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin`). -/
theorem eventually_compressL2_blockOperatorOf_stepG1_zero_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
          compressL2 hG
              ((PairConcrete.blockOperatorOf hG (P.levelSeq n m j hj)
                  (P.levelUnitData n m j hj (P.windowConfig n m q B)).pair
                  ((P.levelUnitData n m j hj (P.windowConfig n m q B)).pair.stepG1
                    hG 0)).restrictScalars ℝ) =
            ((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.conj
              (((P.chainScales n m).spacing 0 ^ 2)⁻¹ •
                P.levelBlockOperator n m j (P.windowConfig n m q B)) := by
  filter_upwards [eventually_preservesLie_levelUnitData_windowConfig] with P hL n m j hj q
  filter_upwards [hL n m j hj q] with B ⟨hV, hT, hQ, hQp⟩
  set U := P.windowConfig n m q B
  set d := (P.levelUnitData n m j hj U).pair
  set S := P.levelSeq n m j hj
  have h := P.isFull_levelSeq n m j hj
  have hQ' : StepsPreserveLie G (SequenceAverages.hS S) S.mT S.k d.inN d.log d.U j := hQ
  have hQp' : BlockAveragesPreserveLie G (SequenceAverages.hS S) S.mT S.k d.inN d.log d.U j := hQp
  -- the real form of `G₁(U, 0)⁻¹` is `a₀⁻² Δ_𝖺(U)`
  have hTr := h.piFun_stepG1Inv_zero_valL2 hG rfl hV hT (h.preservesLie_Qseq hQ')
  rw [h.bondAverageL2_eq_seqComp hG hQ', h.siteAverageL2_eq_seqComp hG hQp', a0_levelSeq] at hTr
  refine (h.compressL2_blockOperatorOf_cdrazin hG hTr hQ').trans ?_
  have hs : d.aa / Lattices.sp S.L S.k j ^ 2 =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ * ((L : ℝ) ^ (2 * j))⁻¹ := by
    rw [sp_levelSeq, ← P.inv_chainScales_spacing_sq n m j]
    exact one_div _
  rw [LinearMap.drazinBlockFormInverse_smul, levelBlockOperator, smul_sub, smul_smul, ← hs,
    P.levelDeltaA_eq_landauOperator n m j hj U]
  rfl

/-! ### The blocks of the cosets -/

section Blocks

variable {H : Type*} [AddCommGroup H] [Fintype H] {n m j : ℕ}
  {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size}

omit [Fintype H] in
/-- **`Δ_𝖺(U)` commutes with `T_p`** at a configuration fixed by `T_p`, as its constituents do. -/
theorem isKerIntertwining_levelDeltaA (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ 0).IsKerIntertwining (P.levelBondRep n m θ 0) ψ₀
      (P.levelDeltaA n m j U) :=
  IsKerIntertwining.landauOperator (P.isKerIntertwining_chainGaugeInvariantHessian hU)
    (P.isKerIntertwining_chainLevelGaugeAction hU (Nat.zero_le _))
    (isKerIntertwining_seqComp_chainLevelStep hU hj)
    (isKerIntertwining_seqComp_chainLevelGaugeAverage hU hj) isUnitary_bondTranslationRep
    isUnitary_siteTranslationRep isUnitary_siteTranslationRep isUnitary_bondTranslationRep _ _

omit [Fintype H] in
/-- **The block operator commutes with `T_p`** at a configuration fixed by `T_p`: `Δ_𝖺(U)` and `Q̃`
do (`isKerIntertwining_levelDeltaA`, `isKerIntertwining_seqComp_chainLevelStep`), and so does the
Drazin block form inverse (`Representation.IsKerIntertwining.drazinBlockFormInverse`). -/
theorem isKerIntertwining_levelBlockOperator
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (P.levelBlockOperator n m j U) :=
  IsIntertwiningMap.sub ((isKerIntertwining_levelDeltaA hU hj).drazinBlockFormInverse
      (isKerIntertwining_seqComp_chainLevelStep hU hj) isUnitary_bondTranslationRep
      isUnitary_bondTranslationRep)
    ((isIntertwiningMap_id _).smul _)

/-- **The block of the block operator is the block operator of the blocks**, `((Q̃ Δ_𝖺ᴰ Q̃ᵀ)ᴰ)_O =
(Q̃_O (Δ_𝖺)_Oᴰ Q̃_Oᵀ)ᴰ`, at a configuration fixed by `T_p`, on every block `O`, with no
invertibility: the Drazin inverses commute with the blocks
(`Representation.IsKerIntertwining.blochBlockMap_drazinBlockFormInverse`). -/
theorem blochBlockMap_levelBlockOperator
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) (hj : j ≤ n + 1)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        (P.levelBlockOperator n m j U) O =
      (blochBlockMap (P.levelBondRep n m θ 0) (P.levelBondRep n m θ 0) ψ₀
          (P.levelDeltaA n m j U) O).drazinBlockFormInverse
        (blochBlockMap (P.levelBondRep n m θ 0) (P.levelBondRep n m θ j) ψ₀
          (seqComp (P.chainLevelStep n m U) j) O) -
        ((L : ℝ) ^ (2 * j))⁻¹ • LinearMap.id := by
  rw [levelBlockOperator, blochBlockMap_sub, blochBlockMap_smul, blochBlockMap_id,
    (isKerIntertwining_levelDeltaA hU hj).blochBlockMap_drazinBlockFormInverse
      (isKerIntertwining_seqComp_chainLevelStep hU hj) isUnitary_bondTranslationRep
      isUnitary_bondTranslationRep]

/-- **On the blocks of the cosets `𝒪 ≠ ℤp` the block operator of the level is its form**
(Supplement `S-lem:top-representation`, `S-sec:symbols` "Cosets"): at a configuration fixed by
`T_p`, where `Δ'_𝖺` is invertible and `P̃` onto on the whole torus and the block `O` is a setting
`S-eq:linear-setting` (`IsLevelBlochLinearSetting`), the form `Δ_{j,O}` of the level on `O`
(`levelBlochForm`) is the block of `(Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}` (`levelBlockOperator`).  The block
of `Δ_𝖺(U)` is the Landau operator of the blocks (`blochBlockMap_landauOperator`), which in the
setting is positive definite, with `Q̃_O` onto (`IsLinearGaugeSetting.isUnit_landauOperator`,
`LinearMap.IsPositive.isUnit_averageCovariance`); so the Drazin inverses on the block are the
inverses, and the form of the level is `(Q̃_O T⁻¹ Q̃_Oᵀ)⁻¹ - L^{-2j}`
(`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`). -/
theorem blochBlockMap_levelBlockOperator_eq_levelBlochForm
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) (hj : j ≤ n + 1)
    (hΔ : IsUnit (constraintLaplacian (P.chainLevelGaugeAction n m U 0)
      (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j / (L : ℝ) ^ (2 * j))))
    (hP : Function.Surjective (seqComp (P.chainLevelGaugeAverage n m U) j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hset : P.IsLevelBlochLinearSetting n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
      U j O) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        (P.levelBlockOperator n m j U) O =
      P.levelBlochForm n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ U j O := by
  have ha := P.aseq_div_L_pow_pos j
  have hb : 0 < ((L : ℝ) ^ (2 * j))⁻¹ := inv_pos.2 (P.L_pow_pos _)
  have hT := hset.isUnit_landauOperator ha hb
  rw [blochBlockMap_levelBlockOperator hU hj, levelDeltaA,
    blochBlockMap_landauOperator _ (P.isKerIntertwining_chainLevelGaugeAction hU (Nat.zero_le _))
      (isKerIntertwining_seqComp_chainLevelStep hU hj)
      (isKerIntertwining_seqComp_chainLevelGaugeAverage hU hj) isUnitary_bondTranslationRep
      isUnitary_siteTranslationRep isUnitary_siteTranslationRep hΔ hP,
    LinearMap.drazinBlockFormInverse_of_isUnit hT
      ((hset.isLandauGaugeSetting.isPositive_landauOperator ha hb.le).isUnit_averageCovariance hT
        hset.surjective_Q)]
  exact ((hset.levelForm_eq_blockFormInverse_sub ha hb).trans (by rw [Module.End.one_eq_id])).symm

end Blocks

/-- **`Δ'_𝖺` of the level is invertible on the whole torus near `U = 1`** (Core
`def:operators`(ii), `thm:landau-operators`(i): `Δ'_𝖺 = DᵀD + 𝖺 Q'ᵀQ'` is invertible at `U = 1` and
depends continuously on `U`), in the units of `Δ_𝖺(U)` (`eventually_isUnit_constraintLaplacian`,
in the units of the levels
`D = L^j D̄₀`, `constraintLaplacian_smul`), along every analytic family through `1`. -/
theorem eventually_isUnit_constraintLaplacian_chainLevelGaugeAction {n m j : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {V : X → Config N (P.chainScales n m).size}
    (hV : Config.AnalyticFamilyAt V 0) (h1 : V 0 = 1) (hj : j ≤ n + 1) :
    ∀ᶠ x in 𝓝 0, IsUnit (constraintLaplacian (P.chainLevelGaugeAction n m (V x) 0)
      (seqComp (P.chainLevelGaugeAverage n m (V x)) j) (aseq 1 L j / (L : ℝ) ^ (2 * j))) := by
  have hc : ((L : ℝ) ^ j) ^ 2 ≠ 0 := pow_ne_zero 2 (P.L_pow_pos j).ne'
  filter_upwards [eventually_isUnit_constraintLaplacian hV h1 hj] with x hx
  have e : ((L : ℝ) ^ j) ^ 2 * (aseq 1 L j / (L : ℝ) ^ (2 * j)) = aseq 1 L j := by
    rw [← pow_mul, mul_comm j 2, mul_div_cancel₀ _ (P.L_pow_pos _).ne']
  rw [levelUnitGaugeAction, ← e, constraintLaplacian_smul] at hx
  have h := hx.smul (Units.mk0 _ (inv_ne_zero hc))
  rwa [Units.smul_mk0, inv_smul_smul₀ hc] at h

/-- **On the blocks of the cosets `𝒪 ≠ ℤp` the block operator of the level is its form**
(Supplement `S-lem:top-representation`, `S-sec:symbols` "Cosets", `S-prop:current-terms`(b) "on
each coset `𝒪 ≠ ℤp`"): in the regime, near `B = 0` at `U = U(B)`, the form `Δ_{j,O}` of the level
on the block `O` (`levelBlochForm`) is the block of `(Q̃ Δ_𝖺(U)ᴰ Q̃ᵀ)ᴰ - L^{-2j}`
(`levelBlockOperator`).  `U(B)` is fixed by `T_p`
(`eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage`), on the block the
operators of the level are a linear gauge setting (`S-eq:linear-setting`;
`eventually_isLinearGaugeSetting_chainLandauConfig`), and on the whole torus `Δ'_𝖺` is invertible
near `U = 1` (`eventually_isUnit_constraintLaplacian_chainLevelGaugeAction`) and `P̃` is onto
(`surjective_seqComp_chainLevelGaugeAverage`); `blochBlockMap_levelBlockOperator_eq_levelBlochForm`.
Only the blocks are invertible: the invertibility of `Δ_𝖺(U)` and of `Q̃ Δ_𝖺(U)⁻¹ Q̃ᵀ` on the whole
torus is neither used nor known, `h(U)` being discontinuous at `U = 1` (the rank of `D_U` jumps
there) and the linear setting failing on the coset `ℤp`. -/
theorem eventually_levelBlochForm_eq_blochBlockMap_levelBlockOperator_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j (_ : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O =
              blochBlockMap (bondTranslationRep (P.towerTranslationHom n m j) hG)
                (bondTranslationRep (P.towerTranslationHom n m j) hG) (planeWave q)
                (P.levelBlockOperator n m j (P.windowConfig n m q B)) O := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self,
    eventually_isLinearGaugeSetting_chainLandauConfig,
    eventually_isRegularStep_Mpow_chainLandauConfig] with P hinv hset hreg n m j hj q O hO
  have hw := tendsto_planeWaveAverage_nhds_zero (LieSpace hG) q
  filter_upwards [eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage
      (hinv n m n le_rfl) q, hw.eventually (hset n m), hw.eventually (hreg n m),
    hw.eventually (P.eventually_isUnit_constraintLaplacian_chainLevelGaugeAction
      (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m) (j := j) (by omega))]
    with B hU hS hR hΔ
  have h := blochBlockMap_levelBlockOperator_eq_levelBlochForm (θ := AddMonoidHom.id _) hU
    (by omega) hΔ (surjective_seqComp_chainLevelGaugeAverage (by omega) fun i hi ↦ hR i (by omega))
    (hS (AddMonoidHom.id _) (planeWave q)
      (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO j (by omega))
  exact h.symm

end ZeroCouplingSetting

end CoreLean.WilsonLoop
