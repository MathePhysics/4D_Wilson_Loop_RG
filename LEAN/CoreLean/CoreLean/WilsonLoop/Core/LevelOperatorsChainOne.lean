module

public import CoreLean.WilsonLoop.Core.ChainSeqOperatorsOne
public import CoreLean.WilsonLoop.Core.FullSeqLayerEmbed
public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.Core.LandauSystemOne
public import CoreLean.WilsonLoop.Core.LevelBlockOperatorOne
public import CoreLean.WilsonLoop.Core.LevelUnitLattice

/-!
# The operators of a level at `U = 1` in the operators of the chain

The old sequence of the level `j ≤ n` on the torus `𝕋_m` of the chain for the step `n + 1`
(`ZeroCouplingSetting.levelSeq`) has the scales of the chain: its block radius, its numbers of
scales and its lattices `T^{(i)}` are those of the chain (`levelSize`), definitionally.  Its fine
configuration `1` is the configuration `1` of the fine lattice of the chain read on `T^{(0)}`
(`towerConfig_one`).  So at `U = 1` its operators are those of the chain:

* the steps `Q̃_i(1)` and the coarse gauge averages `P̃_i(1)` of the levels are `chainLevelStep`
  and `chainLevelGaugeAverage` at `1` (`levelStep_levelSeq_one`, `levelGaugeAverage_levelSeq_one`);
* the covariant derivative `D_1` at the spacing `1` is the coarse gauge action `D̄_0(1)` of the
  level `0` (`covariantDerivative_levelSeq_one`), and the Hessian `𝐇(1)` is the gauge invariant
  Hessian `h(1)` of the chain (`levelHessian_levelSeq_one`, `gaugeInvariantHessian_one`);
* its spacings `a_i` are the spacings of the chain (`a0_levelSeq`, `sp_levelSeq`).

The steps, the averages and the operators are treated on every old sequence of the order `j` on the
torus which is full of the order `j` in `Core/ChainSeqOperatorsOne.lean`; the statements here are
the cases of the old sequences of the levels.

This writes the operators `Δ'_𝖺(1)`, `R(1)`, `Δ_𝖺(1)` of Core `def:operators` on the old sequence
of the level `j`, and the block operator `(Q G_1 Q^*)⁻¹ - 𝖺` of Core `eq:unit-form`, in the
operators of the chain at `U = 1`: `levelDeltaPOne`, `levelROne`, `levelDeltaAOne`,
`levelBlockOperatorOne` (`Core/ChainLandauOperatorsOne.lean`), whose fibre symbols are composites
of the symbols of the chain.  These are written in the units of the levels, in which `a₀ = 1` and
`a_i = L^i`: the operators of the old sequence, in the absolute units of the chain (`a₀ = L^{-k}`),
are `a₀⁻²` times them (`chainScales_spacing_sq`), and `R(1)` does not depend on the units.

## Main statements

* `ZeroCouplingSetting.levelSeq_eq_chainSeq`: the old sequence of a level is a torus sequence.
* `ZeroCouplingSetting.levelStep_levelSeq_one`, `levelGaugeAverage_levelSeq_one`,
  `covariantDerivative_levelSeq_one`, `levelHessian_levelSeq_one`,
  `a0_levelSeq`, `sp_levelSeq`: the identifications of the old sequence of a level with the chain.
* `ZeroCouplingSetting.compressL2_DeltaP_levelSeq_one`, `compressL2_Rs_levelSeq_one`,
  `compressL2_DeltaA_levelSeq_one`: `Δ'_𝖺(1)`, `R(1)` and `Δ_𝖺(1)` of the level are
  `a₀⁻² levelDeltaPOne`, `levelROne` and `a₀⁻² levelDeltaAOne`.
* `ZeroCouplingSetting.projL2_levelUnitData_embed_valForm1L2`: the embedding of the unit lattice
  of the level into the layer `T^{(j)}` is `a_j⁻¹` times `levelUnitForm1L2` read on the bonds.
* `ZeroCouplingSetting.compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`: the
  block operator of the level at `U = 1` is `a₀⁻² levelBlockOperatorOne` read on the bonds of the
  layer.

## References

* Core `def:operators`, `def:landau-operators`(ii), (iv), `def:unit-form`, `eq:unit-form`;
  Supplement `S-sec:symbols` ("The operators", "Symbols"), `S-eq:hessian-difference`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace Lattices PairConcrete
  SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The old sequence of a level is the chain -/

/-- **The old sequence of the level `j ≤ n` is the torus sequence of the order `j`**: both have the
domains `Ω_i = 𝕋` for `i ≤ j` and `∅` after. The equality is not definitional. -/
theorem levelSeq_eq_chainSeq (n m j : ℕ) (hj : j ≤ n) :
    P.levelSeq n m j hj = P.chainSeq n m j := by
  unfold levelSeq chainSeq RetainedUnit.oldSeq
  congr 1
  funext i
  exact ite_congr rfl (fun hi ↦ congrArg (P.chainScales n m).toTorus
    ((ite_eq_left (hi.trans j.le_succ)).trans
      (ite_eq_left (hi.trans (hj.trans n.le_succ))).symm)) fun _ ↦ rfl

/-- **The steps of the levels of the old sequence of the level `j` at `1` are those of the chain**
(`levelStep_oldSeq_one`). -/
theorem levelStep_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    levelStep hG (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k
      (Average.InBall P.r) Average.logU 1 = P.chainLevelStep n m 1 :=
  P.levelStep_oldSeq_one (P.levelTorus n m j hj)

/-- **The coarse gauge averages of the levels of the old sequence of the level `j` at `1` are those
of the chain** (`levelGaugeAverage_oldSeq_one`). -/
theorem levelGaugeAverage_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    levelGaugeAverage hG (hS (P.levelSeq n m j hj)) (P.levelSeq n m j hj).mT
      (P.levelSeq n m j hj).k (Average.InBall P.r) Average.logU 1 =
      P.chainLevelGaugeAverage n m 1 :=
  P.levelGaugeAverage_oldSeq_one (P.levelTorus n m j hj)

/-- **The covariant derivative `D_1` at the spacing `1` of the fine lattice of the old sequence of
a level at `1` is the coarse gauge action `D̄_0(1)` of the chain**
(`covariantDerivative_oldSeq_one`). -/
theorem covariantDerivative_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    covariantDerivative hG 1 (1 : Config N (SequenceAverages.N0 (P.levelSeq n m j hj))) =
      P.chainLevelGaugeAction n m 1 0 :=
  P.covariantDerivative_oldSeq_one (P.levelTorus n m j hj)

/-- **The Hessian `𝐇(1)` of the fine lattice of the old sequence of a level is the gauge invariant
Hessian `h(1)` of the chain** (Supplement `S-eq:hessian-difference`; `levelHessian_oldSeq_one`). -/
theorem levelHessian_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    levelHessian hG (1 : Config N (SequenceAverages.N0 (P.levelSeq n m j hj))) =
      P.chainGaugeInvariantHessian n m 1 :=
  P.levelHessian_oldSeq_one (P.levelTorus n m j hj)

/-- **The fine spacing `a₀` of the old sequence of a level is that of the chain.** -/
theorem a0_levelSeq (n m j : ℕ) (hj : j ≤ n) :
    a0 (P.levelSeq n m j hj) = (P.chainScales n m).spacing 0 :=
  (P.levelTorus n m j hj).a0_toSeqDom

/-- **The spacings `a_i` of the old sequence of a level are those of the chain.** -/
theorem sp_levelSeq (n m j : ℕ) (hj : j ≤ n) (i : ℕ) :
    sp (P.levelSeq n m j hj).L (P.levelSeq n m j hj).k i = (P.chainScales n m).spacing i :=
  (P.levelTorus n m j hj).sp_toSeqDom i

/-- **The embedding of the unit lattice of the level `j` into the layers of its old sequence is
`a_j⁻¹` times the transport to `T^{(j)}` read on the bonds of the layer** (Core `def:unit-form`),
on the `𝔤`-valued `ℓ²` forms: `levelUnitForm1L2` followed by the isometry of the bonds of the
full sequence (`Lattices.SeqDom.IsFull.projL2_layerEmbed_valForm1L2`). -/
theorem projL2_levelUnitData_embed_valForm1L2 (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    projL2 hG (LBond (P.levelSeq n m j hj)) ∘ₗ
        (P.levelUnitData n m j hj U).embed.restrictScalars ℝ ∘ₗ
        valForm1L2 hG ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)) =
      ((P.chainScales n m).spacing j)⁻¹ •
        (((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ
          (P.levelUnitForm1L2 n m j hj).toLinearEquiv.toLinearMap) := by
  rw [← P.sp_levelSeq n m j hj]
  exact (P.isFull_levelSeq n m j hj).projL2_layerEmbed_valForm1L2 _ hG

/-! ### The operators of a level in the operators of the chain -/

/-- **`Δ'_𝖺(1)` of the old sequence of the level `j` is `a₀⁻²` times `levelDeltaPOne`** (Core
`def:operators`(ii); `compressL2_DeltaP_oldSeq_one`). -/
theorem compressL2_DeltaP_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    compressL2 hG ((DeltaP (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU 1
      1).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaPOne n m j :=
  P.compressL2_DeltaP_oldSeq_one _ (P.isFull_levelSeq n m j hj)

/-- **`R(1)` of the old sequence of the level `j` is `levelROne`** (Core `def:operators`(iii);
`compressL2_Rs_oldSeq_one`). -/
theorem compressL2_Rs_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    compressL2 hG ((Rs (P.levelSeq n m j hj) hG (Average.InBall P.r) Average.logU 1 1
      Set.univ).restrictScalars ℝ) = P.levelROne n m j :=
  P.compressL2_Rs_oldSeq_one _ (P.isFull_levelSeq n m j hj)

/-- **`Δ_𝖺(1)` of the old sequence of the level `j` is `a₀⁻²` times `levelDeltaAOne`** (Core
`def:operators`(iv); `compressL2_DeltaA_oldSeq_one`), the `1`-forms read through the currying. -/
theorem compressL2_DeltaA_levelSeq_one (n m j : ℕ) (hj : j ≤ n) :
    compressL2 hG (((curryF (SequenceAverages.N0 (P.levelSeq n m j hj))).symm.conj
      (DeltaA (P.levelSeq n m j hj) hG (Average.InBall P.r) Average.logU 1 1 Set.univ
        (aC_ne _))).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j :=
  P.compressL2_DeltaA_oldSeq_one _ (P.isFull_levelSeq n m j hj)

/-- **The block operator `(Q G_1 Q^*)⁻¹ - 𝖺` of the level `j` at `U = 1` is `a₀⁻²` times
`levelBlockOperatorOne`** (Core `eq:unit-form`), read on the bonds of the layer `T^{(j)}`
(`lbondL2`): `compressL2_blockOperator_levelUnitData_one`, with the operators of the old sequence
written in the operators of the chain in the units of the levels
(`compressL2_DeltaA_levelSeq_one`, `levelStep_levelSeq_one`, `inv_chainScales_spacing_sq`). -/
theorem compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne (n m j : ℕ)
    (hj : j ≤ n) :
    compressL2 hG ((blockOperator hG (P.levelSeq n m j hj)
        (P.levelUnitData n m j hj 1).pair).restrictScalars ℝ) =
      ((P.isFull_levelSeq n m j hj).lbondL2 hG).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelBlockOperatorOne n m j) := by
  rw [compressL2_blockOperator_levelUnitData_one, levelStep_levelSeq_one, sp_levelSeq,
    P.inv_chainScales_spacing_sq n m j, P.compressL2_DeltaA_levelSeq_one n m j hj,
    levelBlockOperatorOne, smul_sub, smul_smul]
  exact congrArg (fun T ↦ LinearEquiv.conj _ (T - _)) (LinearMap.blockFormInverse_smul
    (inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')) _ _)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
