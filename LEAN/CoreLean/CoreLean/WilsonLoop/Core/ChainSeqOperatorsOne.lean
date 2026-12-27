module

public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.ChainLandauOperatorsOne
public import CoreLean.WilsonLoop.Core.FullSeqBlockFormOne
public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.Core.LandauSystemOne

/-!
# The operators of the torus sequences at `U = 1` in the operators of the chain

An old sequence of the order `j` on the torus `𝕋_m` of the chain for the step `n + 1` has the scales
of the chain: its block radius, its numbers of scales and its lattices `T^{(i)}` are those of the
chain, definitionally.  So at `U = 1` its steps, its averages, its covariant derivative and its
Hessian are those of the chain, and when it is full of the order `j`, the operators `Δ'_𝖺(1)`,
`R(1)`, `Δ_𝖺(1)` of Core `def:operators` are `levelDeltaPOne`, `levelROne` and `levelDeltaAOne`
(`Core/ChainLandauOperatorsOne.lean`), in the units of the levels.

Besides the old sequences of the levels `j ≤ n` (`Core/LevelOperatorsChainOne.lean`) these are the
torus sequences `chainSeq` of all the orders `j ≤ n + 1`, the order `n + 1` of the top level
included.  Nothing here depends on the currents or the backgrounds of the levels.

## Main definitions

* `ZeroCouplingSetting.chainSeq`: the torus sequence of the order `j`.

## Main statements

* `ZeroCouplingSetting.levelStep_oldSeq_one`, `levelGaugeAverage_oldSeq_one`,
  `covariantDerivative_oldSeq_one`, `levelHessian_oldSeq_one`: the operators of the levels.
* `ZeroCouplingSetting.compressL2_DeltaP_oldSeq_one`, `compressL2_Rs_oldSeq_one`,
  `compressL2_DeltaA_oldSeq_one`: `Δ'_𝖺(1)`, `R(1)` and `Δ_𝖺(1)` of a full old sequence are
  `a₀⁻² levelDeltaPOne`, `levelROne` and `a₀⁻² levelDeltaAOne`.
* `ZeroCouplingSetting.chainScales_spacing_sq`: `a_i² = L^{2i} a₀²`, the change of units.

## References

* Core `def:operators`, `def:landau-operators`(ii), (iv), `def:sequence`; Supplement `S-sec:symbols`
  ("The operators", "Symbols"), `S-eq:hessian-difference`.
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

/-- **The torus sequence of the order `j`** on the torus `𝕋_m` of the chain for the step `n + 1`:
the old sequence of the order `j` of the sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}`. For `j ≤ n` it is the
old sequence of the level `j` (`levelSeq_eq_chainSeq`); the order `n + 1` is that of the top level,
where it is the torus sequence `chainTorus` itself, as for every `j > n + 1`. -/
abbrev chainSeq (n m j : ℕ) : SeqDom :=
  RetainedUnit.oldSeq (P.chainTorus n m).toSeqDom j

/-- The torus sequence of the order `j ≤ n + 1` is full of the order `j`. -/
theorem isFull_chainSeq {n j : ℕ} (hj : j ≤ n + 1) (m : ℕ) : (P.chainSeq n m j).IsFull j :=
  DomainSeq.isFull_oldSeq_torus _ hj

section OldSeq

variable {n m j : ℕ} (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)

/-- **The steps of the levels of an old sequence on the torus of the chain at `1` are those of the
chain** (`chainLevelStep`): the sequence has the scales of the chain. -/
theorem levelStep_oldSeq_one :
    levelStep hG (hS (RetainedUnit.oldSeq D.toSeqDom j)) (RetainedUnit.oldSeq D.toSeqDom j).mT
      (RetainedUnit.oldSeq D.toSeqDom j).k (Average.InBall P.r) Average.logU 1 =
      P.chainLevelStep n m 1 :=
  congrArg (levelStep hG _ _ _ _ _) (P.towerConfig_one n m).symm

/-- **The coarse gauge averages of the levels of an old sequence on the torus of the chain at `1`
are those of the chain** (`chainLevelGaugeAverage`). -/
theorem levelGaugeAverage_oldSeq_one :
    levelGaugeAverage hG (hS (RetainedUnit.oldSeq D.toSeqDom j))
      (RetainedUnit.oldSeq D.toSeqDom j).mT (RetainedUnit.oldSeq D.toSeqDom j).k
      (Average.InBall P.r) Average.logU 1 = P.chainLevelGaugeAverage n m 1 :=
  congrArg (levelGaugeAverage hG _ _ _ _ _) (P.towerConfig_one n m).symm

/-- **The covariant derivative `D_1` at the spacing `1` of the fine lattice of an old sequence on
the torus of the chain at `1` is the coarse gauge action `D̄_0(1)` of the chain**
(`levelGaugeAction_zero`). -/
theorem covariantDerivative_oldSeq_one :
    covariantDerivative hG 1
        (1 : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq D.toSeqDom j))) =
      P.chainLevelGaugeAction n m 1 0 := by
  rw [chainLevelGaugeAction, levelGaugeAction_zero, towerConfig_one]
  rfl

/-- **The Hessian `𝐇(1)` of the fine lattice of an old sequence on the torus of the chain is the
gauge invariant Hessian `h(1)` of the chain** (Supplement `S-eq:hessian-difference`: the current of
`1` vanishes, `gaugeInvariantHessian_one`). -/
theorem levelHessian_oldSeq_one :
    levelHessian hG (1 : Config N (SequenceAverages.N0 (RetainedUnit.oldSeq D.toSeqDom j))) =
      P.chainGaugeInvariantHessian n m 1 := by
  rw [chainGaugeInvariantHessian, towerConfig_one, gaugeInvariantHessian_one]
  rfl

end OldSeq

/-! ### The units of the levels -/

/-- **The spacings of the chain in the units of the levels** (Core `def:sequence`: `a_i = L^i a₀`):
`a_i² = L^{2i} a₀²`, the rescaling from the absolute units, in which `a₀ = L^{-k}`, to the units
of the levels, in which `a₀ = 1` and `a_i = L^i` (`Scales.spacing_eq_pow_mul`). -/
theorem chainScales_spacing_sq (n m i : ℕ) :
    (P.chainScales n m).spacing i ^ 2 = (L : ℝ) ^ (2 * i) * (P.chainScales n m).spacing 0 ^ 2 := by
  rw [Scales.spacing_eq_pow_mul, mul_pow, ← pow_mul, mul_comm i 2, chainScales_L]

/-- **The spacings of the levels are the same on every torus of the chain** (Core `eq:spacings`:
`a_j = L^{j-k}`): every torus has the block size `L` and `k = n + 1`. -/
theorem chainScales_spacing_eq (n m m' j : ℕ) :
    (P.chainScales n m).spacing j = (P.chainScales n m').spacing j := by
  rw [Scales.spacing, Scales.spacing, chainScales_L, chainScales_L, chainScales_k, chainScales_k]

/-- The inverse squares of the spacings in the units of the levels:
`a_i⁻² = a₀⁻² L^{-2i}` (`chainScales_spacing_sq`). -/
theorem inv_chainScales_spacing_sq (n m i : ℕ) :
    ((P.chainScales n m).spacing i ^ 2)⁻¹ =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ * ((L : ℝ) ^ (2 * i))⁻¹ := by
  rw [chainScales_spacing_sq, mul_inv, mul_comm]

/-! ### The operators of a full sequence in the operators of the chain -/

section OldSeq

variable {n m j : ℕ} (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)
  (h : (RetainedUnit.oldSeq D.toSeqDom j).IsFull j)

include h

/-- **`Δ'_𝖺(1)` of a full old sequence of the order `j` on the torus of the chain is `a₀⁻²` times
`levelDeltaPOne`** (Core `def:operators`(ii);
`Lattices.SeqDom.IsFull.compressL2_DeltaP_eq` at `U = 1`). -/
theorem compressL2_DeltaP_oldSeq_one :
    compressL2 hG ((DeltaP (RetainedUnit.oldSeq D.toSeqDom j) (Average.InBall P.r) Average.logU 1
      1).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaPOne n m j := by
  rw [h.compressL2_DeltaP_eq hG LatticeKappa.IsGField.one (hasTransportsIn_one Average.logU_one),
    h.siteAverageL2_one hG Average.logU_one, P.covariantDerivative_oldSeq_one D,
    levelGaugeAverage_oldSeq_one, show a0 (RetainedUnit.oldSeq D.toSeqDom j) = _ from D.a0_toSeqDom]
  rfl

/-- **`R(1)` of a full old sequence of the order `j` on the torus of the chain is `levelROne`**
(Core `def:operators`(iii); `Lattices.SeqDom.IsFull.compressL2_Rs_eq` at `U = 1`). -/
theorem compressL2_Rs_oldSeq_one :
    compressL2 hG ((Rs (RetainedUnit.oldSeq D.toSeqDom j) hG (Average.InBall P.r) Average.logU 1 1
      Set.univ).restrictScalars ℝ) = P.levelROne n m j := by
  rw [h.compressL2_Rs_eq hG LatticeKappa.IsGField.one (hasTransportsIn_one Average.logU_one),
    h.siteAverageL2_one hG Average.logU_one, P.covariantDerivative_oldSeq_one D,
    levelGaugeAverage_oldSeq_one]
  rfl

/-- **`Δ_𝖺(1)` of a full old sequence of the order `j` on the torus of the chain is `a₀⁻²` times
`levelDeltaAOne`** (Core `def:operators`(iv);
`Lattices.SeqDom.IsFull.compressL2_DeltaA_eq` at `U = 1`), the `1`-forms read through the
currying. -/
theorem compressL2_DeltaA_oldSeq_one :
    compressL2 hG (((curryF (SequenceAverages.N0 (RetainedUnit.oldSeq D.toSeqDom j))).symm.conj
      (DeltaA (RetainedUnit.oldSeq D.toSeqDom j) hG (Average.InBall P.r) Average.logU 1 1 Set.univ
        (aC_ne _))).restrictScalars ℝ) =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j := by
  rw [h.compressL2_DeltaA_eq hG LatticeKappa.IsGField.one (hasTransportsIn_one Average.logU_one)
      (preservesLie_Qseq_one hG _ Average.logU_one),
    h.siteAverageL2_one hG Average.logU_one, h.bondAverageL2_one hG Average.logU_one,
    P.covariantDerivative_oldSeq_one D, P.levelHessian_oldSeq_one D, levelStep_oldSeq_one,
    levelGaugeAverage_oldSeq_one, show a0 (RetainedUnit.oldSeq D.toSeqDom j) = _ from D.a0_toSeqDom,
    one_div]
  rfl

end OldSeq

end ZeroCouplingSetting

end CoreLean.WilsonLoop
