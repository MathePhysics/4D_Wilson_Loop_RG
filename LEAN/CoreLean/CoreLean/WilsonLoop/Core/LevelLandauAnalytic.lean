module

public import CoreLean.WilsonLoop.Core.LandauOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.StepOperators
public import CoreLean.WilsonLoop.Core.UnitFormAnalytic

/-!
# The operators of the pairs of the levels are analytic in the configuration near `1`

Supplement `S-prop:current-terms`(c), (d) ("the analyticity of these operators in a small complex
field on the trivial gauge field"), Core `def:landau-operators`, `thm:landau-operators`(i): on the
torus `𝕋_m` of the chain for the step `n + 1`, at the level `j ≤ n`, the operators `G_1` and
`H_1 = G_1 Q^*(Q G_1 Q^*)⁻¹` of the pair `(U, J(U))` of the level are real analytic along every
real analytic family of configurations `U(p)` through `1`.  This is the analytic counterpart of
`Core/LevelLandauInvertible.lean`, and its proof follows it step by step:

* the inputs of the pairs are analytic (`PairConcrete.Data.InputsAnalyticAt`): the configuration
  and its current (`Config.AnalyticFamilyAt.analyticAt_current`), and the averages `Q`, `Q'` and
  `𝖢^{(2)}` of the Core near `1`, which are there upstream's holomorphic averages
  (`SequenceAverages.analyticAt_Qseq_LogM_of_eq_one`, …), read along real families through the
  chart of the configurations (`Config.analyticAt_comp_of_forall_analyticAt`);
* all the inverses of Core `def:landau-operators` exist at `U = 1`
  (`innerLandauInvertible_levelUnitData_one`, `landauInvertible_levelUnitData_one`), so that the
  operators are analytic (`PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply`,
  `PairConcrete.Data.InputsAnalyticAt.analyticAt_h1_apply`).

The operator `H₁(U, J(U))` of the step (`PairConcrete.Data.stepH1` at the current of the pair) is
built with block inverses and the gauge parameter `φ`, which jumps at `U = 1`; at configurations
with values in `G^c` it is `H_1` where the inverses exist
(`PairConcrete.Data.stepH1_current_eq_H1`), so that it is analytic along the families through `1`
with values in `G^c` (`ZeroCouplingSetting.analyticAt_stepH1_levelUnitData`).

## Main statements

* `CoreLean.Config.AnalyticFamilyAt.analyticAt_qseq`, `analyticAt_qpseq`, `analyticAt_c2`: the
  averages `Q`, `Q'` and `𝖢^{(2)}` of a sequence are real analytic along the real analytic families
  of configurations through `1`.
* `CoreLean.Config.AnalyticFamilyAt.inputsAnalyticAt_pairData`: so are the inputs of the pairs of
  the unit lattice.
* `CoreLean.PairConcrete.Data.InputsAnalyticAt.analyticAt_h1_apply`: **`H_1` is analytic in the
  pair**, where the inverses exist at the base point.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_G1_levelUnitData`,
  `analyticAt_H1_levelUnitData`: `G_1` and `H_1` of the pairs of the levels are real analytic along
  the real analytic families of configurations through `1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_stepH1_levelUnitData`: **so is
  `H₁(U, J(U))`**, along the families with values in `G^c`.

## References

* Supplement `S-prop:current-terms` (c), (d), `S-eq:g-one-inverse`.
* Core `def:operators`, `def:landau-operators`, `thm:landau-operators`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The inputs of the pairs along families through `1` -/

namespace Config.AnalyticFamilyAt

open SequenceAverages SequenceOperators

variable {S : SeqDom} {U : E → Config N (SequenceAverages.N0 S)}
  (hU : Config.AnalyticFamilyAt U p₀) (h1 : U p₀ = 1) {r : ℝ} (hr : 0 < r)
include hU h1 hr

/-- **The average `Q(U)` of a sequence is real analytic along the real analytic families through
`1`** (Core `prop:relative-average`(i), `lem:average-domain`(ii)), with the group mean on the ball
of radius `r > 0`: near `1` it is upstream's holomorphic average
(`SequenceAverages.eventually_Qseq_LogM_eq_inBall_of_eq_one`,
`SequenceAverages.analyticAt_Qseq_LogM_of_eq_one`). -/
theorem analyticAt_qseq (A : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℝ (fun p ↦ Qseq S (Average.InBall r) Average.logU (U p) A) p₀ :=
  analyticAt_comp_of_forall_analyticAt (F := fun V ↦ Qseq S (Average.InBall r) Average.logU V A)
    (fun _ _ hV hV₀ ↦ (analyticAt_Qseq_LogM_of_eq_one S hV (hV₀.trans h1) A).congr <| by
      filter_upwards [eventually_Qseq_LogM_eq_inBall_of_eq_one S hV (hV₀.trans h1) hr] with X hX
      rw [hX]) hU

/-- **The average `Q'(U)` of the `0`-forms of a sequence is real analytic along the real analytic
families through `1`** (Core `def:operators`(i)), with the group mean on the ball of radius
`r > 0` (`SequenceOperators.eventually_Qpseq_LogM_eq_inBall_of_eq_one`,
`SequenceOperators.analyticAt_Qpseq_LogM_of_eq_one`). -/
theorem analyticAt_qpseq (lam : Form0 N (SequenceAverages.N0 S)) :
    AnalyticAt ℝ (fun p ↦ Qpseq S (Average.InBall r) Average.logU (U p) lam) p₀ :=
  analyticAt_comp_of_forall_analyticAt
    (F := fun V ↦ Qpseq S (Average.InBall r) Average.logU V lam)
    (fun _ _ hV hV₀ ↦ (analyticAt_Qpseq_LogM_of_eq_one S hV (hV₀.trans h1) lam).congr <| by
      filter_upwards [eventually_Qpseq_LogM_eq_inBall_of_eq_one S hV (hV₀.trans h1) hr] with X hX
      rw [hX]) hU

/-- **The quadratic part `𝖢^{(2)}(U)` of the averages of a sequence is real analytic along the real
analytic families through `1`** (Core `def:landau-operators`(iii) and the remark after it), with
the group mean on the ball of radius `r > 0` (`PairConcrete.eventually_C2_LogM_eq_inBall_of_eq_one`,
`PairConcrete.analyticAt_C2_LogM_of_eq_one`). -/
theorem analyticAt_c2 (A B : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℝ (fun p ↦ PairConcrete.C2 S (Average.InBall r) Average.logU (U p) A B) p₀ :=
  analyticAt_comp_of_forall_analyticAt
    (F := fun V ↦ PairConcrete.C2 S (Average.InBall r) Average.logU V A B)
    (fun _ _ hV hV₀ ↦
      (PairConcrete.analyticAt_C2_LogM_of_eq_one S hV (hV₀.trans h1) A B).congr <| by
        filter_upwards [PairConcrete.eventually_C2_LogM_eq_inBall_of_eq_one S hV (hV₀.trans h1) hr]
          with X hX
        rw [hX]) hU

/-- **The inputs of the pairs of the unit lattice are real analytic along the real analytic
families of configurations through `1`** (`PairConcrete.Data.InputsAnalyticAt`), with the group
mean on the ball of radius `r > 0` and any real analytic family of currents: the averages are
those of `analyticAt_qseq`, `analyticAt_qpseq` and `analyticAt_c2`.  The base pair is any pair of
`WilsonLoop.pairData` of radius `r`: the inputs read only its group mean and its logarithm. -/
theorem inputsAnalyticAt_pairData {j : E → Form1 N (SequenceAverages.N0 S)} (hj : AnalyticAt ℝ j p₀)
    (V₀ : Config N (SequenceAverages.N0 S)) (J₀ : Form1 N (SequenceAverages.N0 S)) (aa : ℝ) :
    (WilsonLoop.pairData S r V₀ J₀ aa).InputsAnalyticAt U j p₀ where
  analyticAt_config := hU
  analyticAt_current := hj
  analyticAt_qseq := hU.analyticAt_qseq h1 hr
  analyticAt_qpseq := hU.analyticAt_qpseq h1 hr
  analyticAt_c2 := hU.analyticAt_c2 h1 hr

end Config.AnalyticFamilyAt

/-! ### `H_1` along an analytic family of pairs -/

namespace PairConcrete.Data.InputsAnalyticAt

open CompressedInverse SequenceIndex

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {d₀ : Data S N}
  {V : E → Config N (SequenceAverages.N0 S)} {j : E → Form1 N (SequenceAverages.N0 S)}
  (h : InputsAnalyticAt d₀ V j p₀) (hin : (d₀.withPair (V p₀) (j p₀)).InnerLandauInvertible hG)
  (hG1 : (d₀.withPair (V p₀) (j p₀)).LandauInvertible hG)
include h hin hG1

/-- **`H_1 = G_1 Q^*(Q G_1 Q^*)⁻¹` is analytic in the pair** (Core `def:landau-operators`(iv);
Supplement `S-prop:current-terms`(c)), where the inner inverses, `G_1` and `(Q G_1 Q^*)⁻¹` exist at
the base point (`analyticAt_g1_apply`, `CompressedInverse.analyticAt_hop_apply`). -/
theorem analyticAt_h1_apply (μ : LBond S → Mat) :
    AnalyticAt ℝ (fun t ↦ H1 S hG (d₀.withPair (V t) (j t)) μ) p₀ := by
  exact analyticAt_hop_apply _ (h.analyticAt_g1_apply hG hin hG1) h.analyticAt_qseq
    h.analyticAt_qseqStar_apply hG1.isUnit_QG1Q μ

end PairConcrete.Data.InputsAnalyticAt

/-! ### The operators of the pairs of the levels -/

namespace WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup PairConcrete SequenceIndex

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

variable (P : ZeroCouplingSetting G L) in
/-- **The pair of the level at `U` is the pair `(1, 0)` of the level at the configuration `U` and
its current** (`levelUnitData_pair`): the parameters of the pair do not depend on the
configuration. -/
theorem levelUnitData_pair_eq_withPair (n m j : ℕ) (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).pair =
      (pairData (P.levelSeq n m j hj) P.r 1 0 1).withPair
        (U.cast (P.size_eq_N0_levelSeq n m j hj))
        (Form1.cast (P.size_eq_N0_levelSeq n m j hj)
          (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace U)) :=
  rfl

/-- **The configuration of the data of a level lies in `G^c`** where the configuration does. -/
theorem levelUnitData_U_mem_complexified_of_forall {P : ZeroCouplingSetting G L} {n m j : ℕ}
    (hj : j ≤ n) {V : Config N (P.chainScales n m).size}
    (hV : ∀ σ w, V σ w ∈ G.complexified) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (P.levelSeq n m j hj))) :
    (P.levelUnitData n m j hj V).U μ x ∈ G.complexified := by
  change V.cast (P.size_eq_N0_levelSeq n m j hj) μ x ∈ G.complexified
  rw [Config.cast_apply_eq]
  exact hV _ _

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)
  {U : E → Config N (P.chainScales n m).size} (hU : Config.AnalyticFamilyAt U p₀)
  (h1 : U p₀ = 1)
include hU h1

/-- **The inputs of the pairs of a level are real analytic along the real analytic families of
configurations through `1`** (`PairConcrete.Data.InputsAnalyticAt`), on every torus of the chain,
at every level `j ≤ n`: the configuration and its current `J(U)` are analytic
(`Config.AnalyticFamilyAt.analyticAt_current`), and so are the averages near `1`
(`Config.AnalyticFamilyAt.inputsAnalyticAt_pairData`).  The analytic counterpart of
`inputsTendsto_levelUnitData_pair`. -/
theorem inputsAnalyticAt_levelUnitData_pair :
    (pairData (P.levelSeq n m j hj) P.r 1 0 1).InputsAnalyticAt
      (fun p ↦ (U p).cast (P.size_eq_N0_levelSeq n m j hj))
      (fun p ↦ Form1.cast (P.size_eq_N0_levelSeq n m j hj)
        (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (U p))) p₀ :=
  Config.AnalyticFamilyAt.inputsAnalyticAt_pairData (Config.AnalyticFamilyAt.cast hU _)
    (by rw [h1, Config.cast_one]) P.isLogRadius.pos
    ((((Form1.castL (P.size_eq_N0_levelSeq n m j hj)).toContinuousLinearMap.restrictScalars
      ℝ).analyticAt _).comp (hU.analyticAt_current G.lieInput_of_compactSpace _)) _ _ _

/-- **`G_1` of the pair of a level is real analytic in the configuration near `1`** (Core
`def:landau-operators`(iv); Supplement `S-prop:current-terms`(c)), on every torus of the chain, at
every level `j ≤ n`, along every real analytic family of configurations through `1`: the inputs are
analytic (`inputsAnalyticAt_levelUnitData_pair`) and the inverses exist at `1`
(`PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply`). -/
theorem analyticAt_G1_levelUnitData (A : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))) :
    AnalyticAt ℝ (F := Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))) (fun p ↦
      G1 _ G.lieInput_of_compactSpace (P.levelUnitData n m j hj (U p)).pair A) p₀ := by
  simp only [levelUnitData_pair_eq_withPair, levelUnitData_S]
  exact (inputsAnalyticAt_levelUnitData_pair hj hU h1).analyticAt_g1_apply _
    (by rw [h1]; exact P.innerLandauInvertible_levelUnitData_one n m j hj)
    (by rw [h1]; exact P.landauInvertible_levelUnitData_one n m j hj) A

/-- **`H_1` of the pair of a level is real analytic in the configuration near `1`** (Core
`def:landau-operators`(iv); Supplement `S-prop:current-terms`(c), (d)), on every torus of the
chain, at every level `j ≤ n`, along every real analytic family of configurations through `1`
(`PairConcrete.Data.InputsAnalyticAt.analyticAt_h1_apply`). -/
theorem analyticAt_H1_levelUnitData (μ : LBond (P.levelSeq n m j hj) → Mat) :
    AnalyticAt ℝ (F := Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))) (fun p ↦
      H1 _ G.lieInput_of_compactSpace (P.levelUnitData n m j hj (U p)).pair μ) p₀ := by
  simp only [levelUnitData_pair_eq_withPair, levelUnitData_S]
  exact (inputsAnalyticAt_levelUnitData_pair hj hU h1).analyticAt_h1_apply _
    (by rw [h1]; exact P.innerLandauInvertible_levelUnitData_one n m j hj)
    (by rw [h1]; exact P.landauInvertible_levelUnitData_one n m j hj) μ

end WilsonLoop.ZeroCouplingSetting

end CoreLean
