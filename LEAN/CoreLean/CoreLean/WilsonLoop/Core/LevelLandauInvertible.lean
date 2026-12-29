module

public import CoreLean.WilsonLoop.Core.CurrentContinuity
public import CoreLean.WilsonLoop.Core.LandauOperatorsTendsto
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelCurrents
public import CoreLean.WilsonLoop.Core.SequenceOperatorsAtOne
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove
public import CoreLean.WilsonLoop.Lattice.ConfigTopology

/-!
# The inverses of the steps of the levels near the trivial configuration

Supplement `S-prop:current-terms`(a), (c), on the tori of the chain: at the level `j ≤ n` of the
torus `𝕋_m` of the chain for the step `n + 1`, the operators `G_1` and `H_1` of Core
`def:landau-operators`(iv) exist at the data of the level at every configuration near `1`.  The
data of the level at `U` are the pair `(U, J(U))` with the parameters of the level
(`levelUnitData_pair`), and along configurations `V i → 1` its inputs converge to those at `1`
(`inputsTendsto_pairData_one`, for every sequence): the configuration and the current are continuous
(`continuous_current`), and the averages `Q`, `Q'` and `𝖢^{(2)}` of every sequence are continuous
at `1` (`SequenceAverages.continuousAt_qseq_one`, …).  At `U = 1` the current is `J(1) = 0`, so
that the inverses are those of the operators `Δ'_𝖺(1)`, `Q'G'²Q'^*`, `Δ_𝖺(1)` and `Q G(1) Q^*`
(`Data.innerLandauInvertible_iff_of_J_eq_zero`), invertible for every sequence
(`SequenceOperators.isUnit_ckern_deltaP_one`, …).  Then all the operators of the pair converge,
and the inverses exist near `1` (`PairConcrete.Data.InputsTendsto.eventually_landauInvertible`).

The open steps are the general statements of `Core/SequenceOperatorsAtOne.lean`.

## Main statements

* `ZeroCouplingSetting.levelUnitData_pair`, `ZeroCouplingSetting.levelUnitData_one_pair`: the
  pair of the level at `U`, and at `U = 1`.
* `inputsTendsto_pairData_one`: the inputs of the pairs `(V i, J(V i))` of every sequence converge
  along `V i → 1`; `ZeroCouplingSetting.inputsTendsto_levelUnitData_pair`: so do those of a level.
* `innerLandauInvertible_pairData_one`, `landauInvertible_pairData_one`: the inverses exist at
  the pair `(1, 0)` of every sequence;
  `ZeroCouplingSetting.innerLandauInvertible_levelUnitData_one`,
  `ZeroCouplingSetting.landauInvertible_levelUnitData_one`: all the inverses exist at `U = 1`.
* `ZeroCouplingSetting.eventually_landauInvertible_levelUnitData_of_tendsto`: the inverses of
  Core `def:landau-operators`(iv) exist at the levels along every family of configurations
  converging to `1`;
  `ZeroCouplingSetting.eventually_landauInvertible_levelUnitData_chainLandauConfig`: **they exist
  at `U(B)`, for `B` near `0`.**

## References

* Supplement `S-prop:current-terms` (a), (c).
* Core `def:operators`, `def:landau-operators`, `thm:landau-operators`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices PairConcrete SequenceAverages SequenceOperators
  SequenceIndex CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The inner inverses of Core `def:landau-operators` exist at the pair `(1, 0)`** with
`𝖺 = 1`, of every sequence (`PairConcrete.Data.InnerLandauInvertible`): the current is `0`, so
that they are the inverses of `Δ'_𝖺(1)`, `Q'G'(1)²Q'^*`, `Δ_𝖺(1)` and `Q G(1) Q^*`
(`Data.innerLandauInvertible_iff_of_J_eq_zero`, `SequenceOperators.isUnit_ckern_deltaP_one`,
`SequenceOperators.isUnit_ckern_mop_one`, `SequenceOperators.isUnit_ckern_deltaA_one`,
`SequenceOperators.isUnit_ckern_qseq_gs_qseqStar_one`). -/
theorem innerLandauInvertible_pairData_one (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (r : ℝ) : (pairData S r 1 0 1).InnerLandauInvertible hG :=
  (Data.innerLandauInvertible_iff_of_J_eq_zero rfl).2
    ⟨isUnit_ckern_deltaP_one _ _ Average.logU_one one_pos,
      isUnit_ckern_mop_one _ _ Average.logU_one one_pos,
      isUnit_ckern_deltaA_one _ _ Average.logU_one one_pos,
      isUnit_ckern_qseq_gs_qseqStar_one _ _ Average.logU_one one_pos⟩

/-- **The inverses of Core `def:landau-operators`(iv) exist at the pair `(1, 0)`** with `𝖺 = 1`,
of every sequence (`PairConcrete.Data.LandauInvertible`): they are the inverses of `Δ_𝖺(1)` and
`Q G(1) Q^*` (`Data.landauInvertible_iff_of_J_eq_zero`,
`SequenceOperators.isUnit_ckern_deltaA_one`,
`SequenceOperators.isUnit_ckern_qseq_gs_qseqStar_one`). -/
theorem landauInvertible_pairData_one (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (r : ℝ) : (pairData S r 1 0 1).LandauInvertible hG :=
  (Data.landauInvertible_iff_of_J_eq_zero rfl).2
    ⟨isUnit_ckern_deltaA_one _ _ Average.logU_one one_pos,
      isUnit_ckern_qseq_gs_qseqStar_one _ _ Average.logU_one one_pos⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The inputs of the pairs `(V, J(V))` of a sequence converge along configurations `V → 1`** to
those of the pair `(1, 0)` (`PairConcrete.Data.InputsTendsto`), `𝖺 = 1`: the current is continuous
(`continuous_current`), and the averages are continuous at `1`, the radius `r` of the group mean
being positive (`SequenceAverages.continuousAt_qseq_one`,
`SequenceOperators.continuousAt_qpseq_one`, `PairConcrete.continuousAt_c2_one`). -/
theorem inputsTendsto_pairData_one (S : SeqDom) (hG : G.LieInput) {r : ℝ} (hr : 0 < r) {ι : Type*}
    {l : Filter ι} {V : ι → Config N (SequenceAverages.N0 S)} (hV : Tendsto V l (𝓝 1)) :
    (pairData S r 1 0 1).InputsTendsto l V fun i ↦ current (aC S) hG (V i) :=
  ⟨hV, ((_root_.CoreLean.continuous_current _ hG continuous_id).tendsto' 1 0
      (current_one _ _)).comp hV,
    fun A ↦ (continuousAt_qseq_one S hr A).tendsto.comp hV,
    fun lam ↦ (continuousAt_qpseq_one S hr lam).tendsto.comp hV,
    fun A B ↦ (continuousAt_c2_one S hr A B).tendsto.comp hV⟩

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The pair of the level at `U`** (`torusUnitData`): the pair of the old sequence of the level
with the group mean of radius `r`, the logarithm, the configuration `U`, its current `J(U)` and
`𝖺 = 1`. -/
theorem levelUnitData_pair (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).pair =
      pairData (P.levelSeq n m j hj) P.r (U.cast (P.size_eq_N0_levelSeq n m j hj))
        (Form1.cast (P.size_eq_N0_levelSeq n m j hj)
          (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace U)) 1 :=
  rfl

/-- **The pair of the level at `U = 1`** is the pair `(1, 0)` with `𝖺 = 1`: the current of `1`
vanishes. -/
theorem levelUnitData_one_pair (n m j : ℕ) (hj : j ≤ n) :
    (P.levelUnitData n m j hj 1).pair = pairData (P.levelSeq n m j hj) P.r 1 0 1 := by
  rw [levelUnitData_pair, Config.cast_one, current_one, ← Form1.castₗ_apply, map_zero]

/-- **The inputs of the pair of a level converge along configurations converging to `1`**
(`PairConcrete.Data.InputsTendsto`), on every torus of the chain, at every level `j ≤ n`:
`inputsTendsto_pairData_one` for the old sequence of the level. -/
theorem inputsTendsto_levelUnitData_pair (n m j : ℕ) (hj : j ≤ n) {ι : Type*} {l : Filter ι}
    {V : ι → Config N (P.chainScales n m).size} (hV : Tendsto V l (𝓝 1)) :
    (pairData (P.levelSeq n m j hj) P.r 1 0 1).InputsTendsto l
      (fun i ↦ (V i).cast (P.size_eq_N0_levelSeq n m j hj))
      (fun i ↦ Form1.cast (P.size_eq_N0_levelSeq n m j hj)
        (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (V i))) := by
  have h := inputsTendsto_pairData_one (P.levelSeq n m j hj) G.lieInput_of_compactSpace
    P.isLogRadius.pos (((Config.continuous_cast (P.size_eq_N0_levelSeq n m j hj)).tendsto' 1 1
      (Config.cast_one _)).comp hV)
  simp only [Form1.cast_current]
  rwa [aC, show a0 (P.levelSeq n m j hj) = _ from (P.levelTorus n m j hj).a0_toSeqDom] at h

/-- **At `U = 1` the inner inverses of Core `def:landau-operators` exist at every level**
(`PairConcrete.Data.InnerLandauInvertible`), on every torus of the chain: the pair of the level
at `1` is `(1, 0)` with `𝖺 = 1` (`levelUnitData_one_pair`, `innerLandauInvertible_pairData_one`). -/
theorem innerLandauInvertible_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (P.levelUnitData n m j hj 1).pair.InnerLandauInvertible G.lieInput_of_compactSpace := by
  rw [levelUnitData_one_pair]
  exact innerLandauInvertible_pairData_one _ _ _

/-- **At `U = 1` the inverses of Core `def:landau-operators`(iv) exist at every level**
(`PairConcrete.Data.LandauInvertible`), on every torus of the chain: the pair of the level at `1`
is `(1, 0)` with `𝖺 = 1` (`levelUnitData_one_pair`, `landauInvertible_pairData_one`). -/
theorem landauInvertible_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    (P.levelUnitData n m j hj 1).pair.LandauInvertible G.lieInput_of_compactSpace := by
  rw [levelUnitData_one_pair]
  exact landauInvertible_pairData_one _ _ _

/-- **The inverses of Core `def:landau-operators`(iv) exist at the levels along every family of
configurations converging to `1`** (Supplement `S-prop:current-terms`(a), (c)), on every torus of
the chain, at every level `j ≤ n`: the inputs of the pairs converge
(`inputsTendsto_levelUnitData_pair`), all the inverses exist at `1`
(`innerLandauInvertible_levelUnitData_one`, `landauInvertible_levelUnitData_one`), so that the
operators converge and stay invertible
(`PairConcrete.Data.InputsTendsto.eventually_landauInvertible`). -/
theorem eventually_landauInvertible_levelUnitData_of_tendsto (n m j : ℕ) (hj : j ≤ n)
    {ι : Type*} {l : Filter ι} {V : ι → Config N (P.chainScales n m).size}
    (hV : Tendsto V l (𝓝 1)) :
    ∀ᶠ i in l, (P.levelUnitData n m j hj (V i)).pair.LandauInvertible
      G.lieInput_of_compactSpace := by
  have hin := P.innerLandauInvertible_levelUnitData_one n m j hj
  have hout := P.landauInvertible_levelUnitData_one n m j hj
  rw [levelUnitData_one_pair] at hin hout
  filter_upwards [(P.inputsTendsto_levelUnitData_pair n m j hj hV).eventually_landauInvertible _
    hin hout] with i hi
  rw [levelUnitData_pair]
  exact hi

/-- **The inverses of Core `def:landau-operators`(iv) exist at the levels at `U(B)`, for `B` near
`0`** (Supplement `S-prop:current-terms`(a): "at a gauge field `G_1` is symmetric and positive
definite", Core `thm:landau-operators`(iv); (c): at `(1, 0)` the form is "`G(1)⁻¹`", positive):
on every torus of the chain, at every level `i ≤ n`, the compressed
`G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` and `Q G_1 Q^*` of the data of the level at `U(B)` are
invertible (`PairConcrete.Data.LandauInvertible`), for `B` near `0`.

At `B = 0` the configuration is `1` and the current `J(1) = 0`, so that `G_1⁻¹` is
`Δ_𝖺(1) = G(1)⁻¹ = 𝐇(1) + DRD^* + Q^*Q`, positive definite on the torus (the constants carry the
mass of `Q^*Q`), and `Q G(1) Q^*` is positive definite since `Q` is onto.  The inner inverses of
upstream's operators exist there as well: the data have `Ω_D` the whole torus and `𝖺 = 1`, and
`G' = (D^*D + Q'^* 𝖺 Q')⁻¹` (`Gp`, `constraintOp0`, with the weights `𝖺_j > 0`) is positive
definite, the constants carrying the mass of `Q'^* 𝖺 Q'`; then `R`, `G_π = G(1)` and its `H`
exist (`innerLandauInvertible_levelUnitData_one`, `landauInvertible_levelUnitData_one`).  All the
operators are built from `U(B)` and `J(U(B))`, continuous in `B`, by compositions and inverses
which are units at `B = 0`, so they are continuous at `B = 0` and stay invertible near it
(`eventually_landauInvertible_levelUnitData_of_tendsto`, along `U(B) → 1`,
`tendsto_chainLandauConfig`).  Core `thm:landau-operators` is stated on Dirichlet
domains; on the torus of the chain the argument is the one above. -/
theorem eventually_landauInvertible_levelUnitData_chainLandauConfig (n m : ℕ) (i : Fin (n + 1)) :
    ∀ᶠ B in 𝓝 0, (P.levelUnitData n m i i.is_le
      (P.chainLandauConfig n m B)).pair.LandauInvertible G.lieInput_of_compactSpace :=
  P.eventually_landauInvertible_levelUnitData_of_tendsto n m i i.is_le
    (P.tendsto_chainLandauConfig n m)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
