module

public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.PairConeAverages
public import CoreLean.WilsonLoop.Core.RegularFieldLandauOperators
public import CoreLean.WilsonLoop.Core.SequenceOperatorsNearOne
public import CoreLean.WilsonLoop.Core.StepLandauOperators
public import CoreLean.WilsonLoop.Core.TorusProblemBridge

/-!
# The gauge fields near `1` give real pairs of the Landau gauge, on every sequence

Core `thm:landau-operators`(iv) ("A gauge field") states that at a configuration `U` with values in
`G` and its current `J(U)` the operators of the Landau gauge are real.  Reading them as operators of
inner product spaces takes a few more properties of the pair: the transports of the averages lie in
`G`, the averages are the holomorphic ones, and the inverses exist.  This file collects them
(`PairConcrete.Data.IsRealLandauPair`) and proves that they hold on every sequence of domains with a
large block size at the gauge fields near `1`.

## Main definitions

* `PairConcrete.Data.IsRealLandauPair`: a pair on the torus with values in `G` and its current, at
  which the operators of the Landau gauge are real and invertible.

## Main statements

* `WilsonLoop.DomainSeq.exists_eventually_isRealLandauPair_nhds_one`: **the gauge fields near `1`
  give such pairs**, on every sequence of domains with a large block size;
  `WilsonLoop.DomainSeq.exists_eventually_isRealLandauPair_stepData_nhds_one`: so do the data of
  the steps.

## Implementation notes

The bound of the block size depends on `L` and `G` only.  The neighbourhood of `1` may depend on the
torus: it serves the derivatives at `U = 1`, which see the germ only.

## References

* Core `def:operators`, `def:landau-operators`, `thm:landau-operators`(iv).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators GaugeGroup CompressedInverse
  WalkLocal WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A real pair of the Landau gauge on the torus** (Core `def:landau-operators`(i)–(iii),
`thm:landau-operators`(iv), "A gauge field"): a configuration with values in `G` and its current,
with `𝖺 = 1` and the torus as the Dirichlet domain, at which the averages are the holomorphic ones,
with transports in `G`, and the operators of the Landau gauge preserve `𝔤` and exist. -/
structure PairConcrete.Data.IsRealLandauPair (hG : G.LieInput) {S : SeqDom}
    (d : PairConcrete.Data S N) : Prop where
  aa_eq : d.aa = 1
  ΩD_eq : d.ΩD = Set.univ
  J_eq : d.J = current (PairConcrete.aC S) hG d.U
  isGField : LatticeKappa.IsGField G d.U
  /-- The transports of the averages of the `0`-forms lie in `G`. -/
  hasTransportsIn : HasTransportsIn G S d.inN d.log d.U
  /-- The averages are the holomorphic ones on the cones of the layers. -/
  agreesWithHolomorphic : d.AgreesWithHolomorphic
  /-- The operators of the Landau gauge preserve `𝔤`. -/
  retainedLandauRealAt : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J
  /-- The inverses in `G'`, `R`, `G_π` and `H` exist. -/
  innerLandauInvertible : d.InnerLandauInvertible hG

namespace WilsonLoop.DomainSeq

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The gauge fields near `1` give real pairs of the Landau gauge** (Core
`thm:landau-operators`(iv)): there is a block size `M`, depending on `L` and `G` only, such that on
every sequence of domains with the scale factor `L`, the block size at least `M` and the separation
`R ≥ 2`, the pair `(U, J(U))` with `𝖺 = 1` is real for the gauge fields `U` in a neighbourhood of
`1`. -/
theorem exists_eventually_isRealLandauPair_nhds_one (hG : G.LieInput) (L : ℕ) :
    ∃ M ≥ L, ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), M ≤ L ^ e → 2 ≤ R → ∀ {r : ℝ}, G.IsLogRadius r →
        ∀ᶠ U : GField G S.size in 𝓝 1,
          (pairData D.toSeqDom r (U.toConfig.cast D.size_eq_N0)
            (current (PairConcrete.aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0))
              1).IsRealLandauPair hG := by
  obtain ⟨_, a, ha, M, hM, H⟩ := exists_holdsAt_and_retainedLandauRealAt_of_regularField hG L
  refine ⟨M, hM, ?_⟩
  rintro S rfl e he R _ D hMe hR r hr
  have ht : Tendsto (fun U : GField G S.size ↦ U.toConfig.cast D.size_eq_N0) (𝓝 1) (𝓝 1) :=
    ((Config.continuous_cast _).comp GField.continuous_toConfig).tendsto' _ _ (by
      rw [Function.comp_apply, GField.toConfig_one, Config.cast_one])
  let α := min a (regAvgSmallConst G r S.L)
  have hα : 0 < α := lt_min ha (regAvgSmallConst_pos G hr.pos S.L_pos)
  have hreg : ∀ᶠ U : GField G S.size in 𝓝 1,
      SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α :=
    SupportField.continuous_restrict.continuousAt.eventually
      (eventually_mem_regularFields_of_lt (one_mem_regularFields le_rfl) hα)
  filter_upwards [hreg, ht.eventually (eventually_hasTransportsIn_nhds_one hr _),
    (inputsTendsto_pairData_one D.toSeqDom hG hr.pos ht).eventually_innerLandauInvertible hG
      (innerLandauInvertible_pairData_one D.toSeqDom hG r)] with U hU hT hI
  have hUG : LatticeKappa.IsGField G (U.toConfig.cast D.size_eq_N0) :=
    (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig U)
  exact
    { aa_eq := rfl
      ΩD_eq := rfl
      J_eq := rfl
      isGField := hUG
      hasTransportsIn := hT hUG
      agreesWithHolomorphic := D.agreeOnLayerCones_pairData hr
        (S.two_mul_L_le_mul_pow hR (hM.trans hMe)) hα.le (min_le_right _ _)
        fun _ hi ↦ .of_restrict_mem_regularFields_univ hG hα.le hU hi
      retainedLandauRealAt := (H D.toSeqDom rfl hMe _ hα.le (min_le_left _ _)
        ((restrict_univ_mem_regularFields_iff hG hα.le U).1 hU)).2
      innerLandauInvertible := hI }

/-- **The data of a step at the gauge fields near `1` are real pairs of the Landau gauge**:
`exists_eventually_isRealLandauPair_nhds_one` for the old sequence of a step, which is the sequence
of the truncated domains (`stepData_pair_of_truncate`). -/
theorem exists_eventually_isRealLandauPair_stepData_nhds_one (hG : G.LieInput) (L : ℕ) :
    ∃ M ≥ L, ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), M ≤ L ^ e → 2 ≤ R → ∀ {r : ℝ}, G.IsLogRadius r →
        ∀ {n : ℕ} (hn : n + 1 ≤ S.k), ∀ᶠ U : GField G S.size in 𝓝 1,
          (D.stepData r n hn U.toConfig
            (current (S.spacing 0 : ℂ) hG U.toConfig)).pair.IsRealLandauPair hG := by
  obtain ⟨M, hM, H⟩ := exists_eventually_isRealLandauPair_nhds_one hG L
  refine ⟨M, hM, fun hS _ _ _ _ D hMe hR r hr n hn ↦ ?_⟩
  filter_upwards [H hS (D.truncate n) hMe hR hr] with U hU
  refine D.stepData_pair_of_truncate r n hn
    (fun S' d ↦ d.J = current (PairConcrete.aC S') hG d.U → d.IsRealLandauPair hG)
    (fun J' hJ' ↦ ?_) (stepData_J_current hG D r hn _)
  rwa [show J' = _ from hJ']

end WilsonLoop.DomainSeq

end CoreLean
