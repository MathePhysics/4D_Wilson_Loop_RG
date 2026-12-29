module

public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.Core.LandauSystemOne
public import CoreLean.WilsonLoop.Core.LevelGaugeAverageComposite
public import CoreLean.WilsonLoop.Core.RegularStepNearOne
public import CoreLean.WilsonLoop.Core.SequenceLandauGaugeOne

/-!
# The linearised Landau gauge of the chain at `U = 1`

On the torus of the chain for the step `n + 1`, the operator `E₃ = Π'ΔDᵀ` of the linearised Landau
gauge at `U = 1` (`chainLandauGaugeOne`; Core `def:landau-gauge`, `def:operators`(iii)) annihilates
every field whose reading on the fine lattice of the torus sequence is in upstream's Landau gauge of
`1` (`RetainedGauge.InLandauGauge`): `R(1)D^*(1)X = 0` makes `D^*X` orthogonal to `Δ(ker Q'(1))`
(`RetainedGauge.InLandauGauge.pairForm0_Ds1L_D0L_eq_zero`), so `ΔD^*X ⊥ ker Q'(1)`, and
`ker P_{n+1}(1) ⊆ ker Q'(1)`: the coarse gauge average of the chain is `L^{2(n+1)} Q'_{n+1}(1)`
compressed to `𝔤` (`seqComp_levelGaugeAverage_one_apply_eq_zero_iff`), which reads `Q'(1)` on the
single layer of the torus sequence (`DomainSeq.Qpseq_torus_eq_zero`).  The projection
`Π' = 1 - PᵀP` is the orthogonal projection onto `ker P`, as `PPᵀ = 1`
(`chainGaugeAverageKerProjOne_eq_starProjection`).

## Main statements

* `ZeroCouplingSetting.isRegularStep_Mpow_one`: `1` is regular at every step of the chain.
* `ZeroCouplingSetting.seqComp_chainLevelGaugeAverage_one_comp_adjoint`,
  `ZeroCouplingSetting.chainGaugeAverageOne_comp_adjoint`: `P_j(1) P_j(1)ᵀ = 1`, `j ≤ n + 1`.
* `ZeroCouplingSetting.seqComp_chainLevelStep_one_comp_chainLevelGaugeAction`,
  `ZeroCouplingSetting.chainAverageOne_comp_chainLevelGaugeAction_one`:
  `Q_j(1) D = D̄_j(1) P_j(1)`, `j ≤ n + 1`.
* `ZeroCouplingSetting.chainGaugeAverageKerProjOne_eq_starProjection`: `Π' = 1 - PᵀP` is the
  orthogonal projection onto `ker P_{n+1}(1)`.
* `ZeroCouplingSetting.chainGaugeAverageOne_apply_eq_zero_iff`: the kernel of `P_{n+1}(1)`.
* `ZeroCouplingSetting.chainLandauGaugeOne_eq_zero_of_inLandauGauge`: **`E₃X = 0` for `X` in the
  Landau gauge of `1`**.

## References

* Core `def:landau-gauge`, `def:operators`(iii), `def:relative-average-order`.
* Supplement `S-eq:linear-setting`, `S-lem:top-taylor`(i).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup SequenceOperators MultiscaleAverages
open scoped InnerProductSpace LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The coarse gauge averages of the chain at `U = 1` are those of upstream's tower at `1`. -/
theorem chainLevelGaugeAverage_one (n m : ℕ) :
    P.chainLevelGaugeAverage n m 1 = levelGaugeAverage G.lieInput_of_compactSpace
      (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
      (Average.InBall P.r) Average.logU 1 := by
  change levelGaugeAverage _ _ _ _ _ _ (P.towerConfig n m 1) = _
  rw [towerConfig, Config.cast_one]

/-- **The trivial configuration is regular at every step of the chain**: its averaged
configurations are `1` (`Mpow_inBall_one`), which is regular at every step
(`eventually_isRegularStep_nhds_one`). -/
theorem isRegularStep_Mpow_one {n i : ℕ} (m : ℕ) (hi : i ≤ n + 1) :
    IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius i
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU 1 i) := by
  rw [Mpow_inBall_one (P.le_chainScales_k (n := n) m hi)]
  exact (eventually_isRegularStep_nhds_one G G.isClosed_mats P.isLogRadius.pos _ _ _ i).self_of_nhds
    fun _ _ ↦ G.carrier.one_mem

/-- **`P_j(1) P_j(1)ᵀ = 1`** at every level `j ≤ n + 1` of the chain (Supplement
`S-eq:linear-setting`): the trivial configuration is regular at every step
(`isRegularStep_Mpow_one`), so `seqComp_levelGaugeAverage_comp_adjoint` applies. -/
theorem seqComp_chainLevelGaugeAverage_one_comp_adjoint {n j : ℕ} (m : ℕ) (hj : j ≤ n + 1) :
    seqComp (P.chainLevelGaugeAverage n m 1) j ∘ₗ
        (seqComp (P.chainLevelGaugeAverage n m 1) j).adjoint = LinearMap.id := by
  rw [chainLevelGaugeAverage_one]
  exact seqComp_levelGaugeAverage_comp_adjoint (P.le_chainScales_k m hj) fun i hi ↦
    P.isRegularStep_Mpow_one m (by omega)

/-- **`P_{n+1}(1) P_{n+1}(1)ᵀ = 1`** (Supplement `S-eq:linear-setting`;
`seqComp_chainLevelGaugeAverage_one_comp_adjoint` at the level `n + 1`). -/
theorem chainGaugeAverageOne_comp_adjoint (n m : ℕ) :
    P.chainGaugeAverageOne n m ∘ₗ (P.chainGaugeAverageOne n m).adjoint = LinearMap.id :=
  P.seqComp_chainLevelGaugeAverage_one_comp_adjoint m le_rfl

/-- **`Q_j(1) D = D̄_j(1) P_j(1)`** at every level `j ≤ n + 1` of the chain (Supplement
`S-eq:covariance-of-average`): the trivial configuration is regular at every step
(`isRegularStep_Mpow_one`), so `seqComp_levelStep_comp_levelGaugeAction` applies. -/
theorem seqComp_chainLevelStep_one_comp_chainLevelGaugeAction {n j : ℕ} (m : ℕ)
    (hj : j ≤ n + 1) :
    seqComp (P.chainLevelStep n m 1) j ∘ₗ P.chainLevelGaugeAction n m 1 0 =
      P.chainLevelGaugeAction n m 1 j ∘ₗ seqComp (P.chainLevelGaugeAverage n m 1) j := by
  refine seqComp_levelStep_comp_levelGaugeAction (P.le_chainScales_k m hj) (fun i hi ↦ ?_)
    fun _ _ ↦ rfl
  rw [towerConfig, Config.cast_one]
  exact P.isRegularStep_Mpow_one m (by omega)

/-- **`Q_{n+1}(1) D = D̄_{n+1}(1) P_{n+1}(1)`** (Supplement `S-eq:covariance-of-average`) on the
torus of the chain (`seqComp_chainLevelStep_one_comp_chainLevelGaugeAction` at the level
`n + 1`). -/
theorem chainAverageOne_comp_chainLevelGaugeAction_one (n m : ℕ) :
    P.chainAverageOne n m ∘ₗ P.chainLevelGaugeAction n m 1 0 =
      P.chainLevelGaugeAction n m 1 (n + 1) ∘ₗ P.chainGaugeAverageOne n m :=
  P.seqComp_chainLevelStep_one_comp_chainLevelGaugeAction m le_rfl

/-- **`Π' = 1 - PᵀP` is the orthogonal projection onto `ker P_{n+1}(1)`**: `PPᵀ = 1`
(`chainGaugeAverageOne_comp_adjoint`), so `1 - PᵀP = 1 - Pᵀ(PPᵀ)⁻¹P`
(`LinearMap.id_sub_adjoint_comp_ringInverse_comp_eq_starProjection`). -/
theorem chainGaugeAverageKerProjOne_eq_starProjection (n m : ℕ) :
    P.chainGaugeAverageKerProjOne n m =
      ((LinearMap.ker (P.chainGaugeAverageOne n m)).starProjection : Module.End ℝ _) := by
  have h := P.chainGaugeAverageOne_comp_adjoint n m
  have hu : IsUnit (P.chainGaugeAverageOne n m ∘ₗ (P.chainGaugeAverageOne n m).adjoint) := by
    rw [h]
    exact isUnit_one
  have hi : Ring.inverse (LinearMap.id : Module.End ℝ
      (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m (n + 1))))) = LinearMap.id :=
    Ring.inverse_one _
  rw [← LinearMap.id_sub_adjoint_comp_ringInverse_comp_eq_starProjection _ hu, h, hi,
    LinearMap.id_comp]
  rfl

/-- **The kernel of `P_{n+1}(1)`**: a `𝔤`-valued `0`-form of the fine lattice is annihilated by the
coarse gauge average of the chain at `U = 1` iff its values are annihilated by upstream's composite
`Q'_{n+1}(1)` of the block averages (`seqComp_levelGaugeAverage_one_apply_eq_zero_iff`). -/
theorem chainGaugeAverageOne_apply_eq_zero_iff {n m : ℕ}
    {l : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))} :
    P.chainGaugeAverageOne n m l = 0 ↔
      Qpcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU 1 (n + 1) (LieSpace.valL2 _ _ l) = 0 := by
  rw [chainGaugeAverageOne, chainLevelGaugeAverage_one]
  exact seqComp_levelGaugeAverage_one_apply_eq_zero_iff _ Average.logU_one

/-- **`E₃ = Π'ΔDᵀ` annihilates the fields in the Landau gauge of `1`** (Core `def:landau-gauge`,
`def:operators`(iii): `R(1)D^*(1)X = 0`, `R` the orthogonal projection onto `Δ(ker Q')`): on the
torus of the chain for the step `n + 1`, a field `X` of the fine lattice whose values, read on the
fine lattice of the torus sequence, are in upstream's Landau gauge of `1` has `E₃X = 0`.

`Π'` is the orthogonal projection onto `ker P_{n+1}(1)`
(`chainGaugeAverageKerProjOne_eq_starProjection`), so it suffices that `⟨ΔDᵀX, λ⟩ = ⟨DᵀX, Δλ⟩`
vanish for `λ ∈ ker P_{n+1}(1)`.  On the `𝔤`-valued forms `Dᵀ` and `Δ = DᵀD` are upstream's `D^*`
and `D^*D` at the spacing `1` (`adjoint_covariantDerivative`, `valL2_covariantDivergence`,
`valForm1L2_covariantDerivative`), and the scalar product the real part of upstream's pairing
(`LieSpace.inner_projL2_eq_re_pair0`); at the spacing `a₀` of the torus sequence the pairing
vanishes (`RetainedGauge.InLandauGauge.pairForm0_Ds1L_D0L_eq_zero`), `λ` being compressed with
`Q'(1)λ = 0` (`chainGaugeAverageOne_apply_eq_zero_iff`, `Qpcomp_congr_Mpow`,
`DomainSeq.Qpseq_torus_eq_zero`), and the operators are homogeneous in the spacing. -/
theorem chainLandauGaugeOne_eq_zero_of_inLandauGauge {n m : ℕ}
    {X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hX : RetainedGauge.InLandauGauge (P.chainTorus n m).toSeqDom G.lieInput_of_compactSpace
      Set.univ RelativeAverage.oneC (LieSpace.valForm1L2 _ _ X)) :
    P.chainLandauGaugeOne n m X = 0 := by
  rw [chainLandauGaugeOne, LinearMap.comp_apply, LinearMap.comp_apply,
    chainGaugeAverageKerProjOne_eq_starProjection, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
  intro l hl
  rw [LinearMap.mem_ker, chainGaugeAverageOne_apply_eq_zero_iff] at hl
  -- `Q'(1)λ = 0` on the torus sequence
  have hQ : Qpseq (P.chainTorus n m).toSeqDom (fun _ ↦ True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1
        (LieSpace.valL2 _ _ l) = 0 := by
    refine DomainSeq.Qpseq_torus_eq_zero ?_
    rw [Qpcomp_congr_Mpow (inN' := fun _ ↦ True)
      (log' := fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) _
      fun _ _ ↦ by
        rw [Mpow_one Average.logU_one, Mpow_one (by simpa using CoreLean.LogM_one (N := N))]]
      at hl
    exact hl
  -- `⟨ΔDᵀX, λ⟩ = ⟨DᵀX, DᵀDλ⟩`, read on upstream's forms at the spacing `1`
  have hU : LatticeKappa.IsGField G (1 : Config N (P.levelSize n m 0)) :=
    fun _ _ ↦ G.carrier.one_mem
  rw [chainLaplacianOne, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    ← LinearMap.adjoint_inner_right, P.chainLevelGaugeAction_one (Nat.zero_le _), pow_zero,
    adjoint_covariantDerivative,
    ← LieSpace.projL2_valL2 (covariantDivergence _ _ _ (covariantDerivative _ _ _ l)),
    LieSpace.inner_projL2_eq_re_pair0, valL2_covariantDivergence _ hU,
    valL2_covariantDivergence _ hU, valForm1L2_covariantDerivative _ hU, Complex.ofReal_one]
  exact congrArg Complex.re
    (hX.pair0_Ds1L_D0L_eq_zero (PairConcrete.Data.piF0_univ_valL2 _ _) hQ)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
