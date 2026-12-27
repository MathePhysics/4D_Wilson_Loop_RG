module

public import CoreLean.WilsonLoop.Core.Delta2Current
public import CoreLean.WilsonLoop.Core.LandauMinimiserReal
public import CoreLean.WilsonLoop.Core.LevelDeltaPiVertices
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelSecondCorrection

/-!
# The second correction `Δ^{(2)}_π` of a level at the current of the configuration

On the old sequence of a level `j`, at the pair `(V, J(V))`, the operator `H` of Core
`def:landau-operators`(ii) is the constrained minimiser of the form of `Δ_𝖺 - Δ'_π` under the
average, and `Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)}(V, J(V)) 𝒫`, where `Δ^{(2)}(V, J(V))` is the correction by a
current `levelSecondCorrection` of `Core/LevelSecondCorrection.lean` at this `H` and at the current
of `V`.  The minimiser and the current both vary with the configuration.

## Main definitions

* `ZeroCouplingSetting.levelGpiInverseAt`: the real compression of `G_π⁻¹ = Δ_𝖺 - Δ'_π`.
* `ZeroCouplingSetting.levelCurrentAt`: the current `J(V)` on the `𝔤`-valued `1`-forms.
* `ZeroCouplingSetting.levelMinimiserAt`: the operator `H` at the pair `(V, J(V))`.
* `ZeroCouplingSetting.levelDelta2At`: the operator `Δ^{(2)}(V, J(V))`.

## Main statements

* `ZeroCouplingSetting.levelGpiInverseAt_one`, `ZeroCouplingSetting.levelMinimiserAt_one`: at the
  trivial configuration they are the Landau operator of the level and its minimiser
  `levelMinimiserOne`.
* `ZeroCouplingSetting.levelUnitDataAt_pair_J`: the current of the pair of a level.
* `ZeroCouplingSetting.Hpi_levelUnitDataAt_valL2`: `H` of the pair on the `𝔤`-valued functions.
* `ZeroCouplingSetting.compressForm1L2_delta2pi_levelUnitDataAt`: **the real compression of
  `Δ^{(2)}_π`**; `ZeroCouplingSetting.eventually_bareLevelDelta2pi_eventuallyEq`: the bare
  families agree near the zero field, in the regime.

The vertices of `Δ^{(2)}(V, J(V))` and of `Δ^{(2)}_π` are in `Core/LevelDelta2Vertices.lean`.

## References

Core `def:landau-operators`(ii), (iii), `thm:landau-operators`(iv).  Supplement
`S-eq:g-one-inverse`, `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete SequenceAverages SequenceIndex
  SequenceOperators WalkLocal
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace

section Def

variable (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0))

/-- **The real compression of `G_π⁻¹ = Δ_𝖺 - Δ'_π`** (Core `def:landau-operators`(ii)) to the fine
`1`-forms, at the pair `(V, J(V))` of the old sequence of the level `j`. -/
def levelGpiInverseAt :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  compressForm1L2 h𝔤 ((DA (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair -
    DeltaPi (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ)

/-- **The real compression of `Δ_𝖺` of the pair of a level** (Core `def:operators`(iv)) is that of
the operator `Δ_𝖺(V)` of the old sequence, the `1`-forms read through the currying. -/
theorem compressForm1L2_dA_levelUnitDataAt :
    compressForm1L2 h𝔤 ((DA (P.levelSeq n m j hj) h𝔤
        (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) =
      compressL2 h𝔤 (((LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
        (Site (P.levelSize n m 0))).symm.conj (DeltaA (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r)
          Average.logU V 1 Set.univ (aC_ne _))).restrictScalars ℝ) := by
  simp only [levelUnitDataAt, levelUnitData_pair, pairData, Config.cast_cast]
  exact congrArg (fun U : Config N (P.levelSize n m 0) ↦ compressL2 h𝔤
    (((LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
      (Site (P.levelSize n m 0))).symm.conj (DeltaA (P.levelSeq n m j hj) h𝔤
        (Average.InBall P.r) Average.logU U 1 Set.univ (aC_ne _))).restrictScalars ℝ))
    (Config.cast_rfl V)

/-- **`G_π⁻¹ = Δ_𝖺 - Δ'_π`** on the real compressions (Core `def:landau-operators`(ii)). -/
theorem levelGpiInverseAt_eq_sub :
    P.levelGpiInverseAt n m j hj V =
      compressL2 h𝔤 (((LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
        (Site (P.levelSize n m 0))).symm.conj (DeltaA (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r)
          Average.logU V 1 Set.univ (aC_ne _))).restrictScalars ℝ) -
        (compressForm1L2 h𝔤 ((DeltaPi (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) :
          Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)))) := by
  rw [← compressForm1L2_dA_levelUnitDataAt, levelGpiInverseAt, LinearMap.restrictScalars_sub]
  exact compressForm1L2_sub h𝔤 _ _

/-- **The current `J(V)`** (Core `def:current`(ii)) at the spacing `a₀` of the fine lattice, as a
`𝔤`-valued `1`-form. -/
def levelCurrentAt :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 V)

/-- **The operator `H = G_π Q^* (Q G_π Q^*)⁻¹` of the level `j`** (Core `def:landau-operators`(ii))
at the pair `(V, J(V))`, from the fields on the bonds of the level to the fine `1`-forms: the
minimiser of the form of `Δ_𝖺 - Δ'_π` with a given average. -/
def levelMinimiserAt :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  LinearMap.constrainedMinimiser (P.levelGpiInverseAt n m j hj V) (P.levelLayerAverageAt n m j hj V)

/-- **The correction `Δ^{(2)}` of the level `j`** (Core `def:landau-operators`(iii)) at the pair
`(V, J(V))`: the symmetric operator of the form `2⟨H 𝖢^{(2)}(V)(A), J(V)⟩`, with `H` that of the
same pair. -/
def levelDelta2At :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  P.levelSecondCorrection n m j hj V (P.levelMinimiserAt n m j hj V) (P.levelCurrentAt n m V)

/-- At the trivial configuration, where the current vanishes, `G_π⁻¹` is `Δ_𝖺`: the Landau operator
of the level in the units of the fine spacing (Core `def:landau-operators`(ii)). -/
theorem levelGpiInverseAt_one :
    P.levelGpiInverseAt n m j hj 1 =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j := by
  unfold levelGpiInverseAt levelUnitDataAt
  rw [Config.cast_one, levelUnitData_one_pair, Data.deltaPi_eq_zero rfl, sub_zero]
  exact P.compressL2_DeltaA_levelSeq_one n m j hj

/-- At the trivial configuration, where the current vanishes, `H` is `levelMinimiserOne`. -/
theorem levelMinimiserAt_one :
    P.levelMinimiserAt n m j hj 1 = P.levelMinimiserOne n m j hj := by
  rw [levelMinimiserAt, levelGpiInverseAt_one, LinearMap.constrainedMinimiser_smul
      (inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')), levelMinimiserOne]

end Def

/-- The configurations `exp(iz)`, read on the lattice of the data of a level, tend to `1`. -/
theorem tendsto_cast_toConfig_expField (n m : ℕ) :
    Tendsto (fun z ↦ (expField h𝔤 1 z).toConfig.cast (P.chainScales n m).size_eq_nn.symm)
      (𝓝 0) (𝓝 1) := by
  refine ((Config.continuous_cast _).comp (GField.continuous_toConfig.comp
    (continuous_expField h𝔤 1))).tendsto' 0 1 ?_
  rw [Function.comp_apply, Function.comp_apply, expField_zero, GField.toConfig_one,
    Config.cast_one]

/-- The current of the pair of a level at `V` is the current `J(V)` at the spacing `a₀`. -/
theorem levelUnitDataAt_pair_J (n m j : ℕ) (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    (P.levelUnitDataAt n m j hj V).pair.J =
      current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 V := by
  have h : (P.levelUnitDataAt n m j hj V).pair.J =
      current (aC _) h𝔤 (P.levelUnitDataAt n m j hj V).pair.U :=
    DomainSeq.stepData_J_current h𝔤 (P.levelTorus n m j hj) P.r (Nat.succ_le_succ hj) _
  rw [h, P.levelUnitDataAt_pair_U n m j hj V]
  exact congrArg (fun a : ℝ ↦ current (a : ℂ) h𝔤 V) (P.a0_levelSeq n m j hj)

/-- **The inner inverses of Core `def:landau-operators` exist near the trivial configuration**
(`PairConcrete.Data.InnerLandauInvertible`) at the pairs `(exp(iz), J(exp(iz)))` of a level, on
every torus of the chain. -/
theorem eventually_innerLandauInvertible_levelUnitDataAt_expField (n m j : ℕ) (hj : j ≤ n) :
    ∀ᶠ z in 𝓝 0, (P.levelUnitDataAt n m j hj (expField h𝔤 1 z).toConfig).pair.InnerLandauInvertible
      (S := P.levelSeq n m j hj) h𝔤 := by
  have hin := P.innerLandauInvertible_levelUnitData_one n m j hj
  rw [levelUnitData_one_pair] at hin
  exact (P.inputsTendsto_levelUnitData_pair n m j hj
    (P.tendsto_cast_toConfig_expField n m)).eventually_innerLandauInvertible _ hin

section Level

variable {n m j : ℕ} (hj : j ≤ n) {V : Config N (P.levelSize n m 0)}

/-- **The operator `H` of the pair of a level on the `𝔤`-valued functions** (Core
`def:landau-operators`(ii)) is `levelMinimiserAt`, the bonds of the layer read on the unit
lattice of the level. -/
theorem Hpi_levelUnitDataAt_valL2
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J)
    (hK : (P.levelUnitDataAt n m j hj V).pair.InnerLandauInvertible (S := P.levelSeq n m j hj) h𝔤)
    (B : LieSpace.L2 G.lieInput_of_compactSpace (LBond (P.levelSeq n m j hj))) :
    Hpi (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair (valL2 h𝔤 _ B) =
      valForm1L2 h𝔤 _ (P.levelMinimiserAt n m j hj V
        (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
          (P.levelUnitForm1L2 n m j hj).symm B)) := by
  refine (hK.Hpi_valL2 (P.isFull_levelSeq n m j hj) ha rfl rfl hr B).trans ?_
  exact congrArg (valForm1L2 h𝔤 _) (LinearMap.congr_fun
    (LinearMap.constrainedMinimiser_isometry_comp (P.levelGpiInverseAt n m j hj V) _
      (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans (P.levelUnitForm1L2 n m j hj).symm)) B).symm

/-- **The real compression of `Δ^{(2)}_π` of the level `j` at the pair `(V, J(V))`** (Core
`def:landau-operators`(iii)) is `𝒫ᵀ Δ^{(2)}(V, J(V)) 𝒫`. -/
theorem compressForm1L2_delta2pi_levelUnitDataAt [ConnectedSpace G.carrier]
    (hV : LatticeKappa.IsGField G V)
    (hT : HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU V)
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J)
    (hK : (P.levelUnitDataAt n m j hj V).pair.InnerLandauInvertible
      (S := P.levelSeq n m j hj) h𝔤) :
    compressForm1L2 h𝔤 ((Delta2pi (P.levelSeq n m j hj) h𝔤
        (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) =
      (P.levelPcalAt n m j hj V).adjoint ∘ₗ
        P.levelDelta2At n m j hj V ∘ₗ P.levelPcalAt n m j hj V := by
  let d : PairConcrete.Data (P.levelSeq n m j hj) N := (P.levelUnitDataAt n m j hj V).pair
  have hU : d.U = V := P.levelUnitDataAt_pair_U n m j hj V
  have hJ : d.J = current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 V :=
    P.levelUnitDataAt_pair_J n m j hj V
  have hJr μ x : d.J μ x ∈ G.lie := by
    rw [hJ]
    exact current_mem_lie_of_isGField h𝔤 (by simp) hV μ x
  refine (PairConcrete.compressForm1L2_Delta2pi (d := d) h𝔤 rfl (hU ▸ hV) (by rw [hU]; exact hT)
    hK).trans (congrArg (fun T ↦ (P.levelPcalAt n m j hj V).adjoint ∘ₗ T ∘ₗ
      P.levelPcalAt n m j hj V) ?_)
  rw [levelDelta2At, levelCurrentAt, ← hJ]
  refine LinearMap.ext fun g ↦ ext_inner_left ℝ fun f ↦ ?_
  refine Eq.trans ?_ (P.inner_levelSecondCorrection hj V _ _ f g).symm
  refine (PairConcrete.inner_compressForm1L2_Delta2 (d := d) h𝔤
    (H := P.levelMinimiserAt n m j hj V ∘ₗ (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
      (P.levelUnitForm1L2 n m j hj).symm).toLinearMap)
    (P.Hpi_levelUnitDataAt_valL2 hj ha hr hK) hJr f g).trans ?_
  rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
  rfl

end Level

/-- **`Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)}(V, J(V)) 𝒫` near the trivial configuration** (Core
`def:landau-operators`(iii), `thm:landau-operators`(iv)): in the regime the bare families agree near
the zero field, on every torus of the chain. -/
theorem eventually_bareLevelDelta2pi_eventuallyEq [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      (bareMapFamily h𝔤 fun V ↦ compressForm1L2 h𝔤 ((Delta2pi (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ)) =ᶠ[𝓝 0]
        bareMapFamily h𝔤 fun V ↦ (P.levelPcalAt n m j hj V).adjoint ∘ₗ
          P.levelDelta2At n m j hj V ∘ₗ P.levelPcalAt n m j hj V := by
  filter_upwards [eventually_retainedLandauRealAt_levelUnitDataAt_expField] with P h n m j hj
  refine P.bareMapFamily_eventuallyEq_of_hasTransportsIn hj ?_
  filter_upwards [h n m j hj, P.eventually_innerLandauInvertible_levelUnitDataAt_expField n m j hj]
    with z hz hK hV hT
  exact P.compressForm1L2_delta2pi_levelUnitDataAt hj hV hT hz.1 hz.2 hK

end CoreLean.WilsonLoop.ZeroCouplingSetting
