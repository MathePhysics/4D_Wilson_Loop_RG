module

public import CoreLean.WilsonLoop.Core.LandauOperatorFamilies
public import CoreLean.WilsonLoop.Core.LevelDelta2Current
public import CoreLean.WilsonLoop.Core.LevelSecondCorrectionBridge
public import CoreLean.WilsonLoop.Core.RegularGaugeParameterReal
public import CoreLean.WilsonLoop.Core.SecondOrderReal
public import CoreLean.WilsonLoop.Core.StepOperatorReal

/-!
# The operator to invert in a step of the chain, near the trivial configuration

For the old sequence of a level `j` and a configuration `V` of the fine lattice near `1`, the
operators of the pair `(V, J(V))` preserve the values in `𝔤`, and so does `𝖢^{(2)}(V)`.  Here the
operator `G₁(V, c)⁻¹` of a free current `c` (Supplement `S-eq:g-one-inverse`), with the regular
gauge parameter `φ̃`, is computed on the `𝔤`-valued `1`-forms:

`G₁(V, c)⁻¹ = Δ_𝖺(V) + a₀ (K_φ̃(V, c - J(V)) - K_λ(V, c)) - 𝒫ᵀ Δ^{(2)}(V, c) 𝒫`,

with the operators `K_λ` of the Hessian difference at the gauge parameters `φ̃` and `λ = G' R Dᵀ`
(`hessianDifferenceOperator`) and the second correction `Δ^{(2)}(V, c)` through the operator `H` of
the pair `(V, J(V))`.

## Main definitions

* `ZeroCouplingSetting.IsRealLevelConfig`: the properties of a configuration near `1` which are
  used.
* `ZeroCouplingSetting.levelGaugeParameterAt`: `λ = G' R Dᵀ` at `V`.
* `ZeroCouplingSetting.levelStepOperatorAt`: the operator `G₁(V, c)⁻¹`.

## Main statements

* `ZeroCouplingSetting.eventually_isRealLevelConfig_expField`: the configurations `e^{iz}` have the
  properties for `z` near `0`.
* `ZeroCouplingSetting.piF1_stepG1InvWith_levelUnitDataAt`,
  `ZeroCouplingSetting.stepG1With_levelUnitDataAt_valForm1L2`: `G₁(V, c)⁻¹` and `G₁(V, c)` on the
  `𝔤`-valued forms.

## References

* Supplement `S-prop:current-terms`(b), (d), `S-eq:g-one-inverse`, `S-eq:hessian-difference`; Core
  `def:operators`, `def:landau-operators`.
-/

@[expose] public section

open Filter
open scoped Ring RealInnerProductSpace Topology

noncomputable section

namespace CoreLean

open CompressedInverse ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages
  PairConcrete SequenceIndex SequenceAverages SequenceOperators WalkLocal WilsonLoop

/-! ### Two general facts on the `𝔤`-valued forms -/

namespace PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {d : Data S N}

omit [NeZero N] in
/-- `𝖢^{(2)}` of a pair near `1` preserves `𝔤`: a pair at `e^{iX}` whose averages are the
holomorphic ones (Core `def:landau-operators`(ii); `eventually_C2_cfgX_mem_lie`). -/
theorem Data.AgreesWithHolomorphic.C2_mem_lie (ha : d.AgreesWithHolomorphic)
    {X : Form1 N (SequenceAverages.N0 S)} (hU : d.U = SFBox.cfgX X)
    (h : ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      (∀ i x, B i x ∈ G.lie) → ∀ c, C2 S (fun _ ↦ True)
        (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) (SFBox.cfgX X) A B c ∈ G.lie)
    {A B : Form1 N (SequenceAverages.N0 S)} (hA : ∀ i x, A i x ∈ G.lie)
    (hB : ∀ i x, B i x ∈ G.lie) (c : LBond S) : C2 S d.inN d.log d.U A B c ∈ G.lie := by
  unfold Data.AgreesWithHolomorphic at ha
  rw [ha.C2_eq, hU]
  exact h A B hA hB c

/-- **The gauge parameter `λ_A = G' R D^* A`** (Core `def:landau-operators`(i)) on the `𝔤`-valued
forms is `a₀ G R Dᵀ A`, `D` at the spacing `1`, from the real compressions `a₀² G` of `G'` and `R`
of the projection. -/
theorem lamL_valForm1L2 (hG : G.LieInput) (hΩ : d.ΩD = Set.univ) (hV : LatticeKappa.IsGField G d.U)
    (hT : HasTransportsIn G S d.inN d.log d.U)
    {Gr Rr : Module.End ℝ (LieSpace.L2 hG (Site (SequenceAverages.N0 S)))}
    (h₁ : compressL2 hG ((Gp S hG d.inN d.log d.U d.aa Set.univ).restrictScalars ℝ) =
      a0 S ^ 2 • Gr)
    (h₂ : compressL2 hG ((Rs S hG d.inN d.log d.U d.aa Set.univ).restrictScalars ℝ) = Rr)
    (A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    lamL S hG d (valForm1L2 hG _ A) =
      aC S • valL2 hG _ ((Gr ∘ₗ Rr ∘ₗ (covariantDerivative hG 1 d.U).adjoint) A) := by
  have h := compressL2_Gp_comp_Rs_comp_Ds1L hG hV hT d.aa
  rw [h₁, h₂, LinearMap.smul_comp, smul_smul, sq, inv_mul_cancel_left₀ (a0_pos S).ne'] at h
  rw [← valL2_projL2_of_mem (lamL_valForm1L2_mem hG hΩ hV hT A), show aC S = (a0 S : ℂ) from rfl,
    Complex.coe_smul, ← map_smul, ← LinearMap.smul_apply, ← h, lamL, hΩ]
  rfl

end PairConcrete

namespace WilsonLoop.ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF " n:max => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-- **The configurations at which the operators of a level are real** (Core
`thm:landau-operators`(iv)): `V` has values in `G`, the averages at `V` are the holomorphic ones,
the transports lie in `G`, the averages, their second-order parts and the propagators preserve `𝔤`,
and the inner inverses of the Landau operators at `(V, J(V))` exist.  The configurations near `1`
have these properties (`eventually_isRealLevelConfig_expField`). -/
structure IsRealLevelConfig (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) : Prop where
  isGField : LatticeKappa.IsGField G V
  hasTransportsIn :
    HasTransportsIn G (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU V
  agreesWithHolomorphic : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic
  retainedLandauRealAt : RetainedLandauRealAt (S := P.levelSeq n m j hj)
    G.lieInput_of_compactSpace Set.univ (P.levelUnitDataAt n m j hj V).pair.U
      (P.levelUnitDataAt n m j hj V).pair.J
  innerLandauInvertible : (P.levelUnitDataAt n m j hj V).pair.InnerLandauInvertible
    (S := P.levelSeq n m j hj) G.lieInput_of_compactSpace
  C2_mem_lie : ∀ A B : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj)),
    (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 (P.levelSeq n m j hj) (P.levelUnitDataAt n m j hj V).pair.inN
        (P.levelUnitDataAt n m j hj V).pair.log (P.levelUnitDataAt n m j hj V).pair.U A B c ∈ G.lie

/-- **The configurations `e^{iz}`, `z` near `0`, are real at all the levels** (Core
`thm:landau-operators`(iv)). -/
theorem eventually_isRealLevelConfig_expField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n, ∀ᶠ z in 𝓝 0,
      P.IsRealLevelConfig (m := m) hj (expField G.lieInput_of_compactSpace 1 z).toConfig := by
  filter_upwards [eventually_retainedLandauRealAt_levelUnitDataAt_expField] with P h n m j hj
  have hn := P.four_mul_hS_add_four_le_nn_chainTorus n m
  have he : 1 ≤ P.e := by have := P.eM₁_le; have := P.K.two_le_eM₁; omega
  have hRM := (P.chainScales n m).two_mul_L_le_mul_pow (R := P.R) (e := P.e)
    (by have := P.twentySeven_le_R; omega) (Nat.le_self_pow (by omega) _)
  have hC := eventually_C2_cfgX_mem_lie h𝔤 G.isClosed_mats (P.levelSeq n m j hj) hn hRM
  have hv : Tendsto (valForm h𝔤 (n := P.levelSize n m 0)) (𝓝 0) (𝓝 0) :=
    (LinearMap.continuous_of_finiteDimensional
      (valForm h𝔤 (n := P.levelSize n m 0))).tendsto' 0 0 (map_zero _)
  filter_upwards [h n m j hj, eventually_hasTransportsIn_expField h𝔤 P.isLogRadius
    (P.levelSeq n m j hj), P.eventually_innerLandauInvertible_levelUnitDataAt_expField n m j hj,
    hv.eventually hC] with z hz hT hK hz₂
  have hcfg : (expField h𝔤 1 z).toConfig = SFBox.cfgX (valForm h𝔤 z) :=
    funext fun μ ↦ funext fun x ↦ toConfig_expField_one_apply h𝔤 z μ x
  exact
    { isGField := GField.isGField_toConfig _
      hasTransportsIn := hT
      agreesWithHolomorphic := hz.1
      retainedLandauRealAt := hz.2
      innerLandauInvertible := hK
      C2_mem_lie := fun A B hA hB c ↦ hz.1.C2_mem_lie
        ((P.levelUnitDataAt_pair_U n m j hj _).trans hcfg)
        (hz₂ fun i x ↦ valForm_mem_lie z i x) hA hB c }

/-! ### The operators -/

section Def

variable (n m j) (hj : j ≤ n) (V : Config N (P.levelSize n m 0))

/-- **The gauge parameter `λ = G' R Dᵀ`** of the Landau gauge of the level `j` at `V` (Core
`def:landau-operators`(i); `landauGaugeParameter`), on the fine lattice at the spacing `1`. -/
def levelGaugeParameterAt :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0)) :=
  landauGaugeParameter (covariantDerivative h𝔤 1 V)
    ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj V) (aseq 1 L j / (L : ℝ) ^ (2 * j))

/-- **The current `J(V)`** (Core `def:current`(ii)) at the spacing of the fine lattice, as a
`𝔤`-valued `1`-form. -/
def levelCurrentAt :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 V)

/-- **The second correction `Δ^{(2)}_π(V, c) = 𝒫ᵀ Δ^{(2)}(V, c) 𝒫`** of the level `j` by a free
current `c` (Core `def:landau-operators`(iii), Supplement `S-eq:g-one-inverse`), with the operator
`H` of the pair `(V, J(V))`. -/
def levelDelta2piFreeAt
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  (P.levelPcalAt n m j hj V).adjoint ∘ₗ
    P.levelSecondCorrection n m j hj V (P.levelMinimiserAt n m j hj V) c ∘ₗ
      P.levelPcalAt n m j hj V

/-- **The operator `G₁(V, c)⁻¹` of the level `j`** (Supplement `S-eq:g-one-inverse`) in a free
current `c`, with the regular gauge parameter: `Δ_𝖺(V) + a₀ (K_φ̃(V, c - J(V)) - K_λ(V, c)) -
Δ^{(2)}_π(V, c)`. -/
def levelStepOperatorAt
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  stepOperatorOf h𝔤 ((P.chainScales n m).spacing 0) V
    (regularGaugeParameter h𝔤 ((P.chainScales n m).spacing 0) V)
    (P.levelGaugeParameterAt n m j hj V) (P.levelCurrentAt n m V)
    (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • landauOperator (levelHessian h𝔤 V)
      (covariantDerivative h𝔤 1 V) ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj V)
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj V)
      (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j)))
    (P.levelDelta2piFreeAt n m j hj V c) c

end Def

/-- **The form of `Δ^{(2)}_π(V, c)`** (Core `def:landau-operators`(iii)). -/
theorem inner_levelDelta2piFreeAt (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (c B A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    ⟪B, P.levelDelta2piFreeAt n m j hj V c A⟫ =
      ⟪P.levelMinimiserAt n m j hj V (P.levelSecondOrderAt n m j hj V
          (P.levelPcalAt n m j hj V A) (P.levelPcalAt n m j hj V B)), c⟫ +
        ⟪P.levelMinimiserAt n m j hj V (P.levelSecondOrderAt n m j hj V
          (P.levelPcalAt n m j hj V B) (P.levelPcalAt n m j hj V A)), c⟫ := by
  rw [levelDelta2piFreeAt, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    LinearMap.comp_apply, P.inner_levelSecondCorrection hj V, add_comm]

namespace IsRealLevelConfig

variable {P} {hj : j ≤ n} {V : Config N (P.levelSize n m 0)} (h : P.IsRealLevelConfig hj V)
include h

/-- The averages `Q(V)` preserve `𝔤`. -/
theorem preservesLie_Qseq : PreservesLie G (Qseq (P.levelSeq n m j hj) (Average.InBall P.r)
    Average.logU V ∘ₗ (curryF (P.levelSize n m 0)).toLinearMap) := by
  have ha := h.agreesWithHolomorphic
  unfold Data.AgreesWithHolomorphic at ha
  have hQ := ha.Qseq_eq
  have hr := h.retainedLandauRealAt.Qseq_mem_lie
  rw [P.levelUnitDataAt_pair_U n m j hj] at hQ hr
  refine preservesLie_iff.2 fun f hf c ↦ ?_
  exact (congrFun (LinearMap.congr_fun hQ ((curryF (P.levelSize n m 0)) f)) c).symm ▸
    hr _ (fun i x ↦ hf (i, x)) c

/-- **The current `J(V)` of the pair of the level is `𝔤`-valued.** -/
theorem levelUnitDataAt_pair_J : (P.levelUnitDataAt n m j hj V).pair.J =
    valForm1L2 h𝔤 _ (P.levelCurrentAt n m V) := by
  rw [P.levelUnitDataAt_pair_J n m j hj V, levelCurrentAt]
  exact (valForm1L2_projForm1L2_of_mem fun μ x ↦
    current_mem_lie_of_isGField h𝔤 (by simp) h.isGField μ x).symm

/-- **The gauge parameter `λ_A = G' R D^* A` of the pair of the level** (Core
`def:landau-operators`(i)) is `a₀ levelGaugeParameterAt` on the `𝔤`-valued forms. -/
theorem lamL_levelUnitDataAt_valForm1L2
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    lamL (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair (valForm1L2 h𝔤 _ A) =
      aC (P.levelSeq n m j hj) • valL2 h𝔤 _ (P.levelGaugeParameterAt n m j hj V A) := by
  have hU : (P.levelUnitDataAt n m j hj V).pair.U = V := P.levelUnitDataAt_pair_U n m j hj V
  have h₁ := P.compressL2_Gp_levelSeq hj h.isGField h.hasTransportsIn
  rw [← P.a0_levelSeq n m j hj] at h₁
  have h₂ := P.compressL2_Rs_levelSeq hj h.isGField h.hasTransportsIn
  have h' := PairConcrete.lamL_valForm1L2 (d := (P.levelUnitDataAt n m j hj V).pair) h𝔤 rfl
    (by rw [hU]; exact h.isGField) (by rw [hU]; exact h.hasTransportsIn) (by rw [hU]; exact h₁)
    (Rr := landauProjection (covariantDerivative h𝔤 1 V)
      ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj V) (aseq 1 L j / (L : ℝ) ^ (2 * j)))
    (by rw [hU]; exact h₂) A
  rw [hU] at h'
  exact h'

/-- **`𝒫 = 1 - D λ`** of the pair of the level on the `𝔤`-valued forms (Core
`def:landau-operators`(iii)) is `levelPcalAt`. -/
theorem Pcal_levelUnitDataAt_valForm1L2
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Pcal (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair (valForm1L2 h𝔤 _ A) =
      valForm1L2 h𝔤 _ (P.levelPcalAt n m j hj V A) := by
  have hU : (P.levelUnitDataAt n m j hj V).pair.U = V := P.levelUnitDataAt_pair_U n m j hj V
  exact (valForm1L2_projForm1L2_of_mem (Pcal_valForm1L2_mem
    (d := (P.levelUnitDataAt n m j hj V).pair) h𝔤 rfl (by rw [hU]; exact h.isGField)
    (by rw [hU]; exact h.hasTransportsIn) A)).symm

/-- **`𝒫 = 1 - D λ`**, with the gauge parameter of the level (Core
`def:landau-operators`(iii)). -/
theorem levelPcalAt_eq_id_sub : P.levelPcalAt n m j hj V =
    LinearMap.id - covariantDerivative h𝔤 1 V ∘ₗ P.levelGaugeParameterAt n m j hj V := by
  have hU : (P.levelUnitDataAt n m j hj V).pair.U = V := P.levelUnitDataAt_pair_U n m j hj V
  refine LinearMap.ext fun A ↦ ?_
  have h' := PairConcrete.Data.Pcal_valForm1L2 (d := (P.levelUnitDataAt n m j hj V).pair) h𝔤
    (by rw [hU]; exact h.isGField) h.lamL_levelUnitDataAt_valForm1L2 A
  rw [hU] at h'
  have e := congrArg (projForm1L2 h𝔤 _) ((h.Pcal_levelUnitDataAt_valForm1L2 A).symm.trans h')
  exact (projForm1L2_valForm1L2 _).symm.trans (e.trans (projForm1L2_valForm1L2 _))

/-- `H 𝖢^{(2)}` of the pair of the level on the `𝔤`-valued forms (Core
`def:landau-operators`(ii), (iii)). -/
theorem Hpi_C2_levelUnitDataAt_valForm1L2 [ConnectedSpace G.carrier]
    (A B : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Hpi (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair
        (C2 (P.levelSeq n m j hj) (P.levelUnitDataAt n m j hj V).pair.inN
          (P.levelUnitDataAt n m j hj V).pair.log (P.levelUnitDataAt n m j hj V).pair.U
          (valForm1L2 h𝔤 _ A) (valForm1L2 h𝔤 _ B)) =
      valForm1L2 h𝔤 _
        (P.levelMinimiserAt n m j hj V (P.levelSecondOrderAt n m j hj V A B)) := by
  have hC := valL2_projL2_of_mem (hG := h𝔤) (h.C2_mem_lie _ _ (valForm1L2_apply_mem A)
    (valForm1L2_apply_mem B))
  exact (congrArg (Hpi (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair) hC.symm).trans
    (P.Hpi_levelUnitDataAt_valL2 hj h.agreesWithHolomorphic h.retainedLandauRealAt
      h.innerLandauInvertible _)

/-- **`Δ^{(2)}_π(V, c)` of the pair of the level** (Core `def:landau-operators`(iii), Supplement
`S-eq:g-one-inverse`) is `levelDelta2piFreeAt` on the `𝔤`-valued forms. -/
theorem piF1_delta2piAt_levelUnitDataAt [ConnectedSpace G.carrier]
    (c A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitDataAt n m j hj V).pair.ΩD
        ((P.levelUnitDataAt n m j hj V).pair.delta2piAt h𝔤 (valForm1L2 h𝔤 _ c)
          (valForm1L2 h𝔤 _ A)) =
      valForm1L2 h𝔤 _ (P.levelDelta2piFreeAt n m j hj V c A) := by
  have h' := PairConcrete.Data.piF1_delta2piAt_valForm1L2
    (d := (P.levelUnitDataAt n m j hj V).pair) h𝔤 rfl h.innerLandauInvertible
    h.Pcal_levelUnitDataAt_valForm1L2 h.Hpi_C2_levelUnitDataAt_valForm1L2 c
    (T := P.levelDelta2piFreeAt n m j hj V c)
    (fun B A ↦ P.inner_levelDelta2piFreeAt hj V c B A) A
  exact h'

/-- **`Δ_𝖺(V)` of the pair of the level** (Core `def:operators`(iv)) on the `𝔤`-valued forms. -/
theorem piF1_dA_levelUnitDataAt
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitDataAt n m j hj V).pair.ΩD (DA (P.levelSeq n m j hj) h𝔤
        (P.levelUnitDataAt n m j hj V).pair (valForm1L2 h𝔤 _ A)) =
      valForm1L2 h𝔤 _ ((((P.chainScales n m).spacing 0 ^ 2)⁻¹ • landauOperator (levelHessian h𝔤 V)
        (covariantDerivative h𝔤 1 V) ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj V)
        ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj V)
        (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j))) A) := by
  have hU : (P.levelUnitDataAt n m j hj V).pair.U = V := P.levelUnitDataAt_pair_U n m j hj V
  have h₁ := P.compressL2_DeltaA_levelSeq hj h.isGField h.hasTransportsIn h.preservesLie_Qseq
  have h' := (P.isFull_levelSeq n m j hj).piF1_dA_valForm1L2 h𝔤
    (d := (P.levelUnitDataAt n m j hj V).pair) rfl (by rw [hU]; exact h.isGField)
    (by rw [hU]; exact h.hasTransportsIn) (by rw [hU]; exact h.preservesLie_Qseq) A
  rw [hU] at h'
  exact h'.trans (congrArg (fun T : Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site
    (P.levelSize n m 0))) ↦ valForm1L2 h𝔤 (P.levelSize n m 0) (T A)) h₁)

/-- **`G₁(V, c)⁻¹` of the pair of the level** (Supplement `S-eq:g-one-inverse`), with the regular
gauge parameter, is `levelStepOperatorAt` on the `𝔤`-valued forms. -/
theorem piF1_stepG1InvWith_levelUnitDataAt [ConnectedSpace G.carrier]
    (c A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitDataAt n m j hj V).pair.ΩD
        ((P.levelUnitDataAt n m j hj V).pair.stepG1InvWith h𝔤
          ((P.levelUnitDataAt n m j hj V).pair.gaugeParameterReg h𝔤) (valForm1L2 h𝔤 _ c)
            (valForm1L2 h𝔤 _ A)) =
      valForm1L2 h𝔤 _ (P.levelStepOperatorAt n m j hj V c A) := by
  have hU : (P.levelUnitDataAt n m j hj V).pair.U = V := P.levelUnitDataAt_pair_U n m j hj V
  have hG : LatticeKappa.IsGField G (P.levelUnitDataAt n m j hj V).pair.U := by
    rw [hU]
    exact h.isGField
  have hJ : (P.levelUnitDataAt n m j hj V).pair.J = current (aC (P.levelSeq n m j hj)) h𝔤
      (P.levelUnitDataAt n m j hj V).pair.U := DomainSeq.stepData_J_current h𝔤
    (P.levelTorus n m j hj) P.r (Nat.succ_le_succ hj) _
  have hΦ := Data.gaugeParameterReg_valForm1L2 (d := (P.levelUnitDataAt n m j hj V).pair) h𝔤 rfl hG
  rw [hU] at hΦ
  have h' := Data.piF1_stepG1InvWith_valForm1L2_of_gaugeParameter h𝔤
    (d := (P.levelUnitDataAt n m j hj V).pair) hU G.carrier_le_complexified rfl h.isGField
    (fun A x ↦ Data.gaugeParameterReg_mem_lieC A x) hΦ
    h.lamL_levelUnitDataAt_valForm1L2 hJ h.levelUnitDataAt_pair_J c h.piF1_dA_levelUnitDataAt
    (h.piF1_delta2piAt_levelUnitDataAt c) A
  have ha : a0 (P.levelUnitDataAt n m j hj V).S = (P.chainScales n m).spacing 0 :=
    P.a0_levelSeq n m j hj
  have hn : @regularGaugeParameter N (SequenceAverages.N0 (P.levelUnitDataAt n m j hj V).S) G h𝔤 _
      ((P.chainScales n m).spacing 0) V = @regularGaugeParameter N (P.levelSize n m 0) G h𝔤 _
        ((P.chainScales n m).spacing 0) V := rfl
  rw [ha, hn] at h'
  exact h'

/-- **`G₁(V, c)` of the pair of the level** (Core `def:landau-operators`(iv), Supplement
`S-prop:current-terms`(b)), with the regular gauge parameter, is the inverse of
`levelStepOperatorAt` on the `𝔤`-valued forms, where that operator is invertible. -/
theorem stepG1With_levelUnitDataAt_valForm1L2 [ConnectedSpace G.carrier]
    {c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hc : IsUnit (P.levelStepOperatorAt n m j hj V c))
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    (P.levelUnitDataAt n m j hj V).pair.stepG1With h𝔤
        ((P.levelUnitDataAt n m j hj V).pair.gaugeParameterReg h𝔤) (valForm1L2 h𝔤 _ c)
          (valForm1L2 h𝔤 _ A) =
      valForm1L2 h𝔤 _ ((P.levelStepOperatorAt n m j hj V c)⁻¹ʳ A) := by
  have h₁ := h.piF1_stepG1InvWith_levelUnitDataAt c
  have h' := Data.stepG1With_valForm1L2 h𝔤 (d := (P.levelUnitDataAt n m j hj V).pair)
    (φ := (P.levelUnitDataAt n m j hj V).pair.gaugeParameterReg h𝔤) (j := valForm1L2 h𝔤 _ c)
    (T := P.levelStepOperatorAt n m j hj V c) rfl
  exact h' h₁ hc A

end IsRealLevelConfig

end WilsonLoop.ZeroCouplingSetting

end CoreLean
