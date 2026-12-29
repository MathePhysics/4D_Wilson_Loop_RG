module

public import CoreLean.SFAnalyticTorus
public import CoreLean.WilsonLoop.Core.CriticalPathLinear
public import CoreLean.WilsonLoop.Core.CurrentTaylor
public import CoreLean.WilsonLoop.Core.LandauConstraintMap
public import CoreLean.WilsonLoop.Core.SequenceAveragesNearOne
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The criticality of the Landau system as a map of the fine fields

Core `def:minimal`(i), `thm:minimiser`(ii), `thm:background-field`(ii), `lem:current-expansion`;
Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i), `S-lem:top-taylor` (i).  The
configuration `U(B) = e^{ia₀𝓗(ℓB)}` in the Landau gauge of the top level of the chain is critical
(`RetainedVariational.CriticalField`): its current `J(U)` is orthogonal to the forms `A` with values
in `𝔤` with `Q(U)A = 0`.  At `U = 1` this is the linear equation `E₂X = Π𝐇(1)X = 0` of the
derivative `X = DΦ(0)B` (`chainCriticalityOne`), `Π` the orthogonal projection onto the kernel of
the average `Q_{n+1}(1)` of the tower.

This file reads the criticality as a map of the fields of the fine lattice of the tower.  The
**criticality map** `F₂(X) = Π(X) J(X)` (`chainCriticalityMap`) is the orthogonal projection of the
current `J(X)` of `e^{iX}` at the spacing `1` (`chainCurrentAt`) onto the kernel of the linearised
average `Q(e^{iX})` of the torus sequence, read on the tower (`chainAverageAt`).  It is real
analytic at `0` (`analyticAt_chainCriticalityMap`): `Q(e^{iX})` and `J(X)` are, and `Q(1)` is
onto, so the projections onto the kernels are (`AnalyticAt.starProjection_ker`).  Its derivative
at `0` is `E₂ = Π𝐇(1)` (`hasFDerivAt_chainCriticalityMap`): `J(0) = 0`, `DJ(0) = 𝐇(1)`
(`hasFDerivAt_chainCurrentAt`), and `Q(1)` is a multiple of the average of the tower
(`chainAverageAt_zero`).  At the lift `Φ(B)` of a field `B` of the top lattice it vanishes
(`eventually_chainCriticalityMap_formCast_landauLift`): `e^{iΦ(B)} = U(B)` is critical, the
criticality does not depend on the spacing of the current
(`RetainedVariational.CriticalField.pairForm1_one_current_eq_zero`), and near `0` the average
`Q(e^{iX})` preserves the forms with values in `𝔤` (`eventually_Qseq_cfgX_mem_lie`), so that its
kernel among them is that of its compression.

## Main definitions

* `ZeroCouplingSetting.chainConfigAt P n m X`: `e^{iX}` on the fine lattice of the torus sequence.
* `ZeroCouplingSetting.chainAverageAt P n m X`: the linearised average `Q(e^{iX})`, compressed to
  `𝔤` and read on the tower; `ZeroCouplingSetting.chainAverageAtL P n m X`, the same as a
  continuous operator.
* `ZeroCouplingSetting.chainCurrentAt P n m X`: the current of `e^{iX}` at the spacing `1`.
* `ZeroCouplingSetting.chainCriticalityMap P n m`: the criticality map `F₂`.

## Main statements

* `RetainedVariational.CriticalField.pairForm1_one_current_eq_zero`: criticality for the current at
  the spacing `1`.
* `ZeroCouplingSetting.chainAverageAt_zero`: `Q(1) = L^{-2(n+1)} Q_{n+1}(1)`;
  `starProjection_ker_chainAverageAt_zero`: `Π(0) = 1 - Qᵀ(QQᵀ)⁻¹Q`, `Q = Q_{n+1}(1)`.
* `ZeroCouplingSetting.analyticAt_chainAverageAtL`: `X ↦ Q(X)` is analytic at `0`.
* `ZeroCouplingSetting.hasFDerivAt_chainCurrentAt`: `DJ(0) = 𝐇(1)`.
* `ZeroCouplingSetting.analyticAt_chainCriticalityMap`,
  `ZeroCouplingSetting.hasFDerivAt_chainCriticalityMap`: `F₂` is analytic at `0` with
  `DF₂(0) = E₂`.
* `ZeroCouplingSetting.eventually_chainCriticalityMap_formCast_landauLift`: `F₂(Φ(B)) = 0` near
  `0`.

## References

* Core `def:minimal`(i), `thm:minimiser`(ii), `thm:background-field`(ii),
  `lem:current-expansion`, `prop:relative-average`(i).
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:level-lift`(ii), `S-lem:alias-summability`(i),
  `S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

local notation "Mat" => Matrix (Fin _) (Fin _) ℂ

/-! ### Criticality at the spacing `1` -/

/-- **A critical field is critical for the current at the spacing `1`** (Core `def:minimal`(i),
`thm:minimiser`(ii)): the current and the pairing of `1`-forms are homogeneous in the spacing, of
the degrees `-3` and `4` (`current_mul_spacing`, `ConcretePairing.pairForm1_mul_spacing`), so that
the orthogonality of the current at the spacing `a₀` to the forms `A` with values in `𝔤` and
`Q(U)A = 0` is that of the current at the spacing `1`. -/
theorem RetainedVariational.CriticalField.pairForm1_one_current_eq_zero {N : ℕ} [NeZero N]
    {G : GaugeGroup N} {hG : G.LieInput} {S : Lattices.SeqDom}
    {U : Config N (SequenceAverages.N0 S)} (h : RetainedVariational.CriticalField S hG U)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie)
    (hQ : SequenceAverages.Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
      A = 0) :
    ConcretePairing.pairForm1 1 A (current 1 hG U) = 0 := by
  have ha : PairConcrete.aC S ≠ 0 :=
    Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have h := h A hA hQ
  rw [← mul_one (PairConcrete.aC S), ConcretePairing.pairForm1_mul_spacing,
    current_mul_spacing] at h
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul] at h
  simpa [ha] using h

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-! ### The configuration, the average and the current at a field -/

/-- **The configuration `e^{iX}` of a field `X` of the fine lattice of the tower** (`expField`),
transported to the fine lattice of the torus sequence of the chain; it is `e^{iX}` of the field
read there (`chainConfigAt_eq_cfgX`). -/
def chainConfigAt (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    Config N (SequenceAverages.N0 (P.chainTorus n m).toSeqDom) :=
  (expField G.lieInput_of_compactSpace 1 X).toConfig.cast (P.N0_chainTorus_eq_levelSize n m).symm

/-- `e^{iX}` read on the torus sequence is `e^{i}` of the field read there
(`Config.cast_toConfig_expField_one`). -/
theorem chainConfigAt_eq_cfgX (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    P.chainConfigAt n m X = SFBox.cfgX (P.chainFineForm n m X) := by
  rw [chainConfigAt, Config.cast_toConfig_expField_one]
  rfl

/-- `e^{i0} = 1`. -/
@[simp]
theorem chainConfigAt_zero (n m : ℕ) : P.chainConfigAt n m 0 = RelativeAverage.oneC := by
  rw [chainConfigAt_eq_cfgX, map_zero, SFBox.cfgX_zero]

/-- **The linearised average at a field** (Core `def:operators`(i), `prop:relative-average`(i)):
the linear part `Q(e^{iX})` of the relative average of the torus sequence of the chain at `e^{iX}`
(`chainConfigAt`), on the forms with values in `𝔤` read on the fine lattice of the tower
(`chainFineForm`), read on the bonds of the single layer `T^{(n+1)}` and projected onto `𝔤`
(`chainTopRows`).  At `X = 0` it is `L^{-2(n+1)}` times the average `Q_{n+1}(1)` of the tower
(`chainAverageAt_zero`). -/
def chainAverageAt (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  (P.chainTopRows n m).toLinearMap ∘ₗ
    ((SequenceAverages.Qseq (P.chainTorus n m).toSeqDom (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) (P.chainConfigAt n m X)).restrictScalars ℝ) ∘ₗ
    (P.chainFineForm n m).toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap

theorem chainAverageAt_apply (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.chainAverageAt n m X A = P.chainTopRows n m
      (SequenceAverages.Qseq (P.chainTorus n m).toSeqDom (fun _ ↦ True)
        (fun W ↦ LogM (W : Mat)) (P.chainConfigAt n m X) (P.chainFineForm n m A.ofLp)) :=
  rfl

/-- **The linearised average as a continuous operator** (`chainAverageAt`): the form in which the
family `X ↦ Q(X)` is analytic (`analyticAt_chainAverageAtL`) and differentiated. -/
def chainAverageAtL (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  LinearMap.toContinuousLinearMap (P.chainAverageAt n m X)

@[simp]
theorem coe_chainAverageAtL (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    (P.chainAverageAtL n m X : _ →ₗ[ℝ] _) = P.chainAverageAt n m X :=
  rfl

@[simp]
theorem chainAverageAtL_apply (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.chainAverageAtL n m X A = P.chainAverageAt n m X A :=
  rfl

/-- **`Q(1) = L^{-2(n+1)} Q_{n+1}(1)`** (`chainAverageOne_toLp`): at `X = 0` the linearised
average is the average of the tower, up to the normalisation of its steps. -/
theorem chainAverageAt_zero (n m : ℕ) :
    P.chainAverageAt n m 0 =
      ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ))⁻¹ • P.chainAverageOne n m := by
  have hL : ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  refine LinearMap.ext fun A ↦ ?_
  rw [LinearMap.smul_apply, show A = WithLp.toLp 2 A.ofLp from rfl, chainAverageOne_toLp,
    inv_smul_smul₀ hL, chainAverageAt_apply, chainConfigAt_zero]

/-- **The kernel of `Q(1)` is that of the average `Q_{n+1}(1)` of the tower**
(`chainAverageAt_zero`). -/
theorem ker_chainAverageAt_zero (n m : ℕ) :
    LinearMap.ker (P.chainAverageAt n m 0) = LinearMap.ker (P.chainAverageOne n m) := by
  rw [chainAverageAt_zero, LinearMap.ker_smul _ _ (inv_ne_zero (Nat.cast_ne_zero.2
    (pow_ne_zero _ (P.chainScales n m).L_pos.ne')))]

/-- **The projection `Π(0)` onto the kernel of `Q(0)` is `Π = 1 - Qᵀ(QQᵀ)⁻¹Q`**, `Q = Q_{n+1}(1)`
(`ker_chainAverageAt_zero`, `chainAverageKerProjOne_eq_starProjection`). -/
theorem starProjection_ker_chainAverageAt_zero (n m : ℕ) :
    ((LinearMap.ker (P.chainAverageAt n m 0)).starProjection : Module.End ℝ _) =
      P.chainAverageKerProjOne n m := by
  rw [ker_chainAverageAt_zero, chainAverageKerProjOne_eq_starProjection]

/-- **`Q(1)` is onto** (`surjective_seqComp_chainLevelStep_one`, `chainAverageAt_zero`). -/
theorem surjective_chainAverageAt_zero (n m : ℕ) :
    Function.Surjective (P.chainAverageAt n m 0) := by
  have hL : ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  intro y
  obtain ⟨x, hx⟩ := P.surjective_seqComp_chainLevelStep_one m le_rfl
    ((((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ) • y)
  refine ⟨x, ?_⟩
  rw [chainAverageAt_zero, LinearMap.smul_apply, hx, inv_smul_smul₀ hL]

/-- **The linearised average is real analytic in the field** (Core `prop:relative-average`(i),
`lem:average-domain`(ii)): `Q(𝐔)A` is holomorphic along the holomorphic family `Y ↦ e^{iY}` through
`1` (`SequenceAverages.analyticAt_Qseq_LogM_of_eq_one`), and `X ↦ e^{iX}` is its restriction to the
real linear forms with values in `𝔤` (`chainFineForm`). -/
theorem analyticAt_chainAverageAt_apply (n m : ℕ)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun X ↦ P.chainAverageAt n m X A) 0 := by
  set T := (P.chainTorus n m).toSeqDom
  have hQ : AnalyticAt ℂ (fun Y ↦ SequenceAverages.Qseq T (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) (SFBox.cfgX Y) (P.chainFineForm n m A.ofLp)) 0 :=
    SequenceAverages.analyticAt_Qseq_LogM_of_eq_one T
      (fun σ w ↦ SFBounds.cfgX_analyticAt 0 σ w)
      (by rw [SFBox.cfgX_zero, RelativeAverage.oneC_eq_one]) _
  simp_rw [chainAverageAt_apply, chainConfigAt_eq_cfgX]
  exact ((P.chainTopRows n m).analyticAt _).comp
    (AnalyticAt.comp_of_eq hQ.restrictScalars ((P.chainFineForm n m).analyticAt 0) (map_zero _))

/-- **The linearised averages are real analytic in the field**, as a family of continuous operators
(`analyticAt_chainAverageAt_apply`, `analyticAt_toContinuousLinearMap_iff`). -/
theorem analyticAt_chainAverageAtL (n m : ℕ) : AnalyticAt ℝ (P.chainAverageAtL n m) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 (P.analyticAt_chainAverageAt_apply n m)

/-- **The current of `e^{iX}` at the spacing `1`** (Core `def:current`(ii), `eq:current`), on the
fine lattice of the tower, projected onto `𝔤`.  It vanishes at `X = 0` and its derivative there is
the Hessian `𝐇(1)` (`hasFDerivAt_chainCurrentAt`). -/
def chainCurrentAt (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  LieSpace.projForm1L2 G.lieInput_of_compactSpace _
    (current 1 G.lieInput_of_compactSpace (expField G.lieInput_of_compactSpace 1 X).toConfig)

/-- `J(0) = 0`: the current of the trivial configuration vanishes. -/
@[simp]
theorem chainCurrentAt_zero (n m : ℕ) : P.chainCurrentAt n m 0 = 0 := by
  rw [chainCurrentAt, toConfig_expField_one_eq_expMul, map_zero, expMul_zero_left, current_oneC,
    map_zero]

/-- **The current at the spacing `1` is real analytic in the field**
(`analyticAt_current_expField`). -/
theorem analyticAt_chainCurrentAt (n m : ℕ) : AnalyticAt ℝ (P.chainCurrentAt n m) 0 :=
  ((LinearMap.toContinuousLinearMap (LieSpace.projForm1L2 G.lieInput_of_compactSpace
    (P.levelSize n m 0))).analyticAt _).comp (analyticAt_current_expField 1 _)

/-- **`DJ(0) = 𝐇(1)`** (Core `lem:current-expansion`(i) at `U = 1`, `def:hessian`;
`hasFDerivAt_projForm1L2_current_expField_one`). -/
theorem hasFDerivAt_chainCurrentAt (n m : ℕ) :
    HasFDerivAt (P.chainCurrentAt n m)
      (LinearMap.toContinuousLinearMap
        (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)) ∘ₗ
          (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
            LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 :=
  hasFDerivAt_projForm1L2_current_expField_one _

/-! ### The criticality map -/

/-- **The criticality map** `F₂(X) = Π(X) J(X)` (Core `def:minimal`(i), `thm:minimiser`(ii): a
field is critical when its current is orthogonal to the kernel of the linearised average): the
orthogonal projection of the current `J(X)` of `e^{iX}` at the spacing `1` (`chainCurrentAt`) onto
the kernel of the linearised average `Q(e^{iX})` (`chainAverageAt`).  Its derivative at `0` is the
criticality operator `E₂ = Π𝐇(1)` (`hasFDerivAt_chainCriticalityMap`), and it vanishes at the lift
`Φ(B)` of a field `B` of the top lattice (`eventually_chainCriticalityMap_formCast_landauLift`). -/
def chainCriticalityMap (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  (LinearMap.ker (P.chainAverageAt n m X)).starProjection (P.chainCurrentAt n m X)

/-- **The projections onto the kernels of the linearised averages are analytic**
(`AnalyticAt.starProjection_ker`; `Q(1)` is onto, `surjective_chainAverageAt_zero`). -/
theorem analyticAt_starProjection_ker_chainAverageAt (n m : ℕ) :
    AnalyticAt ℝ (fun X ↦ (P.chainAverageAt n m X).ker.starProjection) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun v ↦ AnalyticAt.starProjection_ker
    (P.analyticAt_chainAverageAt_apply n m) (P.surjective_chainAverageAt_zero n m) v

/-- **`F₂` is real analytic at `0`** (`analyticAt_starProjection_ker_chainAverageAt`,
`analyticAt_chainCurrentAt`). -/
theorem analyticAt_chainCriticalityMap (n m : ℕ) :
    AnalyticAt ℝ (P.chainCriticalityMap n m) 0 :=
  (P.analyticAt_starProjection_ker_chainAverageAt n m).clm_apply (P.analyticAt_chainCurrentAt n m)

/-- **`DF₂(0) = E₂ = Π𝐇(1)`** (Core `prop:fixed-points`; Supplement `S-lem:alias-summability`(i)):
`J(0) = 0`, so the derivative of `Π(X)J(X)` at `0` is `Π(0) DJ(0)`, with `DJ(0) = 𝐇(1)`
(`hasFDerivAt_chainCurrentAt`) and `Π(0)` the projection onto the kernel of the average of the
tower, `Π(0) = 1 - Qᵀ(QQᵀ)⁻¹Q` (`starProjection_ker_chainAverageAt_zero`). -/
theorem hasFDerivAt_chainCriticalityMap (n m : ℕ) :
    HasFDerivAt (P.chainCriticalityMap n m)
      (LinearMap.toContinuousLinearMap (P.chainCriticalityOne n m ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
          LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 := by
  have h := (P.analyticAt_starProjection_ker_chainAverageAt n m).differentiableAt.hasFDerivAt
    |>.clm_apply (P.hasFDerivAt_chainCurrentAt n m)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
  rw [chainCurrentAt_zero, map_zero, add_zero, chainCriticalityOne,
    ← starProjection_ker_chainAverageAt_zero]
  rfl

/-- **`F₂(Φ(B)) = 0` near `0`** (Core `thm:background-field`(ii), `def:minimal`(i)): in the regime,
on every torus of the chain, for `B` near `0` the criticality map vanishes at the lift `Φ(B)` of `B`
in the Landau gauge, transported to the lattice `T^{(0)}` of the tower (`landauLift`; this is
`chainLogField`).

Near `0`, `Φ(B) = a₀A` for a Landau critical field `A` of the data `e^{iℓB}`
(`eventually_exists_landauCriticalField_chainFineForm`), so `e^{iΦ(B)} = e^{ia₀A}` is critical: its
current at the spacing `1` is orthogonal to the forms `δ` with values in `𝔤` and `Q(e^{iΦ(B)})δ = 0`
(`RetainedVariational.CriticalField.pairForm1_one_current_eq_zero`).  Near `0`, `Q(e^{iX})`
preserves the forms with values in `𝔤` (`eventually_Qseq_cfgX_mem_lie`), so these are the kernel of
its compression `chainAverageAt`, and the projection of the current onto it vanishes. -/
theorem eventually_chainCriticalityMap_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainCriticalityMap n m
        (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B)) = 0 := by
  filter_upwards [eventually_exists_landauCriticalField_chainFineForm,
    eventually_analyticAt_landauLift, eventually_landauLift_zero] with P hA hφ h0 n m
  have h := P.N0_chainTorus_eq_levelSize n m
  set hG := G.lieInput_of_compactSpace
  set Φ := fun B ↦ formCast (LieSpace hG) (P.chainScales n m).size_eq_nn (P.landauLift n m B)
  have hY : Tendsto (fun B ↦ formCast (LieSpace hG) h.symm (Φ B)) (𝓝 0) (𝓝 0) := by
    have hc := (hφ n m).continuousAt.tendsto
    rw [h0 n m] at hc
    exact ((LinearMap.continuous_of_finiteDimensional
      ((formCast (LieSpace hG) h.symm).toLinearMap ∘ₗ
        (formCast (LieSpace hG) (P.chainScales n m).size_eq_nn).toLinearMap)).tendsto' 0 0
          (map_zero _)).comp hc
  filter_upwards [hA n m, hY.eventually (eventually_Qseq_cfgX_mem_lie hG G.isClosed_mats
    (P.four_mul_L_le_R_mul_L_pow_mM_chainTorus n m) (P.four_mul_hS_add_four_le_nn_chainTorus n m))]
    with B ⟨A, hc, hF⟩ hl
  have hU : P.chainConfigAt n m (Φ B) =
      AverageHolo.moveC RelativeAverage.oneC (PairConcrete.aC (P.chainTorus n m).toSeqDom • A) := by
    rw [chainConfigAt_eq_cfgX, hF, SFBox.cfgX_eq_moveC_oneC]
  rw [chainCriticalityMap, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro δ hδ
  rw [LinearMap.mem_ker, chainAverageAt_apply, chainConfigAt_eq_cfgX] at hδ
  have hQ := P.eq_zero_of_chainTopRows_eq_zero
    (hl (P.chainFineForm n m δ.ofLp) fun _ _ ↦ LieSpace.val_mem _) hδ
  have hJ := RetainedVariational.CriticalField.pairForm1_one_current_eq_zero
    (U := SFBox.cfgX (P.chainFineForm n m (Φ B))) (A := P.chainFineForm n m δ.ofLp)
    (by rw [← chainConfigAt_eq_cfgX, hU]; exact hc.criticalField) (fun _ _ ↦ LieSpace.val_mem _) hQ
  -- the pairing, read back on the tower
  rw [← chainConfigAt_eq_cfgX, chainConfigAt, ← Form1.cast_current, chainFineForm_eq_cast,
    ConcretePairing.pairForm1_cast_cast] at hJ
  rw [chainCurrentAt, LieSpace.inner_projForm1L2, ← ConcretePairing.pairForm1_apply]
  exact (congrArg Complex.re hJ).trans Complex.zero_re

end ZeroCouplingSetting

end CoreLean.WilsonLoop
