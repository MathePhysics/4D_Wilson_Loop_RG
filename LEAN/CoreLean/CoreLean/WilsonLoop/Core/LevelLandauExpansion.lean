module

public import CoreLean.WilsonLoop.Core.LandauGaugeCorrection
public import CoreLean.WilsonLoop.Core.LevelFeynmanVertexFamilies
public import CoreLean.WilsonLoop.Core.TopFormTerms
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.LinearMapApply
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedInverseDeriv

/-!
# The expansion of the constrained minimum of a level to the second order

Supplement `S-prop:top-level` (b).  With `h = 𝐇 - K` the gauge invariant part of the Hessian, the
operator of the constrained minimum of a level (`S-lem:top-representation`) is

`h + D R Dᵀ + QᵀQ = G⁻¹ - K'`, `K' = K - Δ'_π`,

`G⁻¹ = 𝐇 - Δ'_π + D R Dᵀ + QᵀQ` the operator of `S-eq:pbg-propagators`.  Hence
`(Q (G⁻¹ - K')⁻¹ Qᵀ)⁻¹` expands in `K'`, and up to the second order in the field

`(Q (G⁻¹ - K')⁻¹ Qᵀ)⁻¹ - 𝖺 = (Q G Qᵀ)⁻¹ - 𝖺 - Hᵀ K H - Hᵀ K' C_G K' H` (`S-eq:top-expansion`),

where `Hᵀ Δ'_π H = 0`, as the minimiser `H` is in the Landau gauge.  This file proves both along the
chain on the whole torus, in the units of a level, for families of configurations through `1`.

## Main definitions

* `ZeroCouplingSetting.cosetLevelLandauOperator`: the operator `h + D R Dᵀ + QᵀQ` for the cosets,
  with `h = (1 - Π̃)ᵀ 𝐇 (1 - Π̃)`, `Π̃` the projection of the cosets (`cosetRangeProj`).

## Main statements

* `ZeroCouplingSetting.hessianDefect_levelUnitCurrent`: `M_{J(U)} = 𝐇 D` in the units of a level
  (`S-eq:hessian-defect`).
* `ZeroCouplingSetting.levelLandauPrecision_eq_landauOperator`: `G⁻¹` with the defect `𝐇 D`.
* `ZeroCouplingSetting.cosetLevelHessianDifference_levelUnitCurrent`: `K(U, J(U)) = 𝐇 - h`.
* `ZeroCouplingSetting.levelLandauPrecision_sub_eq_cosetLevelLandauOperator`:
  `G⁻¹ - K' = h + D R Dᵀ + QᵀQ`.
* `ZeroCouplingSetting.levelLandauParameter_comp_levelLandauMinimiser`: `λ_H = 0`.
* `ZeroCouplingSetting.fderiv_blockFormInverse_cosetLevelLandauOperator`,
  `fderiv_fderiv_blockFormInverse_cosetLevelLandauOperator`: **`S-eq:top-expansion`**, the first and
  second derivatives at `U = 1` are those of the sum of the four terms of `Core/TopFormTerms.lean`.

## Implementation notes

The identity `G⁻¹ - K' = h + D R Dᵀ + QᵀQ` is exact, at every configuration with values in `G`.  The
gauge parameter `(DᵀD + P₀)⁻¹ Dᵀ` of the cosets replaces `(DᵀD)⁻¹ Dᵀ`; on the cosets `𝒪 ≠ ℤp` they
agree, and `h` is there the gauge invariant part of the Hessian.  Only there is
`(Q (G⁻¹ - K')⁻¹ Qᵀ)⁻¹ - 𝖺` the form of the level (`levelForm_eq_blockFormInverse_sub`), which is
not used here.

The terms of the first and second order are read from derivatives, which is what the vertices use.
In the quadratic term `K'(U, J)` may be replaced by `K'(1, J)`: it is linear in `J` and `J(1) = 0`,
so both have the same first derivative.

## References

* Supplement `S-prop:top-level` (b), `S-lem:top-representation`, `S-eq:top-expansion`,
  `S-eq:pbg-propagators`, `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-sec:symbols`
  ("Cosets"); Core `def:landau-operators`, `thm:landau-operators`(iv).
-/

@[expose] public section

open Filter LinearMap
open scoped Matrix.Norms.L2Operator Ring Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages
open SequenceOperators (aseq)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "clm" => LinearMap.toContinuousLinearMap

namespace ZeroCouplingSetting

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- **The operator `h + D R Dᵀ + QᵀQ` of the constrained minimum of the level `j`** for the cosets
(Supplement `S-lem:top-representation`, `𝖺 = 1`; `landauOperator`), in the units of the level, with
`h = (1 - Π̃)ᵀ 𝐇 (1 - Π̃)` and `Π̃` the projection of the cosets (`cosetRangeProj`). -/
def cosetLevelLandauOperator (P : ZeroCouplingSetting G L) (n m : ℕ)
    (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :=
  landauOperator
    (((L : ℝ) ^ j) ^ 2 •
      ((1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀
          (P.towerConfig n m U)).adjoint ∘ₗ levelHessian lie (P.towerConfig n m U) ∘ₗ
        (1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀ (P.towerConfig n m U))))
    (P.levelUnitGaugeAction n m U j) (seqComp (P.chainLevelStep n m U) j)
    (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j) 1

variable {P : ZeroCouplingSetting G L} {n m j : ℕ}

section Exact

variable {U : Config N (P.chainScales n m).size}

/-! ### The Hessian difference at the current of the configuration -/

/-- **`M_{J(U)} = 𝐇 D` in the units of the level `j`** (Supplement `S-eq:hessian-defect`): at a
configuration with values in `G`, the defect at the current `L^{3j} J(U)` is `L^{2j} 𝐇` after
`L^j D` (`hessianDefect_current_of_connected`). -/
theorem hessianDefect_levelUnitCurrent [ConnectedSpace G.carrier]
    (hU : LatticeKappa.IsGField G U) (j : ℕ) :
    hessianDefect lie (P.towerConfig n m U) (P.levelUnitCurrent n m U j) =
      (((L : ℝ) ^ j) ^ 2 • levelHessian lie (P.towerConfig n m U)) ∘ₗ
        P.levelUnitGaugeAction n m U j := by
  have hU' : LatticeKappa.IsGField G (P.towerConfig n m U) := (LatticeKappa.isGField_cast _).2 hU
  rw [levelUnitCurrent, map_smul, hessianDefect_current_of_connected _ _ hU', levelUnitGaugeAction,
    chainLevelGaugeAction_zero, smul_comp, comp_smul, smul_smul, ← pow_succ]

/-- **`G⁻¹` at a configuration with values in `G`** (Supplement `S-eq:pbg-propagators`): the defect
of the Hessian in `Δ'_π` is `𝐇 D`. -/
theorem levelLandauPrecision_eq_landauOperator [ConnectedSpace G.carrier]
    (hU : LatticeKappa.IsGField G U) (j : ℕ) :
    P.levelLandauPrecision n m U j = landauOperator
      (((L : ℝ) ^ j) ^ 2 • levelHessian lie (P.towerConfig n m U) -
        hessianDifferenceOperator (P.levelUnitGaugeAction n m U j)
          (landauGaugeParameter (P.levelUnitGaugeAction n m U j)
            (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j))
          ((((L : ℝ) ^ j) ^ 2 • levelHessian lie (P.towerConfig n m U)) ∘ₗ
            P.levelUnitGaugeAction n m U j))
      (P.levelUnitGaugeAction n m U j) (seqComp (P.chainLevelStep n m U) j)
      (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j) 1 := by
  rw [levelLandauPrecision, levelLandauCorrection, hessianDefect_levelUnitCurrent hU,
    levelLandauParameter]

private theorem isSymmetric_smul_levelHessian (U : Config N (P.chainScales n m).size) (j : ℕ) :
    (((L : ℝ) ^ j) ^ 2 • levelHessian lie (P.towerConfig n m U)).IsSymmetric :=
  (isSymmetric_levelHessian lie _).smul (conj_trivial _)

variable (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)

/-- **`D φ = Π̃`**: the gauge derivative after the gauge parameter of the cosets is the projection
of the cosets (`cosetRangeProj`); the units of the level cancel. -/
theorem levelUnitGaugeAction_comp_cosetLevelGaugeParameter
    (U : Config N (P.chainScales n m).size) (j : ℕ) :
    P.levelUnitGaugeAction n m U j ∘ₗ P.cosetLevelGaugeParameter n m θ ψ₀ U j =
      cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀ (P.towerConfig n m U) := by
  rw [levelUnitGaugeAction, cosetLevelGaugeParameter, smul_comp, comp_smul, smul_smul,
    mul_inv_cancel₀ (P.L_pow_pos j).ne', one_smul, chainLevelGaugeAction_zero]
  rfl

/-- **`K(U, J(U)) = 𝐇 - h`** for the cosets (Supplement `S-eq:hessian-difference`), in the units of
the level `j` and at a configuration with values in `G`, with `h = (1 - Π̃)ᵀ 𝐇 (1 - Π̃)`. -/
theorem cosetLevelHessianDifference_levelUnitCurrent [ConnectedSpace G.carrier]
    (hU : LatticeKappa.IsGField G U) (j : ℕ) :
    P.cosetLevelHessianDifference n m θ ψ₀ U j (P.levelUnitCurrent n m U j) =
      ((L : ℝ) ^ j) ^ 2 • (levelHessian lie (P.towerConfig n m U) -
        (1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀
          (P.towerConfig n m U)).adjoint ∘ₗ levelHessian lie (P.towerConfig n m U) ∘ₗ
          (1 - cosetRangeProj lie ((P.towerTranslationHom n m 0).comp θ) ψ₀
            (P.towerConfig n m U))) := by
  rw [cosetLevelHessianDifference, hessianDefect_levelUnitCurrent hU,
    hessianDifferenceOperator_comp_eq_sub (isSymmetric_smul_levelHessian U j),
    levelUnitGaugeAction_comp_cosetLevelGaugeParameter, smul_comp, comp_smul, smul_sub]

/-- **`G⁻¹ - K' = h + D R Dᵀ + QᵀQ`**, `K' = K - Δ'_π` (Supplement, the proof of `S-prop:top-level`
(b)), exactly and on the whole torus, at a configuration `U` with values in `G` and its current, in
the units of the level `j`.  The right side is the operator of the constrained minimum of
`S-lem:top-representation` (`cosetLevelLandauOperator`). -/
theorem levelLandauPrecision_sub_eq_cosetLevelLandauOperator [ConnectedSpace G.carrier]
    (hU : LatticeKappa.IsGField G U) (j : ℕ) :
    P.levelLandauPrecision n m U j -
        (P.cosetLevelHessianDifference n m θ ψ₀ U j (P.levelUnitCurrent n m U j) -
          P.levelLandauCorrection n m U j (P.levelUnitCurrent n m U j)) =
      P.cosetLevelLandauOperator n m θ ψ₀ U j := by
  rw [cosetLevelHessianDifference_levelUnitCurrent θ ψ₀ hU, levelLandauPrecision,
    cosetLevelLandauOperator, landauOperator, landauOperator, smul_sub]
  abel

/-! ### The minimiser is in the Landau gauge -/

/-- The average `Q'` of the `0`-forms is onto, since `Q' Q'ᵀ = 1`
(`seqComp_levelGaugeAverage_comp_adjoint`). -/
theorem surjective_seqComp_chainLevelGaugeAverage (hj : j ≤ n + 1)
    (hreg : ∀ i < j, IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius i
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m U) i)) :
    Function.Surjective (seqComp (P.chainLevelGaugeAverage n m U) j) := fun z ↦
  ⟨(seqComp (P.chainLevelGaugeAverage n m U) j).adjoint z, LinearMap.congr_fun
    (seqComp_levelGaugeAverage_comp_adjoint (P.le_chainScales_k m hj) hreg) z⟩

/-- **`λ_H = 0`**: the minimiser `H` of `S-eq:pbg-propagators` is in the Landau gauge (Core
`thm:landau-operators`(iv)), at a configuration `U` with values in `G` whose averaged
configurations below the level `j` are regular at their steps, where the operators of the gauge
fixing are invertible.  The form `𝐇 - Δ'_π` of `G⁻¹` vanishes on the residual gauge directions
(`sub_hessianDifferenceOperator_landauGaugeParameter_apply`) and `Q D = D̄ Q'`. -/
theorem levelLandauParameter_comp_levelLandauMinimiser [ConnectedSpace G.carrier]
    (hU : LatticeKappa.IsGField G U) (hj : j ≤ n + 1)
    (hreg : ∀ i < j, IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius i
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m U) i))
    (hΔ : IsUnit (constraintLaplacian (P.levelUnitGaugeAction n m U j)
      (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j)))
    (hT : IsUnit (P.levelLandauPrecision n m U j)) :
    P.levelLandauParameter n m U j ∘ₗ P.levelLandauMinimiser n m U j = 0 := by
  have hs := isSymmetric_smul_levelHessian U j
  have hc : P.levelLandauCorrection n m U j (P.levelUnitCurrent n m U j) =
      hessianDifferenceOperator (P.levelUnitGaugeAction n m U j)
        (landauGaugeParameter (P.levelUnitGaugeAction n m U j)
          (seqComp (P.chainLevelGaugeAverage n m U) j) (aseq 1 L j))
        ((((L : ℝ) ^ j) ^ 2 • levelHessian lie (P.towerConfig n m U)) ∘ₗ
          P.levelUnitGaugeAction n m U j) := by
    rw [levelLandauCorrection, levelLandauParameter, hessianDefect_levelUnitCurrent hU]
  refine landauGaugeParameter_comp_constrainedMinimiser
    (Dbar := (L : ℝ) ^ j • P.chainLevelGaugeAction n m U j)
    (hs.sub (isSymmetric_hessianDifferenceOperator _ _ _)) (fun y hy ↦ ?_) ?_
    (surjective_seqComp_chainLevelGaugeAverage hj hreg) hΔ hT
  · rw [hc]
    with_reducible exact sub_hessianDifferenceOperator_landauGaugeParameter_apply hs hΔ hy
  · rw [levelUnitGaugeAction, comp_smul, smul_comp]
    exact congrArg _ (seqComp_levelStep_comp_levelGaugeAction (P.le_chainScales_k m hj) hreg
      fun _ _ ↦ rfl)

/-- **`Hᵀ K' H = Hᵀ K H`** (Supplement, the proof of `S-eq:top-expansion`): `Hᵀ Δ'_π H = 0` since
`λ_H = 0` (`adjoint_comp_hessianDifferenceOperator_comp_eq_zero`). -/
theorem adjoint_levelLandauMinimiser_comp_sub_comp (J : LieSpace.L2 lie _)
    (hH : P.levelLandauParameter n m U j ∘ₗ P.levelLandauMinimiser n m U j = 0) :
    (P.levelLandauMinimiser n m U j).adjoint ∘ₗ
        (P.cosetLevelHessianDifference n m θ ψ₀ U j J - P.levelLandauCorrection n m U j J) ∘ₗ
          P.levelLandauMinimiser n m U j =
      (P.levelLandauMinimiser n m U j).adjoint ∘ₗ
        P.cosetLevelHessianDifference n m θ ψ₀ U j J ∘ₗ P.levelLandauMinimiser n m U j := by
  rw [sub_comp, comp_sub, sub_eq_self]
  exact adjoint_comp_hessianDifferenceOperator_comp_eq_zero _ hH

end Exact

/-! ### The expansion -/

section Expansion

/-- The two derivatives of `(Q (T - K)⁻¹ Qᵀ)⁻¹ - c` and of its expansion, for maps `f`, `g` which
are these near zero (`LinearMap.fderiv_blockFormInverse_sub`,
`LinearMap.fderiv_fderiv_blockFormInverse_sub`).  This is stated on arbitrary spaces, since on those
of the chain the unification is slow. -/
private theorem fderiv_and_fderiv_fderiv_eq_of_eventuallyEq {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {T K K₀ : X → Module.End ℝ E} {Q : X → E →ₗ[ℝ] F} {H : X → F →ₗ[ℝ] E} {H₀ : F →ₗ[ℝ] E}
    {C₀ : Module.End ℝ E} {f g : X → F →L[ℝ] F} {c : F →L[ℝ] F}
    (hT : ∀ v, AnalyticAt ℝ (fun x ↦ T x v) 0) (hQ : ∀ v, AnalyticAt ℝ (fun x ↦ Q x v) 0)
    (hK : ∀ v, AnalyticAt ℝ (fun x ↦ K x v) 0) (hK₀ : ∀ v, AnalyticAt ℝ (fun x ↦ K₀ x v) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ x in 𝓝 0, (T x).IsSymmetric) (h0 : K 0 = 0) (h0' : K₀ 0 = 0)
    (h1 : fderiv ℝ (fun x ↦ clm (K₀ x)) 0 = fderiv ℝ (fun x ↦ clm (K x)) 0)
    (hH : ∀ x, (T x).constrainedMinimiser (Q x) = H x) (hH₀ : H 0 = H₀)
    (hC₀ : (T 0).constrainedCovariance (Q 0) = C₀)
    (hf : f =ᶠ[𝓝 0] fun x ↦ clm ((T x - K x).blockFormInverse (Q x)) - c)
    (hg : g =ᶠ[𝓝 0] fun x ↦ clm ((T x).blockFormInverse (Q x)) -
      clm (H x).adjoint ∘L clm (K x) ∘L clm (H x) -
        (clm H₀.adjoint ∘L clm (K₀ x)) ∘L clm C₀ ∘L clm (K₀ x) ∘L clm H₀ - c) :
    fderiv ℝ f 0 = fderiv ℝ g 0 ∧ fderiv ℝ (fderiv ℝ f) 0 = fderiv ℝ (fderiv ℝ g) 0 := by
  have hT := (analyticAt_toContinuousLinearMap_iff.2 hT).contDiffAt (n := 2)
  have hQ := (analyticAt_toContinuousLinearMap_iff.2 hQ).contDiffAt (n := 2)
  have hK := (analyticAt_toContinuousLinearMap_iff.2 hK).contDiffAt (n := 2)
  have hK₀ := (analyticAt_toContinuousLinearMap_iff.2 hK₀).contDiffAt (n := 2)
  have d₁ := LinearMap.fderiv_blockFormInverse_sub (hT.of_le one_le_two) (hQ.of_le one_le_two)
    (hK.of_le one_le_two) (hK₀.of_le one_le_two) hu hs hsym h0 h0'
  have d₂ := LinearMap.fderiv_fderiv_blockFormInverse_sub hT hQ hK hK₀ hu hs hsym h0 h0' h1
  have e (k : X → F →L[ℝ] F) : fderiv ℝ (fun x ↦ k x - c) = fderiv ℝ k :=
    funext fun _ ↦ fderiv_sub_const c
  simp only [hH, hH₀, hC₀] at d₁ d₂
  rw [hf.fderiv.fderiv_eq, hg.fderiv.fderiv_eq, hf.fderiv_eq, hg.fderiv_eq, e, e]
  exact ⟨d₁, d₂⟩

variable (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : X → Config N (P.chainScales n m).size} (hV : Config.AnalyticFamilyAt V 0) (h1 : V 0 = 1)

include hV h1

/-- Near `U = 1` the operator `G⁻¹` is invertible. -/
private theorem eventually_isUnit_levelLandauPrecision (hj : j ≤ n + 1) :
    ∀ᶠ x in 𝓝 0, IsUnit (P.levelLandauPrecision n m (V x) j) :=
  LinearMap.eventually_isUnit_of_tendsto
    (fun f ↦ (analyticAt_levelLandauPrecision_apply hV h1 hj f).continuousAt.tendsto)
    (by rw [h1]; exact isUnit_levelLandauPrecision_one hj)

/-- Near `U = 1` the operator `Δ'_𝖺` is invertible. -/
theorem eventually_isUnit_constraintLaplacian (hj : j ≤ n + 1) :
    ∀ᶠ x in 𝓝 0, IsUnit (constraintLaplacian (P.levelUnitGaugeAction n m (V x) j)
      (seqComp (P.chainLevelGaugeAverage n m (V x)) j) (aseq 1 L j)) := by
  refine LinearMap.eventually_isUnit_of_tendsto (fun f ↦ (AnalyticAt.constraintLaplacian_apply
    (analyticAt_levelUnitGaugeAction_apply hV h1)
    (analyticAt_seqComp_chainLevelGaugeAverage_apply hV h1 hj) f).continuousAt.tendsto) ?_
  rw [h1, constraintLaplacian_levelUnitGaugeAction_one]
  exact (P.isUnit_levelDeltaPOne n m j).smul (Units.mk0 _ (pow_ne_zero 2 (P.L_pow_pos j).ne'))

/-- `K'(U, J(U))` is analytic. -/
private theorem analyticAt_perturbation_apply (hj : j ≤ n + 1)
    {J : X → LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))} (hJ : AnalyticAt ℝ J 0)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun x ↦ (P.cosetLevelHessianDifference n m θ ψ₀ (V x) j (J x) -
      P.levelLandauCorrection n m (V x) j (J x)) f) 0 :=
  (analyticAt_cosetLevelHessianDifference_apply θ ψ₀ hV h1 hJ f).sub
    (analyticAt_levelLandauCorrection_apply hV h1 hj hJ f)

omit hV h1 [NormedSpace ℝ X] [NormedAddCommGroup X] in
/-- `K'(U, 0) = 0`. -/
private theorem perturbation_zero (U : Config N (P.chainScales n m).size) :
    P.cosetLevelHessianDifference n m θ ψ₀ U j 0 - P.levelLandauCorrection n m U j 0 = 0 := by
  rw [cosetLevelHessianDifference, map_zero, map_zero, levelLandauCorrection_zero, sub_zero]

/-- **`K'(U, J(U))` and `K'(1, J(U))` have the same first derivative at `U = 1`** (Supplement
`S-prop:top-level` (c)): `K'` is linear in the current and `J(1) = 0`. -/
theorem fderiv_cosetLevelPerturbation (hj : j ≤ n + 1) :
    fderiv ℝ (fun x ↦ clm (P.cosetLevelPerturbation n m θ ψ₀ j (P.levelUnitCurrent n m (V x) j)))
        0 =
      fderiv ℝ (fun x ↦ clm (P.cosetLevelHessianDifference n m θ ψ₀ (V x) j
        (P.levelUnitCurrent n m (V x) j) -
          P.levelLandauCorrection n m (V x) j (P.levelUnitCurrent n m (V x) j))) 0 := by
  have h := LinearMap.fderiv_apply_of_apply_eq_zero (x := (0 : X))
    (A := fun x ↦ LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (hessianDifferenceOperator (P.levelUnitGaugeAction n m (V x) j)
          (P.cosetLevelGaugeParameter n m θ ψ₀ (V x) j) -
        hessianDifferenceOperator (P.levelUnitGaugeAction n m (V x) j)
          (P.levelLandauParameter n m (V x) j)) ∘ₗ hessianDefect lie (P.towerConfig n m (V x)))
    (u := fun x ↦ P.levelUnitCurrent n m (V x) j)
    (analyticAt_toContinuousLinearMap_iff.2 fun J ↦ analyticAt_toContinuousLinearMap_iff.2
      (analyticAt_perturbation_apply θ ψ₀ hV h1 hj analyticAt_const)).differentiableAt
    (analyticAt_levelUnitCurrent hV).differentiableAt (by rw [h1, levelUnitCurrent_one])
  rw [h1] at h
  exact h.symm

variable (hreg : ∀ᶠ x in 𝓝 0, ∀ i < j,
    IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius i
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m (V x)) i))

omit hV h1 in
/-- `G⁻¹` is symmetric (`isSymmetric_landauOperator`). -/
private theorem isSymmetric_levelLandauPrecision (U : Config N (P.chainScales n m).size) :
    (P.levelLandauPrecision n m U j).IsSymmetric :=
  isSymmetric_landauOperator ((isSymmetric_smul_levelHessian _ j).sub
    (isSymmetric_hessianDifferenceOperator _ _ _))

variable [ConnectedSpace G.carrier] (hG : ∀ᶠ x in 𝓝 0, LatticeKappa.IsGField G (V x))
include hG

omit [NormedSpace ℝ X] hV h1 in
/-- The operator of the constrained minimum is `G⁻¹ - K'` near `U = 1`. -/
private theorem eventuallyEq_cosetLevelLandauOperator :
    (fun x ↦ clm ((P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).blockFormInverse
      (seqComp (P.chainLevelStep n m (V x)) j) - 1)) =ᶠ[𝓝 0] fun x ↦
        clm ((P.levelLandauPrecision n m (V x) j -
          (P.cosetLevelHessianDifference n m θ ψ₀ (V x) j (P.levelUnitCurrent n m (V x) j) -
            P.levelLandauCorrection n m (V x) j (P.levelUnitCurrent n m (V x) j))).blockFormInverse
              (seqComp (P.chainLevelStep n m (V x)) j)) - clm 1 := by
  filter_upwards [hG] with x hx
  rw [levelLandauPrecision_sub_eq_cosetLevelLandauOperator θ ψ₀ hx, map_sub]

include hreg

/-- Near `U = 1`, `λ_H = 0`. -/
private theorem eventually_levelLandauParameter_comp_levelLandauMinimiser (hj : j ≤ n + 1) :
    ∀ᶠ x in 𝓝 0, P.levelLandauParameter n m (V x) j ∘ₗ P.levelLandauMinimiser n m (V x) j = 0 := by
  filter_upwards [hG, hreg, eventually_isUnit_levelLandauPrecision hV h1 hj,
    eventually_isUnit_constraintLaplacian hV h1 hj] with x hx hr hT hΔ
  exact levelLandauParameter_comp_levelLandauMinimiser hx hj hr hΔ hT

/-- The sum of the four terms is `(Q G Qᵀ)⁻¹ - Hᵀ K' H - H₁ᵀ K'₁ C_G K'₁ H₁ - 1` near `U = 1`. -/
private theorem eventuallyEq_terms (hj : j ≤ n + 1) :
    (fun x ↦ clm (P.levelAnalyticTerm n m (V x) j + P.cosetLevelCurrentTerm n m θ ψ₀ (V x) j +
      P.cosetLevelQuadraticTerm n m θ ψ₀ (V x) j + P.cosetLevelMixedTerm n m θ ψ₀ (V x) j))
      =ᶠ[𝓝 0] fun x ↦
        clm ((P.levelLandauPrecision n m (V x) j).blockFormInverse
            (seqComp (P.chainLevelStep n m (V x)) j)) -
          clm (P.levelLandauMinimiser n m (V x) j).adjoint ∘L
            clm (P.cosetLevelHessianDifference n m θ ψ₀ (V x) j (P.levelUnitCurrent n m (V x) j) -
              P.levelLandauCorrection n m (V x) j (P.levelUnitCurrent n m (V x) j)) ∘L
                clm (P.levelLandauMinimiser n m (V x) j) -
          (clm (P.levelLandauMinimiser n m 1 j).adjoint ∘L
            clm (P.cosetLevelPerturbation n m θ ψ₀ j (P.levelUnitCurrent n m (V x) j))) ∘L
              clm (P.levelLandauCovariance n m j) ∘L
                clm (P.cosetLevelPerturbation n m θ ψ₀ j (P.levelUnitCurrent n m (V x) j)) ∘L
                  clm (P.levelLandauMinimiser n m 1 j) - clm 1 := by
  filter_upwards [eventually_levelLandauParameter_comp_levelLandauMinimiser hV h1 hreg hG hj]
    with x hx
  have hK := adjoint_levelLandauMinimiser_comp_sub_comp θ ψ₀ (P.levelUnitCurrent n m (V x) j) hx
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hz := LinearMap.congr_fun hK z
  simp only [LinearMap.comp_apply] at hz
  simp only [levelAnalyticTerm, cosetLevelMixedTerm, cosetLevelQuadraticTerm,
    LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply] at hz ⊢
  rw [hz]
  abel

/-- The two derivatives of the expansion together. -/
private theorem fderiv_and_fderiv_fderiv_blockFormInverse (hj : j ≤ n + 1) :
    fderiv ℝ (fun x ↦ clm ((P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).blockFormInverse
        (seqComp (P.chainLevelStep n m (V x)) j) - 1)) 0 =
      fderiv ℝ (fun x ↦ clm (P.levelAnalyticTerm n m (V x) j +
        P.cosetLevelCurrentTerm n m θ ψ₀ (V x) j + P.cosetLevelQuadraticTerm n m θ ψ₀ (V x) j +
          P.cosetLevelMixedTerm n m θ ψ₀ (V x) j)) 0 ∧
    fderiv ℝ (fderiv ℝ fun x ↦ clm ((P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).blockFormInverse
        (seqComp (P.chainLevelStep n m (V x)) j) - 1)) 0 =
      fderiv ℝ (fderiv ℝ fun x ↦ clm (P.levelAnalyticTerm n m (V x) j +
        P.cosetLevelCurrentTerm n m θ ψ₀ (V x) j + P.cosetLevelQuadraticTerm n m θ ψ₀ (V x) j +
          P.cosetLevelMixedTerm n m θ ψ₀ (V x) j)) 0 := by
  have hJ := analyticAt_levelUnitCurrent (j := j) hV
  refine fderiv_and_fderiv_fderiv_eq_of_eventuallyEq
    (T := fun x ↦ P.levelLandauPrecision n m (V x) j)
    (K₀ := fun x ↦ P.cosetLevelPerturbation n m θ ψ₀ j (P.levelUnitCurrent n m (V x) j))
    (H := fun x ↦ P.levelLandauMinimiser n m (V x) j) (C₀ := P.levelLandauCovariance n m j)
    (analyticAt_levelLandauPrecision_apply hV h1 hj)
    (analyticAt_seqComp_chainLevelStep_apply hV h1 hj)
    (analyticAt_perturbation_apply θ ψ₀ hV h1 hj hJ)
    (analyticAt_perturbation_apply θ ψ₀ (V := fun _ ↦ 1) (fun _ _ ↦ analyticAt_const) rfl hj hJ)
    ?_ ?_ (.of_forall fun x ↦ isSymmetric_levelLandauPrecision (V x)) ?_ ?_
    (fderiv_cosetLevelPerturbation θ ψ₀ hV h1 hj) (fun _ ↦ rfl) (by rw [h1]) (by rw [h1]; rfl)
    (eventuallyEq_cosetLevelLandauOperator θ ψ₀ hG) ?_
  · rw [h1]
    exact isUnit_levelLandauPrecision_one hj
  · rw [h1]
    exact isUnit_averageCovariance_levelLandauPrecision_one hj
  · rw [h1, levelUnitCurrent_one, perturbation_zero]
  · rw [h1, levelUnitCurrent_one]
    exact perturbation_zero θ ψ₀ 1
  · with_reducible exact eventuallyEq_terms θ ψ₀ hV h1 hreg hG hj

/-- **The expansion `S-eq:top-expansion` in the first order** (Supplement `S-prop:top-level` (b)):
along a family of configurations through `1` with values in `G`, regular at the steps below the
level `j`, the coefficient `(Q (h + D R Dᵀ + QᵀQ)⁻¹ Qᵀ)⁻¹ - 𝖺` of the constrained minimum has at
`U = 1` the first derivative of the sum of the analytic, the current, the quadratic and the mixed
term. -/
theorem fderiv_blockFormInverse_cosetLevelLandauOperator (hj : j ≤ n + 1) :
    fderiv ℝ (fun x ↦ clm ((P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).blockFormInverse
        (seqComp (P.chainLevelStep n m (V x)) j) - 1)) 0 =
      fderiv ℝ (fun x ↦ clm (P.levelAnalyticTerm n m (V x) j +
        P.cosetLevelCurrentTerm n m θ ψ₀ (V x) j + P.cosetLevelQuadraticTerm n m θ ψ₀ (V x) j +
          P.cosetLevelMixedTerm n m θ ψ₀ (V x) j)) 0 :=
  (fderiv_and_fderiv_fderiv_blockFormInverse θ ψ₀ hV h1 hreg hG hj).1

/-- **The expansion `S-eq:top-expansion` in the second order** (Supplement `S-prop:top-level` (b)):
along a family of configurations through `1` with values in `G`, regular at the steps below the
level `j`, the coefficient `(Q (h + D R Dᵀ + QᵀQ)⁻¹ Qᵀ)⁻¹ - 𝖺` of the constrained minimum has at
`U = 1` the second derivative of the sum of the analytic, the current, the quadratic and the mixed
term. -/
theorem fderiv_fderiv_blockFormInverse_cosetLevelLandauOperator (hj : j ≤ n + 1) :
    fderiv ℝ (fderiv ℝ fun x ↦ clm ((P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).blockFormInverse
        (seqComp (P.chainLevelStep n m (V x)) j) - 1)) 0 =
      fderiv ℝ (fderiv ℝ fun x ↦ clm (P.levelAnalyticTerm n m (V x) j +
        P.cosetLevelCurrentTerm n m θ ψ₀ (V x) j + P.cosetLevelQuadraticTerm n m θ ψ₀ (V x) j +
          P.cosetLevelMixedTerm n m θ ψ₀ (V x) j)) 0 :=
  (fderiv_and_fderiv_fderiv_blockFormInverse θ ψ₀ hV h1 hreg hG hj).2

end Expansion

end ZeroCouplingSetting

end CoreLean.WilsonLoop
