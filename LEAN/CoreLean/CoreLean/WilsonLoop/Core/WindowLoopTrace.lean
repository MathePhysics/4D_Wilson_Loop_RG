module

public import CoreLean.WilsonLoop.Core.CurrentFibreTrace
public import CoreLean.WilsonLoop.Core.LevelInsertionDeriv

/-!
# The loop of the current as a finite sum of ordered traces

The one-loop term of a level in two currents is `-½ tr_χ(C Γ'') + ½ tr_χ(C Γ' C Γ')` at each
character `χ ∉ ℤp` (Supplement `S-eq:theta-trace`), with the covariance `C = Γ(1, 0)⁻¹`.  Here the
derivatives of the step operator are replaced by the insertions of the current in the constrained
inverse (`Core/LevelInsertion.lean`).  With `Op₁[c] = Cᵀ M_{c} C` and `Op₂[c, c'] = Cᵀ M_{c, c'} C`,

  `𝓕_χ[c, c'] = ½ (tr_χ(C Op₂[c, c']) + tr_χ(C Op₂[c', c]) + tr_χ(C Op₁[c] C Op₁[c']))`.

## Main definitions

* `ZeroCouplingSetting.levelCovariance`: the covariance `C = Γ^{(j)}(1, 0)⁻¹` of a level.
* `ZeroCouplingSetting.levelFibreTrace`: the trace on a character, on the star bonds of a level.

## Main statements

* `ZeroCouplingSetting.isKerIntertwining_levelInsertion`,
  `ZeroCouplingSetting.isKerIntertwining_levelInsertion₂`: the insertions of currents invariant
  under `T_p` commute with `T_p`.
* `ZeroCouplingSetting.eventually_fderiv_blochPairFamily_windowStepGamma`: the derivatives of the
  family of a block in the current.
* `ZeroCouplingSetting.eventually_windowCurrentFibreForm_inr_inr`: **the three ordered traces of
  the loop**.

## Implementation notes

The two orders of the insertions in `C Op₂` stay apart: on a current with the momenta `±p` the
operators between the insertions sit at the internal characters `χ + ψ_p` in one order and
`χ - ψ_p` in the other, so that their symbols are singular at different points.  No order is
reindexed here.

The regularisation of the gauge parameter plays no role in the result: the insertions use `φ̃`,
which is `φ` at `U = 1` (`gaugeParameterReg_eq_gaugeParameter_of_U_eq_one`).

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(c), (d), `S-eq:theta-trace`.
-/

@[expose] public section

open Filter Finset Representation
open scoped Topology InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} (hj : j ≤ n)
  {q : Site ((P.chainScales n m).cellNum (n + 1))}

/-- A current invariant under `T_p` is fixed by the translations of `T_p`. -/
private theorem bondTranslationRep_eq_self (c : P.invariantLevelCurrents n m j hj q)
    {y : Site ((P.chainScales n m).cellNum (n + 1))} (hy : y ∈ (planeWave q).ker) :
    bondTranslationRep (P.levelFineTranslationHom n m j hj) G.lieInput_of_compactSpace
      (Multiplicative.ofAdd y) c = (c : P.LevelCurrents n m j hj) :=
  WithLp.ofLp_injective 2 <| funext fun b ↦
    P.mem_invariantLevelCurrents.1 c.property y hy b.1 b.2

/-- **The insertion of an invariant current commutes with `T_p`** (Supplement `S-sec:symbols`,
"Cosets"). -/
theorem isKerIntertwining_levelInsertion (c : P.invariantLevelCurrents n m j hj q) :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (planeWave q)
      (P.levelInsertion n m j hj c) := by
  refine isKerIntertwining_iff_commute.2 fun y hy ↦ LinearMap.ext fun f ↦ ?_
  have h := levelInsertion_bondTranslationRep hj (Multiplicative.ofAdd y)
    (c : P.LevelCurrents n m j hj) f
  rw [bondTranslationRep_eq_self hj c hy] at h
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  with_reducible exact h

/-- **The two insertions of invariant currents commute with `T_p`** (Supplement `S-sec:symbols`,
"Cosets"). -/
theorem isKerIntertwining_levelInsertion₂ (c c' : P.invariantLevelCurrents n m j hj q) :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (planeWave q)
      (P.levelInsertion₂ n m j hj c c') := by
  refine isKerIntertwining_iff_commute.2 fun y hy ↦ LinearMap.ext fun f ↦ ?_
  have h := levelInsertion₂_bondTranslationRep hj (Multiplicative.ofAdd y)
    (c : P.LevelCurrents n m j hj) (c' : P.LevelCurrents n m j hj) f
  rw [bondTranslationRep_eq_self hj c hy, bondTranslationRep_eq_self hj c' hy] at h
  exact h

variable (P n m j) in
/-- **The covariance `C = Γ^{(j)}(1, 0)⁻¹` of the fluctuation field of the step** at the trivial
configuration (Supplement `S-eq:theta-trace`), on the star bonds. -/
def levelCovariance : Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
    LieSpace G.lieInput_of_compactSpace) :=
  (Ring.inverse (LinearMap.toContinuousLinearMap (P.levelStepGamma n m j hj 1 0)) :)

variable (P n m j) in
/-- **The trace on the character `χ` of an operator of the star bonds of a level** (Supplement
`S-sec:symbols`, `S-eq:theta-trace`), of its complex extension. -/
def levelFibreTrace (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ)
    (f : Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace)) : ℂ :=
  ((P.levelSets n m j hj).complexStarRep (P.isTranslationInvariant_levelSets n m j hj)
    (P.levelTranslationHom n m j) G.lieInput_of_compactSpace).fibreTrace
      (RealForm.piLp (fun _ : (P.levelSets n m j hj).starBonds ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2) χ f

private theorem isKerIntertwining_neg_add_levelInsertion₂
    (c c' : P.invariantLevelCurrents n m j hj q) :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (planeWave q)
      (-(P.levelInsertion₂ n m j hj c c' + P.levelInsertion₂ n m j hj c' c)) :=
  ((isKerIntertwining_levelInsertion₂ hj c c').add
    (isKerIntertwining_levelInsertion₂ hj c' c)).neg

/-- The inclusion of the invariant currents, at the field `0`. -/
private def currentLine (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.invariantLevelCurrents n m j hj q →L[ℝ] P.WindowCurrentFields n m j hj q :=
  ContinuousLinearMap.inr ℝ _ _

private theorem windowStepGamma_currentLine (hu : P.windowConfig n m q 0 = 1)
    (c : P.invariantLevelCurrents n m j hj q) :
    P.windowStepGamma n m j hj q (currentLine P n m j hj q c) = P.levelStepGamma n m j hj 1 c := by
  rw [windowStepGamma, currentLine, ContinuousLinearMap.inr_apply, hu]

variable (P n m j) in
private theorem isUnitary_levelStarRep :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsUnitary :=
  (P.levelSets n m j hj).isUnitary_starRep (P.isTranslationInvariant_levelSets n m j hj)
    (P.levelTranslationHom n m j)

/-- **The derivatives of the family of a block in the current** (Supplement `S-sec:symbols`,
"Cosets", `S-eq:theta-trace`): the insertion, and minus the two orders of the two insertions, both
restricted to the block. -/
theorem eventually_fderiv_blochPairFamily_windowStepGamma [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      ∀ c c' : P.invariantLevelCurrents n m j hj q,
        fderiv ℝ (blochPairFamily (P.levelStarRep n m j hj (P.levelTranslationHom n m j))
            (planeWave q) (P.windowStepGamma n m j hj q) O) 0 (0, c) =
          LinearMap.toContinuousLinearMap (P.levelInsertion n m j hj c ∘ₗ
            (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).realBlochProj
              (planeWave q) O) ∧
        fderiv ℝ (fderiv ℝ (blochPairFamily
            (P.levelStarRep n m j hj (P.levelTranslationHom n m j))
            (planeWave q) (P.windowStepGamma n m j hj q) O)) 0 (0, c) (0, c') =
          LinearMap.toContinuousLinearMap
            ((-(P.levelInsertion₂ n m j hj c c' + P.levelInsertion₂ n m j hj c' c)) ∘ₗ
              (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).realBlochProj
                (planeWave q) O) := by
  filter_upwards [eventually_isKerIntertwining_windowStepGamma,
    eventually_analyticAt_windowStepGamma] with P hk hA n m j hj q O hO c c'
  have hu := P.windowConfig_zero n m q
  have hρ := P.isUnitary_levelStarRep n m j hj
  constructor
  · refine fderiv_blochPairFamily_eq hρ (hA n m j hj q O hO) (hk n m j hj q)
      (currentLine P n m j hj q) (isKerIntertwining_levelInsertion hj c) fun v hv w hw ↦ ?_
    simp only [windowStepGamma_currentLine hj hu]
    simpa only [Submodule.subtypeL_apply] using
      fderiv_inner_levelStepGamma_one hj (P.invariantLevelCurrents n m j hj q).subtypeL v w c
  · refine fderiv_fderiv_blochPairFamily_eq hρ (hA n m j hj q O hO) (hk n m j hj q)
      (currentLine P n m j hj q) ?_ fun v hv w hw ↦ ?_
    · exact isKerIntertwining_neg_add_levelInsertion₂ hj c c'
    simp only [windowStepGamma_currentLine hj hu]
    simpa only [Submodule.subtypeL_apply] using fderiv_fderiv_inner_levelStepGamma_one hj
      (P.invariantLevelCurrents n m j hj q).subtypeL v w c c'

/-- **The loop of the current as a finite sum of ordered traces** (Supplement `S-eq:theta-trace`,
`S-prop:current-terms`(d)): at a character off `ℤψ_q`, for `U = 1`, the second derivative in the
current is the sum of the two orders of two insertions in one constrained inverse and of the loop of
two single insertions. -/
theorem eventually_windowCurrentFibreForm_inr_inr [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
      ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) → ∀ c c' : P.invariantLevelCurrents n m j hj q,
        P.windowCurrentFibreForm n m j hj q χ (0, c) (0, c') = (2 : ℂ)⁻¹ *
          (P.levelFibreTrace n m j hj χ
              (P.levelCovariance n m j hj ∘ₗ P.levelInsertion₂ n m j hj c c') +
            P.levelFibreTrace n m j hj χ
              (P.levelCovariance n m j hj ∘ₗ P.levelInsertion₂ n m j hj c' c) +
            P.levelFibreTrace n m j hj χ
              (P.levelCovariance n m j hj ∘ₗ P.levelInsertion n m j hj c ∘ₗ
                P.levelCovariance n m j hj ∘ₗ P.levelInsertion n m j hj c')) := by
  filter_upwards [eventually_fderiv_blochPairFamily_windowStepGamma,
    eventually_isKerIntertwining_windowStepGamma] with P hd hk n m j hj q χ hχ c c'
  have hO : (planeWave q).blochPair χ ∈ (planeWave q).nonzeroBlochPairs :=
    AddChar.blochPair_mem_nonzeroBlochPairs_iff.2 hχ
  have hC : P.windowStepGamma n m j hj q 0 = P.levelStepGamma n m j hj 1 0 := by
    rw [windowStepGamma, Prod.fst_zero, windowConfig_zero, Prod.snd_zero, ZeroMemClass.coe_zero]
  have hb : (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (planeWave q)
      (P.levelCovariance n m j hj) := by
    have h := (hk n m j hj q).self_of_nhds
    rw [hC] at h
    exact IsKerIntertwining.ringInverse_continuousLinearMap
      (a := LinearMap.toContinuousLinearMap (P.levelStepGamma n m j hj 1 0)) h
  have h := blochPairTrace_eq_sub ((P.levelSets n m j hj).isComplexification_starRep
      (P.isTranslationInvariant_levelSets n m j hj) (P.levelTranslationHom n m j)
      G.lieInput_of_compactSpace) (A := P.windowStepGamma n m j hj q)
    (b := Ring.inverse (LinearMap.toContinuousLinearMap (P.levelStepGamma n m j hj 1 0))) hb
    (isKerIntertwining_levelInsertion hj c') (hd n m j hj q _ hO c c').1
    (hd n m j hj q _ hO c' c').1 (hd n m j hj q _ hO c c').2
  rw [windowCurrentFibreForm, hC, _root_.smul_apply, _root_.smul_apply,
    h, LinearMap.comp_neg, LinearMap.comp_add, map_neg, map_add, Complex.real_smul]
  simp only [levelFibreTrace, levelCovariance]
  push_cast
  ring

end ZeroCouplingSetting

end CoreLean.WilsonLoop
