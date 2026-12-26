module

public import CoreLean.WilsonLoop.Core.BlochPairTrace
public import CoreLean.WilsonLoop.Core.CurrentBilinearSplit
public import CoreLean.WilsonLoop.Core.LevelNormalisationFibreIntegrand
public import CoreLean.WilsonLoop.Core.PolarisationSplitSum

/-!
# The two current traces at a character

## Main definitions

* `ZeroCouplingSetting.windowStepGamma` is `levelStepGamma` along the window with an
  independent invariant current.
* `ZeroCouplingSetting.windowCurrentFibreForm` is the trace on a character of the
  second derivative of the log determinant with coefficient `-1/2`.
* `ZeroCouplingSetting.windowVertexTrace` and `ZeroCouplingSetting.windowLoopTrace`
  take its mixed and current-current entries on plane waves.

## Main statements

* `ZeroCouplingSetting.eventually_analyticAt_windowStepGamma`: on the blocks `𝒪 ≠ ℤψ_q` the
  window family is analytic at the origin.
* `ZeroCouplingSetting.eventually_windowCurrentBilinear_eq_sum_fibreForm` recovers
  the joint derivative with a current in its first slot.
* `ZeroCouplingSetting.eventually_sum_windowVertexTrace` and
  `ZeroCouplingSetting.eventually_sum_windowLoopTrace` identify the two sums separately,
  before substitution of the leg.
* `ZeroCouplingSetting.eventually_planeWaveSymbol_eq_sum_windowCurrentTrace` writes the symbol
  of the vertex and the loop as a sum over the characters.

## Implementation notes

The regularity argument only uses analyticity on nonzero blocks. The projection to
a pair of cosets acts on the input of the step form before differentiation. The inverse
is taken at the trivial configuration, where it exists on the whole space.

The second derivative of the operator in the first trace includes both orders of
the two directions. Thus the internal character reached from `χ` can be `χ + ψ_q`
or `χ - ψ_q`. The two sums here use the original traces, before reindexing either
order to put the singularities at `0` and `-p`.

## References

Supplement `S-sec:symbols`, `S-prop:current-terms` (b)–(e), `S-eq:theta-trace`,
`S-eq:current-polarisation-split`.
-/

@[expose] public section

open Filter Finset Matrix Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- The step operator at the window configuration with an independent current,
as a family on the product of fields and invariant currents (`S-prop:current-terms` (b)). -/
def windowStepGamma (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (p : P.WindowCurrentFields n m j hj q) :
    Module.End ℝ (PiLp 2 fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace G.lieInput_of_compactSpace) :=
  P.levelStepGamma n m j hj (P.windowConfig n m q p.1) p.2

/-- The two traces `-tr_χ(C Γ'')/2 + tr_χ(C Γ' C Γ')/2` on the star bonds
(`S-eq:theta-trace`), for `C = Γ(1,0)⁻¹`. The reference log determinant drops out
when the first direction is a current. -/
def windowCurrentFibreForm (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) :
    P.WindowCurrentFields n m j hj q →L[ℝ] P.WindowCurrentFields n m j hj q →L[ℝ] ℂ :=
  (-(2 : ℝ)⁻¹) • blochPairTrace
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j))
    ((P.levelSets n m j hj).complexStarRep (P.isTranslationInvariant_levelSets n m j hj)
      (P.levelTranslationHom n m j) G.lieInput_of_compactSpace)
    (RealForm.piLp (fun _ : (P.levelSets n m j hj).starBonds ↦
      LieSpace.realForm G.lieInput_of_compactSpace) 2)
    (planeWave q) (P.windowStepGamma n m j hj q)
    (Ring.inverse (LinearMap.toContinuousLinearMap (P.windowStepGamma n m j hj q 0))) χ

/-- The vertex trace at a character, testing the current slot by `Qᵀ` and the
field slot by the external wave (`S-eq:theta-trace`, `S-prop:current-terms` (d)). -/
def windowVertexTrace (j m : ℕ) (q : Site ((P.chainScales j m).cellNum (j + 1)))
    (χ : AddChar (Site ((P.chainScales j m).cellNum (j + 1))) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  planeWaveForm ((P.windowCurrentFibreForm j m j le_rfl q χ).bilinearComp
    (ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest j m q)
    (ContinuousLinearMap.inl ℝ _ _)) q

/-- The loop trace at a character, testing both current slots by `Qᵀ`
(`S-eq:theta-trace`, `S-prop:current-terms` (d)). -/
def windowLoopTrace (j m : ℕ) (q : Site ((P.chainScales j m).cellNum (j + 1)))
    (χ : AddChar (Site ((P.chainScales j m).cellNum (j + 1))) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  planeWaveForm ((P.windowCurrentFibreForm j m j le_rfl q χ).bilinearComp
    (ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest j m q)
    (ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest j m q)) q

variable [ConnectedSpace G.carrier]

/-- The window family commutes with `T_p` near the origin (`S-sec:symbols`). -/
theorem eventually_isKerIntertwining_windowStepGamma :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
      ∀ᶠ p in 𝓝 0, (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
        (P.levelStarRep n m j hj (P.levelTranslationHom n m j)) (planeWave q)
        (P.windowStepGamma n m j hj q p) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hinv n m j hj q
  let C := P.invariantLevelCurrents n m j hj q
  have ht : Tendsto (Prod.fst : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) × C → _) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  have ha := tendsto_planeWaveAverage_nhds_zero (LieSpace G.lieInput_of_compactSpace) q
  filter_upwards [(ha.comp ht).eventually (P.eventually_isGField_levelLandauConfig n m n le_rfl),
    ht.eventually (eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage
      (hinv n m n le_rfl) q)] with p hp hT
  have hk := isKerIntertwining_levelStepGamma (θ := AddMonoidHom.id _) (ψ₀ := planeWave q)
    (c := p.2.val) hj hp hT fun y hy ↦ LieSpace.translateForm_valForm1L2_eq_self
      (P.mem_invariantLevelCurrents.1 p.2.property y hy)
  rw [AddMonoidHom.comp_id] at hk
  exact hk

/-- On a block `𝒪 ≠ ℤψ_q` the window family is analytic at the origin in the field and the current
together (`S-prop:current-terms` (b), `S-sec:symbols`, "Cosets"). -/
theorem eventually_analyticAt_windowStepGamma :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))), ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      ∀ v ∈ (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock (planeWave q) O,
        AnalyticAt ℝ (fun p ↦ P.windowStepGamma n m j hj q p v) 0 := by
  filter_upwards [eventually_analyticAt_levelStepGamma_chainLandauConfig]
    with P hA n m j hj q O hO
  let C := P.invariantLevelCurrents n m j hj q
  have h := hA n m ((planeWaveAverage _ q).comp (ContinuousLinearMap.fst ℝ
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace) C))
    (AddMonoidHom.id _) (planeWave q)
    (fun p _ ht ↦ fieldEquiv_translation_planeWaveAverage ht p.1)
    O hO j hj (C.subtypeL.comp (ContinuousLinearMap.snd ℝ _ C))
    (fun p t ht μ z ↦ P.mem_invariantLevelCurrents.1 p.2.property t ht μ z)
  rw [AddMonoidHom.comp_id] at h
  exact h

/-- At the origin `Γ(1,0)` is the unmodified, invertible step operator
(`S-prop:current-terms` (c)). -/
theorem eventually_isUnit_windowStepGamma_zero :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
        IsUnit (P.windowStepGamma n m j hj q 0) := by
  filter_upwards [eventually_stepGamma_zero_levelUnitData_one,
    eventually_isRealRegime_levelUnitData_one] with P hΓ hR n m j hj q
  have hu := P.windowConfig_zero n m q
  change IsUnit (P.levelStepGamma n m j hj (P.windowConfig n m q 0) 0)
  rw [hu, levelStepGamma_zero, hΓ n m j hj]
  exact UnitFormData.isUnit_starGamma (hR n m j hj).posDef

/-- **The joint derivative as a sum of fibre traces**, for any current in the first
slot and any second direction (`S-eq:theta-trace`). The restriction of the family to
each nonzero block is analytic in the two variables together. -/
theorem eventually_windowCurrentBilinear_eq_sum_fibreForm :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1)))
      (c : P.invariantLevelCurrents n m j hj q) y,
      P.windowCurrentBilinear n m j hj q (0, c) y =
        ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
          P.windowCurrentFibreForm n m j hj q χ (0, c) y := by
  filter_upwards [eventually_analyticAt_windowStepGamma,
    eventually_isKerIntertwining_windowStepGamma, eventually_isUnit_windowStepGamma_zero]
    with P hA hk hu n m j hj q c y
  let E := Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace
  let C := P.invariantLevelCurrents n m j hj q
  let T := ContinuousLinearMap.inl ℝ E C ∘L ContinuousLinearMap.fst ℝ E C
  rw [windowCurrentBilinear_apply, ← AddChar.filter_blochPair_mem_nonzeroBlochPairs]
  have he := sum_polarisation_log_det_sub_eq_sum_blochPairTrace
    ((P.levelSets n m j hj).isComplexification_starRep
      (P.isTranslationInvariant_levelSets n m j hj) (P.levelTranslationHom n m j)
      G.lieInput_of_compactSpace)
    (hA n m j hj q) (hk n m j hj q) (hu n m j hj q) T (-(2 : ℝ)⁻¹) (x := (0, c))
    (by simp [T]) y
  simp only [levelCurrentLogDet_eq]
  exact he

/-- **The vertex traces add up to the vertex matrix `Q Θ₁`** over the characters off `ℤψ_q`,
without the volume factor (`S-eq:theta-trace`, `S-sec:symbols`). -/
theorem eventually_sum_windowVertexTrace :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ j m : ℕ,
      ∀ q : Site ((P.chainScales j m).cellNum (j + 1)),
        ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), P.windowVertexTrace j m q χ =
          P.windowVertexMatrix j m q := by
  filter_upwards [eventually_windowCurrentBilinear_eq_sum_fibreForm] with P h j m q
  exact (planeWaveForm_bilinearComp_eq_sum (univ.filter (· ∉ AddSubgroup.zmultiples (planeWave q)))
    (Φ := P.windowCurrentBilinear j m j le_rfl q) (f := P.windowCurrentFibreForm j m j le_rfl q)
    (A := ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest j m q)
    (B := ContinuousLinearMap.inl ℝ _ _)
    (fun x y ↦ h j m j le_rfl q (P.windowCurrentTest j m q x) (y, 0)) q).symm

/-- **The loop traces add up to the loop matrix `Q 𝓕_{jj} Qᵀ`** over the characters off `ℤψ_q`,
without the volume factor (`S-eq:theta-trace`, `S-sec:symbols`). -/
theorem eventually_sum_windowLoopTrace :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ j m : ℕ,
      ∀ q : Site ((P.chainScales j m).cellNum (j + 1)),
        ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), P.windowLoopTrace j m q χ =
          P.windowLoopMatrix j m q := by
  filter_upwards [eventually_windowCurrentBilinear_eq_sum_fibreForm] with P h j m q
  exact (planeWaveForm_bilinearComp_eq_sum (univ.filter (· ∉ AddSubgroup.zmultiples (planeWave q)))
    (Φ := P.windowCurrentBilinear j m j le_rfl q) (f := P.windowCurrentFibreForm j m j le_rfl q)
    (A := ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest j m q)
    (B := ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest j m q)
    (fun x y ↦ h j m j le_rfl q (P.windowCurrentTest j m q x) (0, P.windowCurrentTest j m q y))
    q).symm

/-- **The finite current calculation** (`S-prop:current-terms` (c), (d),
`S-eq:current-polarisation-split`): the symbol of the vertex and the loop is the sum over the
characters off `ℤψ_q` of the split of the two traces along `Δ̂`, with one division by the volume
of the torus. -/
theorem eventually_planeWaveSymbol_eq_sum_windowCurrentTrace (hsimple : G.IsSimple) :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ j m : ℕ,
      ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
        planeWaveSymbol (fun B ↦ P.windowCurrentVertex j m j le_rfl q B +
            P.windowCurrentLoop j m j le_rfl q B) q =
          (((P.chainScales j m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
            ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
              polarisationSplitForm (minimalSymbol (Blocks.half L (j + 1)) (momentum q))
                (P.windowVertexTrace j m q χ) (P.windowVertexTrace j m q χ)
                (P.windowLoopTrace j m q χ) := by
  filter_upwards [eventually_sum_windowVertexTrace, eventually_sum_windowLoopTrace,
    eventually_planeWaveSymbol_eq_polarisationSplitForm_windowMatrix hsimple]
    with P hτ hρ hsplit j m q hq
  rw [hsplit j m q hq, ← hτ, ← hρ, polarisationSplitForm_sum]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
