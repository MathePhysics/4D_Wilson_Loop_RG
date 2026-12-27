module

public import CoreLean.WilsonLoop.Core.TrivialStepContinuity

/-!
# The factors of the integrand of the new term of `(𝕋, ∅, 𝕋)` are continuous in `W`

The integrand over the fluctuation `A` of the new term of `(𝕋, ∅, 𝕋)` of the step of a term
without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`) has, besides the tests of the fluctuation, the factors
`F(A; W) = ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} (𝒥/𝒥|_{A=0}) Φ(V_n)`
(`HistoryTests.StepIdentitySetting.fluctFactor`) at the field `V_n = V_n(A; W)` of
`eq:step-field`.  The Core uses that they are "continuous functions of the data where they are
defined".  This file states it at `Ω_{n+1} = 𝕋`, in the interior of `𝒲`, where `χ_{n+1}(𝕋)` and the
tests of `A` do not vanish.

## Main statements

* `HistoryTests.StepIdentitySetting.continuousAt_fluctFactor_univ` (`sorry`): at `Ω_{n+1} = 𝕋`
  the factors of the integrand over `A` are continuous in `W` where `χ_{n+1}(𝕋)` and the tests of
  `A` do not vanish.

## References

* Core `lem:step-term`, `def:step-operation`, `lem:old-tests`(i), `thm:step-identity`,
  `def:group-mean`, `lem:group-mean`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **At `Ω_{n+1} = 𝕋` the factors of the integrand over `A` are continuous in `W`** (Core, the
proof of `lem:step-term`, "continuous functions of the data where they are defined";
`def:step-operation`, `lem:old-tests`(i)), at a field `W₀` in the interior of `𝒲` at which
`χ_{n+1}(𝕋) ≠ 0`, and a fluctuation `A` of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` at which the
tests `χ^{(n)}(𝕋)` with the threshold `ϑ_n` do not vanish, under the hypotheses of
`prop:boundary-change`: for functions `Φ` and `Ψ` of the order `n` which agree where
`χ_n(Ω_n) = 1` (as the function `Φ` read by the step and the integrand of the old term), if `Ψ` is
continuous at the field `V_n(A; W₀)` of `eq:step-field`, then `W ↦ F(A; W)` (`fluctFactor`) is
continuous at `W₀`.

`sorry`.  Near `W₀` the field `W` lies in `𝒲` and `χ_{n+1}(𝕋) ≠ 0` there
(`continuousOn_regionTest_univ`), and `A` is fixed, so that the tests of the step pass at
`V_n(A; W)` for **every** `W` near `W₀` (`stepTestsPass_stepField`; at `𝕋`, `ζ(∅) > 0`,
`stepZeta_univ_pos`).  So `χ_n(Ω_n) = χ_n(∅) = 1` there by `lem:old-tests`(i)
(`OldTestsConstants.Holds.labelTest_eq_regionTest_sdiff`), and
`F(A; W) = ζ(∅) e^{-g_n^{-2} 𝐆(V_n(A; W))} (𝒥/𝒥|_{A=0})(A; W) Ψ(V_n(A; W))`.  The field
`V_n(A; W)` is continuous in `W` on `𝒲` (`HistoryTests.continuousOn_stepField`), and so is the
Jacobian `𝒥` at the reference field `V^{ref}_W` (`continuousOn_fluctJacobian`,
`IsReferenceFamily`).  The weight of the gauge fixing reads the transports of the rule `m` at
`V_n(A; W)`: they are the mean transports on the closed domain of the mean `ϱ_m`, on which these are
continuous (`Scales.continuousOn_meanTrans`), and `V_n(A; W)` lies in that domain at each `W` near
`W₀`, again because the tests of the step pass there (the proof of `thm:step-identity`, "The gauge
fixing": by `lem:old-tests`(i) the plaquettes of `V_n` in `Ω^∼_{n+1}` are at most `2 ε_n`, also at
`n = 0`, where the plaquette test is the largest plaquette in `□^∼`). -/
theorem continuousAt_fluctFactor_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ Ψ : GField G (C.cellNum n) → E}
    (hΦΨ : ∀ V, H.labelTest ℓ V = 1 → Φ V = Ψ V) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w₀ : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw₀ : T.regularSet Ω Vout ∈ 𝓝 w₀)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w₀ (T.outField Ω Vout)) ≠ 0)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hAϑ : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.stepFluct (.ofCascade Ω ∅ univ) A))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) ≠ 0)
    (hΨ : ContinuousAt Ψ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w₀ (T.outField Ω Vout))) :
    ContinuousAt (fun w ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) w₀ := by
  sorry

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
