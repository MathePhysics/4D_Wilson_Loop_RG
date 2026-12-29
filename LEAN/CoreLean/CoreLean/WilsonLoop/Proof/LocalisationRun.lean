module

public import CoreLean.WilsonLoop.Core.MovedPairAnalytic
public import CoreLean.WilsonLoop.Proof.HistoryDensity
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The two localisation radii on the support of the step

In [WL] `sec:localisation-expansion`, "The domain of the factors", the bound on the
support of the tests is `|B'| ≤ b_k = 2c₀ r_y ϑ_k`. We use the estimate of
`BoundaryChangeStep.norm_moveField_le` on the entire integration domain of Core
`thm:step-identity`. Its right side is a fixed multiple of `ϑ_k` too.

## Main statements

* `PreCouplingConstants.eventually_stepRadius_lt` bounds the fluctuation on every
  integration domain by any fixed positive number for small `γ`.
* `PreCouplingConstants.eventually_stepRadius_lt_moveRadius` gives both smallness
  conditions for all tubes and steps at small `γ` ([WL] `app:constants`, stage 6).
  The numbers `O` of Core `lem:old-tests`, like `K` and `κ₁`, are fixed before `γ`.
* `LocalisationNumbers.Holds.eventually_word_oldBackground_fibreStep_eq_sum` applies
  [WL] `lem:word-expansion` on this domain, with the real identification of Core
  `prop:action-fluctuation` on the ball given by `eq:coordinates-constant`.

## References

* [WL] `def:tube-parameters`, `sec:localisation-expansion`, `lem:word-expansion`, `app:constants`.
* Core `thm:step-identity`, `prop:action-fluctuation`, `eq:coordinates-constant`.
-/

@[expose] public section

open Filter Finset PiTensorProduct
open scoped Topology TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- The radius of integration of Core `thm:step-identity` is `(r_y/2) ϑ_n` by [WL]
`def:tube-parameters`, with `r_y = π C₁₂ A₀/A₁` as in `sec:localisation-expansion`. -/
theorem ParameterConstants.TubeSetting.IsRunData.stepRadius_eq
    {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    (h : S.IsRunData 𝔇) (O : OldTestsConstants) (n : ℕ) :
    𝔇.c.historyTests.stepRadius O n =
      Real.pi / 2 * (O.C₁₂ * (PC.A₀ / PC.A₁ * (𝔇.c.ϑ n).toReal)) := by
  have hx := S.couplingThreshold_ref_pos PC.A₀_pos PC.p₀ n
  have hy := mul_pos (div_pos PC.A₁_pos PC.A₀_pos) hx
  simp only [HistoryTests.stepRadius, DensityConstants.historyTests_ε, h.ε_eq, h.ϑ_eq,
    ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal hy.le]
  rw [← mul_assoc (PC.A₀ / PC.A₁), div_mul_div_cancel₀ PC.A₁_pos.ne',
    div_self PC.A₀_pos.ne', one_mul]

/-- The support bound for `‖B'(A)‖` tends to zero uniformly over tubes and orders
([WL] `sec:localisation-expansion`, `app:constants`). -/
theorem PreCouplingConstants.eventually_stepRadius_lt
    (C : PreCouplingConstants L) (O : OldTestsConstants) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (𝔇 : RunData S.cubeSystem G),
      S.IsRunData 𝔇 → ∀ n, 7 / 6 * (1 + 2 * L ^ 3 * unitConst r L) *
        𝔇.c.historyTests.stepRadius O n < x := by
  let b := fun t : ℝ ↦ 7 / 6 * (1 + 2 * L ^ 3 * unitConst r L) *
    (Real.pi / 2 * (O.C₁₂ * (C.A₀ / C.A₁ * t)))
  have hb : ∀ᶠ t in 𝓝 0, b t < x :=
    (show Continuous b by unfold b; fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [b] using hx))
  filter_upwards [ParameterConstants.TubeSetting.eventually_couplingThreshold_ref
    C.A₁ C.p₀ hb] with γ h hγ S 𝔇 h𝔇 n
  have hx := S.couplingThreshold_ref_pos C.A₀_pos C.p₀ n
  rw [h𝔇.stepRadius_eq, h𝔇.ϑ_eq]
  change b (ENNReal.ofReal (C.A₁ / C.A₀ * couplingThreshold C.A₀ C.p₀ (S.ref n))).toReal < _
  rw [ENNReal.toReal_ofReal (mul_pos (div_pos C.A₁_pos C.A₀_pos) hx).le]
  have he : C.A₁ / C.A₀ * couplingThreshold C.A₀ C.p₀ (S.ref n) =
      couplingThreshold C.A₁ C.p₀ (S.ref n) := by
    rw [couplingThreshold, couplingThreshold, ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ _ C.A₀_pos.ne']
  rw [he]
  exact h (C.toParameterConstants γ hγ) le_rfl S n

/-- Uniformly over the tube settings and orders, the support bound for `‖B'(A)‖` is
below the analytic and real radii for small `γ` ([WL] `sec:localisation-expansion`,
`app:constants`). Use the same `O` as in the choice of step numbers. -/
theorem PreCouplingConstants.eventually_stepRadius_lt_moveRadius
    (C : PreCouplingConstants L) (O : OldTestsConstants) (P : LocalisationNumbers G r L)
    (K : MinimiserConstants G r L) (κ₁ : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (𝔇 : RunData S.cubeSystem G),
      S.IsRunData 𝔇 → ∀ n, 7 / 6 * (1 + 2 * L ^ 3 * unitConst r L) *
        𝔇.c.historyTests.stepRadius O n < P.moveRadius K κ₁ :=
  C.eventually_stepRadius_lt O _ (P.moveRadius_pos K κ₁)

open Cubes CubeGrid GaugeGroup CyclicArc

/-- **The expansion on the support of the test functions** ([WL]
`sec:localisation-expansion`, `lem:word-expansion`). Fix the numbers of the run before
taking `γ` small. At every fibre in the localisation setting the same field works for all
fluctuations in the domain of Core `thm:step-identity`. Their block fields lie in the
intersection of the two balls. Thus the word at the minimal configuration expands
whenever the insertions are analytic along the moved pairs. -/
theorem LocalisationNumbers.Holds.eventually_word_oldBackground_fibreStep_eq_sum
    {P : LocalisationNumbers G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} (hP : P.Holds hr hG)
    (C : PreCouplingConstants L) (O : OldTestsConstants) (K : MinimiserConstants G r L) (κ₁ : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (𝔇 : RunData S.cubeSystem G),
      S.IsRunData 𝔇 →
      ∀ {eMc n : ℕ} {ℓ : Label S.cubeSystem n} {hk : n < S.cubeSystem.k}
        (T : 𝔇.c.historyTests.StepIdentitySetting O K hr hG eMc ℓ hk)
        {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
        {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier},
        w ∈ T.regularSet σ.region Vout →
        let U := T.fibreStep σ w Vout
        ∀ {ε₁ : ℝ}, U.IsLocalisationSetting K hr hG eMc (P.data K eMc)
          (P.threshold K eMc) κ₁ ε₁ →
        ∃ F, U.IsLocalisationField (Real.exp κ₁) (P.fieldRadius κ₁) (P.moveRadius K κ₁)
            (P.fieldConst κ₁) F ∧
          ∀ A ∈ fluctDomain 𝔇.c.historyTests.cubeTest.hG T.g (𝔇.c.historyTests.stepRadius O n),
            ‖U.moveField A‖ < P.moveRadius K κ₁ ∧
            let g := S.cubeSystem.pi n hk.le
            let B := U.moveField A
            let V := U.oldBackground A
            let η := ((L : ℂ) ^ n)⁻¹
            ∀ [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
              {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
              {p : κ → List (Bond S.cubeSystem.size)} {x : κ → Site S.cubeSystem.size},
              (∀ c, IsPathFromTo (x c) (p c) (x c)) →
              ∀ {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (p c).length)}
                {𝔅 : Finset Q} (h : IsArcFamily ints 𝔅)
                {τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ},
                (∀ c, IsClassFunction (τ c)) →
                ∀ (a : ℂ) (ℐ : CovariantInsertionFamily ℂ p (fun c ↦ (π c).toGL) ints 𝔅)
                  {ρ : ℝ}, 1 < ρ → ℐ.AnalyticOnMovedPairs F a hG η U.background B ρ →
                  h.word τ (fun c b ↦ (π c (V.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
                      (ℐ.atPairs a hG V.toConfig) =
                    ∑ 𝔜 ∈ g.activeFamilies ints 𝔅 (fun b ↦ {g.cubeOf b.posCoord.2}) ℐ.nbhd,
                      h.expansionTerm g (fun b ↦ {g.cubeOf b.posCoord.2}) ℐ.nbhd τ
                        (F.moveTransport hG η U.background B π)
                        (ℐ.atMovedPairs F a hG η U.background B) 𝔜 := by
  filter_upwards [C.eventually_stepRadius_lt_moveRadius O P K κ₁]
    with γ hsmall hγ S 𝔇 h𝔇 eMc n ℓ hk T σ Vout w hw
  intro U ε₁ hU
  obtain ⟨F, hF⟩ := hP.exists_isLocalisationField hU
  have hε := hsmall hγ S 𝔇 h𝔇 n
  conv_lhs at hε => rw [← T.minimiserSetting.r_eq]
  refine ⟨F, hF, fun A hA ↦ ⟨T.norm_moveField_fibreStep_lt hw hε hA, ?_⟩⟩
  intro g B V η _ κ _ _ d π p x hp Q _ ints 𝔅 h τ hτ a ℐ ρ hρ hYa
  exact T.word_oldBackground_fibreStep_eq_sum π hp h hτ a ℐ hρ hw hF
    (lt_min (hε.trans_le (P.moveRadius_le_fieldRadius K κ₁)) hε) hA hYa

end CoreLean.WilsonLoop
