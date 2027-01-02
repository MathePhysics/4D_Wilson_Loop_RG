module

public import CoreLean.WilsonLoop.Proof.HistoryFluctBound
public import CoreLean.WilsonLoop.Proof.HistoryFlowData
import CoreLean.WilsonLoop.Proof.FluctDifferenceFamily
import CoreLean.WilsonLoop.Proof.FluctStepChoice
import CoreLean.WilsonLoop.Proof.LevelKernelBound

/-!
# Exponential decay of the fluctuation kernel

## Main statements

* `eventually_exists_regularTerms_fluct_small` gives regular terms of size `C₇ C ϑ n`
  for the logarithm of the fluctuation integral on every torus of the chain.
* `eventually_exists_fluctKernelBound` gives exponential decay of the mixed kernel
  with a prefactor proportional to the threshold.
* `eventually_hasHistoryFluctBound_of_isSimple` bounds the finite fluctuation moments
  on histories. `eventually_exists_flowData_of_isCollectedCoeff` uses this bound to
  construct flow data given the one-loop window and a collected coefficient.

## Implementation notes

The induction needs the whole families at the lower levels. At the last level
we use the same step to obtain both total identities and the small local difference.
This gives a presentation near zero on each torus separately. The polarisation
estimate only uses that germ, so no comparison of these presentations on covers
is needed.

## References

* [WL] `eq:polarisation-coefficient`, `eq:beta-split`, `lem:zero-coupling-family`,
  `lem:infinite-volume`, `prop:coefficients`, `thm:coupling-flow`.
* Core `thm:fluctuation-integral`(iii), `thm:small-field-step`, `eq:step-family`,
  `prop:polarisation`(i).
-/

public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open RetainedSmallField ConstructionConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The fluctuation part of [WL] `eq:beta-split` on every torus, up to an additive
constant near zero. The radii and the step regime are uniform in the level.
The bound retains the threshold factor from Core `thm:fluctuation-integral`(iii).
The limit coefficients of earlier steps are assumed as in [WL] `lem:infinite-volume`. -/
theorem eventually_exists_regularTerms_fluct_small [ConnectedSpace G.carrier]
    (hL : Odd L) (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ P : ZeroCouplingSetting G L in regime G L,
      ∃ (hM : K.A.blockThreshold ≤ L ^ P.e) (α : RegularFamilyConstants)
        (γ C : ℝ), 0 < γ ∧ 0 < C ∧ ∀ ϑ g β : ℕ → ℝ, IsStepRegime γ C ϑ g →
        ∀ n m : ℕ, P.HasLimitCoefficients ϑ g β n →
        ∃ T : RegularTerms (P.levelPairSetting K.A hM n m n le_rfl) (n + 1)
          α.α₀ α.α₁ (PolymerGrid.C7 * (C * ϑ n)) K.κ,
          ∃ z, IsFamilyOf (j := Fin.last n) (P.fluctFunctional g β (stepCutoff ϑ) n m) T.E z := by
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  obtain ⟨𝔰, _, H⟩ := exists_fluct_steps hL h49 hsimple le_rfl
  obtain ⟨c, hc, hold⟩ := exists_isOldFamilyChain.{0} hL (by omega : 28 ≤ L) 𝔰.K
  refine ⟨𝔰.K, ?_⟩
  filter_upwards [H c hc, eventually_exists_stepData_one 𝔰.stepDataExist,
    eventually_exists_stepData_of_mem_chainRegularLevel 𝔰.stepDataExist 𝔰.one_le_B₃,
    eventually_hasStepFamilyChainOver_of_hasLevelSteps.{0} hL h49 𝔰,
    eventually_exists_fluct_triple hL h49 𝔰,
    eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel hL 𝔰.K.isAdmissible]
    with P ⟨hM, α, cloc, γ, C, hα, hcloc, hγ, hC, H⟩ hD₀ ⟨c₁, hc₁, hD⟩ hstep htriple hpair
  -- Use one radius for the induction and the two identities. Pair membership can
  -- be checked at its own radius, since covariance only needs a neighbourhood.
  obtain ⟨ρ₁, hρ₁, htriple⟩ := htriple hM α
  obtain ⟨ρ₂, hρ₂, hstep⟩ := hstep hM α
  obtain ⟨ρ₀, hρ₀, hpair⟩ := hpair hM _ α.α₀_pos
  have hB₃ : 0 < 𝔰.B₃ := zero_lt_one.trans_le 𝔰.one_le_B₃
  let ρ := min (min ρ₁ ρ₂) (min c₁ (cloc / 𝔰.B₃) / 2)
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (half_pos (lt_min hc₁ (div_pos hcloc hB₃)))
  have h2ρ : 2 * ρ ≤ min c₁ (cloc / 𝔰.B₃) :=
    (le_div_iff₀' zero_lt_two).mp (min_le_right _ _)
  have hdata (n : ℕ) (j : Fin (n + 1)) : P.HasLevelData 𝔰 cloc ρ j := by
    refine ⟨fun m ↦ (hD₀ n m j j.is_le).imp fun _ h ↦ h.2, fun m U hU ↦ ?_⟩
    obtain ⟨D, _, hDε, hDU⟩ :=
      hD ρ (2 * ρ) hρ.le le_rfl (h2ρ.trans (min_le_left _ _)) n m j j.is_le U hU
    refine ⟨D, ?_, hDU⟩
    rw [hDε, ← le_div_iff₀' hB₃]
    exact h2ρ.trans (min_le_right _ _)
  have hρle : ρ ≤ min ρ₁ ρ₂ := min_le_left _ _
  obtain ⟨ε₁, hε₁, htriple⟩ := htriple ρ hρ (le_min_iff.mp hρle).1
  obtain ⟨ε₂, hε₂, hstep⟩ := hstep ρ hρ (le_min_iff.mp hρle).2
  let γ' := min γ (min ε₁ ε₂)
  have hγ' : γ' ≤ γ := min_le_left _ _
  have hε : γ' ≤ min ε₁ ε₂ := min_le_right _ _
  refine ⟨hM, α, γ', C, lt_min hγ (lt_min hε₁ hε₂), hC, ?_⟩
  intro ϑ g β hg n m hβ
  -- The old terms only need the whole families. Use the constant family over Unit.
  have hchain (j : Fin (n + 1)) : P.HasStepFamilyChainOver 𝔰.K α (fun _ : Unit ↦ g) (fun _ ↦ β)
      (stepCutoff ϑ) j (P.regularLevelSets ρ j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      obtain ⟨𝔫, 𝒱, hεf, hrM, hX⟩ := H j.is_le (hg.ϑ_pos j) ((hg.ϑ_le j).trans hγ')
      exact hstep (hX.mono hγ').hasLevelSteps hεf hrM (le_min_iff.mp hε).2 hcloc (hdata n j)
        (fun _ ↦ hg) (fun _ ↦ hβ.mono j.is_le) continuous_const (fun _ _ _ ↦ continuous_const)
        (hold P α hα ih hM)
  -- At the last level retain the small local bound from the very same step.
  obtain ⟨𝔫, 𝒱, hεf, hrM, hX⟩ := H (j := n) le_rfl (hg.ϑ_pos n) ((hg.ϑ_le n).trans hγ')
  obtain ⟨U, hU, _⟩ := hold P α hα (j := Fin.last n) (fun i _ ↦ hchain i) hM m
  obtain ⟨T, Z, F, z, z₀, hf, ht, hz⟩ := htriple (j := Fin.last n) (hX.mono hγ')
    hεf hrM (le_min_iff.mp hε).1 hcloc (hdata n _) hg hβ m (U ()) (hU ())
  obtain ⟨R, _, w, hw⟩ := exists_isFamilyOf_fluct_difference P 𝔰.K.isAdmissible
    α.α₀_pos α.α₁_pos hM (Fin.last n) hρ hρ₀
    (fun U hU X _ ↦ hpair n m n le_rfl U hU α.α₁ α.α₁_pos X) T Z F hf ht hz
  exact ⟨R, w, hw⟩

/-- For [WL] `prop:coefficients`(i), the mixed entry of the fluctuation kernel
satisfies Core `prop:polarisation`(i) with prefactor `A * ϑ k`. The constants are
chosen before the threshold sequence, the couplings and the step. -/
theorem eventually_exists_fluctKernelBound [NeZero L] [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in wlRegime G L, ∃ A δ γs Cs : ℝ, 0 < A ∧ 0 < δ ∧ 0 < γs ∧ 0 < Cs ∧
      P.HasFluctKernelBound A δ γs Cs := by
  apply Eventually.filter_mono (wlRegime_le_regime G L)
  refine eventually_regime_of_odd fun hL h49 ↦ ?_
  obtain ⟨K, hK⟩ := eventually_exists_regularTerms_fluct_small (G := G) hL h49 hsimple
  filter_upwards [hK] with P ⟨hM, α, γ, C, hγ, hC, hterms⟩
  obtain ⟨A, δ, hA, hδ, hbound⟩ := exists_linear_kernel_bound_level hsimple hL K P hM α
  have hC₇ := PolymerGrid.C7_pos
  refine ⟨A * (PolymerGrid.C7 * C), δ, γ, C, by positivity, hδ, hγ, hC, ?_⟩
  intro ϑ g β hg k hβ
  refine .of_forall fun m ↦ ?_
  obtain ⟨T, z, hz⟩ := hterms ϑ g β hg k m hβ
  have hE := mul_pos hC₇ (mul_pos hC (hg.ϑ_pos k))
  rw [mul_assoc A, mul_assoc PolymerGrid.C7]
  exact hbound hE (j := Fin.last k) T hz 0 1

variable [NeZero L]

/-- The fluctuation moment estimate of [WL] `prop:coefficients`(i) holds on every
history, eventually along its tori. The constant is chosen before the coupling. -/
theorem eventually_hasHistoryFluctBound_of_isSimple [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in wlRegime G L, ∀ C : PreCouplingConstants L, 1 / 2 < C.p₀ →
      ∃ B : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ hγ : C.IsSmallCoupling γ,
        P.HasHistoryFluctBound (C.toParameterConstants γ hγ) B :=
  eventually_hasHistoryFluctBound hsimple (eventually_exists_fluctKernelBound hsimple)

/-- Flow data for [WL] `thm:coupling-flow` with the first coefficient of `eq:beta-definition`
and a prescribed collected coefficient.
We assume the window of `thm:one-loop-window` at the prescribed constants and the
properties of the collected coefficient in `IsCollectedCoeff` (expected from
`prop:coefficients`). The finite fluctuation bound follows from the first family. -/
theorem eventually_exists_flowData_of_isCollectedCoeff [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in wlRegime G L, ∀ (T : TermConstants) (C : PreCouplingConstants L),
      C.toConstructionExponents.IsStageZero →
      C.A = 2 * G.oneLoopCoefficient * Real.log L → 0 < C.δ →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        C.A * ((n : ℝ) - m)| ≤ C.CW) →
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (PC : ParameterConstants L),
        PC = C.toParameterConstants γ hγ →
        ∀ βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ, PC.IsCollectedCoeff T βc →
        ∃ F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P),
          F.toConstructionConstants = PC.toConstructionConstants ∧
          ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (K : ℕ),
            F.β K g = PC.flowCoeff P βc (tube hg hle) K := by
  filter_upwards [eventually_hasHistoryFluctBound_of_isSimple hsimple,
    eventually_exists_flowData_of_fluctMoment_bound hsimple] with P hh hf
  intro T C hC hA hδ hwindow
  have hp₀ : 1 / 2 < C.p₀ :=
    lt_trans (by norm_num : (1 : ℝ) / 2 < 37 / 2) hC.thirtySeven_div_two_lt_p₀
  obtain ⟨B, hB⟩ := hh C hp₀
  filter_upwards [hB, hf T C hC hA hδ hwindow B] with γ hb hflow
  intro hγ PC hPC βc hβc
  subst PC
  exact hflow hγ _ rfl βc hβc (hb hγ)

end CoreLean.WilsonLoop.ZeroCouplingSetting
