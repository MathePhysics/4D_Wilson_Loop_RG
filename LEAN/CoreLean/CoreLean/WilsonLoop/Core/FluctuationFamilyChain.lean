module

public import CoreLean.WilsonLoop.Core.LevelFamilyChain
public import CoreLean.WilsonLoop.Core.StepFunctionalAnalytic
public import CoreLean.WilsonLoop.Core.StepMomentDilation
public import CoreLean.WilsonLoop.Core.ZeroCouplingLimit

/-!
# The family of the fluctuation integral along the chain — `lem:infinite-volume`(ii)

The first family of the step `n + 1` is `𝐄^{(n+1)} = (𝖤 + 𝖤^d + 𝖹)/N_X` (Core `eq:step-family`).
Its part of order zero `𝐄_0 = (𝖤^d + 𝖹)/N_X` is treated in `Core/LevelOrderZeroFamily.lean`; this
file is about the other part, the family `𝐄_fl = 𝖤/N_X` of the fluctuation integral proper ([WL]
`eq:beta-split`), formed from the activities of the fluctuation integral.  Its total at the
minimal configurations is the logarithm of the fluctuation integral of the step
(`ZeroCouplingSetting.fluctFunctional`; Core `thm:fluctuation-integral`,
`eq:step-torus-identity`).

[WL] `lem:infinite-volume`(ii) says that the families of two tori of the chain `𝔗_∞` agree on the
domains which are small in the smaller torus, because the steps up to `n` are made on both tori with
the same couplings and the same coefficients `β_1, …, β_n`.  This is stated here for `𝐄_fl`, as
the last level of the common statement for the families of the levels
(`ZeroCouplingSetting.exists_regularTerms_level_chain`, `Core/LevelFamilyChain.lean`, proved there
by induction on the level).
The convergence of the moments of the step `n + 1`, given the coefficients of the earlier steps, is
derived from it; the recursion on the steps is in `Core/StepBeta.lean`.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_fluctFunctional_chain`:
  along the chain, `B ↦ log ∫ χ^{(n)} e^{Σ_Y 𝐕} dμ_C` is given by families of regular terms which
  agree on the small domains, when `β_1, …, β_n` are the limits of the moments of the earlier steps.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTermsChain_fluctFunctional`: hence these
  functions are a chain of functions given by regular terms (`RegularTermsChain`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_exists_abs_fluctMoment_sub_le`: hence the
  moments `β(𝐄^{(n+1)}_{fl,m})` converge, at the rate `C e^{-ℓ_𝕋/(16 M a_{n+1})}` (Core
  `eq:infinite-volume-coefficient`);
  `eventually_exists_tendsto_fluctMoment_of_tendsto_stepMoment`: the limit ([WL]
  `lem:infinite-volume`(iii) at the step `n + 1`).

## Implementation notes

* **One step.**  The coefficients are a sequence `β` of which the theorem assumes that `β_{i+1}` is
  the limit of the moments of the step `i + 1` for `i < n`, and not the coefficients `stepBeta` of
  the construction, so that the recursion on the steps does not enter.
* **The whole family.**  The families of the earlier steps in the potentials are the whole first
  families `𝐄^{(j)} = 𝐄^{(j)}_0 + 𝐄^{(j)}_fl`, and so are the moments of which `β_j` is the limit
  (`stepMoment`).
* **`𝐄_fl` alone.**  The source states regularity and agreement for the whole family `𝐄` (Core
  `thm:small-field-step`) and for `𝐄_0` (`lem:pair-terms`); for `𝐄_fl` they follow from
  `thm:fluctuation-integral`(ii), (iii) with `prop:activity-locality`, or for the difference
  `𝐄 - 𝐄_0`.

## References

* [WL] `lem:infinite-volume`(ii), (iii), `eq:beta-split`, `eq:beta-definition`.
* Core `thm:small-field-step`, `thm:fluctuation-integral`, `prop:activity-locality`,
  `prop:localised-action`, `def:reference-coefficient`, `lem:polarisation-covering`,
  `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices RetainedSmallField Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **Along the chain, the families of the fluctuation integral are regular, give the fluctuation
part of the step functional, and agree on the small domains** ([WL] `lem:infinite-volume`(ii) for
`𝐄_fl = 𝖤/N_X`; Core `thm:small-field-step`(i)–(iii)): for `L` odd and at least `49` and `𝔤` simple
there are good derived constants `P₀`, admissible numbers `A` of a pair setting for them and a rate
`κ` (`RegularFamilyNumbers`), such that in the regime there are constants `α₀, α₁, E₀ > 0`
(`RegularFamilyConstants`), `γ > 0` and `C > 0` for which the following holds.  Let `g` and `ϑ` be
couplings and thresholds of a small step (`IsStepRegime γ C`: `g_j, ϑ_j ≤ γ` and
`e^{-(ϑ_j/g_j)²/C} ≤ ϑ_j`, the conditions of Core `thm:small-field-step` on `g` and `ε^f`), and let
`β_{i+1}` be the limit of the moments of the first family of the step `i + 1` for `i < n`.  Then the
functions `B ↦ log ∫ χ^{(n)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` (`fluctFunctional`) are given by families
along the chain (`HasFamilyChain`): when the block size `L^e` is above the threshold of the numbers,
for every torus `𝕋_m` there are families of regular terms at the scale
`n + 1` on the tori `𝕋_m, 𝕋_{m+1}, …`, with these constants in the pair settings of the numbers,
which give the functions up to constants and agree on the small domains.

The potentials of the step contain the counterterms `β_j A(U)` of the earlier steps, `j ≤ n`.  They
are local with bounds uniform in the torus only when `β_j` removes the marginal part of `𝐄^{(j)}`:
Core `thm:small-field-step` asks that `β_j` be a coefficient of `𝐄^{(j)}` with a reference length
(`def:reference-coefficient`), and in infinite volume these are the limits of the moments ([WL]
`lem:infinite-volume`(i)).  Being the same numbers on all tori, they make the families agree.

In the source the constant is `0` modulo `2πi`, `exp Σ_X 𝖤(X)` being the fluctuation integral, and
`κ ≥ κ₃` is arbitrary; here the numbers and `κ` are chosen before the regime, as for the families of
order zero (`Core/LevelRegularFamily.lean`).

It is the last level of the second part of `exists_regularTerms_level_chain`, proved by
induction on the levels (`exists_regularTerms_regularLevelSets_step`). -/
theorem exists_regularTerms_fluctFunctional_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g β : ℕ → ℝ,
        IsStepRegime γ C ϑ g → ∀ n : ℕ,
          P.HasLimitCoefficients ϑ g β n →
            P.HasFamilyChain K α (Fin.last n) (P.fluctFunctional g β (stepCutoff ϑ) n) := by
  obtain ⟨K, hB⟩ := exists_regularTerms_level_chain (G := G) hL h49 hsimple
  exact ⟨K, hB.mono fun P ⟨α, _, γ, hγ, C, hC, hP⟩ ↦
    ⟨α, γ, hγ, C, hC, fun ϑ g β h n ↦ hP ϑ g β h n (Fin.last n)⟩⟩

/-- **Along the chain, the fluctuation parts of the step functional are given by regular terms**
([WL] `lem:infinite-volume`(ii)): for `L` odd and at least `49` and `𝔤` simple there are a sequence
of domains `R₀` with blocking factor `L` and good derived constants `P₀` such that in the regime
there are constants `α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa`, `γ > 0` and `C > 0` for which, for
couplings and thresholds of a small step and coefficients `β_1, …, β_n` which are the limits of the
moments of the earlier steps, the functions `fluctFunctional` of the step `n + 1` on
`𝕋_m, 𝕋_{m+1}, …` form a chain of functions given by regular terms (`RegularTermsChain`), for every
torus `𝕋_m` of the chain.  It is `exists_regularTerms_fluctFunctional_chain`
read in upstream's language (`RegularFamilyNumbers.eventually_exists_regularTermsChain`). -/
theorem exists_regularTermsChain_fluctFunctional [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ (R₀ : SeqDom) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L), R₀.L = L ∧ P₀.Good ∧
      ∀ᶠ P in regime G L,
        ∃ α₀ α₁ E₀ κ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          polarisationKappa ≤ κ ∧ ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
          ∀ ϑ g β : ℕ → ℝ, IsStepRegime γ C ϑ g → ∀ n : ℕ,
            P.HasLimitCoefficients ϑ g β n →
            ∀ m : ℕ,
              Nonempty (RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (n + 1)
                fun i ↦ P.fluctFunctional g β (stepCutoff ϑ) n (m + i)) := by
  obtain ⟨K, hB⟩ := exists_regularTerms_fluctFunctional_chain (G := G) hL h49 hsimple
  refine ⟨refSeqDom L hL K.A.three_le_L, K.P₀, rfl, K.isAdmissible.good, ?_⟩
  filter_upwards [hB, K.eventually_exists_regularTermsChain hL]
    with P ⟨α, γ, hγ, C, hC, hP⟩ hchain
  obtain ⟨α', hchain⟩ := hchain α
  exact ⟨α'.α₀, α'.α₁, α'.E₀, K.κ, α'.α₀_pos, α'.α₁_pos, α'.E₀_pos, K.le_κ, γ, hγ, C, hC,
    fun ϑ g β h n hβ ↦ hchain (hP ϑ g β h n hβ)⟩

/-- **The rate of the limit of the moments of the family of the fluctuation integral** (Core
`cor:infinite-volume-coefficient`, `eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`,
`M = L^e`; [WL] `lem:infinite-volume`(iii) at the step `n + 1`), when the coefficients of the
earlier steps are the limits of their moments: for a simple group, in the regime, there are `γ > 0`,
`C > 0` and `K ≥ 0` such that for couplings and thresholds of a small step (`IsStepRegime`), and for
every `n` and every sequence `β` with `β(𝐄^{(i+1)}_m) → β_{i+1}` for `i < n`, the moments
`β(𝐄^{(n+1)}_{fl,m})` converge to a number `f` along the chain, and differ from it by at most
`K e^{-cellNum (n + 1) / (16 M)}` on every torus `𝕋_m`.  It is the counterpart
of `exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`: the functions `fluctFunctional` form
chains of functions given by regular terms (`exists_regularTermsChain_fluctFunctional`), whose
coefficients converge at the rate of the chain
(`RegularTermsChain.eventually_exists_tendsto_polarisationBeta`). -/
theorem eventually_exists_abs_fluctMoment_sub_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ ϑ g β : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        P.HasLimitCoefficients ϑ g β n →
          ∃ f, Tendsto (P.fluctMoment ϑ g β n) atTop (𝓝 f) ∧
            ∀ m,
              |P.fluctMoment ϑ g β n m - f| ≤ K * P.chainRate n m (n + 1) := by
  refine eventually_regime_of_odd fun hL h49 ↦ ?_
  obtain ⟨R₀, P₀, hR₀, hP₀, hchain⟩ :=
    exists_regularTermsChain_fluctFunctional (G := G) hL h49 hsimple
  filter_upwards [hchain,
    RegularTermsChain.eventually_exists_tendsto_polarisationBeta hsimple hR₀ hP₀]
    with P ⟨α₀, α₁, E₀, κ, hα₀, hα₁, hE₀, hκ, γ, hγ, C, hC, hchain⟩ hcoeff
  obtain ⟨K, hK, hcoeff⟩ := hcoeff hα₀ hα₁ hE₀ hκ
  exact ⟨γ, hγ, C, hC, K, hK, fun ϑ g β h n hβ ↦
    hcoeff (f := P.fluctFunctional g β (stepCutoff ϑ) n) (hchain ϑ g β h n hβ)⟩

/-- **The moments of the family of the fluctuation integral of a step converge**, when the
coefficients of the earlier steps are the limits of their moments ([WL] `lem:infinite-volume`(iii)
at the step `n + 1`; Core `cor:infinite-volume-coefficient`): the limit of
`eventually_exists_abs_fluctMoment_sub_le`, without the rate. -/
theorem eventually_exists_tendsto_fluctMoment_of_tendsto_stepMoment [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g β : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        P.HasLimitCoefficients ϑ g β n →
          ∃ f, Tendsto (P.fluctMoment ϑ g β n) atTop (𝓝 f) := by
  filter_upwards [eventually_exists_abs_fluctMoment_sub_le hsimple] with P ⟨γ, hγ, C, hC, K, _, h⟩
  exact ⟨γ, hγ, C, hC, fun ϑ g β hs n hβ ↦ (h ϑ g β hs n hβ).imp fun _ hf ↦ hf.1⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
