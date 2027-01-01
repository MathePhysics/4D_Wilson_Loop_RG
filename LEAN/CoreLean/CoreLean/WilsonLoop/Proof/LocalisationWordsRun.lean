module

public import CoreLean.WilsonLoop.Proof.LocalisationRun
public import CoreLean.WilsonLoop.Proof.LocalisationSettingRun

/-!
# The expansion of the words at the steps of a run

[WL] `lem:word-expansion` writes the word of a family, at the configuration of integration of a step
from a term without large-field regions, as the sum of the terms `w(𝔅, 𝔜)`.
`LocalisationNumbers.Holds.eventually_word_oldBackground_fibreStep_eq_sum` states this for a step
which is assumed to be in the localisation setting, with the minimiser numbers chosen before `γ`.
This file states it for the steps which a run makes, with the numbers of the run, where the setting
is proved.

## Main definitions

* `HistoryTests.BoundaryChangeStep.HasWordExpansion`: for a field `F` of the localisation expansion
  and a fluctuation `A`, every word at the configuration of integration `U_n(A)` is the sum of its
  expansion terms, if its insertions are analytic along the moved pairs.

## Main statements

* `PreCouplingConstants.eventually_hasWordExpansion_stepData`: for small `γ`, every field of the
  localisation expansion with the radii of the numbers `LP` expands the words, at every fibre of a
  step of the run and for every fluctuation of the domain of integration.
* `PreCouplingConstants.eventually_word_oldBackground_stepData`: if the term of origin is without
  large-field regions, there is such a field.

## Implementation notes

The expansion is stated for every field `F` with the given radii, so that it applies to the field of
`PreCouplingConstants.exists_eventually_mapsToProductionNbhds_stepData`, whose moved pairs lie in
the production neighbourhoods.

The regions `Ω_{n+1}`, `𝖱_{n+1}`, `Λ_{n+1}` of the step are arbitrary, as in [WL]
`sec:localisation-expansion`. At the order `0` the field for a region `Ω₁ ≠ 𝕋` has the constant
`C_𝐇` at least `2e^{κ₁}` (`StepIdentitySetting.exists_isLocalisationField_fibreStep_zero`), which is
asked of the numbers `LP` there.

## References

* [WL] `sec:localisation-expansion`, `lem:word-expansion`, `prop:step-identity`, `app:constants`.
* Core `thm:step-identity`, `lem:step-term`, `prop:action-fluctuation`.
-/

public section

open Finset Filter

open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup CyclicArc

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The expansion of the words at a step -/

/-- **The words expand at the configuration of integration of the step** ([WL]
`lem:word-expansion`), for a field `F` of the localisation expansion (in [WL] `𝐇`) and a fluctuation
`A`: for closed loops with unitary representations, a family `𝔅` of arcs, class functions `τ` and
covariant insertions which are analytic along the moved pairs of `F` at `B'(A)` on a polydisc of
radius `ρ > 1`, the word at the configuration `U_n(A)` and its pairs is `Σ_𝔜 w(𝔅, 𝔜)`, over the
active families `𝔜` of `𝔅`.  The analyticity of the insertions is assumed here (expected from
[WL] `def:dressed-loop`(iii) and `eq:expansion-condition`). -/
@[expose]
def HistoryTests.BoundaryChangeStep.HasWordExpansion.{u, v} {C : CubeSystem} {H : HistoryTests C G}
    {n e R : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    (S : H.BoundaryChangeStep e R σ)
    (F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx)
    (A : S.unitBonds → LieSpace S.P.hG) : Prop :=
  ∀ [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type u} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {p : κ → List (Bond C.size)} {x : κ → Site C.size}, (∀ c, IsPathFromTo (x c) (p c) (x c)) →
    ∀ {Q : Type v} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (p c).length)}
      {𝔅 : Finset Q} (h : IsArcFamily ints 𝔅) {τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ},
      (∀ c, IsClassFunction (τ c)) →
      ∀ (a : ℂ) (ℐ : CovariantInsertionFamily ℂ p (fun c ↦ (π c).toGL) ints 𝔅) {ρ : ℝ}, 1 < ρ →
        ℐ.AnalyticOnMovedPairs F a S.P.hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) ρ →
        h.word τ (fun c b ↦ (π c ((S.oldBackground A).val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
            (ℐ.atPairs a S.P.hG (S.oldBackground A).toConfig) =
          ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints 𝔅
              (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd,
            h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) ℐ.nbhd τ
              (F.moveTransport S.P.hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
              (ℐ.atMovedPairs F a S.P.hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A)) 𝔜

/-- **The words expand at the fibres of Core `thm:step-identity`** ([WL] `lem:word-expansion`), for
a field of the localisation expansion and a fluctuation of the domain of integration, if the bound
`(7/6)(1 + 2L³C_ul)(π/2)C₁₂ε_n` of `‖B'(A)‖` is below both radii of the field
(`StepIdentitySetting.word_oldBackground_fibreStep_eq_sum`). -/
theorem HistoryTests.StepIdentitySetting.hasWordExpansion_fibreStep.{u, v} {C : CubeSystem}
    {H : HistoryTests C G} {O : OldTestsConstants} {r : ℝ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {σ : ℓ.StepChoice hk}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hw : w ∈ T.regularSet σ.region Vout)
    {R ε εᵣ CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}
    (hF : (T.fibreStep σ w Vout).IsLocalisationField R ε εᵣ CH F)
    (hε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * H.stepRadius O n < min ε εᵣ)
    {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    (T.fibreStep σ w Vout).HasWordExpansion.{u, v} F A :=
  fun π _ _ hp _ _ _ _ h _ hτ a ℐ _ hρ hY ↦
    T.word_oldBackground_fibreStep_eq_sum π hp h hτ a ℐ hρ hw hF hε hA hY

/-! ### The expansion at the steps of a run -/

namespace PreCouplingConstants

/-- **The words expand at the step data of a run for small `γ`** ([WL] `lem:word-expansion`,
`prop:step-identity`, `app:constants`).  The localisation numbers `LP`, the numbers `K`, `M_c`, `O`
of the run and the rate `κ₁` are fixed before `γ`.  At every fibre of a step of the run at which the
block field lies in `𝒲`, every field `F` of the localisation expansion with the radii of `LP` and
every fluctuation `A` of the domain of integration satisfy `‖B'(A)‖ < εᵣ` and expand the words.
The term of origin and the regions of the step are arbitrary; that there is a field `F` is
`eventually_word_oldBackground_stepData`, for a term of origin without large-field regions. -/
theorem eventually_hasWordExpansion_stepData.{u, v} (C : PreCouplingConstants L)
    (O : OldTestsConstants) {r : ℝ} (LP : LocalisationNumbers G r L) (K : MinimiserConstants G r L)
    (eMc : ℕ) (κ₁ : ℝ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 →
      𝔇.HasPreCouplingNumbers K eMc O →
      ∀ {n : ℕ} {ϱ : Density S.cubeSystem G n} {hk : n < S.cubeSystem.k}
        {form : ∀ i, (ϱ.term i).ComponentForm} {σ : ϱ.StepData 𝔇.c hk}, σ ∈ 𝔇.stepData form hk →
      ∀ i (φ : (σ.componentForm i).Fields) {τ : (ϱ.term i).label.StepChoice hk}
        {w : ((ϱ.term i).label.stepCoordinateSets (σ.setting i).hLR τ.region).coarse → G.carrier}
        {Vout : (ϱ.term i).label.stepOutBonds τ.region → G.carrier},
        w ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).regularSet τ.region Vout →
      ∀ {R CH : ℝ} {F : LocalisationField G S.cubeSystem.size (S.cubeSystem.cellNum n)
          (S.cubeSystem.pi n hk.le).Idx},
        (((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreStep τ w Vout).IsLocalisationField R (LP.fieldRadius κ₁) (LP.moveRadius K κ₁)
            CH F →
      ∀ A ∈ fluctDomain 𝔇.c.historyTests.cubeTest.hG (σ.setting i).g
          (𝔇.c.historyTests.stepRadius O n),
        ‖(((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreStep τ w Vout).moveField A‖ < LP.moveRadius K κ₁ ∧
        (((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreStep τ w Vout).HasWordExpansion.{u, v} F A := by
  filter_upwards [C.eventually_stepRadius_lt_moveRadius O LP K κ₁]
    with γ h hγ S 𝔇 hR hnum n ϱ hk form σ hσ i φ τ w Vout hw R CH F hF A hA
  have hO : σ.O = O := (𝔇.isConstruction_of_mem_stepData hσ).1.trans hnum.O_eq
  have hε := h hγ S 𝔇 hR n
  conv_lhs at hε => rw [← hnum.r_eq, ← hO]
  rw [← hO] at hA
  let T := (σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i) φ
  exact ⟨T.norm_moveField_fibreStep_lt hw hε hA, T.hasWordExpansion_fibreStep hw hF
    (lt_min (hε.trans_le (LP.moveRadius_le_fieldRadius K κ₁)) hε) hA⟩

/-- **The expansion of the words at the steps of a run from a term without large-field regions**
([WL] `lem:word-expansion`, `sec:localisation-expansion`, `prop:step-identity`): this is
`LocalisationNumbers.Holds.eventually_word_oldBackground_fibreStep_eq_sum` at the step data of the
run, where its hypothesis on the setting holds.  Fix localisation numbers `LP` and a rate `κ₁ ≥ 1`
with the block size `M = L^m ≥ M_*(κ₁)`.  For small `γ`, at every fibre of a step of the run from a
term without large-field regions at which the block field lies in `𝒲`, one field `F` of the
localisation expansion expands the words for all fluctuations `A` of the domain of integration.

The regions of the step are arbitrary at the orders `n ≥ 1`.  At the order `0` either `Ω₁ = 𝕋`, or
the constant `C_𝐇` of `LP` is assumed at least `2e^{κ₁}`, which holds for the numbers
`LocalisationNumbers.forMatrices` (`two_mul_exp_le_forMatrices_fieldConst`). -/
theorem eventually_word_oldBackground_stepData.{u, v} (C : PreCouplingConstants L)
    (O : OldTestsConstants) {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {LP : LocalisationNumbers G r L} (hLP : LP.Holds hr hG) (K : MinimiserConstants G r L)
    (eMc : ℕ) {κ₁ : ℝ} (hκ₁ : 1 ≤ κ₁) (hD : (LP.data K eMc).IsBlockSize κ₁ (L ^ C.m)) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 →
      𝔇.HasPreCouplingNumbers K eMc O →
      ∀ {n : ℕ} {ϱ : Density S.cubeSystem G n} {hk : n < S.cubeSystem.k}
        {form : ∀ i, (ϱ.term i).ComponentForm} {σ : ϱ.StepData 𝔇.c hk}, σ ∈ 𝔇.stepData form hk →
      ∀ i, (ϱ.term i).label.NoLargeFields → ∀ (φ : (σ.componentForm i).Fields)
        {τ : (ϱ.term i).label.StepChoice hk},
        (n = 0 → (τ.region : Finset (S.cubeSystem.r (n + 1) hk).Idx) = univ ∨
          2 * Real.exp κ₁ ≤ LP.fieldConst κ₁) →
      ∀ {w : ((ϱ.term i).label.stepCoordinateSets (σ.setting i).hLR τ.region).coarse → G.carrier}
        {Vout : (ϱ.term i).label.stepOutBonds τ.region → G.carrier},
        w ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).regularSet τ.region Vout →
      ∃ F, (((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreStep τ w Vout).IsLocalisationField (Real.exp κ₁) (LP.fieldRadius κ₁)
            (LP.moveRadius K κ₁) (LP.fieldConst κ₁) F ∧
        ∀ A ∈ fluctDomain 𝔇.c.historyTests.cubeTest.hG (σ.setting i).g
            (𝔇.c.historyTests.stepRadius O n),
          ‖(((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
            φ).fibreStep τ w Vout).moveField A‖ < LP.moveRadius K κ₁ ∧
          (((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
            φ).fibreStep τ w Vout).HasWordExpansion.{u, v} F A := by
  filter_upwards [C.eventually_hasWordExpansion_stepData.{u, v} O LP K eMc κ₁,
    C.eventually_isLocalisationSetting_stepData (G := G) (LP.threshold_pos K eMc) hκ₁ hD]
    with γ h₁ h₂ hγ S 𝔇 hR hnum n ϱ hk form σ hσ i hi φ τ hτ w Vout hw
  obtain ⟨hO, -, hc⟩ := 𝔇.isConstruction_of_mem_stepData hσ
  let T := (σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i) φ
  suffices hF : ∃ F, (T.fibreStep τ w Vout).IsLocalisationField (Real.exp κ₁) (LP.fieldRadius κ₁)
      (LP.moveRadius K κ₁) (LP.fieldConst κ₁) F from
    hF.imp fun _ hF ↦ ⟨hF, h₁ hγ S 𝔇 hR hnum hσ i φ hw hF⟩
  by_cases hΩ : n = 0 → (τ.region : Finset (S.cubeSystem.r (n + 1) hk).Idx) = univ
  · exact hnum.forall_fibreStep (hr := hr) (hG := hG)
      (Q := fun _ S ↦ ∃ F, S.IsLocalisationField (Real.exp κ₁) (LP.fieldRadius κ₁)
        (LP.moveRadius K κ₁) (LP.fieldConst κ₁) F)
      (fun _ _ _ _ _ hS ↦ hLP.exists_isLocalisationField hS) hO T hw (h₂ hγ S 𝔇 hR hc i hi φ hΩ hw)
  · obtain ⟨rfl, hne⟩ := Classical.not_imp.1 hΩ
    exact T.exists_isLocalisationField_fibreStep_zero hi hw hκ₁
      ((LP.moveRadius_pos K κ₁).trans_le (LP.moveRadius_le_fieldRadius K κ₁))
      ((hτ rfl).resolve_left hne)

end PreCouplingConstants

end CoreLean.WilsonLoop
