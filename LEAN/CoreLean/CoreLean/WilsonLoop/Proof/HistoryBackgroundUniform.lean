module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul
public import CoreLean.WilsonLoop.Proof.CascadeSmallness
public import CoreLean.WilsonLoop.Proof.RunBackgroundPair

/-!
# The backgrounds of a run: all layers small and critical on `W⁺`, at one coupling

[WL] `prop:large-field-weight` bounds the regular parts and the `𝐑`-part of a term of the
density by Core `eq:theorem-two`, which asks of the background `U_n` of the term
(Core `def:density`(i)) that its plaquettes be small in all the layers of the label and that it
be critical in `𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)` (Core `thm:minimiser`).  Both hold along the runs of
[WL] `thm:densities` for all small couplings, with one bound on `γ`:

* the bounds `K_b ε̄_j` of `prop:history-regular`(ii) of the backgrounds in the layers `j`
  (`ChainRunSetting.TermField.layerPlaquettesLE`) are at most any given `ε > 0` at every
  reference index `j` of every tube setting, as `ε̄_j` is a threshold of the reference coupling
  `ĝ_j` (`PreCouplingConstants.eventually_cascadeBackgroundThreshold_ref`);
* the regularity constant `δ̄_n` of the data (`prop:history-regular`(i)) is at most `a^v_1`
  at every order, including the last step `n = k`, so that the background is critical
  (`ChainRunSetting.TermField.isCritical_background`).

The two thresholds are distinct: `ε̄_j = (log ĝ_j⁻²) δ̄_j` carries one more power of the
logarithm than `δ̄_j` (`AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold`).

## Main statements

* `CoreTerm.restrict_backgroundField`: the background on the torus restricts to `U_n` on `W⁺`.
* `ChainRunSetting.TermField.isCritical_background`: the background of a field of the support of
  a term of the run is critical on `W⁺` if `δ̄_n ≤ a^v_1`.
* `ChainRunSetting.TermField.layerPlaquettesLE_of_le`: the plaquettes of the background in the
  layers are bounded by every bound of `K_b ε̄_j`.
* `PreCouplingConstants.exists_layerPlaquettesLE_and_isCritical_background`: for every `ε > 0`
  and all small `γ`, `K_b ε̄_j ≤ ε` at every tube setting and every `j`, and at every field of
  the support of a term of every chain run, the background has the layer tests at `ε`, `W⁺` has
  the collar of `def:support`, and the background is critical on `W⁺`.
* `PreCouplingConstants.eventually_isCritical_background_univ`: the same criticality on the
  whole torus for the terms without large-field regions, where `Ω_n = 𝕋`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `thm:densities`,
  `eq:space-of-step`, `lem:background-gauge`, `prop:large-field-weight` (the upper bound).
* Core, `def:density`(i), `thm:minimiser`, `prop:history-regular`, `lem:cascade-factor`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The background on the torus restricts to `U_n` on `W⁺`** (Core `def:density`(i)): it is
`U_n` on `W⁺`, continued by the datum `V₀` of the layer `0` (`CoreTerm.backgroundField_eq`). -/
@[simp]
theorem CoreTerm.restrict_backgroundField {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n)
    (x : t.Field) :
    SupportField.restrict t.label.supportPlus (t.backgroundField x) = t.background x := by
  rw [t.backgroundField_eq, SupportField.restrict_extend]

variable [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.ChainRunSetting.TermField

variable {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}
  (z : Z.TermField)

/-- **The background of a field of the support of a term of the run is critical on `W⁺`**
(Core `def:density`(i), `thm:minimiser`(ii), `prop:history-regular`(i), as in
`prop:chain-membership`(i)), in `𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)` for the data `V` of the term, if
`δ̄_n ≤ a^v_1` (`CoreTerm.HasAxialBackground.isCritical_background`).  At the orders `n < k` the
hypothesis follows from the numbers of the step (`δ_le_a₁v`); at `n = k` from a small coupling
(`PreCouplingConstants.exists_layerPlaquettesLE_and_isCritical_background`). -/
theorem isCritical_background (hδ : Z.runData.δ z.n ≤ Z.runData.c.a₁v) :
    IsCritical Z.runData.c.hr z.term.label.toDomainSeq z.term.label.supportPlus
      Z.runData.c.hG Z.runData.c.a₀v (z.term.data z.y) (z.term.background z.y) :=
  z.hasAxialBackground.isCritical_background Z.isMinimalOrbit z.one_le hδ z.dataRegular
    z.mem_history.1 z.mem_history.2

/-- **The plaquettes of the background in the layers, against any bound of `K_b ε̄_j`** (Core
`prop:history-regular`(ii), `eq:layer-plaquettes-all`; `layerPlaquettesLE`): if
`K_b ε̄_j ≤ β_j` for `j ≤ n`, with `K_b` formed with `B₃` of `P`, then `A_j(U_n) ≤ β_j` for
`j ≤ n`. -/
theorem layerPlaquettesLE_of_le {β : ℕ → ℝ}
    (h : ∀ j ≤ z.n, Hc.Kb P.K.B₃ *
      PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref j ≤ β j) :
    z.term.label.LayerPlaquettesLE (z.term.backgroundField z.y) β :=
  z.layerPlaquettesLE.mono fun j hj ↦ Z.hasPreCouplingNumbers.B₃_eq ▸ h j hj

end ParameterConstants.ChainRunSetting.TermField

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
  (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)

/-- **All layers of the backgrounds small and the backgrounds critical, at one coupling** ([WL]
`prop:large-field-weight`, the upper bound, which applies Core `eq:theorem-two` to the background
of each term of `thm:densities`; Core `prop:history-regular`, `thm:minimiser`,
`lem:cascade-factor`): for the constants `C` of the construction chosen before `γ`, the setting
`P`, the block size `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and `Hc` of
`prop:history-regular`(ii), and every `ε > 0`, for all small `γ`

* `K_b ε̄_j ≤ ε` at every reference index `j` of every tube setting of the constants at `γ`,
  with `K_b = 3 B₃ + 5 C₃₄ + 5` for `B₃` of `P`;
* on every chain run of the construction with these numbers, at every field of the support of a
  term of `ϱ^h_n`, `1 ≤ n ≤ k` (the last step included), the background `U_n` satisfies
  `A_j(U_n) ≤ ε` in every layer `j ≤ n`, `W⁺` has the collar of `def:support`, and `U_n` is
  critical in `𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)` for the data `V` of the term.

The first clause concerns every tube setting, not only those of a run, for the histories of
`prop:large-field-weight` which are not fields of a run.  The thresholds are
`K_b ε̄_j ≤ ε` (`eventually_cascadeBackgroundThreshold_ref`) and `δ̄_j ≤ a^v_1`
(`eventually_cascadeThreshold_ref`), which gives the criticality also at `n = k`, where the
numbers of the step do not bound `δ̄_n`. -/
theorem exists_layerPlaquettesLE_and_isCritical_background {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ),
      (∀ S : (C.toParameterConstants γ hγ).TubeSetting, ∀ j,
        Hc.Kb P.K.B₃ *
          (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
            S.ref j ≤ ε) ∧
      ∀ (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
        z.term.label.LayerPlaquettesLE (z.term.backgroundField z.y) (fun _ ↦ ε) ∧
        z.term.label.toDomainSeq.HasCollar z.term.label.supportPlus ∧
        IsCritical Z.runData.c.hr z.term.label.toDomainSeq z.term.label.supportPlus
          Z.runData.c.hG Z.runData.c.a₀v (z.term.data z.y)
          (SupportField.restrict z.term.label.supportPlus (z.term.backgroundField z.y)) := by
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref
      (eventually_const_mul_le_nhds_zero (Hc.Kb P.K.B₃) hε),
    C.eventually_cascadeThreshold_ref (eventually_le_nhds P.K.a₁v_pos)] with γ hε' hδ hγ
  refine ⟨hε' hγ, fun Z z ↦ ⟨z.layerPlaquettesLE_of_le fun j _ ↦ hε' hγ Z.setting j,
    z.term.label.hasCollar_supportPlus, ?_⟩⟩
  rw [z.term.restrict_backgroundField z.y]
  refine z.isCritical_background ?_
  rw [Z.isRunData.δ_eq, Z.a₁v_eq]
  exact hδ hγ Z.setting z.n

/-- **The backgrounds without large-field regions are critical on the whole torus** (the case of
`exists_layerPlaquettesLE_and_isCritical_background` used by [WL] `sec:carried-complex`(b) and
`lem:background-gauge`): for all small `γ`, on every chain run of the construction, at every field
of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, without large-field regions, the domain `Ω_n`
of the sequence of the label is the torus and the background is critical in
`𝔘_𝕋(a^v_0) ∩ 𝔙_𝕋(V)`.  Then `W⁺ = 𝕋` (`Label.NoLargeFields.supportPlus_eq_univ`). -/
theorem eventually_isCritical_background_univ :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
      z.term.label.NoLargeFields →
        z.term.label.toDomainSeq.Ω z.n = univ ∧
        IsCritical Z.runData.c.hr z.term.label.toDomainSeq univ Z.runData.c.hG Z.runData.c.a₀v
          (z.term.data z.y) (SupportField.restrict univ (z.term.backgroundField z.y)) := by
  filter_upwards [C.exists_layerPlaquettesLE_and_isCritical_background P eMc O Hc one_pos]
    with γ h hγ Z z hZ
  have hc := ((h hγ).2 Z z).2.2
  rw [hZ.supportPlus_eq_univ] at hc
  exact ⟨hZ.Ω_eq_univ le_rfl, hc⟩

end PreCouplingConstants

end WilsonLoop

end CoreLean
