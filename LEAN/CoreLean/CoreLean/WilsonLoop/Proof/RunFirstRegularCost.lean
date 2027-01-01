module

public import CoreLean.WilsonLoop.Proof.HistoryBackgroundUniform
public import CoreLean.WilsonLoop.Proof.HistoryDiagonalCost

/-!
# The first family of regular terms along the runs, with the constant of `eq:theorem-two`

The upper bound of [WL] `prop:large-field-weight` (before `eq:term-majorant`) sums Core
`eq:theorem-two` over the scales, for the cut-off functions `φ_j` of the term.  The part of `φ_j`
outside `(Λ_j^{∼-1})^∼` is paid by the cells which the diagonal terms do not count, provided that
`|β_j| 6 (√N L² ε)² ≤ E` for a bound `ε` of the plaquettes of the background in the layers
(`DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_layer_budget`).  Here this
condition is met along the runs: for a lower bound `E₀ > 0` of the constants `E` and a bound `b`
of the coefficients `β_j`, one `ε` serves all `E ≥ E₀`, and the plaquettes are at most `ε` for all
small couplings `γ`.  The threshold of `γ` depends on `E₀` and `b`, and not on `E`, the exponent,
the torus, the order, the term or the field.

## Main statements

* `eventually_collarCost_le`: the two conditions on `ε`, for all small `ε > 0`.
* `DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_abs_le`: the bound of the first
  family for every label, action and gauge field, from the conditions on `ε`, `b` and `E₀`.
* `PreCouplingConstants.eventually_norm_firstRegularPart_le_of_layerPlaquettesLE`: for all small
  `γ`, the same on every tube setting for the gauge fields with the bounds `K_b ε̄_j` of Core
  `prop:history-regular`(ii), without a chain run.
* `PreCouplingConstants.eventually_norm_firstRegularPart_le`: for all small `γ`, the bound at the
  background of every field of the support of a term of every chain run.

## Implementation notes

`E₀` is a lower bound of the constants `E` in this file, not the number `E₀` of Core
`def:regular-terms`.  It has to be positive: for `E = 0` the action of `φ_j` outside
`(Λ_j^{∼-1})^∼` is not paid.

## References

* [WL] `eq:regular-part`, `eq:balaban-theorem-two`, `prop:large-field-weight`, `eq:term-majorant`.
* Core `eq:theorem-two`, `def:density`, `prop:history-regular`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

/-- **The cut-off correction is below a positive constant for all small plaquettes** ([WL]
`prop:large-field-weight`, the upper bound): for `E₀ > 0` and every `b`, all small `ε > 0` satisfy
`√N L² ε ≤ 1/2` and `b · 6 (√N L² ε)² ≤ E₀`, the conditions of
`DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_abs_le`. -/
theorem eventually_collarCost_le (N L : ℕ) (b : ℝ) {E₀ : ℝ} (hE₀ : 0 < E₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.sqrt N * ((L : ℝ) ^ 2 * ε) ≤ 1 / 2 ∧
      b * (6 * (Real.sqrt N * ((L : ℝ) ^ 2 * ε)) ^ 2) ≤ E₀ := by
  have ht : Tendsto (fun ε : ℝ ↦ Real.sqrt N * ((L : ℝ) ^ 2 * ε)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hq : Tendsto (fun t : ℝ ↦ b * (6 * t ^ 2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact nhdsWithin_le_nhds <|
    (ht.eventually_le_const one_half_pos).and ((hq.comp ht).eventually_le_const hE₀)

/-- **The first family of regular terms with the constant of Core `eq:theorem-two`, for bounded
coefficients** ([WL] `prop:large-field-weight`, the upper bound before `eq:term-majorant`): if
`|β_j| ≤ b` for `1 ≤ j ≤ n`, the plaquettes of `U` in the layers of the nested label are at most
`ε`, and `√N L² ε ≤ 1/2`, `b · 6 (√N L² ε)² ≤ E₀`, then for every `E ≥ E₀`
`|first family| ≤ E (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`.  The conditions on `ε` do not contain `E`,
so that `ε` can be chosen before it (`eventually_collarCost_le`). -/
theorem DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_abs_le
    {N n : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N}
    {ℓ : Label C n} {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {a : ℂ}
    {hG : G.LieInput} {U : GField G C.size} {E₀ E b β ε : ℝ}
    (hv : D.HasRegularValues ℓ a hG E β U.toConfig) (hn : ℓ.IsNested)
    (hφ : ℓ.AreCutoffs T.cutoff) (hβ : 0 < β) (hE₀ : 0 ≤ E₀) (hE : E₀ ≤ E)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    (hb : b * (6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2) ≤ E₀)
    (hD : ∀ j, 1 ≤ j → j ≤ n → |D.β j| ≤ b) (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε) :
    ‖T.firstRegularPart D ℓ a hG U.toConfig‖ ≤
      E * (1 / (1 - (C.L : ℝ) ^ (-β))) *
        ∑ j : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k j) univ : ℝ) :=
  hv.norm_firstRegularPart_le_of_layer_budget hn hφ (hE₀.trans hE) hβ hsmall hU fun j hj₁ hj ↦
    (mul_le_mul_of_nonneg_right (hD j hj₁ hj) (by positivity)).trans (hb.trans hE)

namespace PreCouplingConstants

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
  (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)

/-- **The first family of regular terms on every tube setting, at one coupling** ([WL]
`prop:large-field-weight`, the upper bound before `eq:term-majorant`; Core `eq:theorem-two`,
`prop:history-regular`(ii)): for `E₀ > 0` and every `b`, for all small `γ`, on every tube setting
of the constants at `γ`, let `U` be a gauge field whose plaquettes in the layers of a nested label
of an order `n` are at most `K_b ε̄_j`.  Then for all shared data `D` with `|β_j| ≤ b` for
`1 ≤ j ≤ n`, all `E ≥ E₀` and `β' > 0` with the bounds of Core `eq:theorem-two` at `U`,
`|first family| ≤ E (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`.  The field `U` need not come from a chain
run; for those that do see `eventually_norm_firstRegularPart_le`. -/
theorem eventually_norm_firstRegularPart_le_of_layerPlaquettesLE {E₀ : ℝ} (b : ℝ)
    (hE₀ : 0 < E₀) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) {n : ℕ} {ℓ : Label S.cubeSystem n}
      {Q : Type*} {T : TermAction N S.cubeSystem Q} {D : DensityCouplings N S.cubeSystem}
      {a : ℂ} {hG : G.LieInput} {U : GField G S.cubeSystem.size} {E β : ℝ},
      E₀ ≤ E → 0 < β → ℓ.IsNested → ℓ.AreCutoffs T.cutoff →
      (∀ j, 1 ≤ j → j ≤ n → |D.β j| ≤ b) →
      ℓ.LayerPlaquettesLE U (fun j ↦ Hc.Kb P.K.B₃ *
        (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
          S.ref j) →
      D.HasRegularValues ℓ a hG E β U.toConfig →
      ‖T.firstRegularPart D ℓ a hG U.toConfig‖ ≤
        E * (1 / (1 - (L : ℝ) ^ (-β))) *
          ∑ i : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k i) univ : ℝ) := by
  obtain ⟨ε, ⟨hsmall, hb⟩, hε⟩ :=
    ((eventually_collarCost_le N L b hE₀).and self_mem_nhdsWithin).exists
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref
    (eventually_const_mul_le_nhds_zero (Hc.Kb P.K.B₃) hε)]
    with γ hγε hγ S n ℓ Q T D a hG U E β hE hβ hn hφ hD hU hv
  exact hv.norm_firstRegularPart_le_of_abs_le hn hφ hβ hE₀.le hE hsmall hb hD
    (hU.mono fun j _ ↦ hγε hγ S j)

/-- **The first family of regular terms at the backgrounds of the runs, at one coupling** ([WL]
`prop:large-field-weight`, the upper bound before `eq:term-majorant`; `eq:regular-part`,
`eq:balaban-theorem-two`): for `E₀ > 0` and every `b`, for all small `γ`, on every chain run of the
construction with the numbers `P`, `M_c = L^{eMc}`, `O` and `Hc`, at every field of the support of
a term of `ϱ^h_n`, `1 ≤ n ≤ k`, and for all shared data `D` with `|β_j| ≤ b` for `1 ≤ j ≤ n`, all
`E ≥ E₀` and `β' > 0` with the bounds of Core `eq:theorem-two` at the background `U_n` of the term,
`|first family| ≤ E (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`.  This is the hypothesis `h₁` of
`CoreTerm.re_regularPart_add_re_rPart_le_sum_cellCost_of_scales`, with the constant `E` of
`eq:theorem-two` and the actual cut-off functions of the term.  The shared data are explicit, as
those of the density (`ParameterConstants.TubeSetting.IsHistoryDensities`) are not those which the
terms of the run carry. -/
theorem eventually_norm_firstRegularPart_le {E₀ : ℝ} (b : ℝ) (hE₀ : 0 < E₀) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField)
      (D : DensityCouplings N Z.setting.cubeSystem) (E β : ℝ),
      E₀ ≤ E → 0 < β → z.term.label.IsNested → z.term.label.AreCutoffs z.term.action.cutoff →
      (∀ j, 1 ≤ j → j ≤ z.n → |D.β j| ≤ b) →
      D.HasRegularValues z.term.label (Z.scales.spacing 0) Z.runData.c.hG E β
        z.backgroundConfig →
      ‖z.term.action.firstRegularPart D z.term.label (Z.scales.spacing 0) Z.runData.c.hG
        z.backgroundConfig‖ ≤
        E * (1 / (1 - (L : ℝ) ^ (-β))) *
          ∑ i : Fin z.n,
            (z.term.label.toDomainSeq.layerCount (z.term.label.succ_le_k i) univ : ℝ) := by
  filter_upwards [C.eventually_norm_firstRegularPart_le_of_layerPlaquettesLE P Hc b hE₀]
    with γ h hγ Z z D E β hE hβ hn hφ hD hv
  rw [z.backgroundConfig_eq] at hv ⊢
  exact h hγ Z.setting hE hβ hn hφ hD (z.layerPlaquettesLE_of_le fun _ _ ↦ le_rfl) hv

end PreCouplingConstants

end CoreLean.WilsonLoop
