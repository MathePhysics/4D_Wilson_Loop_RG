module

public import CoreLean.WilsonLoop.Core.TermReducedIntegrand
public import CoreLean.WilsonLoop.Core.DensityConstants
public import CoreLean.WilsonLoop.Core.BoxDensityBound
public import CoreLean.WilsonLoop.Core.ChainOldData
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.TermStepIdentity
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion

/-!
# The data of a treated term are regular

`lem:term-data` of the Core on the fields of the term `τ_{t,𝒳}` of `lem:r-decomposition`: at the
fields at which the function under its operation does not vanish, the data `V''` is regular with the
constant `2 a_⋆` for the old sequence, on the support `W⁺` of the background of the term.  The
statement for a label and its products, and the proof, are in `Core/ChainOldData.lean`.

## Main results

* `CoreTerm.isRegularData_data_of_rDecompositionTerm`: the data of the label at these fields.
* `CoreTerm.isRegularData_chainOldData_of_rDecompositionTerm`: `lem:term-data` for a term whose
  integrand is carried by its history set and whose data are regular with a constant `≤ 2 a_⋆`.
* `AdmissibleConstants.exists_cascadeThreshold_le`: the bounds `δ̄_n` of `prop:history-regular` are
  below a given number for small `γ`, and increase with the order.
* `AdmissibleConstants.exists_isRegularData_chainOldData`: `lem:term-data` for the terms of a
  density: for small `γ` the regularity of the data of the label is a conclusion.

## Implementation notes

"The function under its operation does not vanish" is `integrand x ≠ 0` for the term
`CoreTerm.rDecompositionTerm`.  Its factor contains `Π^Θ_X` for every `X ∈ 𝒳`, and no
measurability of `Π^Θ_X` is asked: where the function of the fields is not zero, it is the product
at the data and the outer variables.

For the data of the label the Core cites `lem:old-tests`(ii), which has the regularity of the data
with a threshold `ε̂` as a hypothesis.  Here it is `prop:history-regular`(i), with the constant
`δ̄_n ≤ 2 a_⋆` for small `γ`, as in the remark after `eq:stage-factors`.

## References

* Core, `lem:term-data`, `def:r-operation`, `eq:operation-factors`, `eq:stage-factors`,
  `prop:history-regular`(i), `lem:cascade-factor`(i).
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

variable {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {P : ROperationParams}

variable [NeZero N] {c : OperationConstants C G}

/-- The data of the label are regular, with the constant of the data of `t`, at the fields at which
the integrand of the term `τ_{t,𝒳}` does not vanish. -/
theorem isRegularData_data_of_rDecompositionTerm (ht : t.HasHistorySupport c) {δ : ℝ}
    (hV : t.DataRegular c δ) (hL : 28 ≤ C.L) {g : ℕ → ℝ}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} {x : t.Field}
    (hx : (t.rDecompositionTerm P hL (c.stageNumbers g) r s S 𝒳).integrand x ≠ 0) :
    IsRegularData c.hr t.label.toDomainSeq t.label.supportPlus (t.data x) δ := by
  rw [integrand_rDecompositionTerm] at hx
  obtain ⟨hhist, hχ⟩ := ht x (left_ne_zero_of_mul hx)
  exact hV x hhist hχ

/-- **`lem:term-data`** (Core): at the fields of the term `τ_{t,𝒳}` at which its integrand does not
vanish, the data `V''` is regular with the constant `2 a_⋆` for the old sequence, on the support
`W⁺` of the background of the term.  The integrand of `t` is carried by its history set and the
support of `χ_n(Ω_n)`, and the data of `t` are regular there with a constant `δ ≤ 2 a_⋆`; for a
term of a density both are theorems (`IsDensityTerm.hasHistorySupport`,
`IsDensityTerm.dataRegular`). -/
theorem isRegularData_chainOldData_of_rDecompositionTerm (ht : t.HasHistorySupport c) {δ : ℝ}
    (hV : t.DataRegular c δ) (hδ : δ ≤ 2 * P.aStar) (hL : 28 ≤ C.L) {g : ℕ → ℝ}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (h𝒳 : t.label.AreSmallOld P.toOperationParams 𝒳) {x : t.Field}
    (hx : (t.rDecompositionTerm P hL (c.stageNumbers g) r s S 𝒳).integrand x ≠ 0) :
    IsRegularData c.hr (h𝒳.chainOldSeq hL) t.label.supportPlus
      (t.label.chainOldData P.toOperationParams 𝒳 c.hr (t.data x)) (2 * P.aStar) := by
  have hreg := isRegularData_data_of_rDecompositionTerm ht hV hL hx
  rw [integrand_rDecompositionTerm] at hx
  have hw := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hx)
  exact h𝒳.isRegularData_chainOldData_of_operationGaugeProduct_ne_zero hL
    (𝔫 := c.stageNumbers g) subset_rfl hreg hδ fun X hX ↦
      operationGaugeProduct_ne_zero_of_operationGaugeFactor_ne_zero (h𝒳 X hX)
        (t.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero P hL _ hX hw)

end CoreTerm

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **The bounds `δ̄_n` of `prop:history-regular` are small for small `γ`, and increase** (Core,
`lem:cascade-factor`(i) and the remark after `eq:stage-factors`: "`δ̄_n ≤ 2 a_⋆` for `γ` small"):
for `b > 0` there is `γ₀ > 0`, which depends on `L`, the constants `a` and `b` only, such that for
every admissible system with `ĝ_k ≤ γ₀` and all `j ≤ n ≤ k`, `δ̄_j ≤ δ̄_n ≤ b`. -/
theorem exists_cascadeThreshold_le (hL : 1 ≤ L) {b : ℝ} (hb : 0 < b) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ₀ →
      ∀ n ≤ S.k, a.cascadeThreshold L ĝ n ≤ b ∧
        ∀ j ≤ n, a.cascadeThreshold L ĝ j ≤ a.cascadeThreshold L ĝ n := by
  have h₁ := (tendsto_couplingThreshold (a.cascadeCoeff L * a.A₀)
    (a.p₀ + a.cascadeExponent L)).eventually (ge_mem_nhds hb)
  have h₂ : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 ∧ g ≤ Real.exp (-(a.p₀ + a.cascadeExponent L)) :=
    eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds one_pos).and (eventually_le_nhds (Real.exp_pos _)))
  obtain ⟨γ₀, hγ₀, h⟩ := (eventually_mem_nhdsWithin.and
    (a.eventually_forall_ref (h₁.and h₂))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hγ n hn ↦ ?_⟩
  obtain ⟨hb', hg1, hgγ⟩ := h hS hγ n hn
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rwa [cascadeThreshold_eq_couplingThreshold (hS.ref_pos hn) hg1]
  · exact a.cascadeThreshold_le_cascadeThreshold hL (hS.ref_pos (hj.trans hn))
      (hS.ref_mono hj hn) hg1 hgγ

/-- **`lem:term-data` for the terms of a density** (Core): there is `γ₀ > 0`, which depends on `L`,
the constants `a` and `a_⋆` only, such that for every admissible system with `ĝ_k ≤ γ₀`, every term
`t` of a density of an order `n ≥ 1` and every set `𝒳` of small and old components of its label, the
data `V''` is regular with the constant `2 a_⋆` for the old sequence on `W⁺`, at the fields at which
the integrand of `τ_{t,𝒳}` does not vanish.  The data with a history are regular with the bounds
`δ̄_j` (`prop:history-regular`(i), `HistoryNumbers.HistoryRegular`; on the runs of the construction
it is `ParameterConstants.TubeSetting.HasRegularHistories.historyRegular`), and the state of `t`
off the Haar block reads the fields of the components only (`StateLocal`). -/
theorem exists_isRegularData_chainOldData [NeZero N] (hL : 1 ≤ L) {aStar : ℝ} (ha : 0 < aStar) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ₀ →
      ∀ {c : OperationConstants S.toCubeSystem G},
      c.historyTests.HistoryRegular (a.cascadeThreshold L ĝ) →
      ∀ {n : ℕ} {t : CoreTerm S.toCubeSystem G n} {D : DensityCouplings N S.toCubeSystem}
        {Sp : DensitySpaces N S.toCubeSystem}, 1 ≤ n → t.IsDensityTerm c D Sp →
      ∀ {f : t.ComponentForm}, f.StateLocal →
      ∀ {P : ROperationParams}, P.aStar = aStar → ∀ (hL' : 28 ≤ S.L) {g : ℕ → ℝ}
        {r : Finset (S.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {T 𝒳 : Finset (Finset (S.pi n t.label.ord_le).Idx)}
        (h𝒳 : t.label.AreSmallOld P.toOperationParams 𝒳) {x : t.Field},
      (t.rDecompositionTerm P hL' (c.stageNumbers g) r s T 𝒳).integrand x ≠ 0 →
      IsRegularData c.hr (h𝒳.chainOldSeq hL') t.label.supportPlus
        (t.label.chainOldData P.toOperationParams 𝒳 c.hr (t.data x)) (2 * aStar) := by
  obtain ⟨γ₀, hγ₀, h⟩ := a.exists_cascadeThreshold_le hL (b := 2 * aStar) (by positivity)
  refine ⟨γ₀, hγ₀, ?_⟩
  rintro S ĝ hS hγ c hc n t D Sp hn ht f hf P rfl hL' g r s T 𝒳 h𝒳 x hx
  obtain ⟨hδ, hmono⟩ := h hS hγ n t.label.ord_le
  exact CoreTerm.isRegularData_chainOldData_of_rDecompositionTerm ht.hasHistorySupport
    (ht.dataRegular hf hc hn hmono) hδ hL' h𝒳 hx

end AdmissibleConstants

end CoreLean.WilsonLoop
