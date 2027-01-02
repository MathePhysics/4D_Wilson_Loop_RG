module

public import CoreLean.WilsonLoop.Proof.HistoryFirstCoefficient
public import CoreLean.WilsonLoop.Proof.RegularValues
public import CoreLean.WilsonLoop.Proof.RunFirstRegularCost

/-!
# The first family of regular terms on the histories of a construction

The upper bound of [WL] `prop:large-field-weight` (before `eq:term-majorant`) reads Core
`eq:theorem-two` ([WL] `thm:densities`, `eq:balaban-theorem-two`) at the backgrounds of the terms
and sums it over the scales, with the cut-off functions `φ_j` of the terms.  This file states the
result for the densities of every history of a construction ([WL] `def:construction`): one function
`E ≥ 1` of the exponent `β'` is the number of `eq:theorem-two` and the coefficient of the bound

`|first family of eq:regular-part| ≤ E(β') (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`.

The part of `φ_j` outside `(Λ_j^{∼-1})^∼`, to which `eq:theorem-two` does not apply, adds nothing
to the coefficient.  It costs `|β_j| 6 (√N L² ε)²` for each cell of `Γ_j` which the diagonal term of
`eq:theorem-two` does not count, and this is at most `1 ≤ E(β')` for small plaquettes `ε`: the
coefficients `β_j` have a bound `b` which depends on the constants only (Core `lem:cell-energy`),
and the plaquettes of the backgrounds in the layers are at most `K_b ε̄_j` (Core
`prop:history-regular`(ii)), which is small with `γ`.

## Main definitions

* `CoreTerm.HasFirstRegularCost`: the bound at the backgrounds of a term.
* `ZeroCouplingSetting.WLConstruction.HasFirstRegularCost`: the bound for all densities of the
  histories of a construction, with given numbers of the spaces of pairs.

## Main statements

* `ZeroCouplingSetting.WLConstruction.layerPlaquettesLE_backgroundField`: the plaquettes of the
  backgrounds of the terms of a history in the layers of their labels.
* `ZeroCouplingSetting.forallWLConstructionsBelow_hasFirstRegularCost`: for `e₀ > 0` and all small
  `γ`, `eq:theorem-two` with a function `E ≥ e₀` gives the bound with the same `E`.
* `exists_eventually_hasRegularValues_and_firstRegularCost`: for a simple group, one function
  `E ≥ 1` serves `eq:theorem-two` and the bound of the first family.

## Implementation notes

* **`E ≥ 1`.**  Core `eq:theorem-two` holds with every larger number, so its function `E₁ ≥ 0` is
  replaced by `max 1 E₁`, before the bounds of `γ_♯` and `γ` are chosen.  A positive lower bound is
  needed: for `E = 0` the action of `φ_j` outside `(Λ_j^{∼-1})^∼` is not paid.
* **The shared data.**  The families and the coefficients `β_j` are those of the shared data `D`
  with which the densities of the history are densities
  (`ParameterConstants.TubeSetting.IsHistoryDensities`), and not those which the terms carry.  For a
  Core run use `exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun`
  (`Proof/CoreRunRegularValues.lean`).

## References

* [WL] `eq:regular-part`, `thm:densities`, `eq:balaban-theorem-two`, `def:construction`,
  `prop:large-field-weight`, `eq:term-majorant`.
* Core `thm:inductive`(iii), `eq:theorem-two`, `prop:history-regular`, `lem:cell-energy`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The first family of the regular part of a term has the cost `E (1 - L^{-β'})⁻¹ ∑_j #Γ_j`**
([WL] `prop:large-field-weight`, the upper bound before `eq:term-majorant`; [WL] `eq:regular-part`)
with the constants `c` and the shared data `D`: at the background `U_n` of every field of the term
at which the test function does not vanish, with the cut-off functions `φ_j` of the term,
`|∑_{j=1}^n (∑_{z ∈ Λ_j^{∼-1}} [𝐄^{(j)}(Λ_j, U_n, z) − 𝐄^{(j)}(Λ_j, 1, z)] − β_j A(φ_j, U_n))|
  ≤ E (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`. -/
def CoreTerm.HasFirstRegularCost {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n)
    (c : DensityConstants C G) (D : DensityCouplings N C) (E β' : ℝ) : Prop :=
  ∀ y ∈ t.history, t.testFunction c y ≠ 0 →
    ‖t.action.firstRegularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig y)‖ ≤
      E * (1 / (1 - (C.L : ℝ) ^ (-β'))) *
        ∑ j : Fin n, (t.label.toDomainSeq.layerCount (t.label.succ_le_k j) univ : ℝ)

/-- The bound of the first family where the integrand of a term of a density does not vanish: the
premise `h₁` of `StepFrame.Run.hasPointwiseMajorant_of_cellConst`. -/
theorem CoreTerm.HasFirstRegularCost.norm_le_of_integrand_ne_zero {C : CubeSystem} {n : ℕ}
    {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
    {𝒮 : DensitySpaces N C} {E β' : ℝ} (h : t.HasFirstRegularCost c D E β')
    (ht : t.IsDensityTerm c D 𝒮) {y : t.Field} (hy : t.integrand y ≠ 0) :
    ‖t.action.firstRegularPart D t.label (C.spacing 0) c.hG (t.backgroundConfig y)‖ ≤
      E * (1 / (1 - (C.L : ℝ) ^ (-β'))) *
        ∑ j : Fin n, (t.label.toDomainSeq.layerCount (t.label.succ_le_k j) univ : ℝ) :=
  have hy' := ht.integrand_ne_zero_iff.1 hy
  h y hy'.1 hy'.2.2

namespace ZeroCouplingSetting

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}

namespace WLConstruction

/-- **The first families of the densities of the histories of a construction have the cost
`E(β') (1 - L^{-β'})⁻¹ ∑_j #Γ_j`** ([WL] `prop:large-field-weight`, the upper bound before
`eq:term-majorant`): `CoreTerm.HasFirstRegularCost` for the terms, the shared data and the exponents
`β' ∈ (0, β_d]` of `WLConstruction.HasRegularValues`, with the same constants and numbers. -/
def HasFirstRegularCost (w : P.WLConstruction T) (K : DensityConstructionConstants)
    {hG : G.LieInput} (P₀ : DerivedConstants hG L) (βd Br : ℝ) (mc : ℕ) (E : ℝ → ℝ) : Prop :=
  ∀ S : w.PC.TubeSetting, S.Admits → ∀ (Pp : PairSpaceParams N S.cubeSystem G)
    derivedOver relicFamilies, Pp.HasNumbers P₀ βd Br mc →
    ∀ (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ D : DensityCouplings N S.cubeSystem,
      S.IsHistoryDensities (w.runFamily.runData S)
        (DensitySpaces.core Pp S.ref derivedOver relicFamilies) K.refCoeff
        (S.cubeSystem.size / 2) β₁ βc x D →
      ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
        ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i).HasFirstRegularCost
          (w.runFamily.runData S).c D (E β') β'

/-- The bound `eq:theorem-two` of the densities of a construction holds with every larger function
`E₁` of the exponent. -/
theorem HasRegularValues.mono {w : P.WLConstruction T} {K : DensityConstructionConstants}
    {hG : G.LieInput} {P₀ : DerivedConstants hG L} {βd Br : ℝ} {mc : ℕ} {E E' : ℝ → ℝ}
    (h : w.HasRegularValues K P₀ βd Br mc E) (hE : ∀ β', E β' ≤ E' β') :
    w.HasRegularValues K P₀ βd Br mc E' :=
  fun S hS Pp dO rF hp β₁ βc x hx D hD n hn i β' hβ' ↦
    (h S hS Pp dO rF hp β₁ βc x hx D hD n hn i β' hβ').mono (hE β')

/-- **The plaquettes of the backgrounds of the histories of a construction** (Core
`prop:history-regular`(ii)): on every tube setting, for every sequence `x` and all coefficients
`β`, at every field of the history set of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, at which the test function
does not vanish, the plaquettes of the background in the layer `j` of the label are at most
`K_b ε̄_j`.  The history need not come from a chain run. -/
theorem layerPlaquettesLE_backgroundField (w : P.WLConstruction T) (S : w.PC.TubeSetting)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) {n : ℕ} (hn₀ : 1 ≤ n) (hn : n ≤ S.k)
    (i : (S.historyDensity (w.runFamily.runData S) β x n hn).Index)
    {y : ((S.historyDensity (w.runFamily.runData S) β x n hn).term i).Field}
    (hy : y ∈ ((S.historyDensity (w.runFamily.runData S) β x n hn).term i).history)
    (hχ : ((S.historyDensity (w.runFamily.runData S) β x n hn).term i).testFunction
      (w.runFamily.runData S).c y ≠ 0) :
    ((S.historyDensity (w.runFamily.runData S) β x n hn).term i).label.LayerPlaquettesLE
      (((S.historyDensity (w.runFamily.runData S) β x n hn).term i).backgroundField y)
      fun j ↦ w.Hc.Kb P.K.B₃ *
        w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j := by
  rw [← (w.hasPreCouplingNumbers S).B₃_eq]
  exact CoreTerm.layerPlaquettesLE_backgroundField (S.stateLocal_historyForm _ β x n hn i)
    (S.hasHistories_historyDensity _ β x hn i)
    ((w.runFamily.runData S).hasAxialBackground_term_run _ _ n hn i)
    ((w.hasPlaquetteHistories S).historyLayerPlaquettes (w.runFamily.isRunData S)) hn₀ hy hχ

end WLConstruction

variable (P) in
/-- **The first family of regular terms is paid with the constant of Core `eq:theorem-two` on every
history of a construction** ([WL] `prop:large-field-weight`, the upper bound before
`eq:term-majorant`; [WL] `eq:regular-part`, `eq:balaban-theorem-two`).  For constants with the
conditions of [WL], good numbers of the spaces of pairs and `e₀ > 0`, for all small `γ` every
construction with these constants has the following property: for every function `E ≥ e₀` with
which its densities have the bound `eq:theorem-two` (`WLConstruction.HasRegularValues`), their first
families have the cost `E(β') (1 - L^{-β'})⁻¹ ∑_j #Γ_j`.  The threshold of `γ` does not depend
on `E`. -/
theorem forallWLConstructionsBelow_hasFirstRegularCost [ConnectedSpace G.carrier]
    {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants}
    (Hc : HistoryPlaquetteConstants) {K : DensityConstructionConstants}
    (hc : WLConstantConditions T C eMc O K)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) {e₀ : ℝ} (he₀ : 0 < e₀) :
    P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
      fun w ↦ ∀ E : ℝ → ℝ, (∀ β', e₀ ≤ E β') → w.HasRegularValues K P₀ βd Br eMc E →
        w.HasFirstRegularCost K P₀ βd Br eMc E := by
  obtain ⟨b, -, hb⟩ :=
    exists_forall_abs_historyFirstCoeff_le hP₀ hβd Br eMc C.m K hc.polarisationKappa_le_κ
  refine ⟨.const 1 one_pos, ?_⟩
  filter_upwards [C.eventually_norm_firstRegularPart_le_of_layerPlaquettesLE P Hc b he₀]
    with γ hcost w hw _ hK E hE hv S hS Pp dO rF hp β₁ βc x hx D hD n hn i β' hβ' y hy hχ
  -- the bound at the coupling `γ`, for the tube settings of the construction
  obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
  have hcost := hcost hγ
  rw [← hPC] at hcost
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · simp [TermAction.firstRegularPart]
  -- the coefficients of the shared data
  have hmin := (w.hasPreCouplingNumbers S).transport
    (p := fun _ hr K _ _ ↦ K.IsMinimalOrbit hr (w.runFamily.runData S).c.hG) P.isMinimalOrbit
  have hβ := (hb S (by rw [S.cubeSystem_eM, hw.toPreCouplingConstants_eq]) _ _ (hK S) hmin Pp _
    dO rF hp (by positivity) hD).1
  -- the plaquettes of the background
  have hU := w.layerPlaquettesLE_backgroundField S (β₁ + βc) x hn₀ hn i hy hχ
  rw [hw.Hc_eq] at hU
  exact hcost S (hE β') hβ'.1 (CoreTerm.formation _).isNested ((hD.isDensity n hn).term i).cutoff
    (fun j hj₁ hjn ↦ hβ j hj₁ (hjn.trans hn)) hU
    (hv S hS Pp dO rF hp β₁ βc x hx D hD n hn i β' hβ' y hy hχ)

end ZeroCouplingSetting

/-- **The values of the first family and its cost, with one function `E`** ([WL]
`thm:densities`(iii), `eq:balaban-theorem-two`, and `prop:large-field-weight`, the upper bound
before `eq:term-majorant`; Core `eq:theorem-two`).  For a simple group there is a threshold of the
constants such that for all constants with the conditions of [WL] beyond it and all numbers of the
spaces of pairs as in `exists_eventually_hasRegularValues` there is a function `E ≥ 1` of the
exponent `β'` such that for all small `γ` every construction with these constants has both
properties: the densities of its histories have the bound `eq:theorem-two` with `E`, and at the
background of every field of a term at which the test function does not vanish the first family of
[WL] `eq:regular-part`, with the cut-off functions of the term, is at most
`E(β') (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`, for every `β' ∈ (0, β_d]`.  The numbers `E(β')` depend on
the constants and on `β'` only, not on `γ`, the torus, the tube, the history, the order or the
term. -/
theorem exists_eventually_hasRegularValues_and_firstRegularCost {N : ℕ} (G : GaugeGroup N)
    [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ)
    [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ E : ℝ → ℝ, (∀ β', 1 ≤ E β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ w.HasRegularValues K P₀ βd Br eMc E ∧
              w.HasFirstRegularCost K P₀ βd Br eMc E) := by
  refine (exists_eventually_hasRegularValues G hsimple L).mono ?_
  intro P T C eMc O Hc K hc h P₀ hP₀ βd Br hβd
  obtain ⟨E₁, -, hE₁⟩ := h P₀ hP₀ βd Br hβd
  have hE (β' : ℝ) : 1 ≤ max 1 (E₁ β') := le_max_left _ _
  refine ⟨fun β' ↦ max 1 (E₁ β'), hE,
    (hE₁.and (P.forallWLConstructionsBelow_hasFirstRegularCost Hc hc hP₀ hβd Br one_pos)).mono ?_⟩
  rintro w - ⟨hv, hcost⟩
  have hv' := hv.mono fun β' ↦ le_max_right 1 (E₁ β')
  exact ⟨hv', hcost _ hE hv'⟩

end CoreLean.WilsonLoop
