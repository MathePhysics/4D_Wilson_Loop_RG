module

public import CoreLean.WilsonLoop.Core.Density

@[expose] public section

/-!
# Data with a history are regular in the layers — `prop:history-regular`(i)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:history-regular`(i)) shows that data
of a label of an order `m ≥ 1` which have a history (`def:history`) and at which `χ_m(Ω_m)` does
not vanish are regular in every layer: for every `j ≤ m` the plaquettes of the data of the layer
`j` are at most `δ̄_j`, so that the data are regular with the constant `δ̄_m`.  The step of a term
(`lem:step-term`, "The identity of the step") uses it for the hypothesis of `lem:old-tests` on the
regularity of the data: they are regular with the constant `δ̄_n ≤ 2 L² (1 + κ_s) ε̂` on the
support `W⁺`.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.HistoryRegular`: the conclusion of `prop:history-regular`(i)
  for the tests `H` and numbers `δ̄_j`, as a named property.
* `CoreLean.WilsonLoop.CoreTerm.DataRegular`: the data of a term are regular on `W⁺` with a
  constant `ε₁` at the fields of its history set at which `χ_n(Ω_n)` does not vanish.  For a term
  of a density whose state is local on the fibres it follows from `prop:history-regular`(i)
  (`CoreTerm.IsDensityTerm.dataRegular`, `Core/TermStepIdentity.lean`).

## Main statements

* `HistoryTests.HistoryRegular.isRegularData`: under `prop:history-regular`(i), data with a
  history at which `χ_m(Ω_m) ≠ 0` are regular on `W⁺` with the constant `δ̄_m`, if `δ̄_j ≤ δ̄_m`
  for `j ≤ m`.
* `IsRegularData.mono_set`: regularity on `W` gives regularity on every `W' ⊆ W`.

## Implementation notes

* **`prop:history-regular` is a named property, not a theorem.**  Its hypotheses are conditions on
  an admissible system of parameters (`def:admissible`) with the numbers `δ̄_l`, `ε̄_l` of
  `lem:cascade-factor`, the depths `N(n)`, and the conditions `eq:join-room`,
  `eq:relic-data-room` and those of `prop:box-background`, none of which is formalised yet.
  Stated over free numbers they would be placeholders.  So the conclusion of (i), with the numbers
  `δ̄_j` as a parameter, is the property `HistoryTests.HistoryRegular`, which the users of the
  proposition take as a hypothesis (ledger, `ours/assumed`, a debt until the system of parameters
  exists).
* **The region.**  The data of a label are the data on `W⁺` (`def:history`); the layer `0` is the
  whole torus, where the data need not be regular, so the bound is asked at the plaquettes with
  their corners in `W⁺` (`Label.supportPlus`), as the Core reads it in `lem:step-term` ("regular
  with the constant `δ̄_n` on the support `W⁺`").
* **The order `0`** is excluded, as in the Core (`m ≥ 1`): the data of the empty label are the
  field `V₀`, which need not be regular.

## References

* Core, `prop:history-regular`(i), `def:history`, `def:regular-data`, `lem:step-term` (the
  proof, "The identity of the step"), `lem:old-tests`.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **Regularity on `W` gives regularity on every `W' ⊆ W`**: `IsRegularData` asks the bound at
the plaquettes with their corners in the set. -/
theorem IsRegularData.mono_set {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V : Data G S}
    {ε₁ : ℝ} (h : IsRegularData hr D W V ε₁) (hW : W' ⊆ W) : IsRegularData hr D W' V ε₁ :=
  fun j hj p hp hpW ↦ h j hj p hp (hpW.trans hW)

namespace HistoryTests

variable (H : HistoryTests C G)

/-- **Data with a history are regular in the layers** (Core, `prop:history-regular`(i)), with the
numbers `δ̄_j` given by `δ`: for every label `ℓ` of an order `m ≥ 1` with a formation, and every
datum `V` of the label which has a history (`Label.Formation.HasHistory`) and at which `χ_m(Ω_m)`
(`HistoryTests.labelTest`) does not vanish, for every `j ≤ m` the plaquettes of the data of the
layer `j` (`DomainSeq.layerPlaquettes`, with the averages `M(V)` on the bonds with no end in
`Ω_j`, `dataPlaqField`) with their corners in `W⁺` are at most `δ̄_j`.

The Core proves this under hypotheses on an admissible system of parameters which are not
formalised (see the module docstring); here it is a named property, a hypothesis of its users
(ledger, `ours/assumed`).  The Core's last sentence (a label whose last formation is an operation,
with only some factors of `χ_m` nonvanishing) is not included. -/
def HistoryRegular (δ : ℕ → ℝ) : Prop :=
  ∀ ⦃m : ℕ⦄ (ℓ : Label C m) (F : ℓ.Formation) (V : Data G C.toScales), 1 ≤ m →
    F.HasHistory H V → H.labelTest ℓ (V m) ≠ 0 →
      ∀ j (hj : j ≤ C.k), j ≤ m → ∀ p ∈ ℓ.toDomainSeq.layerPlaquettes j hj,
        DomainSeq.plaqCornerSites j hj p ⊆ ℓ.supportPlus →
          (plaqDev (dataPlaqField H.cubeTest.hr ℓ.toDomainSeq V j hj) p : ℝ) ≤ δ j

variable {H}

/-- **Data with a history are regular with the constant `δ̄_m`** (Core, `prop:history-regular`(i):
"so that the data is regular with the constant `δ̄_m`"), on `W⁺`, when `δ̄_j ≤ δ̄_m` for `j ≤ m`.
The layers above `m` have no plaquettes, `Ω_j` being empty there. -/
theorem HistoryRegular.isRegularData {δ : ℕ → ℝ} (h : H.HistoryRegular δ) {m : ℕ}
    (hm : 1 ≤ m) (hδ : ∀ j ≤ m, δ j ≤ δ m) {ℓ : Label C m} (F : ℓ.Formation)
    {V : Data G C.toScales} (hV : F.HasHistory H V) (hχ : H.labelTest ℓ (V m) ≠ 0) :
    IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V (δ m) := by
  intro j hj p hp hpW
  rcases le_or_gt j m with hjm | hjm
  · exact (h ℓ F V hm hV hχ j hj hjm p hp hpW).trans (hδ j hjm)
  · obtain ⟨x, -, hx⟩ := (ℓ.toDomainSeq.mem_layerPlaquettes.1 hp).2.1
    exact absurd hx (by simp [Label.toDomainSeq, ℓ.Ω_of_lt j hjm])

end HistoryTests

/-! ### The data of a term -/

namespace CoreTerm

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)

/-- **The data of a term are regular on `W⁺` with the constant `ε₁`** at the fields of its history
set at which `χ_n(Ω_n)` does not vanish (Core, the proof of `lem:step-term`: "where
`χ_n(Ω_n) Φ` does not vanish, the data has a history and `χ_n(Ω_n) ≠ 0`, so that by
`prop:history-regular`(i) the data ... is regular with the constant `δ̄_n` on the support `W⁺`").
It follows from `prop:history-regular`(i) for the terms of a density of an order `n ≥ 1`
(`IsDensityTerm.dataRegular`); it is the regularity which `thm:step-identity` asks of the data,
on the supports in `W⁺`, and which the minimality of an axial background asks
(`HasAxialBackground.background_isMinimal`). -/
def DataRegular (ε₁ : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    IsRegularData c.hr t.label.toDomainSeq t.label.supportPlus (t.data x) ε₁

variable {t c}

/-- The regularity of the data of a term with a constant gives it with every larger constant. -/
theorem DataRegular.mono {ε₁ ε₁' : ℝ} (h : t.DataRegular c ε₁) (hε : ε₁ ≤ ε₁') :
    t.DataRegular c ε₁' :=
  fun x hx hχ ↦ (h x hx hχ).mono hε

variable (t c) in
/-- **The data of a term are regular where the tests of a step pass**: for every choice `σ` of the step from the order `n`, on the support `W(Ω_{n+1})`, with the constant `ε₁`, at the fields of the
history set at which `χ_n(Ω_n)` and the factors of the tests of `σ` do not vanish. This is what `thm:step-identity` uses. For `n ≥ 1` it follows from `DataRegular` for supports in `W⁺`
(`DataRegular.atStep`); for `n = 0`, where no test function restricts the plaquettes of `V_0`, it follows from the tests of the step for the supports `Ω_1^∼` (Core, `thm:step-identity`). -/
def DataRegularAtStep {hk : n < C.k} (W : t.label.newRegions hk → Finset (Site C.size)) (ε₁ : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 → ∀ σ : t.label.StepChoice hk, c.historyTests.StepTestsPass t.label σ (t.data x n) →
    IsRegularData c.hr t.label.toDomainSeq (W σ.region) (t.data x) ε₁

/-- Data which are regular on `W⁺` are regular on the supports of a step in `W⁺`. -/
theorem DataRegular.atStep {ε₁ : ℝ} (h : t.DataRegular c ε₁) {hk : n < C.k} {W : t.label.newRegions hk → Finset (Site C.size)} (hW : ∀ Ω, W Ω ⊆ t.label.supportPlus) :
    t.DataRegularAtStep c W ε₁ :=
  fun x hx hχ σ _ ↦ (h x hx hχ).mono_set (hW σ.region)

end CoreTerm

end WilsonLoop

end CoreLean
