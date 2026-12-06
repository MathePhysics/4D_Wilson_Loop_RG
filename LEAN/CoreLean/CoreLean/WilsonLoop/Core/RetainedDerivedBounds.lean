import CoreLean.RetainedPairSpace

/-!
# The derived configurations are defined — charts, and the trivial configuration

Upstream's derived configuration `CoreLean.RetainedSmallField.derivedMinimiser`
(`CoreLean/RetainedDerivedMinimiser.lean`, Core `def:derived-minimiser`) is the configuration
`U(B)` of a chart of `lem:support-moved-minimiser` (`CoreLean.RetainedSmallField.DerivedChart`)
picked by choice, and the trivial configuration when there is no chart.  Upstream's condition (iv)
of `def:pair-space` (`CoreLean.RetainedSmallField.DerivedBounds`) asks the hypotheses of
`def:derived-minimiser` (`DerivedHypotheses`), not a chart; where no chart is known to exist its
bounds are bounds on the trivial configuration.  This file adds the literal reading of "the derived
configurations are defined", the existence of the charts, and the two statements on the trivial
configuration which the spaces of pairs need.  Everything is stated in upstream's namespace and
terms, and can be offered upstream.

## Main definitions

* `CoreLean.RetainedSmallField.DerivedCharts`: for `1 ≤ m ≤ j` and every union `Z ⊆ X` of cubes of
  `π_{m-1}`, the derived configurations `U_{m,Z}(𝐔; U)` and `U_{m,Z}(U; U)` have charts.

## Main statements

* `CoreLean.RetainedSmallField.DerivedCharts.anti_congr`: the charts on the unions of cubes in
  `Y ⊆ X` read the configurations on the bonds of `Y` only.
* `CoreLean.RetainedSmallField.derivedCharts_one` (**sorried**): under the conditions of
  `def:block-size` which upstream's uniform theorem uses, the derived configurations of the trivial
  configuration have charts.
* `CoreLean.RetainedSmallField.derivedBounds_one` (**sorried**): the trivial configuration
  satisfies upstream's condition (iv) for `α₀ ≥ 0` (Core, `lem:critical-membership` at `U = 1`).

## References

* Core, `def:derived-minimiser`, `lem:support-moved-minimiser`, `def:pair-space`(iv),
  `lem:critical-membership`, `def:minimal-sequence`, `eq:layer-condition`, `def:block-size`.
-/

open Set

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices RetainedVariational SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The charts of the derived configurations -/

variable {hG : G.LieInput} in
/-- **The derived configurations are defined** (Core, `def:pair-space`(iv), "the configurations
`U_{m,Z}(𝐔; U)` and `U_{m,Z}(U; U)` of `def:derived-minimiser` are defined"): for `1 ≤ m ≤ j`
(`m ≤ k`) and every union `Z ⊆ X` of cubes of `π_{m-1}`, both derived configurations, of the real
part `U` and of `𝐔 = V`, read on the bonds of `Z`, have a chart of `lem:support-moved-minimiser`
(`DerivedChart`), so that `derivedMinimiser` is the configuration `U(B)` of the definition. -/
def DerivedCharts (S : SeqDom) (P : DerivedConstants hG S.L) (mc : ℕ) (hmc : mc ≤ S.mT)
    (hm : P.m₁ ≤ mc) (j : ℕ) (X : Set (Tor (ellT S.L S.mT)))
    (U V : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ m (_ : 1 ≤ m) (_ : m ≤ j) (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ X →
    IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
    Nonempty (DerivedChart S hG P mc m hmk hmc hm Z
      (restrictSupport (derivedReblock S hG P mc m hmk hmc hm Z)
        (SeqDom.ef (derivedReblock S hG P mc m hmk hmc hm Z) ⁻¹' Z) U)
      (restrictSupport (derivedReblock S hG P mc m hmk hmc hm Z)
        (SeqDom.ef (derivedReblock S hG P mc m hmk hmc hm Z) ⁻¹' Z) V)) ∧
    Nonempty (DerivedChart S hG P mc m hmk hmc hm Z
      (restrictSupport (derivedReblock S hG P mc m hmk hmc hm Z)
        (SeqDom.ef (derivedReblock S hG P mc m hmk hmc hm Z) ⁻¹' Z) U)
      (restrictSupport (derivedReblock S hG P mc m hmk hmc hm Z)
        (SeqDom.ef (derivedReblock S hG P mc m hmk hmc hm Z) ⁻¹' Z) U))

namespace DerivedCharts

variable {S : SeqDom} {hG : G.LieInput} {P : DerivedConstants hG S.L} {mc : ℕ}
  {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {j : ℕ} {X Y : Set (Tor (ellT S.L S.mT))}
  {U U' V V' : Config N (SequenceAverages.N0 S)}

/-- **The charts pass to the subsets and read the configurations on their bonds only**: the
derived configurations on a union `Z ⊆ Y` of cubes read `U` and `V` on the bonds of `Z`, which are
bonds of `Y`. -/
theorem anti_congr (hYX : Y ⊆ X) (hU : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ → U μ x = U' μ x)
    (hV : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ → V μ x = V' μ x)
    (h : DerivedCharts S P mc hmc hm j X U V) : DerivedCharts S P mc hmc hm j Y U' V' := by
  intro m hm1 hmj hmk Z hZ hZc
  obtain ⟨h₁, h₂⟩ := h m hm1 hmj hmk Z (hZ.trans hYX) hZc
  set T := derivedReblock S hG P mc m hmk hmc hm Z
  have hW : ∀ {F F' : Config N (SequenceAverages.N0 S)},
      (∀ μ x, x ∈ bondsOf (fineSet S Y) μ → F μ x = F' μ x) →
      restrictSupport T (SeqDom.ef T ⁻¹' Z) F = restrictSupport T (SeqDom.ef T ⁻¹' Z) F' :=
    fun hF ↦ funext fun b ↦ hF _ _ ⟨hZ b.2.1, hZ b.2.2⟩
  rw [← hW hU, ← hW hV]
  exact ⟨h₁, h₂⟩

end DerivedCharts

/-! ### The trivial configuration -/

/-- **The derived configurations of the trivial configuration have charts**, under the conditions
which upstream's uniform theorem (`DerivedConstants.uniform`) asks of the minimal sequences:
`L R₂ M₁ ≤ M_c` (the first condition of `eq:layer-condition`), `ϱ ≤ 27 M_c` (the lower bound of
`lem:base-setting`(ii), the third condition of `eq:layer-condition-operators`), `10 M_c < L^{m_𝕋}`
(the minimal sequences fit into the torus), and `L M_c ≤ M` (from `M ≥ L² M_c`, `def:block-size`:
a union of cubes of `π_{m-1}` is a union of cubes of `π^{M_c}_m`), with `a^v_0, B₃ ≥ 0`.

The proof (not yet formalised) runs as follows.  For a union `Z` of cubes of `π_{m-1}` the minimal
sequence of the order `m` has the support `Z` with the wide collar
(`minimal_support_collar`).  The data `V₀` of `1` is trivial, regular with `ε₁ = a^v_1'/C'_d`,
and the deviation `B` of `1` from it vanishes.  The configuration `U₀ = 1` is regular (the
plaquettes and the current vanish), in the axial gauge (its averages and transports are `1`), and
minimal for `V₀` (its action vanishes, and the action of a gauge field is nonnegative).  The
uniform theorem at `U₀ = 1` gives the inner charts, which with these data make a `DerivedChart`. -/
theorem derivedCharts_one (S : SeqDom) {hG : G.LieInput} (P : DerivedConstants hG S.L)
    (haV0 : 0 ≤ P.aV0) (hB₃ : 0 ≤ P.B₃) {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc)
    (hMc : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ))
    (hT : 10 * S.L ^ mc < S.L ^ S.mT) (hM : mc + 1 ≤ S.mM) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) :
    DerivedCharts S P mc hmc hm j X 1 1 := by
  sorry

/-- **The trivial configuration satisfies the condition (iv)** (Core, `lem:critical-membership`
for the critical configuration `U = 1`): for `α₀ ≥ 0` and `a^v_0 ≥ 0`, the hypotheses of
`def:derived-minimiser` hold for `U_{m,Z}(1; 1)`, and these configurations have trivial plaquettes
and a vanishing current on `Z^{∼-2}`.

The proof (not yet formalised) runs as follows.  The data of `1` is trivial, so it is regular
with every `ε₁ > 0`, and the deviation `B` of `1` from it vanishes: the hypotheses of
`def:derived-minimiser` hold with `ε₁ = a^v_1' / C'_d`.  At `B = 0` a chart gives `U(0) = U₀`
(`A 0 = 0`, `u 0 = 1` in `RetainedSupportMovedMinimiserAt`), the minimal configuration for the
trivial data; the configuration `1` competes in the minimisation, so `U₀` has the action `0`,
whence trivial plaquettes on the support and a vanishing current on `Z^{∼-2}`.  Without a chart
the value of `derivedMinimiser` is `1`. -/
theorem derivedBounds_one (S : SeqDom) {hG : G.LieInput} (P : DerivedConstants hG S.L)
    (haV0 : 0 ≤ P.aV0) {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) {α₀ : ℝ} (hα : 0 ≤ α₀) :
    DerivedBounds S P mc hmc hm j X α₀ 1 1 := by
  sorry

end RetainedSmallField

end CoreLean
