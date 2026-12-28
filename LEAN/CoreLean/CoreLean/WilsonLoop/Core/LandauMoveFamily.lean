module

public import CoreLean.AverageHolo
public import CoreLean.RetainedBasePairSetting
public import CoreLean.RetainedLandauGaugeStatement

/-!
# Families of moves in the Landau gauge — the common part of `thm:background-field` and
`lem:support-moved-minimiser`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a configuration `U₀` to the minimisers of
moved data `e^{iB}V₀` twice: on a sequence of domains (`thm:background-field`(ii), (iii)) and on a
support (`lem:support-moved-minimiser`, which enters `prop:comparison`(ii), (iii)).  Both times the
move is `U(B) = (e^{ia₀𝓗(B)}U₀)^{w(B)}` with a form `𝓗(B)` in the Landau gauge of `U₀` and an
admissible gauge transformation `w(B)`, which are holomorphic in the row `B` and trivial at `B = 0`,
and `U(B)` is in the axial gauge of `U₀`.  This file states these properties of the pair `(𝓗, w)`;
the data, the bounds and the variational problem of the two results are added to them
(`IsBackgroundFieldOn` in `Core/BackgroundField.lean`, `IsSupportedComparisonOn` in
`Core/MinimiserComparison.lean`).

## Main definitions

* `CoreLean.RetainedVariational.rowPolydiscC G ι r`, `rowPolydisc G ι r`: the rows with values in
  `𝔤^c`, resp. `𝔤`, and supremum norm at most `r`, the domains of the families.
* `CoreLean.RetainedVariational.IsLandauMoveFamilyOn S hG Ω U₀ r φ w`: the pair `(φ, w)` is a family
  of moves of `U₀` on the polydisc `‖B‖_∞ ≤ r`, in the Landau gauge on `Ω`.

## Main statements

* `CoreLean.RetainedVariational.admissible_retainedBaseReblock_iff`: the admissible gauge
  transformations of a reblocked sequence are those of the sequence.
* `CoreLean.RetainedVariational.IsLandauMoveFamilyOn.mono`: on a smaller polydisc.
* `CoreLean.RetainedVariational.IsLandauMoveFamilyOn.of_retainedBaseReblock`: a family of a
  reblocked sequence is one of the sequence.

## Implementation notes

* **The Landau gauge** is `RD^*𝓗(B) = 0` with the operator `R` of the domain `Ω`
  (`InLandauGauge`); it pins the form, which a gauge transformation could otherwise trade against
  `w`.
* **The parent of two structures.**  `IsBackgroundFieldOn` (`Core/BackgroundField.lean`) extends
  `IsLandauMoveFamilyOn` for `Ω = univ`, next to `IsBoundedLandauFamilyOn`, with which it shares
  the fields `analyticOnNhd`, `map_zero` and `inLandauGauge`; `IsSupportedComparisonOn`
  (`Core/MinimiserComparison.lean`) extends it on a domain `Ω`.

## References

* Core, `thm:background-field`(ii), (iii), `lem:support-moved-minimiser`, `prop:comparison`(ii),
  (iii), `def:landau-gauge`, `def:axial-gauge`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex RetainedGauge WalkLocal PairConcrete

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The polydiscs of the rows -/

section Polydisc

variable (G) (ι : Type*) [Fintype ι] (r : ℝ)

/-- **The complex polydisc of the rows** (Core, `thm:background-field`: `B` with values in `𝔤^c`
and `‖B(c)‖ ≤ r` for all `c`): the rows on `ι` with values in `𝔤^c` and supremum norm at most
`r`. -/
def rowPolydiscC : Set (ι → Mat) :=
  {B | (∀ c, B c ∈ G.lieC) ∧ ‖B‖ ≤ r}

/-- **The real polydisc of the rows**: the rows on `ι` with values in `𝔤` and supremum norm at
most `r`. -/
def rowPolydisc : Set (ι → Mat) :=
  {B | (∀ c, B c ∈ G.lie) ∧ ‖B‖ ≤ r}

variable {G ι r}

@[simp]
theorem mem_rowPolydiscC {B : ι → Mat} :
    B ∈ rowPolydiscC G ι r ↔ (∀ c, B c ∈ G.lieC) ∧ ‖B‖ ≤ r :=
  Iff.rfl

@[simp]
theorem mem_rowPolydisc {B : ι → Mat} : B ∈ rowPolydisc G ι r ↔ (∀ c, B c ∈ G.lie) ∧ ‖B‖ ≤ r :=
  Iff.rfl

/-- The real polydisc lies in the complex one (`𝔤 ⊆ 𝔤^c`). -/
theorem rowPolydisc_subset_rowPolydiscC : rowPolydisc G ι r ⊆ rowPolydiscC G ι r :=
  fun _ hB ↦ ⟨fun c ↦ GaugeGroup.lie_subset_lieC (hB.1 c), hB.2⟩

/-- The complex polydiscs increase with the radius. -/
@[gcongr]
theorem rowPolydiscC_mono {r r' : ℝ} (h : r ≤ r') : rowPolydiscC G ι r ⊆ rowPolydiscC G ι r' :=
  fun _ hB ↦ ⟨hB.1, hB.2.trans h⟩

/-- The real polydiscs increase with the radius. -/
@[gcongr]
theorem rowPolydisc_mono {r r' : ℝ} (h : r ≤ r') : rowPolydisc G ι r ⊆ rowPolydisc G ι r' :=
  fun _ hB ↦ ⟨hB.1, hB.2.trans h⟩

/-- `0` lies in the real polydisc of every radius `r ≥ 0`. -/
theorem zero_mem_rowPolydisc (hr : 0 ≤ r) : (0 : ι → Mat) ∈ rowPolydisc G ι r :=
  ⟨fun _ ↦ G.zero_mem_lie, by rwa [norm_zero]⟩

/-- `0` lies in the complex polydisc of every radius `r ≥ 0`. -/
theorem zero_mem_rowPolydiscC (hr : 0 ≤ r) : (0 : ι → Mat) ∈ rowPolydiscC G ι r :=
  rowPolydisc_subset_rowPolydiscC (zero_mem_rowPolydisc hr)

/-- Near `0`, the real rows lie in the real polydisc of every radius `r > 0`. -/
theorem eventually_mem_rowPolydisc (hr : 0 < r) :
    ∀ᶠ B in 𝓝 (0 : ι → Mat), (∀ c, B c ∈ G.lie) → B ∈ rowPolydisc G ι r := by
  filter_upwards [Metric.closedBall_mem_nhds 0 hr] with B hB hBl
  exact ⟨hBl, by simpa using hB⟩

end Polydisc

/-! ### Reblocked sequences

Upstream's theorems are applied to a sequence reblocked with a fixed block size
(`retainedBaseReblock`); the gauge transformations read here do not depend on the block size of
the description. -/

/-- **The averaged gauge transformations of a reblocked sequence are those of the sequence**: the
recursion `eq:averaged-gauge-transformation` reads the layers and the blocks of the sites, not the
block size of the description. -/
theorem averagedGauge_retainedBaseReblock (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) (t : TransportRule) (U : Config N (SequenceAverages.N0 S))
    (w : Site (SequenceAverages.N0 S) → GLN) (j : ℕ) :
    averagedGauge (retainedBaseReblock S m hm hC) t U w j = averagedGauge S t U w j := by
  induction j with
  | zero => rfl
  | succ j ih => funext y; simp only [averagedGauge]; rw [ih]; rfl

/-- **The admissible transformations of a reblocked sequence are those of the sequence**
(`averagedGauge_retainedBaseReblock`). -/
theorem admissible_retainedBaseReblock_iff (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) (t : TransportRule) (U : Config N (SequenceAverages.N0 S))
    (w : Site (SequenceAverages.N0 S) → GLN) :
    RetainedGauge.Admissible (retainedBaseReblock S m hm hC) t U w ↔
      RetainedGauge.Admissible S t U w := by
  unfold RetainedGauge.Admissible
  simp only [averagedGauge_retainedBaseReblock]
  rfl

/-! ### Families of moves -/

variable [NeZero N]

/-- **A family of moves of `U₀` in the Landau gauge** (Core, `thm:background-field`(ii), (iii),
`lem:support-moved-minimiser`): a family `φ(B)` of forms (the Core's `𝓗(𝔟_B)`, on a support `𝒜_B`)
and a family `w(B)` of complex gauge transformations of the rows `B` on the bonds of the layers of
`S`, such that

* on the complex polydisc `‖B‖_∞ ≤ r` (`rowPolydiscC`): `φ` and `w` are holomorphic, `φ(B)` is in
  the Landau gauge of `U₀` on `Ω`, `w(B)` takes its values in `G^c`, and
  `U(B) = (e^{ia₀φ(B)}U₀)^{w(B)}` is in the axial gauge of `U₀`;
* `φ(0) = 0` and `w(0) = id`;
* on the real polydisc (`rowPolydisc`): `w(B)` takes its values in `G` and is admissible. -/
structure IsLandauMoveFamilyOn (S : SeqDom) (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U₀ : Config N (SequenceAverages.N0 S)) (r : ℝ)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
    (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN) : Prop where
  /-- `𝓗(0) = 0`. -/
  map_zero : φ 0 = 0
  /-- `w_0 = id`. -/
  gauge_zero : w 0 = 1
  /-- `𝓗` is holomorphic on the polydisc. -/
  analyticOnNhd : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond S) r)
  /-- `w` is holomorphic on the polydisc. -/
  analyticOnNhd_gauge : ∀ x, AnalyticOnNhd ℂ (fun D ↦ (w D x : Mat)) (rowPolydiscC G (LBond S) r)
  /-- `RD^*𝓗(B) = 0`: the form is in the Landau gauge of `U₀` on `Ω`. -/
  inLandauGauge : ∀ B ∈ rowPolydiscC G (LBond S) r, InLandauGauge S hG Ω U₀ (φ B)
  /-- `w_B` is a complex gauge transformation. -/
  gauge_mem_complexified : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ x, w B x ∈ G.complexified
  /-- `U(B)` is in the axial gauge of `U₀`. -/
  inAxialGauge : ∀ B ∈ rowPolydiscC G (LBond S) r,
    InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))
  /-- At real `B`, `w_B` takes its values in `G`. -/
  gauge_mem_carrier : ∀ B ∈ rowPolydisc G (LBond S) r, ∀ x, w B x ∈ G.carrier
  /-- At real `B`, `w_B` is admissible (`def:landau-gauge`). -/
  admissible : ∀ B ∈ rowPolydisc G (LBond S) r, RetainedGauge.Admissible S .mean U₀ (w B)

variable {S : SeqDom} {hG : G.LieInput} {U₀ : Config N (SequenceAverages.N0 S)}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

namespace IsLandauMoveFamilyOn

variable {Ω : Set (Tor (ellT S.L S.mT))} {r : ℝ}

/-- A family of moves on a polydisc is one on every smaller polydisc. -/
theorem mono (h : IsLandauMoveFamilyOn S hG Ω U₀ r φ w) {r' : ℝ} (hr : r' ≤ r) :
    IsLandauMoveFamilyOn S hG Ω U₀ r' φ w where
  map_zero := h.map_zero
  gauge_zero := h.gauge_zero
  analyticOnNhd := h.analyticOnNhd.mono (rowPolydiscC_mono hr)
  analyticOnNhd_gauge x := (h.analyticOnNhd_gauge x).mono (rowPolydiscC_mono hr)
  inLandauGauge B hB := h.inLandauGauge B (rowPolydiscC_mono hr hB)
  gauge_mem_complexified B hB := h.gauge_mem_complexified B (rowPolydiscC_mono hr hB)
  inAxialGauge B hB := h.inAxialGauge B (rowPolydiscC_mono hr hB)
  gauge_mem_carrier B hB := h.gauge_mem_carrier B (rowPolydisc_mono hr hB)
  admissible B hB := h.admissible B (rowPolydisc_mono hr hB)

/-- **A family of moves of a reblocked sequence is one of the sequence**: the Landau gauge, the
axial gauge and the admissibility do not read the block size and the separation of the sequence
(`admissible_retainedBaseReblock_iff`). -/
theorem of_retainedBaseReblock {m : ℕ} {hm : m ≤ S.mM} {hC : RetainedBaseCells S m}
    (h : IsLandauMoveFamilyOn (retainedBaseReblock S m hm hC) hG Ω U₀ r φ w) :
    IsLandauMoveFamilyOn S hG Ω U₀ r φ w where
  map_zero := h.map_zero
  gauge_zero := h.gauge_zero
  analyticOnNhd := h.analyticOnNhd
  analyticOnNhd_gauge := h.analyticOnNhd_gauge
  inLandauGauge := h.inLandauGauge
  gauge_mem_complexified := h.gauge_mem_complexified
  inAxialGauge := h.inAxialGauge
  gauge_mem_carrier := h.gauge_mem_carrier
  admissible B hB := (admissible_retainedBaseReblock_iff S hm hC _ _ _).1 (h.admissible B hB)

end IsLandauMoveFamilyOn

end CoreLean.RetainedVariational
