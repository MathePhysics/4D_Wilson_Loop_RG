module

public import CoreLean.RetainedComparison
public import CoreLean.RetainedCriticalSupportedReconstruction
public import CoreLean.RetainedPlaquetteFieldsGeneral
public import CoreLean.RetainedSupportedInnerBackground
public import CoreLean.RetainedSupportedInnerReal
public import CoreLean.RetainedVariationalConstraintChart
public import CoreLean.SFPosVec
public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.DataRows
public import CoreLean.WilsonLoop.Core.HolomorphicFamily
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.WilsonLoop.Core.SupportBridge

/-!
# The background field with a Dirichlet domain — `def:background-field` on a support

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a minimal configuration `U₀` of regular
data `V₀` to the minimal configuration of the moved data `V_B = e^{iB}V₀`:
`U(B) = (e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` (`thm:background-field`(iii), `eq:moved-minimiser`), where
`𝓗(𝔟) = T(𝒜₀(H₀𝔟) + H₀𝔟)` is the function of `def:background-field` at the pair `(U₀, J(U₀))`, and
`𝔟_B = 𝖻(V_B, V₀)` the constraint field.  By `thm:support` the construction holds with a Dirichlet
domain `ΩD` (the support, at a continuation of `U₀` off it, or an inner domain); the identities of
the chain (`prop:chain-identities`(i), (ii)) read it on the supports of the chain at fixed rows
`B` of the polydisc `‖B‖_∞ ≤ C_dε₁`.

`thm:critical`(ii) characterises `𝓗(𝔟)` at real `𝔟` pointwise: it is the only form `A` supported
in `ΩD`, with values in `𝔤`, in the Landau gauge `R D^* A = 0`, small, with `e^{ia₀A}U₀` critical
on the support and relative average `X(A) = R𝔟`.  This file states this characterisation
(`LandauCriticalFieldOn`), the properties of `B ↦ 𝓗(𝔟_B)` on the complex polydisc
(`LandauBoundOn`: support in `ΩD`, Landau gauge, the bound `B₆‖B‖` of `eq:background-bounds`), and
makes the field a definite object on the whole polydisc as the holomorphic family with these
properties (`backgroundFieldOn`, an instance of `holoFamily`): by the uniqueness of
`thm:critical`(ii) (upstream's `RetainedPlaquetteCriticalSupportedConclusion`) any two such
families agree on the real polydisc, hence on the complex one.  Upstream's supported background
`retainedSupportedComparisonSolution` is such a family, and the minimality of the moved
configuration on the support (`thm:background-field`(iii)) is a theorem about every such family.

## Main definitions

* `CoreLean.RetainedVariational.LandauCriticalFieldOn S hG ΩD V₀ U₀ B A`: the form `A` is a Landau
  critical field of the moved data `e^{iB}V₀` with the Dirichlet domain `ΩD` (`thm:critical`(ii)).
* `CoreLean.RetainedVariational.LandauBoundOn S hG ΩD U₀ B₆ B A`: `A` is supported in `ΩD`, in its
  Landau gauge, and bounded by `B₆‖B‖` in the norm of `eq:background-bounds`.
* `CoreLean.RetainedVariational.IsLandauFamilyOn`, `IsLandauUniqueOn`, `backgroundFieldOn`: the
  holomorphic families with these properties on the polydisc `‖B‖_∞ ≤ r`, the pointwise uniqueness,
  and the chosen family `B ↦ 𝓗(𝔟_B)`.
* `CoreLean.WilsonLoop.DomainSeq.supportBackgroundField`, `DomainSeq.supportMovedConfig`: the field
  and the moved configuration `e^{ia₀𝓗(𝔟)}U₀` on the support `W` for our sequences, data and
  fields.

## Main statements

* `CoreLean.RetainedVariational.landauCriticalFieldOn_univ_iff`: on the torus these are the Landau
  critical fields `LandauCriticalField` of `Core/BackgroundField.lean`.
* `CoreLean.RetainedVariational.LandauCriticalFieldOn.eq_retainedSupportedComparisonSolution`,
  `isLandauUniqueOn_of_retainedPlaquetteCriticalSupportedConclusion`: the uniqueness of
  `thm:critical`(ii) on a support.
* `CoreLean.RetainedVariational.isLandauFamilyOn_retainedSupportedComparisonSolution`: upstream's
  supported background is a family.
* `CoreLean.RetainedVariational.IsLandauFamilyOn.backgroundFieldOn_eqOn`: the chosen field is every
  family on the complex polydisc.
* `CoreLean.RetainedVariational.IsLandauFamilyOn.map_zero`, `backgroundFieldOn_zero`: a family and
  the chosen field vanish at `0` (`thm:critical`(iii)).
* `CoreLean.RetainedVariational.IsLandauFamilyOn.supportedMinimalField`: the moved configuration of
  a family is minimal on the support for the moved data (`thm:background-field`(iii)).
* `CoreLean.WilsonLoop.DomainSeq.supportMovedConfig_eq`: the moved configuration on a support is the
  one of every family.

## Implementation notes

* **The characterisation** is `thm:critical`(ii)'s, as upstream states it in the second clause of
  `RetainedPlaquetteCriticalSupportedConclusion` (support in `ΩD`, values in `𝔤`, Landau gauge,
  `SupportedCriticalField` of the moved configuration on the fine sites of `ΩD`), with the relative
  average `X(A) = R𝔟_B` on the layer bonds of `ΩD`.  It reads `𝔟_B` on these bonds only
  (`LandauCriticalFieldOn.of_constraint_eq`), so it is meaningful for an inner Dirichlet domain as
  well; the minimality of the moved configuration on a support `W` is a theorem where upstream's
  comparison (`RetainedComparisonBackgroundAt`) holds, which upstream proves on the full domain.
* **The values in `𝔤`** of `𝓗(𝔟_B)` at real `B` are among the defining properties: upstream gives
  them in the first clause of `RetainedPlaquetteCriticalSupportedConclusion` and in
  `RetainedSupportedInnerRealPhase`.
* **The choice.**  `backgroundFieldOn` is chosen among the families on the polydisc of radius `r`,
  not among germs at `0`: its value at a fixed row of the polydisc is the one of every family there
  (`IsLandauFamilyOn.backgroundFieldOn_eqOn`), given the uniqueness `IsLandauUniqueOn`, which holds
  when `B₆r` is at most the radius `a₅` of `thm:critical`(ii).
* **The charts.**  Upstream's supported theorems come for charts `D`, `F₀`, `F₁` of its fixed
  points: `RetainedSupportContinuedBackgroundAtScales` gives `RetainedSupportedInnerBackgroundAt`
  and `RetainedComparisonBackgroundAt` on the full domain, `RetainedPlaquetteCriticalSupportedAt`
  gives `RetainedPlaquetteCriticalSupportedConclusion`, and `retained_support_moved_inner_real_from_
  critical` derives the real phase and the constraint from the latter, as
  `isLandauFamilyOn_retainedSupportedComparisonSolution` does here.

* **TODO.**  `IsBoundedLandauFamilyOn`, `IsLandauFamily` and `backgroundField`
  (`Core/BackgroundField.lean`) are to become the case `ΩD = univ` of `IsLandauFamilyOn` and
  `backgroundFieldOn` (`landauCriticalFieldOn_univ_iff` identifies the pointwise properties), chosen
  on the polydisc rather than as a germ.

## References

* Core, `def:background-field`, `thm:background-field`(ii), (iii), `eq:background-bounds`,
  `thm:critical`(ii), `thm:support`, `lem:support-moved-minimiser`, `prop:chain-identities`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-! ### Landau critical fields with a Dirichlet domain -/

/-- **The Landau gauge through upstream's fluctuation operator**: for a form supported on the bonds
of the Dirichlet domain `ΩD`, `R D^* A = 0` reads the same with the divergence of upstream's
critical-field theorems (`retainedFluctuationDs`, which projects onto the domain first). -/
theorem inLandauGauge_iff_retainedFluctuationDs {S : SeqDom} {hG : G.LieInput}
    {ΩD : Set Torus[S]} {U : Cfg[S]} {A : Forms[S]} (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    InLandauGauge S hG ΩD U A ↔ (RsD S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U 1
      (S.ef ⁻¹' ΩD) ∘ₗ retainedFluctuationDs hG ΩD U) A = 0 := by
  rw [retained_critical_supported_gauge_eq hG ΩD U A hA]
  simp only [retainedFunctionalGauge, InLandauGauge, LinearMap.comp_apply, Ds1L_apply]

/-- **A Landau critical field of the moved data `e^{iB}V₀` with the Dirichlet domain `ΩD`** at the
base `U₀` (Core, `thm:critical`(ii) on a support, `thm:support`: the defining properties of
`𝓗(𝔟_B)` at real `B`): `A` is supported on the bonds of `ΩD`, takes its values in `𝔤`, is in the
Landau gauge of `U₀` on `ΩD` (`R D^* A = 0`), the moved configuration `e^{ia₀A}U₀` is critical on
the fine sites of `ΩD`, and the relative average `X(A)` on the bonds of the layers in `ΩD` is the
constraint `𝔟_B` of the moved data there.  On the torus (`ΩD = univ`) these are the properties of
`LandauCriticalField`. -/
structure LandauCriticalFieldOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S])
    (V₀ : LBond S → GLN) (U₀ : Cfg[S]) (B : LBond S → Mat) (A : Forms[S]) : Prop where
  /-- `A` is supported on the bonds of the Dirichlet domain. -/
  piF1_eq : piF1 hG (S.ef ⁻¹' ΩD) A = A
  /-- `A` takes its values in `𝔤`. -/
  mem_lie : ∀ μ x, A μ x ∈ G.lie
  /-- `A` is in the Landau gauge of `U₀` on the Dirichlet domain. -/
  inLandauGauge : InLandauGauge S hG ΩD U₀ A
  /-- `e^{ia₀A}U₀` is critical on the fine sites of the Dirichlet domain. -/
  supportedCriticalField : SupportedCriticalField S hG (S.ef ⁻¹' ΩD)
    (restrictSupport S (S.ef ⁻¹' ΩD) (AverageHolo.moveC U₀ (aC S • A)))
  /-- The relative average of `A` is the constraint `𝔟_B` on the layer bonds of the domain. -/
  constraint_eq : retainedLinearisingConstraint ΩD U₀ A =
    retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B)

/-- **A Landau critical field reads the moved data through their constraint on the domain
only.** -/
theorem LandauCriticalFieldOn.of_constraint_eq {S : SeqDom} {hG : G.LieInput}
    {ΩD : Set Torus[S]} {V₀ V₀' : LBond S → GLN} {U₀ : Cfg[S]} {B B' : LBond S → Mat}
    {A : Forms[S]} (h : LandauCriticalFieldOn S hG ΩD V₀ U₀ B A)
    (hB : retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B) =
      retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀' B')) :
    LandauCriticalFieldOn S hG ΩD V₀' U₀ B' A :=
  ⟨h.piF1_eq, h.mem_lie, h.inLandauGauge, h.supportedCriticalField, h.constraint_eq.trans hB⟩

/-- **On the torus the Landau critical fields are those with the Dirichlet domain `univ`**: with
`ΩD = univ` the support condition holds for every `𝔤`-valued form (`SFBounds.piF1_lie`), the
criticality on the fine sites of the torus is the criticality
(`supportedCriticalField_restrictSupport_univ_iff`), and the relative average on the layer bonds
of the torus is `relativeAverage`. -/
theorem landauCriticalFieldOn_univ_iff {S : SeqDom} {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Cfg[S]} {B : LBond S → Mat} {A : Forms[S]} :
    LandauCriticalFieldOn S hG univ V₀ U₀ B A ↔ LandauCriticalField S hG V₀ U₀ B A := by
  constructor
  · intro h
    have hc := h.supportedCriticalField
    rw [preimage_univ] at hc
    exact ⟨h.mem_lie, h.inLandauGauge,
      (supportedCriticalField_restrictSupport_univ_iff S hG _).1 hc,
      funext fun c ↦ congrFun h.constraint_eq ⟨c, mem_univ _, mem_univ _⟩⟩
  · intro h
    refine ⟨?_, h.mem_lie, h.inLandauGauge, ?_, funext fun c ↦ congrFun h.relativeAverage_eq c.val⟩
    · rw [preimage_univ]
      exact piF1_lie S hG fun μ x ↦ GaugeGroup.lie_subset_lieC (h.mem_lie μ x)
    · rw [preimage_univ]
      exact (supportedCriticalField_restrictSupport_univ_iff S hG _).2 h.criticalField

/-- **The properties of `𝓗(𝔟_B)` on the complex polydisc** with the Dirichlet domain `ΩD` (Core,
`thm:background-field`(ii), `eq:background-bounds`, on a support): `A` is supported on the bonds of
`ΩD`, in its Landau gauge at `U₀`, and bounded by `B₆‖B‖` in the norm of `eq:background-bounds`
(`backgroundFieldNorm`). -/
structure LandauBoundOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (U₀ : Cfg[S])
    (B₆ : ℝ) (B : LBond S → Mat) (A : Forms[S]) : Prop where
  /-- `A` is supported on the bonds of the Dirichlet domain. -/
  piF1_eq : piF1 hG (S.ef ⁻¹' ΩD) A = A
  /-- `A` is in the Landau gauge of `U₀` on the Dirichlet domain. -/
  inLandauGauge : InLandauGauge S hG ΩD U₀ A
  /-- The bound of `eq:background-bounds`. -/
  backgroundFieldNorm_le : backgroundFieldNorm U₀ A ≤ B₆ * ‖B‖

/-- **A Landau family with the Dirichlet domain `ΩD` on the polydisc `‖B‖_∞ ≤ r`** at the base
`(V₀, U₀)` (Core, `thm:background-field`(ii) on a support): a holomorphic family of the rows on the
bonds of the layers, with the properties `LandauBoundOn` on the complex polydisc and which is a
Landau critical field of the moved data at the real rows (`LandauCriticalFieldOn`).  It vanishes at
`0` by the bound (`IsLandauFamilyOn.map_zero`). -/
abbrev IsLandauFamilyOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (r B₆ : ℝ) : ((LBond S → Mat) → Forms[S]) → Prop :=
  IsHoloFamilyOn G (LandauBoundOn S hG ΩD U₀ B₆) (LandauCriticalFieldOn S hG ΩD V₀ U₀) r

/-- **The uniqueness of the Landau critical field on the polydisc** (Core, `thm:critical`(ii)): at
each real row of the polydisc at most one form has the properties `LandauBoundOn` and
`LandauCriticalFieldOn`. -/
abbrev IsLandauUniqueOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (r B₆ : ℝ) : Prop :=
  HoloUniqueOn G (LandauBoundOn S hG ΩD U₀ B₆) (LandauCriticalFieldOn S hG ΩD V₀ U₀) r

/-- **The background field with the Dirichlet domain `ΩD`** `B ↦ 𝓗(𝔟_B)` at the base `(V₀, U₀)` on
the polydisc `‖B‖_∞ ≤ r` (Core, `def:background-field`, `thm:background-field`(ii), on a support by
`thm:support`): the Landau family on the polydisc (`IsLandauFamilyOn`), chosen; `0` if there is
none or the polydisc is empty.  Under the uniqueness it is every Landau family on the complex
polydisc (`IsLandauFamilyOn.backgroundFieldOn_eqOn`). -/
def backgroundFieldOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (r B₆ : ℝ) : (LBond S → Mat) → Forms[S] :=
  holoFamily G (LandauBoundOn S hG ΩD U₀ B₆) (LandauCriticalFieldOn S hG ΩD V₀ U₀) r

variable {S : SeqDom} {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ} {A : Form1 N (SequenceAverages.N0 S)} {r B₆ : ℝ}
  {D : Form1 N (SequenceAverages.N0 S) → (retainedLayerBonds S ΩD → Matrix (Fin N) (Fin N) ℂ)}
  {F₀ F₁ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}
  {α a₅ B₅ : ℝ}

/-- **The Landau critical field is unique in a ball** (Core, `thm:critical`(ii) on a support): a
Landau critical field of the moved data with the Dirichlet domain `ΩD` whose field norm is at most
the radius `a₅` of upstream's supported critical configurations is upstream's supported background
`𝓗(𝔟_B) = T(𝒜₀(H₀R𝔟_B) + H₀R𝔟_B)`, by the second clause of
`RetainedPlaquetteCriticalSupportedConclusion`. -/
theorem LandauCriticalFieldOn.eq_retainedSupportedComparisonSolution
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG ΩD U₀ D F₀ F₁ α a₅ B₅)
    (hA : LandauCriticalFieldOn S hG ΩD V₀ U₀ B A)
    (hAn : landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅) :
    A = retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀ B := by
  have h := hd.2.1 A hA.piF1_eq hA.mem_lie
    ((inLandauGauge_iff_retainedFluctuationDs hA.piF1_eq).1 hA.inLandauGauge) hAn
    hA.supportedCriticalField
  rw [hA.constraint_eq] at h
  exact h

/-- **The uniqueness on the polydisc** (Core, `thm:critical`(ii) on a support): if `B₆r` is at most
the radius `a₅` of upstream's supported critical configurations, at most one form at each real row
of the polydisc has the properties of `𝓗(𝔟_B)`. -/
theorem isLandauUniqueOn_of_retainedPlaquetteCriticalSupportedConclusion
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG ΩD U₀ D F₀ F₁ α a₅ B₅) (hB₆ : 0 ≤ B₆)
    (hr : B₆ * r ≤ a₅) : IsLandauUniqueOn S hG ΩD V₀ U₀ r B₆ := by
  have hsmall {B A} (hB : B ∈ rowPolydisc G (LBond S) r) (hA : LandauBoundOn S hG ΩD U₀ B₆ B A) :
      landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅ :=
    (landauFieldNorm_le_backgroundFieldNorm U₀ A).trans <| hA.backgroundFieldNorm_le.trans <|
      (mul_le_mul_of_nonneg_left hB.2 hB₆).trans hr
  rintro B hB A ⟨hAb, hA⟩ A' ⟨hA'b, hA'⟩
  rw [hA.eq_retainedSupportedComparisonSolution hd (hsmall hB hAb),
    hA'.eq_retainedSupportedComparisonSolution hd (hsmall hB hA'b)]

/-- **Upstream's supported background is a Landau family** (Core, `def:background-field`,
`thm:background-field`(ii), `thm:critical`(i) on a support): if the supported comparison solution
`retainedSupportedComparisonSolution` of the charts `D`, `F₀` satisfies upstream's conclusions on
the complex polydisc of radius `r` (`RetainedSupportedInnerBackgroundAt`: holomorphic, `0` at `0`,
supported in `ΩD`, in its Landau gauge, bounded by `B₆‖B‖`) and the critical reconstruction at `U₀`
holds for the same charts (`RetainedPlaquetteCriticalSupportedConclusion`, first clause: at the
real constraints of layer norm at most `a₅`, the solution takes its values in `𝔤`, is critical on
the domain and has the prescribed relative average), then on every polydisc of radius `ρ ≤ r` on
which the real constraints are real with layer norm at most `a₅` (upstream's chart
`RetainedBackgroundConstraintAt` with the constant `Ccf`, `Ccfρ ≤ a₅`) it is a Landau family.  The
derivation of the real clauses is upstream's `retained_support_moved_inner_real_from_critical`. -/
theorem isLandauFamilyOn_retainedSupportedComparisonSolution {δ βb B₆' r₀ Ccf ρ : ℝ}
    (hInner : RetainedSupportedInnerBackgroundAt hG ΩD U₀ V₀ D F₀ r δ βb B₆ B₆')
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG ΩD U₀ D F₀ F₁ α a₅ B₅)
    (hChart : RetainedBackgroundConstraintAt V₀ r₀ Ccf) (hCcf : 0 ≤ Ccf)
    (hData : ∀ B : LBond S → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hρ : ρ ≤ r) (hρ₀ : ρ < r₀) (hSmall : Ccf * ρ ≤ a₅) :
    IsLandauFamilyOn S hG ΩD V₀ U₀ ρ B₆ (retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀) where
  analyticOnNhd B hB := (hInner.2 B hB.1 (hB.2.trans hρ)).1
  complex B hB := by
    obtain ⟨-, hpi, hL, hn, -⟩ := hInner.2 B hB.1 (hB.2.trans hρ)
    exact ⟨hpi, hL, hn⟩
  real B hB := by
    have hBr : ‖B‖ < r₀ := hB.2.trans_lt hρ₀
    obtain ⟨-, hpi, hL, -⟩ :=
      hInner.2 B (fun c ↦ GaugeGroup.lie_subset_lieC (hB.1 c)) (hB.2.trans hρ)
    obtain ⟨-, -, hLie, -, hQ, hC, -⟩ := hd.1 _ (fun c ↦ hData B hBr hB.1 c.val)
      ((retained_supported_principal_row_norm ΩD V₀ hCcf hChart B hBr.le).trans
        ((mul_le_mul_of_nonneg_left hB.2 hCcf).trans hSmall))
    exact ⟨hpi, hLie, hL, hC, hQ⟩

/-- A form with field norm `0` is `0`. -/
theorem eq_zero_of_landauFieldNorm_nonpos {U : Config N (SequenceAverages.N0 S)}
    (h : landauFieldNorm U (fun _ ↦ 1) A ≤ 0) : A = 0 := by
  ext1 μ
  ext1 x
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right
    ((vectorBlockSpacing_mul_norm_le_landauFieldNorm U A μ x).trans h)
    (vectorBlockSpacing_pos S x))

/-- **A Landau family vanishes at the rows `0`** (Core, `thm:background-field`(ii),
`thm:critical`(iii)), by its bound `B₆‖B‖`. -/
theorem IsLandauFamilyOn.map_zero {φ : (LBond S → Mat) → Forms[S]}
    (h : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) (hr : 0 ≤ r) : φ 0 = 0 := by
  have h0 := (h.complex 0 (zero_mem_rowPolydiscC hr)).backgroundFieldNorm_le
  rw [norm_zero, mul_zero] at h0
  exact eq_zero_of_landauFieldNorm_nonpos ((landauFieldNorm_le_backgroundFieldNorm U₀ _).trans h0)

/-- **The chosen field is every Landau family on the complex polydisc** under the uniqueness
(`IsLandauUniqueOn`): `𝓗(𝔟_B)` is a definite function of `B` on the whole polydisc. -/
theorem IsLandauFamilyOn.backgroundFieldOn_eqOn {φ : (LBond S → Mat) → Forms[S]}
    (hφ : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) (hu : IsLandauUniqueOn S hG ΩD V₀ U₀ r B₆) :
    EqOn (backgroundFieldOn S hG ΩD V₀ U₀ r B₆) φ (rowPolydiscC G (LBond S) r) :=
  IsHoloFamilyOn.holoFamily_eqOn hG hφ hu

/-- **The chosen field is a Landau family** wherever there is one. -/
theorem isLandauFamilyOn_backgroundFieldOn
    (h : ∃ φ, IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) :
    IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ (backgroundFieldOn S hG ΩD V₀ U₀ r B₆) :=
  isHoloFamilyOn_holoFamily h

/-- **The background field vanishes at the rows `0`** (Core, `thm:background-field`(ii),
`thm:critical`(iii)), wherever there is a Landau family. -/
theorem backgroundFieldOn_zero (h : ∃ φ, IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) :
    backgroundFieldOn S hG ΩD V₀ U₀ r B₆ 0 = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [backgroundFieldOn, holoFamily_of_neg hr, Pi.zero_apply]
  · exact (isLandauFamilyOn_backgroundFieldOn h).map_zero hr

/-- **The moved configuration of a Landau critical field is minimal on the support** (Core,
`thm:background-field`(iii), `eq:moved-minimiser`, on a support): where upstream's comparison
holds at the real row `B` (`RetainedComparisonBackgroundAt` for the same charts, on a support `W`,
in the class `𝔘_W(a)`), the transform of `e^{ia₀A}U₀` by the principal admissible transformation
(`constraintChartMove`) of a small Landau critical field `A` of the moved data is minimal on `W`
for `e^{iB}V₀`, and in the axial gauge of `U₀`. -/
theorem LandauCriticalFieldOn.supportedMinimalField {W : Set (Site (SequenceAverages.N0 S))}
    {a r' δ βb B₆' : ℝ}
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG ΩD U₀ D F₀ F₁ α a₅ B₅)
    (hCmp : RetainedComparisonBackgroundAt hG W ΩD U₀ V₀ D F₀ a r' δ βb B₆ B₆')
    (hA : LandauCriticalFieldOn S hG ΩD V₀ U₀ B A) (hAn : landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅)
    (hBl : ∀ c, B c ∈ G.lie) (hB : ‖B‖ ≤ r') :
    SupportedMinimalField S hG W a (retainedBackgroundMovedData V₀ B)
        (restrictSupport S W (constraintChartMove S U₀ A)) ∧
      InAxialGauge S .mean U₀ (constraintChartMove S U₀ A) := by
  rw [hA.eq_retainedSupportedComparisonSolution hd hAn]
  exact (hCmp.2 B (fun c ↦ GaugeGroup.lie_subset_lieC (hBl c)) hB).2.2 hBl

/-- **The moved configuration of a Landau family is minimal on the support** (Core,
`thm:background-field`(iii) on a support) at the real rows of the polydisc, where upstream's
comparison holds and `B₆r ≤ a₅`. -/
theorem IsLandauFamilyOn.supportedMinimalField {φ : (LBond S → Mat) → Forms[S]}
    {W : Set (Site (SequenceAverages.N0 S))} {a r' δ βb B₆' : ℝ}
    (hφ : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ)
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG ΩD U₀ D F₀ F₁ α a₅ B₅) (hB₆ : 0 ≤ B₆)
    (hr : B₆ * r ≤ a₅) (hCmp : RetainedComparisonBackgroundAt hG W ΩD U₀ V₀ D F₀ a r' δ βb B₆ B₆')
    (hrr' : r ≤ r') (hB : B ∈ rowPolydisc G (LBond S) r) :
    SupportedMinimalField S hG W a (retainedBackgroundMovedData V₀ B)
        (restrictSupport S W (constraintChartMove S U₀ (φ B))) ∧
      InAxialGauge S .mean U₀ (constraintChartMove S U₀ (φ B)) :=
  (hφ.real B hB).supportedMinimalField hd hCmp
    ((landauFieldNorm_le_backgroundFieldNorm U₀ _).trans <|
      (hφ.complex B (rowPolydisc_subset_rowPolydiscC hB)).backgroundFieldNorm_le.trans <|
        (mul_le_mul_of_nonneg_left hB.2 hB₆).trans hr)
    hB.1 (hB.2.trans hrr')

end CoreLean.RetainedVariational

/-! ### Our sequences, supports and data -/

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable (D : DomainSeq S e he R)

/-- **The background field on the support `W`** of the data `V₀` at the field `U₀` of the fine
lattice, on the polydisc `‖B‖_∞ ≤ r` with the constant `B₆` (Core, `def:background-field`,
`thm:background-field`(ii) on a support, `thm:support`): `backgroundFieldOn` for `D.toSeqDom`, the
closed union of the cells of `W` as the Dirichlet domain (its fine sites are the transported `W`,
`ef_preimage_toTorus`), the data `V₀` on the bonds of the layers, and `U₀` as the continuation of
the base. -/
def supportBackgroundField (hG : G.LieInput) (W : Finset (Site S.size)) (V₀ : Data G S)
    (U₀ : GField G S.size) (r B₆ : ℝ) :
    (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom) :=
  backgroundFieldOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D) (U₀.toConfig.cast D.size_eq_N0) r B₆

/-- **The moved configuration on a support** `e^{ia₀𝓗(𝔟)}U₀` of `eq:moved-minimiser`, for the
data `V` and `V₀` (`𝔟 = 𝖻(V, V₀)`, the rows `dataRows V V₀`), at the field `U₀`; it is read
through `supportMovedConfig_eq`. -/
def supportMovedConfig (hG : G.LieInput) (W : Finset (Site S.size)) (V V₀ : Data G S)
    (U₀ : GField G S.size) (r B₆ : ℝ) : Config N (SequenceAverages.N0 D.toSeqDom) :=
  AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0)
    (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ r B₆ (D.dataRows V V₀))

/-- **The moved configuration on a support is the one of every Landau family** (Core,
`eq:moved-minimiser` on a support): at data `V` whose rows lie in the polydisc, under the
uniqueness of `thm:critical`(ii), `supportMovedConfig` is `e^{ia₀φ(B)}U₀` for every Landau family
`φ` on the polydisc. -/
theorem supportMovedConfig_eq (hG : G.LieInput) {W : Finset (Site S.size)} {V V₀ : Data G S}
    {U₀ : GField G S.size} {r B₆ : ℝ}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (hφ : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) r B₆ φ)
    (hu : IsLandauUniqueOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D)
      (U₀.toConfig.cast D.size_eq_N0) r B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydiscC G (LBond D.toSeqDom) r) :
    D.supportMovedConfig hG W V V₀ U₀ r B₆ =
      AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0) (aC D.toSeqDom • φ (D.dataRows V V₀)) := by
  rw [supportMovedConfig, supportBackgroundField, hφ.backgroundFieldOn_eqOn hu hB]

end DomainSeq

end CoreLean.WilsonLoop
