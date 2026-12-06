import CoreLean.WilsonLoop.Core.AxialGauge
import CoreLean.WilsonLoop.Core.CriticalCovariance
import CoreLean.WilsonLoop.Core.CubeTest
import CoreLean.WilsonLoop.Core.MeasurableData

/-!
# The minimiser in the axial gauge, as a measurable function of the data

`thm:minimiser`(i), (ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.5604), on a
support by `thm:support` (l.7026), gives for regular data `V` a minimal configuration, unique up to
the group `𝒢_𝐁`; by `lem:axial-representative` exactly one of them is in the axial gauge
(`def:axial-gauge`).  The Core uses this representative throughout: "the minimal configuration
... which is in the axial gauge" of `def:cube-minimiser`(ii), the background `U_n` of
`def:density`(i), the configuration `U₀` of `def:derived-minimiser`.  This file defines it as a
function of the data, `CoreLean.WilsonLoop.axialMinimiser`, proves that it is minimal, in the axial
gauge, in `𝔘_W(B₃ ε₁)`, and the only minimal field in the axial gauge, and that it is a Borel
function of the data.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds`: every bond with an end in `Ω₁` is a bond of
  `W` (true for a support, `CoreLean.WilsonLoop.DomainSeq.Support.containsΩOneBonds`).
* `CoreLean.WilsonLoop.DomainSeq.IsAxialGaugeOn`: a field on `W` is in the axial gauge, read on its
  continuation by the datum `V₀`.
* `CoreLean.WilsonLoop.axialMinimiser`: the minimal field in the axial gauge for regular data, and
  `1` for other data.
* `CoreLean.WilsonLoop.minimiserGraph`: the closed graph `{(V, U) | U ∈ 𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W}`
  of the variational problem on `W`, on the space of all data.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_univ`, `containsΩOneBonds_univ`: the torus
  satisfies the conditions of a support, so that the results on the minimiser on a support apply
  to the minimiser of the torus.
* `CoreLean.WilsonLoop.exists_isMinimal_isAxialGaugeOn`: for regular data there is a minimal field
  in the axial gauge, in `𝔘_W(B₃ ε₁)`.
* `CoreLean.WilsonLoop.isMinimal_axialMinimiser`,
  `CoreLean.WilsonLoop.isAxialGaugeOn_axialMinimiser`,
  `CoreLean.WilsonLoop.axialMinimiser_mem_regularFields`: the minimiser is minimal, in the axial
  gauge, and in `𝔘_W(B₃ ε₁)` when the data are regular with the constant `ε₁ ≤ a^v_1`.
* `CoreLean.WilsonLoop.eq_axialMinimiser`: it is the only minimal field in the axial gauge.
* `CoreLean.WilsonLoop.isClosed_minimiserGraph`: the graph of the variational problem is closed.
* `CoreLean.WilsonLoop.measurable_axialMinimiser`,
  `CoreLean.WilsonLoop.measurable_axialMinimiser_of_le`: it is a Borel function of the data.

## Implementation notes

* **Hypotheses.**  The statements assume the conclusion of `thm:minimiser` with (i′) on `W` as the
  hypothesis `MinimalOrbit` (which holds at the Core's numbers on every support,
  `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimalOrbit`), that every bond with an end
  in `Ω₁` is a bond of `W` (so that a transformation of `𝒢_𝐁` acts on the continuation of a field of
  `W` as on the field), and for the invariance of `𝔙_W(V)` under `𝒢_𝐁`
  (`CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges`) that `W` contains the blocks of its
  layer bonds and `2L ≤ RM`.  The measurability assumes in addition that `𝔘_W(a^v_0) ∩ 𝔙_W(V)` lies
  in the domain `𝒪_W` of the averages, which holds for `a^v_0 ≤ c₂`
  (`CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain`).
* **Off the hypotheses** (data not regular with the constant `a^v_1`, or no minimal field in the
  axial gauge) the value is the trivial field `1`, a junk value: the Core defines the minimiser only
  for regular data.
* **The definition** chooses a minimal field in the axial gauge when there is one; under the
  hypotheses it is unique (`eq_axialMinimiser`), so the choice is no choice.
* **Measurability.**  The minimisers of the action on the fibres of the closed graph
  `minimiserGraph` form a Borel set (the marginal infimum is lower semicontinuous,
  `SetRel.lowerSemicontinuous_fiberInf`), and so do the fields in the axial gauge
  (`CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGauge`); the minimiser picks the only point
  of their intersection over each regular datum, and its graph is Borel.  The data and the fields
  form standard Borel spaces (a compact gauge group is Polish,
  `CoreLean.WilsonLoop.GaugeGroup.instPolishSpaceCarrier`), so the Borel graph theorem applies
  (`measurable_of_unique_mem_measurableSet`).  The Core leaves the measurability of the minimiser
  implicit (it is used in the integrals of the steps).

## References

* Core, `def:regular-fields`, `def:minimal`, `thm:minimiser`(i), (ii), `def:support`,
  `thm:support`, `def:axial-gauge`, `lem:axial-representative`, `def:cube-minimiser`(ii),
  `def:density`(i).
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The gauge transformations of `𝒢_𝐁` on the continuation of a field -/

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- Every bond with an end in `Ω₁` is a bond of `W`: the property of a support which the proof of
`lem:support` uses ("a bond which is not a bond of `W` has no end in `Ω₁`"). -/
def ContainsΩOneBonds : Prop :=
  ∀ b : Fin 4 × Site S.size, b.2 ∈ D.Ω 1 ∨ b.2 + unit _ b.1 ∈ D.Ω 1 → b ∈ bondsIn W

variable {D W}

/-- The torus is a support which contains the bonds with an end in `Ω₁`. -/
theorem containsΩOneBonds_univ : D.ContainsΩOneBonds Finset.univ := fun b _ ↦ by
  rw [bondsIn_univ]
  exact Finset.mem_univ b

/-- The torus is a support which contains the blocks of the layers. -/
theorem containsLayerBlocks_univ : D.ContainsLayerBlocks Finset.univ :=
  fun _ _ _ _ _ _ ↦ Finset.subset_univ _

/-- A transformation of `𝒢_𝐁` is `1` off `Ω₁`: every point of `Ω₀ \ Ω₁` is a point of the layer
`Γ₀` of the determining set. -/
theorem apply_eq_one_of_mem_detGauges {u : GaugeTransform G.carrier S.size}
    (hu : u ∈ D.detGauges G) {x : Site S.size} (hx : x ∉ D.Ω 1) : ⇑u x = 1 := by
  have hmem : (S.cells 0 (Nat.zero_le _)).cubeOf x ∈ D.layer 0 (Nat.zero_le _) := by
    rw [D.mem_layer, Scales.centre_cubeOf_zero, D.Ω_zero]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
  have h := hu 0 (Nat.zero_le _) _ hmem
  rwa [Scales.centre_cubeOf_zero] at h

/-- If every bond with an end in `Ω₁` is a bond of `W`, a transformation of `𝒢_𝐁` acts on the
continuation of a field on `W` by any background as on the field. -/
theorem ContainsΩOneBonds.extend_gauge (hW : D.ContainsΩOneBonds W)
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) (B : GField G S.size)
    (U : SupportField G W) : (U.gauge ⇑u).extend B = (U.extend B).gauge ⇑u := by
  funext μ x
  by_cases h : (μ, x) ∈ bondsIn W
  · simp [SupportField.extend, h, SupportField.gauge, GField.gauge]
  · have h1 : x ∉ D.Ω 1 := fun hx ↦ h (hW (μ, x) (Or.inl hx))
    have h2 : x + unit _ μ ∉ D.Ω 1 := fun hx ↦ h (hW (μ, x) (Or.inr hx))
    simp only [SupportField.extend, h, dite_false, GField.gauge]
    rw [apply_eq_one_of_mem_detGauges hu h1, apply_eq_one_of_mem_detGauges hu h2]
    simp

/-- A support contains the bonds with an end in `Ω₁` (Core, the proof of `lem:support`), for
`R₂ ≥ 1`. -/
theorem Support.containsΩOneBonds {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (W : D.Support eM₁ heM₁ R₂) (hR₂ : 0 < R₂) : D.ContainsΩOneBonds W.sites := by
  have hd := dinf_add_unit (n := S.size)
  rintro ⟨μ, x⟩ (h | h) <;> refine mem_bondsIn.2 ⟨?_, ?_⟩
  · exact W.Ω_one_subset h
  · exact W.mem_of_dinf_le_one hR₂ h (hd x μ)
  · exact W.mem_of_dinf_le_one hR₂ h (by rw [Blocks.dinf_comm]; exact hd x μ)
  · exact W.Ω_one_subset h

/-! ### The axial gauge of a field on `W` -/

variable [CompactSpace G.carrier] {r : ℝ} (D W) (𝔱 : TransportRule G S)
  (hr : G.IsLogRadius r)

/-- A field on `W` is **in the axial gauge** (Core, `def:axial-gauge`, on a support by
`thm:support`) if its continuation by the datum `V₀` is.  The Core's notion is intrinsic to `W`;
the two agree once the continuation is shown not to matter, which needs the locality of the
averages `fieldAverage` (not yet proved; the transports are local by `transport_congr`). -/
def IsAxialGaugeOn (V : Data G S) (U : SupportField G W) : Prop :=
  D.IsAxialGauge 𝔱 hr (U.extend V.background)

variable {D W 𝔱 hr}

/-- **`lem:axial-representative` on `W`, existence**: every orbit of `𝒢_𝐁` of fields on `W`
contains a field in the axial gauge. -/
theorem ContainsΩOneBonds.exists_isAxialGaugeOn_gauge (hW : D.ContainsΩOneBonds W) (V : Data G S)
    (U : SupportField G W) :
    ∃ u ∈ D.detGauges G, D.IsAxialGaugeOn W 𝔱 hr V (U.gauge ⇑u) := by
  have hu := D.axialRep_mem_detGauges (𝔱 := 𝔱) (hr := hr) (U.extend V.background)
  refine ⟨_, hu, ?_⟩
  rw [IsAxialGaugeOn, hW.extend_gauge hu]
  exact D.isAxialGauge_gauge_axialRep _

/-- **`lem:axial-representative` on `W`, uniqueness**: two fields in the axial gauge in one orbit
of `𝒢_𝐁` are equal. -/
theorem ContainsΩOneBonds.gauge_eq_self (hW : D.ContainsΩOneBonds W) {V : Data G S}
    {U : SupportField G W} {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G)
    (hU : D.IsAxialGaugeOn W 𝔱 hr V U) (hUu : D.IsAxialGaugeOn W 𝔱 hr V (U.gauge ⇑u)) :
    U.gauge ⇑u = U := by
  rw [IsAxialGaugeOn, hW.extend_gauge hu] at hUu
  have h := D.gauge_eq_self_of_isAxialGauge hu hU hUu
  rw [← hW.extend_gauge hu] at h
  simpa only [SupportField.restrict_extend] using congrArg (SupportField.restrict W) h

end DomainSeq

/-! ### The minimiser in the axial gauge -/

section Minimiser

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ)

open scoped Classical in
/-- **The minimiser in the axial gauge** (Core, `thm:minimiser`(i), (ii) with
`lem:axial-representative`, on `W` by `thm:support`; `def:cube-minimiser`(ii), `def:density`(i)):
for data `V` regular on `W` with the constant `a^v_1`, the field on `W` which is minimal in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` and in the axial gauge for the rule `𝔱`.  Under the hypotheses of
`thm:minimiser` it exists and is unique (`isMinimal_axialMinimiser`, `eq_axialMinimiser`); off
them the value is the trivial field `1`, a junk value. -/
def axialMinimiser (V : Data G S) : SupportField G W :=
  if h : IsRegularData hr D W V a₁v ∧
      ∃ U, IsMinimal hr D W hG a₀v V U ∧ D.IsAxialGaugeOn W 𝔱 hr V U then h.2.choose
  else 1

variable {hr D W hG 𝔱 a₀v a₁v}

/-- For data which are not regular with the constant `a^v_1` the minimiser is the junk value `1`. -/
theorem axialMinimiser_of_not_isRegularData {V : Data G S} (hV : ¬IsRegularData hr D W V a₁v) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = 1 := by
  unfold axialMinimiser
  split_ifs with h
  exacts [absurd h.1 hV, rfl]

/-- `axialMinimiser` is minimal and in the axial gauge as soon as such a field exists. -/
theorem axialMinimiser_spec {V : Data G S} (hV : IsRegularData hr D W V a₁v)
    (h : ∃ U, IsMinimal hr D W hG a₀v V U ∧ D.IsAxialGaugeOn W 𝔱 hr V U) :
    IsMinimal hr D W hG a₀v V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) ∧
      D.IsAxialGaugeOn W 𝔱 hr V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) := by
  unfold axialMinimiser
  split_ifs with h'
  exacts [h'.2.choose_spec, absurd ⟨hV, h⟩ h']

variable [NeZero R]

omit [NeZero R] in
/-- `𝒢_𝐁` preserves the minimal fields: `𝔙_W(V^u) = 𝔙_W(V)` for `u ∈ 𝒢_𝐁`
(`fieldsWithData_gauge_of_mem_detGauges`) and `lem:problem-covariance`. -/
theorem IsMinimal.gauge_of_mem_detGauges [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) {α : ℝ} {V : Data G S} {U : SupportField G W}
    (hU : IsMinimal hr D W hG α V U) {u : GaugeTransform G.carrier S.size}
    (hu : u ∈ D.detGauges G) : IsMinimal hr D W hG α V (U.gauge ⇑u) := by
  have h := (isMinimal_gauge_iff hr D W hGc hconn hG α V U ⇑u).2 hU
  have hV : fieldsWithData hr D W (V.gauge ⇑u) = fieldsWithData hr D W V :=
    fieldsWithData_gauge_of_mem_detGauges hr hRM hWL V hu
  rwa [IsMinimal, constraintSet, hV] at h

variable {B₃ : ℝ}

/-- **Existence of a minimal field in the axial gauge** (`thm:minimiser`(i) with
`lem:axial-representative`): for data regular with a constant `0 ≤ ε₁ ≤ a^v_1` there is a minimal
field in the axial gauge in `𝔘_W(B₃ ε₁)`. -/
theorem exists_isMinimal_isAxialGaugeOn [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) :
    ∃ U ∈ regularFields D W hG (B₃ * ε₁), IsMinimal hr D W hG a₀v V U ∧
      D.IsAxialGaugeOn W 𝔱 hr V U := by
  obtain ⟨U, hUr, hmin, -⟩ := H.criticalOrbit V ε₁ hε₁₀ hε₁ hV
  obtain ⟨u, hu, hax⟩ := hW.exists_isAxialGaugeOn_gauge (𝔱 := 𝔱) (hr := hr) V U
  exact ⟨U.gauge ⇑u, gauge_mem_regularFields hGc hconn hUr u,
    hmin.gauge_of_mem_detGauges hGc hconn hRM hWL hu, hax⟩

/-- **The minimiser is minimal and in the axial gauge** for data regular with the constant
`a^v_1 ≥ 0`. -/
theorem axialMinimiser_isMinimal_isAxialGaugeOn [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) :
    IsMinimal hr D W hG a₀v V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) ∧
      D.IsAxialGaugeOn W 𝔱 hr V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  let ⟨U, _, hU⟩ := exists_isMinimal_isAxialGaugeOn hGc hconn hRM hWL hW H ha₁ le_rfl hV
  axialMinimiser_spec hV ⟨U, hU⟩

/-- **The minimiser is minimal** (`thm:minimiser`(i)). -/
theorem isMinimal_axialMinimiser [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) :
    IsMinimal hr D W hG a₀v V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  (axialMinimiser_isMinimal_isAxialGaugeOn hGc hconn hRM hWL hW H ha₁ hV).1

/-- **The minimiser is in the axial gauge** (`def:axial-gauge`). -/
theorem isAxialGaugeOn_axialMinimiser [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) :
    D.IsAxialGaugeOn W 𝔱 hr V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  (axialMinimiser_isMinimal_isAxialGaugeOn hGc hconn hRM hWL hW H ha₁ hV).2

/-- **Uniqueness** (`thm:minimiser`(ii) with (i′) and `lem:axial-representative`): a minimal field
in the axial gauge for regular data is the minimiser. -/
theorem eq_axialMinimiser [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U)
    (hax : D.IsAxialGaugeOn W 𝔱 hr V U) : U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V := by
  obtain ⟨hmin, hax'⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hGc hconn hRM hWL hW H
    ha₁ hV
  obtain ⟨u, hu, hUu⟩ := DomainSeq.mem_orbit_detGauges_iff.1
    (H.isMinimal_orbit V a₁v ha₁ le_rfl hV _ U hmin hU)
  rw [hUu] at hax ⊢
  exact hW.gauge_eq_self hu hax' hax

/-- **Uniqueness among the critical fields** (`thm:minimiser`(ii) with
`lem:axial-representative`): a critical field of `𝔘_W(a^v_0) ∩ 𝔙_W(V)` (`def:minimal`(i)) in the
axial gauge, for regular data, is the minimiser. -/
theorem eq_axialMinimiser_of_isCritical [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) {U : SupportField G W} (hU : IsCritical hr D W hG a₀v V U)
    (hax : D.IsAxialGaugeOn W 𝔱 hr V U) : U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V := by
  obtain ⟨hmin, hax'⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hGc hconn hRM hWL hW H
    ha₁ hV
  obtain ⟨U₀, -, hmin₀, horb⟩ := H.criticalOrbit V a₁v ha₁ le_rfl hV
  have hU₀ : U ∈ MulAction.orbit (D.detGauges G) U₀ := horb ▸ hU
  rw [← MulAction.orbit_eq_iff.2 (H.isMinimal_orbit V a₁v ha₁ le_rfl hV _ _ hmin₀ hmin)] at hU₀
  obtain ⟨u, hu, hUu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hU₀
  rw [hUu] at hax ⊢
  exact hW.gauge_eq_self hu hax' hax

/-- **The minimiser is in `𝔘_W(B₃ ε₁)`** (`thm:minimiser`(i)) for data regular with a constant
`0 ≤ ε₁ ≤ a^v_1`. -/
theorem axialMinimiser_mem_regularFields [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V ∈ regularFields D W hG (B₃ * ε₁) := by
  obtain ⟨U, hUr, hU, hax⟩ :=
    exists_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hGc hconn hRM hWL hW H hε₁₀ hε₁ hV
  rw [← eq_axialMinimiser hGc hconn hRM hWL hW H (hε₁₀.trans hε₁) (hV.mono hε₁) hU hax]
  exact hUr

end Minimiser

/-! ### The minimiser is a Borel function of the data -/

section Measurability

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **The graph of the variational problem on `W`**, on the space of all data: the pairs `(V, U)`
with `U ∈ 𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` (Core, `def:minimal`, `def:support`), where `𝒪_W`
(`CoreLean.WilsonLoop.avgDomainOn`) is the domain on which the averages read by the constraints
are continuous.  Where `𝔘_W(α) ∩ 𝔙_W(V) ⊆ 𝒪_W` its fibre over `V` is the constraint set of the
Core (`mk_mem_minimiserGraph_iff`). -/
def minimiserGraph (α : ℝ) : SetRel (Data G S) (SupportField G W) :=
  {p | p.2 ∈ constraintSet hr D W hG α p.1 ∩ avgDomainOn hr D W p.1}

/-- **The graph of the variational problem is closed.**  The averages read by the constraints are
continuous on `𝒪_W` (`CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain`), and the
continuation of a field by the datum `V₀` is continuous in both. -/
theorem isClosed_minimiserGraph (α : ℝ) : IsClosed (minimiserGraph hr D W hG α) := by
  set E : Data G S × SupportField G W → GField G S.size := fun p ↦ p.2.extend p.1.background
    with hE_def
  have hE : Continuous E := SupportField.continuous_extend_prod.comp
    ((Data.continuous_background.comp continuous_fst).prodMk continuous_snd)
  set K := {p : Data G S × SupportField G W | E p ∈ layerAvgDomain hr D W}
  have hK : IsClosed K := (isClosed_layerAvgDomain hr D W).preimage hE
  have e : minimiserGraph hr D W hG α = (K ∩ {p | ∀ i (hi : i ≤ S.k),
      ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W →
        (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
          fieldAverage S hr i hi (E p) b.1 b.2 = p.1 i b.1 b.2}) ∩
      Prod.snd ⁻¹' regularFields D W hG α := by
    ext p
    simp only [minimiserGraph, constraintSet, fieldsWithData, avgDomainOn, K, hE_def,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [e]
  refine IsClosed.inter ?_ ((isClosed_regularFields D W hG α).preimage continuous_snd)
  simp only [Set.ofPred_forall]
  refine isClosed_inter_iInter_of_inter hK fun i ↦ isClosed_inter_iInter_of_inter hK fun hi ↦
    isClosed_inter_iInter_of_inter hK fun b ↦ isClosed_inter_iInter_of_inter hK fun hb ↦
    isClosed_inter_iInter_of_inter hK fun hb1 ↦ isClosed_inter_iInter_of_inter hK fun hb2 ↦ ?_
  refine isClosed_inter_setOf_eq hK ?_ ?_
  · exact (continuousOn_fieldAverage_layerAvgDomain hi hb hb1 hb2).comp
      hE.continuousOn fun p hp ↦ hp
  · exact ((continuous_apply b.2).comp ((continuous_apply b.1).comp
      ((continuous_apply i).comp continuous_fst))).continuousOn

variable {hr D W hG}

/-- Where the constraint set lies in `𝒪_W`, the fibre of the graph is the constraint set
`𝔘_W(α) ∩ 𝔙_W(V)` of the Core. -/
theorem mk_mem_minimiserGraph_iff {α : ℝ} {V : Data G S}
    (hO : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V) {U : SupportField G W} :
    (V, U) ∈ minimiserGraph hr D W hG α ↔ U ∈ constraintSet hr D W hG α V :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, hO h⟩⟩

/-- Where the constraint set lies in `𝒪_W`, the minimisers of the action on the fibre of the graph
are the minimal fields of `def:minimal`(ii). -/
theorem mem_fiberArgmin_minimiserGraph_iff {α : ℝ} {V : Data G S}
    (hO : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V) {U : SupportField G W} :
    U ∈ (minimiserGraph hr D W hG α).fiberArgmin (fun U ↦ (U.action : EReal)) V ↔
      IsMinimal hr D W hG α V U := by
  have hf : Prod.mk V ⁻¹' minimiserGraph hr D W hG α = constraintSet hr D W hG α V :=
    Set.ext fun _ ↦ mk_mem_minimiserGraph_iff hO
  rw [SetRel.mem_fiberArgmin_iff_isMinOn, hf, mk_mem_minimiserGraph_iff hO, IsMinimal]
  exact and_congr_right fun _ ↦ by simp only [isMinOn_iff, EReal.coe_le_coe_iff]

/-- Where every constraint set lies in `𝒪_W`, the pairs `(V, U)` with `U` minimal for `V` and in
the axial gauge form a Borel set. -/
theorem measurableSet_isMinimal_isAxialGaugeOn (𝔱 : TransportRule G S) {α : ℝ}
    (hO : ∀ V, constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V) :
    MeasurableSet {p : Data G S × SupportField G W |
      IsMinimal hr D W hG α p.1 p.2 ∧ D.IsAxialGaugeOn W 𝔱 hr p.1 p.2} := by
  have hA : Continuous fun U : SupportField G W ↦ (U.action : EReal) :=
    continuous_coe_real_ereal.comp SupportField.continuous_action
  have hm : Measurable ((minimiserGraph hr D W hG α).fiberInf fun U ↦ (U.action : EReal)) :=
    (SetRel.lowerSemicontinuous_fiberInf (isClosed_minimiserGraph hr D W hG α)
      hA.lowerSemicontinuous).measurable
  have hE : Continuous fun p : Data G S × SupportField G W ↦ p.2.extend p.1.background :=
    SupportField.continuous_extend_prod.comp
      ((Data.continuous_background.comp continuous_fst).prodMk continuous_snd)
  have e : {p : Data G S × SupportField G W |
      IsMinimal hr D W hG α p.1 p.2 ∧ D.IsAxialGaugeOn W 𝔱 hr p.1 p.2} =
      (minimiserGraph hr D W hG α ∩ {p | (p.2.action : EReal) ≤
        (minimiserGraph hr D W hG α).fiberInf (fun U ↦ (U.action : EReal)) p.1}) ∩
      (fun p : Data G S × SupportField G W ↦ p.2.extend p.1.background) ⁻¹'
        {F | D.IsAxialGauge 𝔱 hr F} := by
    ext ⟨V, U⟩
    simp only [Set.mem_ofPred_eq, ← mem_fiberArgmin_minimiserGraph_iff (hO V),
      SetRel.fiberArgmin_eq]
    rfl
  rw [e]
  exact ((isClosed_minimiserGraph hr D W hG α).measurableSet.inter
    (measurableSet_le (hA.measurable.comp measurable_snd) (hm.comp measurable_fst))).inter
    (hE.measurable (D.measurableSet_isAxialGauge 𝔱 hr))

/-- For `0 ≤ α ≤ c₂` the constraint set `𝔘_W(α) ∩ 𝔙_W(V)` lies in the domain `𝒪_W` of the
averages, for a sequence with `2L ≤ RM` and a set `W` containing the blocks of its layer bonds
(`CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain`). -/
theorem constraintSet_subset_avgDomainOn [NeZero N] (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (V : Data G S) : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V :=
  fun _ hU ↦ hWL.extend_mem_layerAvgDomain hr hRM hG hα hc hU.1 V.background

variable {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ} [NeZero R]

/-- **The minimiser is a Borel function of the data** (implicit in the Core, which integrates
functions of it): under the hypotheses of `eq_axialMinimiser`, and if every constraint set
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` lies in the domain `𝒪_W` of the averages
(`constraintSet_subset_avgDomainOn` for `0 ≤ a^v_0 ≤ c₂`). -/
theorem measurable_axialMinimiser [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    (hO : ∀ V, constraintSet hr D W hG a₀v V ⊆ avgDomainOn hr D W V) :
    Measurable (axialMinimiser hr D W hG 𝔱 a₀v a₁v) :=
  measurable_of_unique_mem_measurableSet (measurableSet_isMinimal_isAxialGaugeOn 𝔱 hO)
    (measurableSet_isRegularData hr D W (d := fun V ↦ V) (fun i ↦ measurable_pi_apply i) a₁v)
    (fun _ hV ↦ axialMinimiser_isMinimal_isAxialGaugeOn hGc hconn hRM hWL hW H ha₁ hV)
    (fun _ hV _ hU ↦ eq_axialMinimiser hGc hconn hRM hWL hW H ha₁ hV hU.1 hU.2)
    (fun _ hV ↦ axialMinimiser_of_not_isRegularData hV)

/-- **The minimiser is a Borel function of the data**, for `0 ≤ a^v_0 ≤ c₂`. -/
theorem measurable_axialMinimiser_of_le [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (ha₀ : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r S.L) :
    Measurable (axialMinimiser hr D W hG 𝔱 a₀v a₁v) :=
  measurable_axialMinimiser hGc hconn hRM hWL hW H ha₁
    (constraintSet_subset_avgDomainOn hRM hWL ha₀ hc)

end Measurability

end WilsonLoop

end CoreLean
