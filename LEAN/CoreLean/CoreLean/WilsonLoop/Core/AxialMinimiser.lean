module

public import CoreLean.WilsonLoop.Core.AxialGauge
public import CoreLean.WilsonLoop.Core.CriticalCovariance
public import CoreLean.WilsonLoop.Core.CubeTest
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConst
public import CoreLean.WilsonLoop.GaugeGroup.Polish

/-!
# The minimiser in the axial gauge, as a measurable function of the data

`thm:minimiser`(i), (ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), on a
support by `thm:support`, gives for regular data `V` a minimal configuration, unique up to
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
* `CoreLean.WilsonLoop.measurableAxialMinimiser`: the minimiser if it is a measurable function of
  the data, and `1` otherwise; measurable with no hypothesis, and the minimiser under the
  hypotheses of the measurability (`measurableAxialMinimiser_eq_of_le`).
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp` bundles the hypotheses for uniqueness
  in the axial gauge, covariance and measurability from `thm:minimiser`(i), (ii).
* `CoreLean.WilsonLoop.DomainSeq.MinimiserHyp` adds the hypotheses for continuity up to gauge
  used in `Core/FreeMinimiserContinuity.lean`.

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
* `CoreLean.WilsonLoop.isAxialMinimiserDefined_iff_isRegularData` identifies the domain of the
  minimiser with the data regular with constant `a^v_1`.
* `CoreLean.WilsonLoop.eq_axialMinimiser`: it is the only minimal field in the axial gauge.
* `CoreLean.WilsonLoop.axialMinimiser_one`: the minimiser of the trivial data is the trivial field,
  for a rule which transports the trivial field trivially (`TransportRule.TransportsOne`).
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
  `minimiserGraph` (`Core/MinimiserExistence.lean`) form a Borel set (the marginal infimum is
  lower semicontinuous, `SetRel.lowerSemicontinuous_fiberInf`), and so do the fields in the
  axial gauge (`CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGauge`); the minimiser picks
  the only point of their intersection over each regular datum, and its graph is Borel.  The
  data and the fields form standard Borel spaces (a compact gauge group is Polish,
  `CoreLean.GaugeGroup.instPolishSpaceCarrier`), so the Borel graph theorem applies
  (`measurable_of_unique_mem_measurableSet`).  The Core leaves the measurability of the minimiser
  implicit (it is used in the integrals of the steps).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Given `MinimalOrbit` (`thm:minimiser`, proved for a connected group in
  `exists_isMinimalOrbit`), the uniqueness of the minimiser in the axial gauge and its measurability
  follow with no further use of the connectedness: the covariance of the problem
  (`CoreLean.WilsonLoop.isMinimal_gauge_iff`) needs none.

## References

* Core, `def:regular-fields`, `def:minimal`, `thm:minimiser`(i), (ii), `def:support`,
  `thm:support`, `def:axial-gauge`, `lem:axial-representative`, `def:cube-minimiser`(ii),
  `def:density`(i).
-/

@[expose] public section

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

/-- If every bond with an end in `Ω₁` is a bond of `W`, then `Ω₁ ⊆ W`. -/
theorem ContainsΩOneBonds.Ω_one_subset (hW : D.ContainsΩOneBonds W) : D.Ω 1 ⊆ W :=
  fun x hx ↦ (mem_bondsIn.1 (hW (0, x) (Or.inl hx))).1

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

/-- **A set which contains the `a₀`-neighbourhood of `Ω₁` contains the bonds with an end in `Ω₁`**
(Core, the proof of `lem:support`). -/
theorem containsΩOneBonds_of_mem_of_dinf_le
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 1 → x ∈ W) : D.ContainsΩOneBonds W := by
  have hd := dinf_add_unit (n := S.size)
  rintro ⟨μ, x⟩ (h | h) <;> refine mem_bondsIn.2 ⟨?_, ?_⟩
  · exact hW x x h (by simp)
  · exact hW _ x h (hd x μ)
  · exact hW x _ h (by rw [Blocks.dinf_comm]; exact hd x μ)
  · exact hW _ _ h (by simp)

/-- **A set with the collar of the width `2 a₁` about `Ω₁` contains the bonds with an end in
`Ω₁`** (Core, the proof of `lem:support`). -/
theorem HasCollar.containsΩOneBonds (hW : D.HasCollar W) : D.ContainsΩOneBonds W :=
  containsΩOneBonds_of_mem_of_dinf_le fun x y hy hxy ↦
    hW x y hy (hxy.trans (Nat.mul_pos (by decide) S.L_pos))

/-- A support contains the bonds with an end in `Ω₁` (Core, the proof of `lem:support`), for
`R₂ ≥ 1`. -/
theorem Support.containsΩOneBonds {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (W : D.Support eM₁ heM₁ R₂) (hR₂ : 0 < R₂) : D.ContainsΩOneBonds W.sites :=
  containsΩOneBonds_of_mem_of_dinf_le fun _ _ hy hxy ↦ W.mem_of_dinf_le_one hR₂ hy hxy

/-! ### The axial gauge of a field on `W` -/

variable [CompactSpace G.carrier] {r : ℝ} (D W) (𝔱 : TransportRule G S)
  (hr : G.IsLogRadius r)

/-- A field on `W` is **in the axial gauge** (Core, `def:axial-gauge`, on a support by
`thm:support`) if its continuation by the datum `V₀` is.  The Core's notion is intrinsic to `W`;
the two agree, because on every `W ⊇ Ω₁` the axial gauge of the continuation does not depend on
the continuation (`DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset`, `Core/MinimiserLocality.lean`),
and every support contains `Ω₁` (`DomainSeq.Support.Ω_one_subset`). -/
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

/-- **The minimiser in the axial gauge is defined** (Core, `thm:minimiser`(i), (ii) with
`lem:axial-representative`, `def:cube-minimiser`(ii)): the data `V` are regular on `W` with the
constant `a^v_1`, and there is a field on `W` which is minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` and in
the axial gauge for the rule `𝔱`. -/
def IsAxialMinimiserDefined (V : Data G S) : Prop :=
  IsRegularData hr D W V a₁v ∧ ∃ U, IsMinimal hr D W hG a₀v V U ∧ D.IsAxialGaugeOn W 𝔱 hr V U

open scoped Classical in
/-- **The minimiser in the axial gauge** (Core, `thm:minimiser`(i), (ii) with
`lem:axial-representative`, on `W` by `thm:support`; `def:cube-minimiser`(ii), `def:density`(i)):
for data `V` regular on `W` with the constant `a^v_1`, the field on `W` which is minimal in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` and in the axial gauge for the rule `𝔱`.  Under the hypotheses of
`thm:minimiser` it exists and is unique (`isMinimal_axialMinimiser`, `eq_axialMinimiser`); off
them (`IsAxialMinimiserDefined`) the value is the trivial field `1`, a junk value. -/
def axialMinimiser (V : Data G S) : SupportField G W :=
  if h : IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V then h.2.choose else 1

variable {hr D W hG 𝔱 a₀v a₁v}

/-- Where it is not defined, the minimiser is the junk value `1`. -/
theorem axialMinimiser_of_not {V : Data G S}
    (hV : ¬IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = 1 := by
  simp only [axialMinimiser, hV, ↓reduceDIte]

/-- For data which are not regular with the constant `a^v_1` the minimiser is the junk value `1`. -/
theorem axialMinimiser_of_not_isRegularData {V : Data G S} (hV : ¬IsRegularData hr D W V a₁v) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V = 1 :=
  axialMinimiser_of_not fun h ↦ hV h.1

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
theorem IsMinimal.gauge_of_mem_detGauges (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) {α : ℝ} {V : Data G S} {U : SupportField G W}
    (hU : IsMinimal hr D W hG α V U) {u : GaugeTransform G.carrier S.size}
    (hu : u ∈ D.detGauges G) : IsMinimal hr D W hG α V (U.gauge ⇑u) := by
  have h := (isMinimal_gauge_iff hr D W hG α V U ⇑u).2 hU
  have hV : fieldsWithData hr D W (V.gauge ⇑u) = fieldsWithData hr D W V :=
    fieldsWithData_gauge_of_mem_detGauges hr hRM hWL V hu
  rwa [IsMinimal, constraintSet, hV] at h

variable {B₃ : ℝ}

/-- **Existence of a minimal field in the axial gauge** (`thm:minimiser`(i) with
`lem:axial-representative`): for data regular with a constant `0 ≤ ε₁ ≤ a^v_1` there is a minimal
field in the axial gauge in `𝔘_W(B₃ ε₁)`. -/
theorem exists_isMinimal_isAxialGaugeOn (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) :
    ∃ U ∈ regularFields D W hG (B₃ * ε₁), IsMinimal hr D W hG a₀v V U ∧
      D.IsAxialGaugeOn W 𝔱 hr V U := by
  obtain ⟨U, hUr, hmin, -⟩ := H.criticalOrbit V ε₁ hε₁₀ hε₁ hV
  obtain ⟨u, hu, hax⟩ := hW.exists_isAxialGaugeOn_gauge (𝔱 := 𝔱) (hr := hr) V U
  exact ⟨U.gauge ⇑u, gauge_mem_regularFields hUr u,
    hmin.gauge_of_mem_detGauges hRM hWL hu, hax⟩

/-- **The minimiser is minimal and in the axial gauge** for data regular with the constant
`a^v_1 ≥ 0`. -/
theorem axialMinimiser_isMinimal_isAxialGaugeOn (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) :
    IsMinimal hr D W hG a₀v V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) ∧
      D.IsAxialGaugeOn W 𝔱 hr V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  let ⟨U, _, hU⟩ := exists_isMinimal_isAxialGaugeOn hRM hWL hW H ha₁ le_rfl hV
  axialMinimiser_spec hV ⟨U, hU⟩

/-- **The minimiser is minimal** (`thm:minimiser`(i)). -/
theorem isMinimal_axialMinimiser (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) :
    IsMinimal hr D W hG a₀v V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  (axialMinimiser_isMinimal_isAxialGaugeOn hRM hWL hW H ha₁ hV).1

/-- **The minimiser is in the axial gauge** (`def:axial-gauge`). -/
theorem isAxialGaugeOn_axialMinimiser (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) :
    D.IsAxialGaugeOn W 𝔱 hr V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  (axialMinimiser_isMinimal_isAxialGaugeOn hRM hWL hW H ha₁ hV).2

/-- **Uniqueness** (`thm:minimiser`(ii) with (i′) and `lem:axial-representative`): a minimal field
in the axial gauge for regular data is the minimiser. -/
theorem eq_axialMinimiser (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U)
    (hax : D.IsAxialGaugeOn W 𝔱 hr V U) : U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V := by
  obtain ⟨hmin, hax'⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hWL hW H
    ha₁ hV
  obtain ⟨u, hu, hUu⟩ := DomainSeq.mem_orbit_detGauges_iff.1
    (H.isMinimal_orbit V a₁v ha₁ le_rfl hV _ U hmin hU)
  rw [hUu] at hax ⊢
  exact hW.gauge_eq_self hu hax' hax

/-- **Uniqueness among the critical fields** (`thm:minimiser`(ii) with
`lem:axial-representative`): a critical field of `𝔘_W(a^v_0) ∩ 𝔙_W(V)` (`def:minimal`(i)) in the
axial gauge, for regular data, is the minimiser. -/
theorem eq_axialMinimiser_of_isCritical (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) {U : SupportField G W} (hU : IsCritical hr D W hG a₀v V U)
    (hax : D.IsAxialGaugeOn W 𝔱 hr V U) : U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V := by
  obtain ⟨hmin, hax'⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hWL hW H
    ha₁ hV
  obtain ⟨U₀, -, hmin₀, horb⟩ := H.criticalOrbit V a₁v ha₁ le_rfl hV
  have hU₀ : U ∈ MulAction.orbit (D.detGauges G) U₀ := horb ▸ hU
  rw [← MulAction.orbit_eq_iff.2 (H.isMinimal_orbit V a₁v ha₁ le_rfl hV _ _ hmin₀ hmin)] at hU₀
  obtain ⟨u, hu, hUu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hU₀
  rw [hUu] at hax ⊢
  exact hW.gauge_eq_self hu hax' hax

/-- **The minimiser is in `𝔘_W(B₃ ε₁)`** (`thm:minimiser`(i)) for data regular with a constant
`0 ≤ ε₁ ≤ a^v_1`. -/
theorem axialMinimiser_mem_regularFields (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V ∈ regularFields D W hG (B₃ * ε₁) := by
  obtain ⟨U, hUr, hU, hax⟩ :=
    exists_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hWL hW H hε₁₀ hε₁ hV
  rw [← eq_axialMinimiser hRM hWL hW H (hε₁₀.trans hε₁) (hV.mono hε₁) hU hax]
  exact hUr

/-- **The minimiser of the trivial data is the trivial field** (Core, `thm:minimiser`(ii) with
`lem:axial-representative`, at `V = 1`: the base point `U_0 = 1` of `eq:moved-minimiser` at the
trivial base): `1` is minimal for the trivial data (`isMinimal_one`) and in the axial gauge of
every rule which transports the trivial field trivially (`DomainSeq.isAxialGauge_one`, the mean
rule by `TransportRule.mean_transportsOne`), so it is the minimiser (`eq_axialMinimiser`). -/
theorem axialMinimiser_one [NeZero N]
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₀ : 0 ≤ a₀v) (ha₁ : 0 ≤ a₁v)
    (h𝔱 : 𝔱.TransportsOne) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v 1 = 1 := by
  refine (eq_axialMinimiser hRM hWL hW H ha₁
    ((isRegularData_one hr D W).mono ha₁) (isMinimal_one hr D W hG ha₀) ?_).symm
  rw [DomainSeq.IsAxialGaugeOn, Data.background_one, SupportField.extend_one_one]
  exact D.isAxialGauge_one 𝔱 hr h𝔱

end Minimiser

/-! ### The minimiser is a Borel function of the data -/

section Measurability

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput)

variable {hr D W hG}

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
    (Data.continuous_background.comp continuous_fst).supportFieldExtend continuous_snd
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
theorem measurable_axialMinimiser (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    (hO : ∀ V, constraintSet hr D W hG a₀v V ⊆ avgDomainOn hr D W V) :
    Measurable (axialMinimiser hr D W hG 𝔱 a₀v a₁v) :=
  measurable_of_unique_mem_measurableSet (measurableSet_isMinimal_isAxialGaugeOn 𝔱 hO)
    (measurableSet_isRegularData hr D W (d := fun V ↦ V) (fun i ↦ measurable_pi_apply i) a₁v)
    (fun _ hV ↦ axialMinimiser_isMinimal_isAxialGaugeOn hRM hWL hW H ha₁ hV)
    (fun _ hV _ hU ↦ eq_axialMinimiser hRM hWL hW H ha₁ hV hU.1 hU.2)
    (fun _ hV ↦ axialMinimiser_of_not_isRegularData hV)

/-- **The minimiser is a Borel function of the data**, for `0 ≤ a^v_0 ≤ c₂`. -/
theorem measurable_axialMinimiser_of_le [NeZero N] (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (ha₀ : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r S.L) :
    Measurable (axialMinimiser hr D W hG 𝔱 a₀v a₁v) :=
  measurable_axialMinimiser hRM hWL hW H ha₁
    (constraintSet_subset_avgDomainOn hRM hWL ha₀ hc)

omit [NeZero R] in
variable (hr D W hG 𝔱 a₀v a₁v) in
/-- **The axial minimiser as a measurable map of the data**: `axialMinimiser` if it is a measurable
function of the data, and the trivial field otherwise (`measurableOrConst`).  It is measurable
with no hypothesis (`measurable_measurableAxialMinimiser`), and it is the axial minimiser under the
hypotheses of `measurable_axialMinimiser_of_le` (`measurableAxialMinimiser_eq_of_le`).

The constructions of the Core (the step, `def:step-operation`, and the operation `𝐑`,
`def:r-operation`) will take it as the background of their terms: the measurability of the
background component of a term's state (`CoreLean.WilsonLoop.CoreTerm.measurable_state`, a field
of a structure) then rests on no theorem, while the identification with the minimiser of the
Core, which `MinimalOrbit` gives, is proved where the density predicate is.  The localised
minimiser of the boundary fields of the state is formed with it in the same way
(`DomainSeq.localisedMinimiser`), so that the boundary fields are measurable with no hypothesis
(`Label.Formation.measurable_boundaryFields`). -/
def measurableAxialMinimiser : Data G S → SupportField G W :=
  measurableOrConst (axialMinimiser hr D W hG 𝔱 a₀v a₁v) 1

omit [NeZero R] in
/-- The measurable axial minimiser is measurable. -/
@[fun_prop]
theorem measurable_measurableAxialMinimiser :
    Measurable (measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v) :=
  measurable_measurableOrConst _ _

/-- **The measurable axial minimiser is the axial minimiser** under the hypotheses of
`measurable_axialMinimiser_of_le`. -/
theorem measurableAxialMinimiser_eq_of_le [NeZero N] (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (ha₀ : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r S.L) :
    measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v = axialMinimiser hr D W hG 𝔱 a₀v a₁v :=
  measurableOrConst_of_measurable
    (measurable_axialMinimiser_of_le hRM hWL hW H ha₁ ha₀ hc) 1

end Measurability

/-! ### The hypotheses of `thm:minimiser` on a sequence and a support -/

section Hypotheses

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R]

variable (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))
  (hG : G.LieInput) (a₀v a₁v B₃ : ℝ)

/-- **Uniqueness up to gauge on a support** (Core, `thm:minimiser`(i), (ii), `thm:support`).
The minimal fields form one orbit, so `lem:axial-representative` gives a unique minimiser in
the axial gauge. Only the two containment conditions below and `2L ≤ RM` are needed from the
geometry of the support. The bounds on `a^v_0` also give measurability of the representative. -/
structure DomainSeq.MinimiserUniquenessHyp : Prop where
  /-- `2L ≤ RM` for the invariance of `𝔙_W(V)` under `𝒢_𝐁`. -/
  two_mul_L_le : 2 * S.L ≤ R * S.L ^ e
  /-- `W` contains the blocks of the bonds of the layers which it reads. -/
  containsLayerBlocks : D.ContainsLayerBlocks W
  /-- Every bond with an end in `Ω₁` is a bond of `W`. -/
  containsΩOneBonds : D.ContainsΩOneBonds W
  /-- `thm:minimiser` with (i′): the minimal fields form one orbit of `𝒢_𝐁`. -/
  minimalOrbit : MinimalOrbit hr D W hG a₀v a₁v B₃
  a₁v_nonneg : 0 ≤ a₁v
  a₀v_nonneg : 0 ≤ a₀v
  /-- `a^v_0 ≤ c₂`, so that the constraint sets lie in the domain of the averages
  (`constraintSet_subset_avgDomainOn`); for the condition `a^v_0 ≤ L⁻² c'₄` of `thm:minimiser`. -/
  a₀v_le : a₀v ≤ regAvgSmallConst G r S.L

/-- **Hypotheses for continuity up to gauge** (Core, `thm:minimiser`, proof of `lem:step-term`).
The additional hypotheses of `prop:constraint-chart`(iii), (v) ensure that the critical fields
in `𝔘_W(B₃ a^v_1)` form a closed set. -/
structure DomainSeq.MinimiserHyp : Prop extends D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ where
  /-- `4L ≤ RM`: in `thm:minimiser` it follows from `R ≥ R₂` (the remark after the theorem,
  "`RM₁ ≥ 4L`"); a hypothesis of `lem:critical` and of `prop:constraint-chart`(iii). -/
  four_mul_L_le : 4 * S.L ≤ R * S.L ^ e
  /-- The collar: `W` contains every site within the `ℓ^∞`-distance `2 a₁ = 2L a₀` of `Ω₁`, the
  hypothesis on `W` of `prop:constraint-chart`(v).  A support of `def:support` with `R₂ M₁ ≥ 2`
  has it (`Support.hasCollar`). -/
  hasCollar : D.HasCollar W
  /-- `B₃ a^v_1 ≤ criticalMarginConst G L`, so that the critical fields of `𝔘_W(B₃ a^v_1)` form a
  closed set (`isClosed_regularCriticalFields`); for the condition `B₃ a^v_1 ≤ c_b` of
  `thm:minimiser`. -/
  B₃_mul_a₁v_le_criticalMarginConst : B₃ * a₁v ≤ criticalMarginConst G S.L

variable {hr D W hG a₀v a₁v B₃}

/-- `W` has upstream's `SupportCollar` (`supportCollar_iff`). -/
theorem DomainSeq.MinimiserHyp.supportCollar (H : D.MinimiserHyp hr W hG a₀v a₁v B₃) :
    RetainedVariational.SupportCollar D.toSeqDom
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) :=
  DomainSeq.supportCollar_iff.2 H.hasCollar

namespace DomainSeq.MinimiserUniquenessHyp

/-- **Uniqueness** (`eq_axialMinimiser`): a minimal field in the axial gauge for regular data is the
minimiser. -/
theorem eq_axialMinimiser (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v) {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U)
    (hax : D.IsAxialGaugeOn W 𝔱 hr V U) : U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V :=
  WilsonLoop.eq_axialMinimiser H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg hV hU hax

/-- **The minimiser is a Borel function of the data** (`measurable_axialMinimiser_of_le`). -/
theorem measurable_axialMinimiser (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) :
    Measurable (axialMinimiser hr D W hG 𝔱 a₀v a₁v) :=
  measurable_axialMinimiser_of_le H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg H.a₀v_nonneg H.a₀v_le

/-- **The measurable axial minimiser is the axial minimiser**
(`measurableAxialMinimiser_eq_of_le`). -/
theorem measurableAxialMinimiser_eq (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) :
    measurableAxialMinimiser hr D W hG 𝔱 a₀v a₁v = axialMinimiser hr D W hG 𝔱 a₀v a₁v :=
  measurableAxialMinimiser_eq_of_le H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg H.a₀v_nonneg H.a₀v_le

/-- **The minimiser is minimal** (`thm:minimiser`(i); `isMinimal_axialMinimiser`), for data
regular with `a^v_1`. -/
theorem isMinimal_axialMinimiser (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) {V : Data G S} (hV : IsRegularData hr D W V a₁v) :
    IsMinimal hr D W hG a₀v V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  WilsonLoop.isMinimal_axialMinimiser H.two_mul_L_le H.containsLayerBlocks H.containsΩOneBonds
    H.minimalOrbit H.a₁v_nonneg hV

/-- **The minimiser is in the axial gauge** (`def:axial-gauge`; `isAxialGaugeOn_axialMinimiser`),
for data regular with `a^v_1`. -/
theorem isAxialGaugeOn_axialMinimiser (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) {V : Data G S} (hV : IsRegularData hr D W V a₁v) :
    D.IsAxialGaugeOn W 𝔱 hr V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) :=
  WilsonLoop.isAxialGaugeOn_axialMinimiser H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg hV

/-- **The minimiser is in `𝔘_W(B₃ ε₁)`** (`thm:minimiser`(i); `axialMinimiser_mem_regularFields`)
for data regular with a constant `0 ≤ ε₁ ≤ a^v_1`. -/
theorem axialMinimiser_mem_regularFields (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr D W V ε₁) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V ∈ regularFields D W hG (B₃ * ε₁) :=
  WilsonLoop.axialMinimiser_mem_regularFields H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit hε₁₀ hε₁ hV

/-- **The minimiser for regular data is regular and has the data** (`thm:minimiser`(i)): for data
regular with a constant `ε₁ ≤ a^v_1`, the minimiser lies in `𝔘_W(B₃ ε₁)` (`ε₁` replaced by `0` if
negative) and in `𝔙_W` of the data. -/
theorem axialMinimiser_mem (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (𝔱 : TransportRule G S)
    {V : Data G S} {ε₁ : ℝ} (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V ∈
      regularFields D W hG (B₃ * max ε₁ 0) ∩ fieldsWithData hr D W V := by
  have hε₁' : max ε₁ 0 ≤ a₁v := max_le hε₁ H.a₁v_nonneg
  exact ⟨H.axialMinimiser_mem_regularFields 𝔱 (le_max_right _ _) hε₁' (hV.mono (le_max_left _ _)),
    (H.isMinimal_axialMinimiser 𝔱 ((hV.mono (le_max_left _ _)).mono hε₁')).1.2⟩

/-- For data regular with `0 ≤ ε₁ ≤ a^v_1` the minimiser lies in `𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)`
(Core, `thm:minimiser`(i)). -/
theorem axialMinimiser_mem_constraintSet (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr D W V ε₁) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V ∈ constraintSet hr D W hG (B₃ * ε₁) V := by
  have h := H.axialMinimiser_mem 𝔱 hε₁ hV
  rwa [max_eq_left hε₁₀] at h

/-- **The minimiser is critical at every cutoff above its own bound** (Core, `thm:minimiser`(i),
(ii)): if the data are regular on `W` with a constant `0 ≤ ε₁ ≤ a^v_1` and `B₃ε₁ ≤ a₀`, the
minimiser in the axial gauge at the numbers `a^v_0`, `a^v_1`, `B₃` lies in `𝔘_W(B₃ε₁)`, hence is a
critical field of the class `𝔘_W(a₀)`, whichever of `a₀` and `a^v_0` is the larger. -/
theorem isCritical_axialMinimiser_of_le
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (𝔱 : TransportRule G S) {V : Data G S} {ε₁ a₀ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr D W V ε₁) (ha₀ : B₃ * ε₁ ≤ a₀) :
    IsCritical hr D W hG a₀ V (axialMinimiser hr D W hG 𝔱 a₀v a₁v V) := by
  have hcr := H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl (hV.mono hε₁)
    (H.isMinimal_axialMinimiser 𝔱 (hV.mono hε₁))
  exact ⟨⟨regularFields_mono ha₀ (H.axialMinimiser_mem_regularFields 𝔱 hε₁₀ hε₁ hV),
    hcr.1.2⟩, hcr.2⟩

end DomainSeq.MinimiserUniquenessHyp

/-- **The minimiser in the axial gauge is defined exactly for the regular data** (Core,
`thm:minimiser`(i) with `lem:axial-representative`). -/
theorem isAxialMinimiserDefined_iff_isRegularData {𝔱 : TransportRule G S}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) {V : Data G S} :
    IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V ↔ IsRegularData hr D W V a₁v :=
  and_iff_left_of_imp fun hV ↦
    ⟨_, H.isMinimal_axialMinimiser 𝔱 hV, H.isAxialGaugeOn_axialMinimiser 𝔱 hV⟩

end Hypotheses

end WilsonLoop

end CoreLean
