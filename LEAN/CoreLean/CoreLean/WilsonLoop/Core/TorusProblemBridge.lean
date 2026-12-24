module

public import CoreLean.RetainedSupportRestrictionProof
public import CoreLean.WilsonLoop.Core.CriticalFields
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv

@[expose] public section

/-!
# The problem on the torus as upstream's torus problem, and the restriction to a support

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) poses the variational problem on the torus
(`def:regular-fields`, `def:minimal`) and on a support `W` (`def:support`), and relates the two by
`lem:support`: for `U ∈ 𝔘(ε₀) ∩ 𝔙(V)` the restriction `U|_W` lies in
`𝔘_W(ε₀) ∩ 𝔙_W(V)`, the restriction is a bijection of the two constraint sets along which
`A(U') - A_W(U'|_W)` is constant, and `U` is critical, or minimal, if and only if `U|_W` is.
"For `W = 𝕋` these are the statements of the preceding subsections" (after `thm:support`).

Our problem (`Core/Variational.lean`, `Core/CriticalFields.lean`) is stated on a support `W`, a
`Finset` of fine sites; the torus is `W = univ`.  Upstream states the torus problem
(`CoreLean.RetainedVariational.DataFibre`, `MinimalField`, `CriticalField`,
`RetainedVariationalProblem.lean`), the supported problem (`SupportedDataFibre`,
`SupportedMinimalField`, `SupportedCriticalField`, `RetainedSupportRestriction.lean`), and
`lem:support` between them (`CoreLean.RetainedVariational.retained_support_restriction`).
Our problem on a support is upstream's supported problem (`Core/SupportedFibreBridge.lean`,
`Core/CriticalFields.lean`), and upstream's supported problem on the support `univ` is its torus
problem (`Core/RetainedSupportUniv.lean`).  This file deduces that our problem at `W = univ` is
upstream's torus problem, and pulls `lem:support` back to our notions.

## Main statements

Our problem on the torus:

* `CoreLean.WilsonLoop.restrict_univ_mem_regularFields_iff`: `𝔘(α)` is upstream's
  `RegularField`, for `α ≥ 0`.
* `CoreLean.WilsonLoop.IsCritical.criticalField_cast`: a critical field of the torus is upstream's
  `CriticalField`.
* `CoreLean.WilsonLoop.restrict_univ_mem_constraintSet_iff`: `𝔘(α) ∩ 𝔙(V)` is upstream's
  `DataFibre ∩ RegularField`, for `0 ≤ α ≤ c₂`.
* `CoreLean.WilsonLoop.isMinimal_restrict_univ_iff`: our minimal fields on the torus are
  upstream's `MinimalField`.
* `CoreLean.WilsonLoop.isCritical_restrict_univ_iff`: our critical fields on the torus are
  upstream's `CriticalField`s of the constraint set.

`lem:support` for our notions, for a set `W` with upstream's collar (in particular a support of
`def:support`) and a field `U` of the torus constraint set:

* `CoreLean.WilsonLoop.bijOn_restrict_constraintSet`: if the torus constraint set is not empty,
  the restriction is a bijection of it onto the constraint set on `W`.
* `CoreLean.WilsonLoop.restrict_mem_constraintSet_of_restrict_univ_mem`:
  `U|_W ∈ 𝔘_W(α) ∩ 𝔙_W(V)`.
* `CoreLean.WilsonLoop.action_sub_action_restrict_eq`: along it `A(U') - A_W(U'|_W)` is constant.
* `CoreLean.WilsonLoop.isCritical_restrict_univ_iff_restrict`,
  `CoreLean.WilsonLoop.isMinimal_restrict_univ_iff_restrict`: `U` is critical, or minimal, on the
  torus if and only if `U|_W` is on `W`.
* `CoreLean.WilsonLoop.exists_isMinimal_restrict_univ_of_isMinimal`: if the torus constraint
  set is not empty, every minimal field on `W` is the restriction of a minimal field on the
  torus.

## Implementation notes

* **Fields of the torus.**  A field of the torus is a gauge field `U : GField G S.size`, and the
  field on `W = univ` is `SupportField.restrict univ U` (every field on `univ` is one,
  `SupportField.restrict_extend`); upstream's configuration is `U.toConfig.cast D.size_eq_N0`.
  The support `univ` transported to upstream's fine lattice is `univ`
  (`CoreLean.Site.image_cast_univ`, `Lattice/ConfigCast.lean`), and has upstream's collar
  (`CoreLean.WilsonLoop.DomainSeq.supportCollar_univ`).
* **Hypotheses.**  The identifications on the torus are those of `Core/SupportedFibreBridge.lean`
  at `W = univ`: they hold on `𝔘(α)`, `0 ≤ α ≤ c₂`, for a sequence with `2L ≤ RM`, because our
  constraints read the averages `M^j` with the second branch of `eq:average`, upstream's the
  holomorphic `Mpow`, and the two agree on the averages the constraints read for such fields.
  `lem:support` needs in addition the collar of `W`; upstream's proof needs `0 ≤ ε₀` only.
* **Regular data.**  The identification of `IsRegularData` at `W = univ` with upstream's
  `RegularData` is `CoreLean.WilsonLoop.isRegularData_univ_iff` (`Core/RegularDataBridge.lean`):
  our data plaquettes read the averages `M(V_j)` of the whole field `V_j` with the second branch
  of `eq:average`, upstream's the holomorphic average of the field which is `V` on the bonds of
  the layer `Γ_j` and `1` elsewhere, and the two agree for `√N · 4L² ε₁ ≤ r_G` and `2L ≤ RM`,
  by the locality of the average and `lem:average-domain`.

## References

* Core, `def:regular-fields`, `def:minimal`, `def:support`, `lem:support`, `thm:support` and the
  remark after it.
-/

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-! ### Our problem on the torus -/

namespace WilsonLoop

open Lattices RetainedVariational RetainedGauge SupportField

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- The support `univ` transported to upstream's fine lattice is `univ`. -/
theorem DomainSeq.image_cast_univ :
    Site.cast D.size_eq_N0 '' ((Finset.univ : Finset (Site S.size)) : Set (Site S.size)) = univ :=
  by rw [Finset.coe_univ, Site.image_cast_univ]

/-- The torus has upstream's collar. -/
theorem DomainSeq.supportCollar_univ :
    SupportCollar D.toSeqDom
      (Site.cast D.size_eq_N0 '' ((Finset.univ : Finset (Site S.size)) : Set (Site S.size))) :=
  DomainSeq.supportCollar_of_distGE le_rfl
    (by rw [Finset.compl_univ]; exact distGE_empty_left _ _)

/-- **`𝔘(α)` is upstream's set of regular fields** (Core, `def:regular-fields`): for `α ≥ 0`, a
field of the torus lies in `𝔘(α)` if and only if its configuration is upstream's `RegularField`
for `D.toSeqDom`.  No condition on the sequence is needed: the plaquettes and the current are
read on the fine lattice. -/
theorem restrict_univ_mem_regularFields_iff {G : GaugeGroup N} (hG : G.LieInput) {α : ℝ}
    (hα : 0 ≤ α) (U : GField G S.size) :
    restrict Finset.univ U ∈ regularFields D Finset.univ hG α ↔
      RegularField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) α := by
  rw [← supportedRegularField_toSupported_iff hG α _ hα, toSupported_restrict,
    DomainSeq.image_cast_univ, supportedRegularField_restrictSupport_univ_iff _ hG hα]

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r)

variable {α : ℝ} {V : Data G S}

variable {hr} in
/-- **A critical field of the torus is upstream's `CriticalField`** (Core, `def:minimal`(i)):
the configuration of a field of the torus critical in `𝔘(ε₀) ∩ 𝔙(V)` is stationary against the
real variations in the kernel of upstream's average.  Unlike `isCritical_restrict_univ_iff`, no
condition on the sequence or on `ε₀` is needed for this direction. -/
theorem IsCritical.criticalField_cast {hG : G.LieInput} {ε₀ : ℝ} {U : GField G S.size}
    (h : IsCritical hr D Finset.univ hG ε₀ V (restrict Finset.univ U)) :
    CriticalField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) := by
  have h' := h.supportedCriticalField
  rwa [toSupported_restrict, DomainSeq.image_cast_univ,
    supportedCriticalField_restrictSupport_univ_iff] at h'

/-- **`𝔘(α) ∩ 𝔙(V)` is upstream's torus constraint set** (Core, `def:regular-fields`,
`def:minimal`): for `0 ≤ α ≤ c₂` and a sequence with `2L ≤ RM`, a field of the torus lies in
`𝔘(α) ∩ 𝔙(V)` if and only if its configuration lies in upstream's `DataFibre` with the data
`V.toLayer` and is a `RegularField`. -/
theorem restrict_univ_mem_constraintSet_iff (hRM : 2 * S.L ≤ R * S.L ^ e) (hG : G.LieInput)
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) (U : GField G S.size) :
    restrict Finset.univ U ∈ constraintSet hr D Finset.univ hG α V ↔
      U.toConfig.cast D.size_eq_N0 ∈ DataFibre D.toSeqDom G (V.toLayer D) ∧
        RegularField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) α := by
  rw [← toSupported_mem_supported_iff hr hRM DomainSeq.supportCollar_univ hG hα hc,
    toSupported_restrict, DomainSeq.image_cast_univ,
    restrictSupport_univ_mem_supportedDataFibre_iff,
    supportedRegularField_restrictSupport_univ_iff _ hG hα]
  exact ⟨fun h ↦ ⟨⟨h.2.1, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩

/-- **Our minimal fields on the torus are upstream's `MinimalField`** (Core, `def:minimal`(ii)):
for `0 ≤ ε₀ ≤ c₂` and a sequence with `2L ≤ RM`, a field of the torus is minimal in
`𝔘(ε₀) ∩ 𝔙(V)` if and only if its configuration is upstream's `MinimalField` with the data
`V.toLayer`. -/
theorem isMinimal_restrict_univ_iff (hRM : 2 * S.L ≤ R * S.L ^ e) (hG : G.LieInput) {ε₀ : ℝ}
    (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) (U : GField G S.size) :
    IsMinimal hr D Finset.univ hG ε₀ V (restrict Finset.univ U) ↔
      MinimalField D.toSeqDom hG ε₀ (V.toLayer D) (U.toConfig.cast D.size_eq_N0) := by
  rw [← supportedMinimalField_toSupported_iff hr hRM DomainSeq.supportCollar_univ hG hε hc,
    toSupported_restrict, DomainSeq.image_cast_univ,
    supportedMinimalField_restrictSupport_univ_iff _ hG hε]

/-- **Our critical fields on the torus are upstream's `CriticalField`s of the torus constraint
set** (Core, `def:minimal`(i), with the operator `Q(U)` of `def:operators`): for `0 ≤ ε₀ ≤ c₂`
and a sequence with `2L ≤ RM`, a field of the torus is critical in `𝔘(ε₀) ∩ 𝔙(V)` if and only if
its configuration lies in upstream's `DataFibre` with the data `V.toLayer`, is a `RegularField`
and is a `CriticalField`. -/
theorem isCritical_restrict_univ_iff (hRM : 2 * S.L ≤ R * S.L ^ e) (hG : G.LieInput) {ε₀ : ℝ}
    (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) (U : GField G S.size) :
    IsCritical hr D Finset.univ hG ε₀ V (restrict Finset.univ U) ↔
      U.toConfig.cast D.size_eq_N0 ∈ DataFibre D.toSeqDom G (V.toLayer D) ∧
        RegularField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) ε₀ ∧
        CriticalField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) := by
  rw [isCritical_iff, restrict_univ_mem_constraintSet_iff hr hRM hG hε hc,
    toSupported_restrict, DomainSeq.image_cast_univ,
    supportedCriticalField_restrictSupport_univ_iff, and_assoc]

/-! ### `lem:support`: the restriction of the problem on the torus to a support -/

section Restriction

variable {W : Finset (Site S.size)} (hRM : 2 * S.L ≤ R * S.L ^ e)
  (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
  (hG : G.LieInput) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) {U : GField G S.size}

include hRM hW hα hc in
/-- **`lem:support`, the bijection**: for a set `W` with upstream's collar (a support of
`def:support`, `DomainSeq.Support.supportCollar`), a sequence with `2L ≤ RM` and
`0 ≤ α ≤ c₂`, if `𝔘(α) ∩ 𝔙(V)` is not empty then the restriction to `W` is a bijection of
`𝔘(α) ∩ 𝔙(V)` onto `𝔘_W(α) ∩ 𝔙_W(V)`. -/
theorem bijOn_restrict_constraintSet
    (hne : (SupportField.restrict Finset.univ ⁻¹'
      constraintSet hr D Finset.univ hG α V).Nonempty) :
    BijOn (restrict W) (restrict Finset.univ ⁻¹' constraintSet hr D Finset.univ hG α V)
      (constraintSet hr D W hG α V) := by
  obtain ⟨U, hU⟩ := hne
  set h := D.size_eq_N0
  have hT := restrict_univ_mem_constraintSet_iff hr (D := D) hRM hG hα hc (V := V)
  have hS (Y : SupportField G W) := toSupported_mem_supported_iff hr hRM hW hG hα hc (V := V) Y
  have hBij := (retained_support_regular_action D.toSeqDom hG _ hW hRM (V.toLayer D) hα _
    ((hT U).1 hU)).2.1
  refine ⟨fun U' hU' ↦ ?_, fun U₁ hU₁ U₂ hU₂ he ↦ ?_, fun Y hY ↦ ?_⟩
  · rw [← hS, toSupported_restrict]
    exact hBij.mapsTo ((hT U').1 hU')
  · have he' := congrArg (toSupported D.toSeqDom h) he
    rw [toSupported_restrict, toSupported_restrict] at he'
    have := congrArg (Config.cast h.symm)
      (hBij.injOn ((hT U₁).1 hU₁) ((hT U₂).1 hU₂) he')
    simp only [Config.cast_cast, Config.cast_rfl] at this
    exact GField.toConfig_injective this
  · obtain ⟨X, hX, hXY⟩ := hBij.surjOn ((hS Y).2 hY)
    have hXG : LatticeKappa.IsGField G (X.cast h.symm) :=
      (LatticeKappa.isGField_cast h.symm).2 hX.1.1
    have hφ : (GField.ofConfig _ hXG).toConfig.cast h = X := by
      rw [GField.toConfig_ofConfig, Config.cast_cast, Config.cast_rfl]
    refine ⟨GField.ofConfig _ hXG, (hT _).2 (by rw [hφ]; exact hX),
      toSupported_injective D.toSeqDom h ?_⟩
    rw [toSupported_restrict, hφ, hXY]

include hRM hW hα hc in
/-- **`lem:support`, the restricted field**: under the hypotheses of
`bijOn_restrict_constraintSet`, the restriction to `W` of a field of `𝔘(α) ∩ 𝔙(V)` lies in
`𝔘_W(α) ∩ 𝔙_W(V)`. -/
theorem restrict_mem_constraintSet_of_restrict_univ_mem
    (hU : restrict Finset.univ U ∈ constraintSet hr D Finset.univ hG α V) :
    restrict W U ∈ constraintSet hr D W hG α V :=
  (bijOn_restrict_constraintSet hr hRM hW hG hα hc ⟨U, hU⟩).mapsTo hU

include hRM hW hα hc in
/-- **`lem:support`, the actions**: under the hypotheses of `bijOn_restrict_constraintSet`, the
difference `A(U') - A_W(U'|_W)` is the same for all `U' ∈ 𝔘(α) ∩ 𝔙(V)`. -/
theorem action_sub_action_restrict_eq
    (hU : restrict Finset.univ U ∈ constraintSet hr D Finset.univ hG α V) {U' : GField G S.size}
    (hU' : restrict Finset.univ U' ∈ constraintSet hr D Finset.univ hG α V) :
    (restrict Finset.univ U').action - (restrict W U').action =
      (restrict Finset.univ U).action - (restrict W U).action := by
  have hT := restrict_univ_mem_constraintSet_iff hr (D := D) hRM hG hα hc (V := V)
  have H := (retained_support_regular_action D.toSeqDom hG _ hW hRM (V.toLayer D) hα _
    ((hT U).1 hU)).2.2.1 _ ((hT U').1 hU')
  rw [← supportAction_toSupported D.toSeqDom D.size_eq_N0 (restrict W U'),
    ← supportAction_toSupported D.toSeqDom D.size_eq_N0 (restrict W U), toSupported_restrict,
    toSupported_restrict, action_univ, action_univ, ← action_cast D.size_eq_N0,
    ← action_cast D.size_eq_N0 U.toConfig]
  exact H

include hRM hW hα hc in
/-- **`lem:support`, critical fields**: under the hypotheses of
`bijOn_restrict_constraintSet`, a field of `𝔘(α) ∩ 𝔙(V)` is critical on the torus
if and only if its restriction is critical on `W`. -/
theorem isCritical_restrict_univ_iff_restrict
    (hU : restrict Finset.univ U ∈ constraintSet hr D Finset.univ hG α V) :
    IsCritical hr D Finset.univ hG α V (restrict Finset.univ U) ↔
      IsCritical hr D W hG α V (restrict W U) := by
  rw [isCritical_restrict_univ_iff hr hRM hG hα hc, isCritical_iff, toSupported_restrict,
    ← retained_support_critical_iff D.toSeqDom hG _ hW hRM]
  exact ⟨fun h ↦ ⟨restrict_mem_constraintSet_of_restrict_univ_mem hr hRM hW hG hα hc hU, h.2.2⟩,
    fun h ↦ ⟨((restrict_univ_mem_constraintSet_iff hr hRM hG hα hc U).1 hU).1,
      ((restrict_univ_mem_constraintSet_iff hr hRM hG hα hc U).1 hU).2, h.2⟩⟩

include hRM hW hα hc in
/-- **`lem:support`, minimal fields**: under the hypotheses of
`bijOn_restrict_constraintSet`, a field of `𝔘(α) ∩ 𝔙(V)` is minimal on the torus if and only if
its restriction is minimal on `W`.  So a minimal field on the torus restricts to a minimal field
on `W`, and conversely every minimal field on `W` is the restriction of one on the torus
(`exists_isMinimal_restrict_univ_of_isMinimal`).  That the minimiser on a support is *the*
restriction of *the* minimiser on the torus (the remark after `thm:support`) needs in addition
the uniqueness of the minimiser, which waits for `thm:minimiser`. -/
theorem isMinimal_restrict_univ_iff_restrict
    (hU : restrict Finset.univ U ∈ constraintSet hr D Finset.univ hG α V) :
    IsMinimal hr D Finset.univ hG α V (restrict Finset.univ U) ↔
      IsMinimal hr D W hG α V (restrict W U) := by
  rw [isMinimal_restrict_univ_iff hr hRM hG hα hc,
    ← supportedMinimalField_toSupported_iff hr hRM hW hG hα hc, toSupported_restrict]
  exact (retained_support_regular_action D.toSeqDom hG _ hW hRM (V.toLayer D) hα _
    ((restrict_univ_mem_constraintSet_iff hr hRM hG hα hc U).1 hU)).2.2.2

include hRM hW hα hc in
/-- **Minimal fields on `W` come from the torus**: under the hypotheses of
`bijOn_restrict_constraintSet`, every field minimal in `𝔘_W(α) ∩ 𝔙_W(V)` is the restriction of
a field minimal in `𝔘(α) ∩ 𝔙(V)` (Core, `lem:support`). -/
theorem exists_isMinimal_restrict_univ_of_isMinimal
    (hne : (SupportField.restrict Finset.univ ⁻¹'
      constraintSet hr D Finset.univ hG α V).Nonempty)
    {Y : SupportField G W} (hY : IsMinimal hr D W hG α V Y) :
    ∃ U' : GField G S.size, restrict W U' = Y ∧
      IsMinimal hr D Finset.univ hG α V (restrict Finset.univ U') := by
  obtain ⟨U', hU', rfl⟩ := (bijOn_restrict_constraintSet hr hRM hW hG hα hc hne).surjOn hY.1
  exact ⟨U', rfl, (isMinimal_restrict_univ_iff_restrict hr hRM hW hG hα hc hU').2 hY⟩

end Restriction

end WilsonLoop

end CoreLean
