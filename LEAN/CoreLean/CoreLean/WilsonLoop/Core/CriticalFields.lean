module

public import CoreLean.RetainedVariationalSupportedCritical
public import CoreLean.WilsonLoop.Core.SupportedCriticalClosed
public import CoreLean.WilsonLoop.Core.SupportedFibreBridge
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# Critical fields on a support — the constraint operator `Q(U)`, minimal fields are critical

`def:minimal`(i) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) calls a field
`U ∈ 𝔘(ε₀) ∩ 𝔙(V)` *critical* if `⟨δA, J(U)⟩ = 0` for every `1`-form `δA` with values in `𝔤`
and `Q(U) δA = 0`, where `Q(U)` is the operator of `def:operators`, the derivative at `U` of the
averages which define `𝔙(V)`.  On a support `W` (`def:support`(iii)) the forms live on
the bonds of `W` and the action is `A_W`, whose current `J_W(U)` is that of the plaquettes of
`W`.  `lem:critical`(ii) (with the sentence after its list) says that a minimal field
with a strict margin in the plaquette bound is critical.

This file defines the critical fields of our problem on `W` (`Core/Variational.lean`) through
upstream's formalisation of `def:support`(iii) and proves `lem:critical`(ii) on a support from
upstream's `CoreLean.RetainedVariational.retained_critical_supported`.

## Main definitions

* `CoreLean.WilsonLoop.IsCritical`: `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)`.
* `CoreLean.WilsonLoop.criticalMarginConst`: the threshold of `lem:critical`(ii) and of the
  closedness of the critical fields, in the role of the Core's `c_b`.

## Main statements

* `CoreLean.WilsonLoop.isCritical_iff_supported`: for `0 ≤ ε₀ ≤ c₂`, a set with upstream's collar
  and `2L ≤ RM`, `IsCritical` is membership in upstream's supported constraint set together with
  `SupportedCriticalField`.
* `CoreLean.WilsonLoop.IsMinimal.isCritical`: `lem:critical`(ii) on a support: a field
  `U ∈ 𝔘_W(ε'₀)`, `ε'₀ ≤ criticalMarginConst G L`, which is minimal in `𝔘_W(ε₀) ∩ 𝔙_W(V)` with
  `ε'₀ < ε₀ ≤ c₂`, is critical, for every sequence with `RM ≥ 4L` and every `W` with upstream's
  collar.
* `CoreLean.WilsonLoop.DomainSeq.Support.isCritical_of_isMinimal`: the same for a support of
  `def:support`.
* `CoreLean.WilsonLoop.isClosed_inter_setOf_supportedCriticalField`: the second property of
  `criticalMarginConst G L`: below it the critical configurations of a closed set of small
  supported configurations form a closed set.

## Implementation notes

* **The definition.**  `IsCritical hr D W hG ε₀ V U` is `U ∈ 𝔘_W(ε₀) ∩ 𝔙_W(V)` (the standing
  hypothesis of `def:minimal`) and upstream's `SupportedCriticalField` of the supported
  configuration `U.toSupported` for the sequence `D.toSeqDom` and the support transported to
  upstream's fine lattice (`Core/SupportedConfigBridge.lean`).  That predicate is the Core's
  condition: the forms `δA` take values in `𝔤` and vanish off the bonds of `W`; `Q(U) δA = 0` is
  read at the bonds of the layers with both ends in `W` (`retainedLayerBonds`), with upstream's
  operator `Qseq`, the derivative of the holomorphic averages `Mpow` of the field continued by
  `1`; the current is `supportCurrent`, the covariant divergence of the curvature of the
  plaquettes of `W`, the gradient of `A_W`.  Upstream has no operator `Q(U)` on our lattices, and
  restating `Qseq` on them would duplicate it, so the definition is a pull-back rather than an
  intrinsic restatement.
* **The current and the continuation.**  The Core pairs with `J(U)` and notes that on forms with
  `Q δA = 0` the pairing is determined by the field on `W` (the remark after `def:support`); the
  masked current `J_W` gives the same pairing on these forms (upstream's
  `CoreLean.RetainedVariational.support_active_pairing`).  Our averages read the field continued
  by the datum `V₀`, upstream's `Qseq` the field continued by `1`; under the collar and
  `2L ≤ RM` the operator and the constraints read only the field on `W`.
* **The hypotheses of `lem:critical`(ii).**  The Core takes `ε'₀ ≤ c_b` (`prop:block-form`) and
  `0 < ε₀ ≤ L⁻² c'₄`; upstream's theorem gives a threshold `δ > 0` depending on `L` and `G`, for
  a closed connected group (the Core's standing assumption on `G`; here `[CompactSpace G.carrier]`
  and `[ConnectedSpace G.carrier]`) and `L ≥ 3`.  `criticalMarginConst G L` is at most this
  threshold and plays the role of `c_b`.  Our `ε₀ ≤ c₂`
  (`regAvgSmallConst`, `prop:regular-averages`(ii)) is the range on which our `𝔙_W(V)` is
  upstream's supported data fibre (`Core/SupportedFibreBridge.lean`); like `L⁻² c'₄` it depends
  on `L` and `G` only.  The support enters through upstream's `SupportCollar`, which a support of
  `def:support` with `R₂ M₁ ≥ 2` has (`CoreLean.WilsonLoop.DomainSeq.Support.supportCollar`).
* **The constant `c_b`.**  In the Core, `c_b` is the number of `prop:block-form` below which
  `Q(U)` maps the forms onto the data of the layers, for `RM ≥ 4L` (`prop:constraint-chart`(iii),
  on a support by (v)).  Two consequences of this surjectivity are used: a minimal field is
  critical (`lem:critical`(ii)), and the critical fields form a closed set, which the Core does not
  state.  Each comes with a threshold of its own, and `criticalMarginConst G L` is their minimum.

## References

* Core, `def:operators`, `def:minimal`, `def:support`, `lem:critical`, `prop:block-form`,
  `prop:constraint-chart`(iii), (v), the remark after `def:support`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open RetainedVariational

section Critical

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- A field is *critical* in `𝔘_W(ε₀) ∩ 𝔙_W(V)` (Core, `def:minimal`(i), `def:support`(iii)): it
lies in this set, and `⟨δA, J_W(U)⟩ = 0` for every `1`-form `δA` with values in `𝔤` which
vanishes off the bonds of `W` and satisfies `Q(U) δA = 0` at the bonds of the layers with both
ends in `W`, with the operator `Q(U)` of `def:operators`.  The second condition is upstream's
`SupportedCriticalField` of the supported configuration of `U` for `D.toSeqDom` (see the
implementation notes).  On a set with upstream's `SupportCollar` and for `2L ≤ RM` (in particular
on a support) this pull-back is the Core's notion: there `𝔘_W(ε₀) ∩ 𝔙_W(V)` is upstream's
supported constraint set (`isCritical_iff_supported`). -/
def IsCritical (hG : G.LieInput) (ε₀ : ℝ) (V : Data G S) (U : SupportField G W) : Prop :=
  U ∈ constraintSet hr D W hG ε₀ V ∧
    SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0)

variable {hr D W} {hG : G.LieInput} {ε₀ : ℝ} {V : Data G S} {U : SupportField G W}

/-- Unfolding `IsCritical`: the constraint set and upstream's `SupportedCriticalField`. -/
theorem isCritical_iff :
    IsCritical hr D W hG ε₀ V U ↔ U ∈ constraintSet hr D W hG ε₀ V ∧
      SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (U.toSupported D.toSeqDom D.size_eq_N0) :=
  Iff.rfl

/-- A critical field lies in `𝔘_W(ε₀) ∩ 𝔙_W(V)`. -/
theorem IsCritical.mem_constraintSet (h : IsCritical hr D W hG ε₀ V U) :
    U ∈ constraintSet hr D W hG ε₀ V :=
  h.1

/-- The supported configuration of a critical field is upstream's `SupportedCriticalField`. -/
theorem IsCritical.supportedCriticalField (h : IsCritical hr D W hG ε₀ V U) :
    SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0) :=
  h.2

/-- A field critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` which lies in `𝔘_W(ε)` is critical in
`𝔘_W(ε) ∩ 𝔙_W(V)`: the condition on the forms does not depend on the bound. -/
theorem IsCritical.of_mem_regularFields {ε : ℝ} (h : IsCritical hr D W hG ε₀ V U)
    (hU : U ∈ regularFields D W hG ε) : IsCritical hr D W hG ε V U :=
  ⟨⟨hU, h.1.2⟩, h.2⟩

/-- A field critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` is critical in `𝔘_W(ε) ∩ 𝔙_W(V)` for `ε ≥ ε₀`. -/
theorem IsCritical.mono {ε : ℝ} (h : IsCritical hr D W hG ε₀ V U) (hε : ε₀ ≤ ε) :
    IsCritical hr D W hG ε V U :=
  h.of_mem_regularFields (regularFields_mono hε h.1.1)

/-- **Our critical fields are upstream's critical supported fields of the supported constraint
set** (Core, `def:minimal`(i), `def:support`(iii)): for `0 ≤ ε₀ ≤ c₂`, a set `W` with upstream's
collar and a sequence with `2L ≤ RM`, `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` if and only if its
supported configuration lies in `SupportedDataFibre` with the data `V.toLayer`, is a
`SupportedRegularField` and is a `SupportedCriticalField` (`IsSupportedCritical`). -/
theorem isCritical_iff_supported (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    [NeZero N] (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) :
    IsCritical hr D W hG ε₀ V U ↔ IsSupportedCritical D W hG ε₀ V U := by
  rw [isCritical_iff, isSupportedCritical_iff, ← toSupported_mem_supported_iff hr hRM hW hG hε hc,
    and_assoc]

end Critical

/-! ### Minimal fields are critical -/

section MinimalCritical

variable [NeZero N]

open Classical in
/-- **The margin constant of the critical fields**, in the role of the Core's `c_b`
(`prop:block-form`): the minimum of two numbers `> 0` which depend on `L` and `G` only, each chosen
once and for all (and `1` where its theorem does not apply):
* the threshold of `lem:critical`(ii), upstream's
  `CoreLean.RetainedVariational.retained_critical_supported` for the scale factor `L`, a Lie input
  and a connected group: a field `U ∈ 𝔘_W(ε'₀)`, `ε'₀ ≤ criticalMarginConst G L`, which is minimal
  in `𝔘_W(ε₀) ∩ 𝔙_W(V)`, `ε'₀ < ε₀`, is critical (`IsMinimal.isCritical`);
* the threshold of `CoreLean.RetainedVariational.exists_isClosed_inter_setOf_supportedCriticalField`
  for a Lie input: the critical fields of `𝔘_W(ε₀)`, `ε₀ ≤ criticalMarginConst G L`, form a closed
  set (`isClosed_inter_setOf_supportedCriticalField`, `isClosed_regularCriticalFields`).

In the Core both properties follow from the surjectivity of `Q(U)` for plaquettes at most `c_b`
(`prop:constraint-chart`(iii), (v)).  A proof of `thm:minimiser` from this file has to choose
`a^v_0 ≤ c₂` and `B₃ a^v_1 ≤ criticalMarginConst G L`. -/
def criticalMarginConst (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) : ℝ :=
  min
    (if h : 3 ≤ L ∧ G.LieInput ∧ IsConnected (G.carrier : Set GLN) then
      Classical.choose (retained_critical_supported h.2.1 G.isClosed_mats h.2.2 L h.1)
    else 1)
    (if h : G.LieInput then
      Classical.choose (exists_isClosed_inter_setOf_supportedCriticalField h G.isClosed_mats L)
    else 1)

variable {G : GaugeGroup N} [CompactSpace G.carrier]

variable (G) in
/-- The margin constant of the critical fields is positive. -/
theorem criticalMarginConst_pos (L : ℕ) : 0 < criticalMarginConst G L := by
  refine lt_min ?_ ?_ <;> split_ifs with h
  · exact (Classical.choose_spec (retained_critical_supported h.2.1 G.isClosed_mats h.2.2 L
      h.1)).1
  · exact one_pos
  · exact (Classical.choose_spec
      (exists_isClosed_inter_setOf_supportedCriticalField h G.isClosed_mats L)).1
  · exact one_pos

/-- The common margin is at most the threshold for minimal fields to be critical
(Core, `lem:critical`(ii) on a support). -/
theorem criticalMarginConst_le_criticalityThreshold (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hL : 3 ≤ L) :
    criticalMarginConst G L ≤
      Classical.choose (retained_critical_supported hG G.isClosed_mats hconn L hL) := by
  have h : 3 ≤ L ∧ G.LieInput ∧ IsConnected (G.carrier : Set GLN) := ⟨hL, hG, hconn⟩
  rw [criticalMarginConst, dite_eq_left h]
  exact min_le_left _ _

/-- The common margin is at most the threshold for closedness of the critical fields
(Core, `prop:constraint-chart`(iii), (v)). This bound holds for every Lie input. -/
theorem criticalMarginConst_le_closednessThreshold (hG : G.LieInput) (L : ℕ) :
    criticalMarginConst G L ≤ Classical.choose
      (exists_isClosed_inter_setOf_supportedCriticalField hG G.isClosed_mats L) := by
  rw [criticalMarginConst, dite_eq_left hG]
  exact min_le_right _ _

/-- **Below `criticalMarginConst G L` the critical configurations of a closed set of small supported
configurations form a closed set** (Core, `def:minimal`(i), `def:support`(iii), from
`prop:constraint-chart`(iii), (v)): for every sequence with `RM ≥ 4L`, every set `W` with upstream's
collar and every closed set `s` of configurations on `W` with values in `G` and plaquettes bounded
with a constant `0 ≤ α ≤ criticalMarginConst G L`.  It is the bound of
`exists_isClosed_inter_setOf_supportedCriticalField` in `criticalMarginConst`; on our fields it is
`isClosed_regularCriticalFields`.  The group need not be connected. -/
theorem isClosed_inter_setOf_supportedCriticalField (hG : G.LieInput) {S : Lattices.SeqDom}
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {W : Set (Site (SequenceAverages.N0 S))}
    (hW : SupportCollar S W) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ criticalMarginConst G S.L)
    {s : Set (SupportedConfig S W N)} (hs : IsClosed s)
    (hsmall : ∀ V ∈ s, (∀ b, V b ∈ G.carrier) ∧ SupportedChartPlaquettes S W V α) :
    IsClosed (s ∩ {V | SupportedCriticalField S hG W V}) :=
  (Classical.choose_spec
    (exists_isClosed_inter_setOf_supportedCriticalField hG G.isClosed_mats S.L)).2 S rfl hRM W hW
      hα (hc.trans (criticalMarginConst_le_closednessThreshold hG S.L)) hs hsmall

variable {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {ε₀ ε'₀ : ℝ} {V : Data G S}

/-- **`lem:critical`(ii) on a support** (Core, with the sentence after its list): for a
sequence of domains with `RM ≥ 4L`, a set `W` of fine sites with upstream's collar (in particular
a support, `DomainSeq.Support.isCritical_of_isMinimal`), `0 < ε₀ ≤ c₂` and `ε'₀ < ε₀` with
`ε'₀ ≤ criticalMarginConst G L` (the Core's `ε'₀ ≤ c_b`), a field `U ∈ 𝔘_W(ε'₀)` which is
minimal in `𝔘_W(ε₀) ∩ 𝔙_W(V)` is critical there.  The group is connected, as in the Core.  The
range `ε₀ ≤ c₂` here contains the Core's `ε₀ ≤ L⁻² c'₄` (`c'₄ ≤ c₂`); on the excess, criticality
is upstream's supported notion, the Core defining it only below `L⁻² c'₄` (see the implementation
notes). -/
theorem IsMinimal.isCritical {W : Finset (Site S.size)} {U : SupportField G W}
    (hmin : IsMinimal hr D W hG ε₀ V U) [ConnectedSpace G.carrier]
    (hRM : 4 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hε₀ : 0 < ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) (hlt : ε'₀ < ε₀)
    (hε'₀ : ε'₀ ≤ criticalMarginConst G S.L) (hU : U ∈ regularFields D W hG ε'₀) :
    IsCritical hr D W hG ε₀ V U := by
  have hδ' := criticalMarginConst_le_criticalityThreshold hG G.isConnected_carrier S.three_le_L
  obtain ⟨hδ, H⟩ := Classical.choose_spec
    (retained_critical_supported hG G.isClosed_mats G.isConnected_carrier S.L S.three_le_L)
  -- `0 ≤ ε'₀` is not assumed: the margin `β = max ε'₀ 0` has `U ∈ 𝔘_W(β)`, `0 ≤ β ≤ δ`, `β < ε₀`
  set β := max ε'₀ 0
  have hβ : 0 ≤ β := le_max_right _ _
  have hUβ := (supportedRegularField_toSupported_iff hG β U hβ).2
    (regularFields_mono (le_max_left _ _) hU)
  have hRM₂ : 2 * S.L ≤ R * S.L ^ e := le_trans (by omega) hRM
  refine ⟨hmin.1, (H D.toSeqDom rfl hRM _ hW _ (SupportField.toSupported_mem _ _ U) β hβ
    (max_le (hε'₀.trans hδ') hδ.le) hUβ.supportedChartPlaquettes).2 ε₀ (V.toLayer D)
    (max_lt hlt hε₀) hUβ ?_⟩
  exact (supportedMinimalField_toSupported_iff hr hRM₂ hW hG hε₀.le hc).2 hmin

/-- **`lem:critical`(ii) on a support of `def:support`**: for a support `W` with `R₂ M₁ ≥ 2` (the
Core has `M₁ ≥ L²`) of a sequence with `RM ≥ 4L`, a field `U ∈ 𝔘_W(ε'₀)`,
`ε'₀ ≤ criticalMarginConst G L`, minimal in `𝔘_W(ε₀) ∩ 𝔙_W(V)` with `ε'₀ < ε₀`, `0 < ε₀ ≤ c₂`,
is critical. -/
theorem DomainSeq.Support.isCritical_of_isMinimal {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (W : D.Support eM₁ heM₁ R₂) (hM : 2 ≤ R₂ * S.L ^ eM₁) {U : SupportField G W.sites}
    (hmin : IsMinimal hr D W.sites hG ε₀ V U) [ConnectedSpace G.carrier]
    (hRM : 4 * S.L ≤ R * S.L ^ e) (hε₀ : 0 < ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L)
    (hlt : ε'₀ < ε₀) (hε'₀ : ε'₀ ≤ criticalMarginConst G S.L)
    (hU : U ∈ regularFields D W.sites hG ε'₀) :
    IsCritical hr D W.sites hG ε₀ V U :=
  hmin.isCritical hRM (W.supportCollar hM) hε₀ hc hlt hε'₀ hU

end MinimalCritical

end WilsonLoop

end CoreLean
