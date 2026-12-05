import CoreLean.WilsonLoop.Core.MinimalOrbit
import CoreLean.WilsonLoop.Core.VariationalCovariance
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Gauge covariance of the critical fields on a support — `lem:problem-covariance`

`lem:problem-covariance` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.5596), on a
support by `thm:support` (l.7026, the paragraph "Lemma problem-covariance on `W`"): for a gauge
transformation `u`, `U ↦ U^u` is a bijection of `𝔘_W(ε₀) ∩ 𝔙_W(V)` onto `𝔘_W(ε₀) ∩ 𝔙_W(V^u)`
which preserves the action and maps critical configurations to critical ones and minimal
configurations to minimal ones; "in particular the critical and the minimal configurations in
`𝔘(ε₀) ∩ 𝔙(V)` form unions of orbits of `𝒢_𝐁`", the case `u ∈ 𝒢_𝐁`, for which `V^u = V`.

The clauses on the constraint set and the minimal fields are
`CoreLean.WilsonLoop.gauge_mem_constraintSet_iff` and `CoreLean.WilsonLoop.isMinimal_gauge_iff`
(`Core/VariationalCovariance.lean`).  This file adds the clause on the critical fields and the
orbits of `𝒢_𝐁`.

## Main definitions

* `CoreLean.WilsonLoop.CriticalFieldsOrbitClosed`: the critical fields on `W` form a union of
  orbits of `𝒢_𝐁`, that is an invariant block (`MulAction.IsInvariantBlock`,
  `CoreLean.WilsonLoop.criticalFieldsOrbitClosed_iff_isInvariantBlock`).

## Main statements

* `CoreLean.WilsonLoop.SupportField.supportedCriticalField_gauge`: upstream's critical condition
  on a support is gauge invariant on `𝔘_W(ε₀)`, `0 ≤ ε₀ ≤ c₂` (`sorry`).
* `CoreLean.WilsonLoop.isCritical_gauge_iff`: `U^u` is critical for the data `V^u` if and only if
  `U` is critical for `V` (`lem:problem-covariance`, the critical clause).
* `CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges`: `𝔙_W(V^u) = 𝔙_W(V)` for
  `u ∈ 𝒢_𝐁` (`sorry`).
* `CoreLean.WilsonLoop.IsCritical.gauge_of_mem_detGauges`,
  `CoreLean.WilsonLoop.IsCritical.of_mem_orbit`, `CoreLean.WilsonLoop.criticalFieldsOrbitClosed`:
  the critical fields form a union of orbits of `𝒢_𝐁` (the last sentence of
  `lem:problem-covariance`).

## Implementation notes

* **The two statements left open.**  `SupportField.supportedCriticalField_gauge` is the
  covariance `J(U^u) = Ad_u J(U)`, `Q(U^u) Ad_u = Ad_u Q(U)` (`eq:current-covariance`,
  `prop:relative-average-order`(v)) for upstream's supported critical condition: upstream proves
  it on the torus with the covariance of the rows as a hypothesis
  (`CoreLean.RetainedVariational.CriticalField.gauge_of_rows`), and the current covariance
  (`CoreLean.RetainedGauge.gauge_current_covariance`); on a support the field is continued by `1`
  off `W`, which the collar makes immaterial (as in `retained_support_restriction`).
  `fieldsWithData_gauge_of_mem_detGauges` says that `V^u = V` on the bonds of the layers with both
  ends in `W` when `u ∈ 𝒢_𝐁` (both ends of such a bond are centres of blocks of the determining
  set, for `2L ≤ RM`), and that the averages of these bonds read the field on `W` only
  (`DomainSeq.ContainsLayerBlocks`, `Core/BlockAverageLocality.lean`).
* **Hypotheses.**  The covariance is stated on `𝔘_W(ε₀)`, `0 ≤ ε₀ ≤ c₂`, for a set with
  upstream's collar and `2L ≤ RM` (in particular a support): there our critical fields are the
  Core's (`CoreLean.WilsonLoop.isCritical_iff_supported`), and the averages are in the domain of
  the holomorphic average which upstream's `Q` uses.  The Core states the lemma for
  `ε₀ ≤ L⁻² c'₄`.

## References

* Core, `lem:problem-covariance` and its proof, `thm:support` (the paragraph on
  `lem:problem-covariance`), `eq:current-covariance`, `prop:relative-average-order`(v).
-/

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open RetainedVariational

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {hG : G.LieInput} {ε₀ : ℝ}

/-- **The critical condition on a support is gauge invariant** (Core, `lem:problem-covariance`,
the critical clause, on a support by `thm:support`): for a field `U ∈ 𝔘_W(ε₀)`, `0 ≤ ε₀ ≤ c₂`, on
a set with upstream's collar of a sequence with `2L ≤ RM`, if the supported configuration of `U`
is upstream's `SupportedCriticalField`, so is that of `U^u`, for every gauge transformation `u`.

The proof, as in the Core, is `J(U^u) = Ad_u J(U)` and `Q(U^u) Ad_u = Ad_u Q(U)`, so that
`δA ↦ Ad_u δA` maps the kernel of `Q(U)` onto that of `Q(U^u)` and preserves the pairing; upstream
has the torus form `CoreLean.RetainedVariational.CriticalField.gauge_of_rows` (with the covariance
of the rows as a hypothesis) and `CoreLean.RetainedGauge.gauge_current_covariance`.  On the torus,
`CoreLean.RetainedVariational.retained_problem_covariance`
(`CoreLean/RetainedVariationalAveraging.lean`, its step on the critical fields) discharges the
row-covariance hypothesis of `gauge_of_rows`, through `variationalRowCharts_of_plaquettes` and
`CoreLean.SFCov.Qseq_gauge_loc_active`; the proof here should follow it.  On a support the field
is continued by `1` off `W`; the masked current and the collar make this continuation harmless
(as in `retained_support_restriction`). -/
theorem SupportField.supportedCriticalField_gauge (hr : G.IsLogRadius r) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) {U : SupportField G W}
    (hU : U ∈ regularFields D W hG ε₀)
    (hcrit : SupportedCriticalField D.toSeqDom hG
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (U.toSupported D.toSeqDom D.size_eq_N0))
    (u : Site S.size → G.carrier) :
    SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      ((U.gauge u).toSupported D.toSeqDom D.size_eq_N0) := by
  sorry

/-- **`lem:problem-covariance`, the critical clause, on a support**: on a set with upstream's
collar of a sequence with `2L ≤ RM` and for `0 ≤ ε₀ ≤ c₂`, `U^u` is critical in
`𝔘_W(ε₀) ∩ 𝔙_W(V^u)` if and only if `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)`, for every gauge
transformation `u`; the group is closed and connected. -/
theorem isCritical_gauge_iff (hr : G.IsLogRadius r) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) (V : Data G S) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    IsCritical hr D W hG ε₀ (V.gauge u) (U.gauge u) ↔ IsCritical hr D W hG ε₀ V U := by
  rw [isCritical_iff, isCritical_iff, gauge_mem_constraintSet_iff hr D W hGc hconn hG ε₀ V U u]
  refine and_congr_right fun hCS ↦ ⟨fun h ↦ ?_, fun h ↦
    SupportField.supportedCriticalField_gauge hr hGc hconn hRM hW hε hc hCS.1 h u⟩
  have h' := SupportField.supportedCriticalField_gauge hr hGc hconn hRM hW hε hc
    (gauge_mem_regularFields hGc hconn hCS.1 u) h u⁻¹
  rwa [SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one] at h'

/-- **The data are invariant under `𝒢_𝐁`** (Core, the last sentence of the proof of
`lem:problem-covariance`: "`u ∈ 𝒢_𝐁`, for which `V^u = V`", on a support by `thm:support`): for a
set `W` which contains the blocks of the bonds of the layers with both ends in it (in particular a
support) and `2L ≤ RM`, `𝔙_W(V^u) = 𝔙_W(V)` for every `u ∈ 𝒢_𝐁`.

Proof sketch: a bond of the layer `Γ_j` with both ends in `W` has `u = 1` at both ends, since
both are centres of blocks of the determining set: one lies in `Ω_j \ Ω_{j+1}`, and the other,
if it is not in `Ω_j`, is the centre of a block of `Γ_{j-1}` (`L` is odd, and the
`a_j`-neighbourhood of `Ω_j` lies in `Ω_{j-1}` by `eq:separation`, using `2L ≤ RM`); so
`V^u = V` there.  The averages of these bonds read the field on `W` only
(`DomainSeq.ContainsLayerBlocks`), so the continuation of the field by `V₀` or by `(V^u)₀` off `W`
does not matter.

The torus analogue is `CoreLean.RetainedGauge.layerData_gauge_fixing_determining`
(`CoreLean/RetainedLandauBoxAxial.lean`), used in the same way in
`CoreLean.RetainedVariational.retained_problem_covariance`
(`CoreLean/RetainedVariationalAveraging.lean`).  A first step is a bridge between
`DomainSeq.detGauges` and upstream's `CoreLean.RetainedAxialRepresentative.FixesDetermining`. -/
theorem fieldsWithData_gauge_of_mem_detGauges (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.ContainsLayerBlocks W) (V : Data G S)
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) :
    fieldsWithData hr D W (V.gauge u) = fieldsWithData hr D W V := by
  sorry

/-- **The critical fields are invariant under `𝒢_𝐁`** (Core, `lem:problem-covariance`, the last
sentence, on a support by `thm:support`): on a set with upstream's collar of a sequence with
`2L ≤ RM` and for `0 ≤ ε₀ ≤ c₂`, if `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)`, so is `U^u` for every
`u ∈ 𝒢_𝐁`. -/
theorem IsCritical.gauge_of_mem_detGauges (hr : G.IsLogRadius r) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) {V : Data G S} {U : SupportField G W}
    (h : IsCritical hr D W hG ε₀ V U) {u : GaugeTransform G.carrier S.size}
    (hu : u ∈ D.detGauges G) : IsCritical hr D W hG ε₀ V (U.gauge u) := by
  have h' := (isCritical_gauge_iff hr hGc hconn hRM hW hε hc V U u).2 h
  have hV := fieldsWithData_gauge_of_mem_detGauges hr hRM
    (DomainSeq.containsLayerBlocks_of_supportCollar hRM hW) V hu
  exact ⟨⟨h'.1.1, hV ▸ h'.1.2⟩, h'.2⟩

/-- **The critical fields form a union of orbits of `𝒢_𝐁`** (Core, `lem:problem-covariance`, the
last sentence, on a support): under the hypotheses of `IsCritical.gauge_of_mem_detGauges`, every
field of the orbit of a critical field under `𝒢_𝐁` is critical. -/
theorem IsCritical.of_mem_orbit (hr : G.IsLogRadius r) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) {V : Data G S} {U U' : SupportField G W}
    (h : IsCritical hr D W hG ε₀ V U) (hU' : U' ∈ MulAction.orbit (D.detGauges G) U) :
    IsCritical hr D W hG ε₀ V U' := by
  obtain ⟨u, hu, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hU'
  exact h.gauge_of_mem_detGauges hr hGc hconn hRM hW hε hc hu

/-- **The critical fields form a union of orbits of `𝒢_𝐁`** on `W` (Core, `lem:problem-covariance`,
the last sentence), as a property of `W` and `ε₀`: for all data `V`, every field of the orbit
under `𝒢_𝐁` of a field critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` is critical. -/
def CriticalFieldsOrbitClosed (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (hG : G.LieInput) (ε₀ : ℝ) : Prop :=
  ∀ (V : Data G S) (U U' : SupportField G W), IsCritical hr D W hG ε₀ V U →
    U' ∈ MulAction.orbit (D.detGauges G) U → IsCritical hr D W hG ε₀ V U'

/-- `lem:problem-covariance` on a support: under the hypotheses of `IsCritical.of_mem_orbit`, the
critical fields form a union of orbits of `𝒢_𝐁`. -/
theorem criticalFieldsOrbitClosed (hr : G.IsLogRadius r) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L) :
    CriticalFieldsOrbitClosed hr D W hG ε₀ :=
  fun _ _ _ h hU' ↦ h.of_mem_orbit hr hGc hconn hRM hW hε hc hU'

omit [NeZero N] in
/-- `CriticalFieldsOrbitClosed` says that, for all data, the set of critical fields is an invariant
block of the action of `𝒢_𝐁` (`MulAction.IsInvariantBlock`): it is a union of orbits. -/
theorem criticalFieldsOrbitClosed_iff_isInvariantBlock {hr : G.IsLogRadius r} :
    CriticalFieldsOrbitClosed hr D W hG ε₀ ↔
      ∀ V : Data G S,
        MulAction.IsInvariantBlock (D.detGauges G) {U | IsCritical hr D W hG ε₀ V U} := by
  refine ⟨fun h V g ↦ ?_, fun h V U U' hU hU' ↦ ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact h V U _ hU (MulAction.mem_orbit U g)
  · obtain ⟨g, rfl⟩ := hU'
    exact h V g (Set.smul_mem_smul_set hU)

end WilsonLoop

end CoreLean
