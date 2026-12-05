import CoreLean.WilsonLoop.Core.ConstraintLocality
import CoreLean.WilsonLoop.Core.SupportedGaugeBridge
import CoreLean.WilsonLoop.Core.SupportedTheorems
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Gauge covariance of the critical fields on a support — `lem:problem-covariance`

`lem:problem-covariance` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.5596), on a
support by `thm:support` (l.7026, the paragraph "Lemma problem-covariance on `W`"): for `V` and
`ε₀` as in `def:minimal` (`0 < ε₀ ≤ L⁻² c'₄`, `c'₄ = min {r_o/2, c₂}`) and a gauge transformation
`u`, `U ↦ U^u` is a bijection of `𝔘_W(ε₀) ∩ 𝔙_W(V)` onto `𝔘_W(ε₀) ∩ 𝔙_W(V^u)` which preserves
the action and maps critical configurations to critical ones and minimal configurations to
minimal ones; "in particular the critical and the minimal configurations in `𝔘(ε₀) ∩ 𝔙(V)` form
unions of orbits of `𝒢_𝐁`", the case `u ∈ 𝒢_𝐁`, for which `V^u = V`.

The clauses on the constraint set and the minimal fields are
`CoreLean.WilsonLoop.gauge_mem_constraintSet_iff` and `CoreLean.WilsonLoop.isMinimal_gauge_iff`
(`Core/VariationalCovariance.lean`), and `V^u = V` on the constraints is
`CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges` (`Core/ConstraintLocality.lean`).
This file adds the clause on the critical fields and the orbits of `𝒢_𝐁`.

## Main definitions

* `CoreLean.WilsonLoop.SupportedCriticalGaugeInvariant`: the critical condition on `W` is gauge
  invariant at `ε₀`, a property of a sequence and a set (`DomainSeq.SupportPred`).
* `CoreLean.WilsonLoop.CriticalFieldsOrbitClosed`: the critical fields on `W` form a union of
  orbits of `𝒢_𝐁`, that is an invariant block (`MulAction.IsInvariantBlock`,
  `CoreLean.WilsonLoop.criticalFieldsOrbitClosed_iff_isInvariantBlock`).

## Main statements

* `CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant`: the critical clause as the Core
  states it, below a threshold `δ > 0` (the part of the unformalised `L⁻² c'₄`) and for
  `2L ≤ RM` (`sorry`).
* `CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant_of_four_mul_le`: the same for
  `4L ≤ RM`, below upstream's threshold, proved from upstream's
  `CoreLean.RetainedVariational.retained_support_problem_covariance`.
* `CoreLean.WilsonLoop.isCritical_gauge_iff`,
  `CoreLean.WilsonLoop.IsCritical.gauge_of_mem_detGauges`,
  `CoreLean.WilsonLoop.IsCritical.of_mem_orbit`, `CoreLean.WilsonLoop.criticalFieldsOrbitClosed`:
  where the critical condition is gauge invariant, `U^u` is critical for `V^u` if and only if `U`
  is critical for `V`, and the critical fields form a union of orbits of `𝒢_𝐁`.
* `CoreLean.WilsonLoop.HoldsOnCollaredAt.isCritical_gauge_iff`,
  `CoreLean.WilsonLoop.HoldsOnCollaredAt.criticalFieldsOrbitClosed`: the same on every set with
  upstream's collar, for every `κ` (`κ ≥ 2` for the orbits).
* `CoreLean.WilsonLoop.exists_isCritical_gauge_iff`,
  `CoreLean.WilsonLoop.exists_criticalFieldsOrbitClosed`: the Core's form, `2L ≤ RM`, from the
  open statement; `CoreLean.WilsonLoop.exists_isCritical_gauge_iff_of_four_mul_le`,
  `CoreLean.WilsonLoop.exists_criticalFieldsOrbitClosed_of_four_mul_le`: for `4L ≤ RM`, proved;
  the last is what `thm:minimiser` uses (`Core/Minimiser.lean`).

## Implementation notes

* **The thresholds.**  The Core states the lemma for `ε₀ ≤ L⁻² c'₄` and `2L ≤ RM`, and proves the
  critical clause from `J(U^u) = Ad_u J(U)` and `Q(U^u) Ad_u = Ad_u Q(U)` (`eq:current-covariance`,
  `prop:relative-average-order`(v)), which needs `L² ε₀ ≤ c'₄` since the blocks of a bond of a
  layer lie in `Ω_{j-1}` (`lem:layer-bonds`(ii)).  The constant `c'₄` is not formalised, so the
  statement in the Core's form, `exists_supportedCriticalGaugeInvariant`, has an
  existential threshold (ledger #162).  Upstream proves the clause through its `lem:critical`
  (`CoreLean.RetainedVariational.retained_critical_supported`: below its threshold a supported
  field is critical if and only if it is stationary in its fibre), with the threshold
  `δ = min {ε_b, ε/L²}`, which plays the part of the threshold `min {c_b, L⁻² c'₄}` of the Core's
  `lem:critical`, and `4L ≤ RM` (ledger #143); that is
  `exists_supportedCriticalGaugeInvariant_of_four_mul_le`.  It is enough for
  `thm:minimiser`, whose numbers are chosen.
* **The critical condition.**  Our critical fields (`CoreLean.WilsonLoop.IsCritical`) are those
  of upstream's supported critical condition (`CoreLean.WilsonLoop.isCritical_iff`).  It is
  defined for every `ε₀`, and it coincides with the Core's `def:minimal`(i) only below
  `L⁻² c'₄`, where the Core defines criticality.

## References

* Core, `lem:problem-covariance` and its proof, `def:minimal`, `lem:critical`, `thm:support` (the
  paragraph on `lem:problem-covariance`), `eq:current-covariance`,
  `prop:relative-average-order`(v).
-/

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open RetainedVariational

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {hG : G.LieInput} {ε₀ : ℝ}

/-! ### The critical clause on a support -/

omit [CompactSpace G.carrier] [NeZero N] in
variable (G) in
/-- **The critical condition on `W` is gauge invariant at `ε₀`** (Core, `lem:problem-covariance`,
the critical clause, on a support by `thm:support`): for every field `U ∈ 𝔘_W(ε₀)` whose supported
configuration is upstream's `SupportedCriticalField` and every gauge transformation `u`, the
supported configuration of `U^u` is a `SupportedCriticalField`.  A property of a sequence of
domains and a set of fine sites (`DomainSeq.SupportPred`), for the statements on every set with
upstream's collar (`HoldsOnCollaredAt`). -/
def SupportedCriticalGaugeInvariant (hG : G.LieInput) (ε₀ : ℝ) : DomainSeq.SupportPred :=
  @fun S _ _ _ _ D W ↦ ∀ ⦃U : SupportField G W⦄, U ∈ regularFields D W hG ε₀ →
    SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0) →
    ∀ u : Site S.size → G.carrier,
      SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        ((U.gauge u).toSupported D.toSeqDom D.size_eq_N0)

omit [CompactSpace G.carrier] in
/-- **The critical condition on a support is gauge invariant** (Core, `lem:problem-covariance`,
the critical clause, on a support by `thm:support`): for a closed connected gauge group with a
Lie input and `L ≥ 3` there is `δ > 0` such that, on every set with upstream's collar of a
sequence with the scale factor `L` and `2L ≤ RM` (`HoldsOnCollaredAt 2 L`), the critical
condition is gauge invariant at every `0 ≤ ε₀ ≤ δ` (`SupportedCriticalGaugeInvariant`).

The Core states the lemma for `ε₀ ≤ L⁻² c'₄`, `c'₄ = min {r_o/2, c₂}` (`def:minimal`); `c'₄` is
not formalised, and `δ` stands for it (ledger #162).  The proof in the Core is
`J(U^u) = Ad_u J(U)` and `Q(U^u) Ad_u = Ad_u Q(U)`, so that `δA ↦ Ad_u δA` maps the kernel of
`Q(U)` onto that of `Q(U^u)` and preserves the pairing; upstream has the torus form
`CoreLean.RetainedVariational.CriticalField.gauge_of_rows` (with the covariance of the rows as a
hypothesis) and `CoreLean.RetainedGauge.gauge_current_covariance`.  On the torus,
`CoreLean.RetainedVariational.retained_problem_covariance`
(`CoreLean/RetainedVariationalAveraging.lean`, its step on the critical fields) discharges the
row-covariance hypothesis of `gauge_of_rows`, through `variationalRowCharts_of_plaquettes` and
`CoreLean.SFCov.Qseq_gauge_loc_active`; the proof here should follow it.  On a support the field
is continued by `1` off `W`; the masked current and the collar make this continuation harmless
(as in `retained_support_restriction`).  For `4L ≤ RM` this is
`exists_supportedCriticalGaugeInvariant_of_four_mul_le`. -/
theorem exists_supportedCriticalGaugeInvariant (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ HoldsOnCollaredAt 2 L fun D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → SupportedCriticalGaugeInvariant G hG ε₀ D W := by
  sorry

omit [CompactSpace G.carrier] in
/-- **The critical condition on a support is gauge invariant, for `4L ≤ RM`** (Core,
`lem:problem-covariance`, the critical clause, on a support by `thm:support`; upstream's
`CoreLean.RetainedVariational.retained_support_problem_covariance`): the statement of
`exists_supportedCriticalGaugeInvariant` on the sets with upstream's collar of the sequences with
`4L ≤ RM`.

The threshold is upstream's `δ = min {ε_b, ε/L²}`, that of upstream's `lem:critical` (the part of
`min {c_b, L⁻² c'₄}`), and `4L ≤ RM` is the hypothesis of upstream's `lem:critical` (ledger #143):
upstream proves the clause through `lem:critical`, below `δ` a supported field being critical if
and only if it is stationary in its fibre, and stationarity being gauge covariant.  The fibre is
that of the field's own data. -/
theorem exists_supportedCriticalGaugeInvariant_of_four_mul_le (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ HoldsOnCollaredAt 4 L fun D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → SupportedCriticalGaugeInvariant G hG ε₀ D W := by
  obtain ⟨δ, hδ, hcov⟩ := exists_supportedCriticalField_gaugeSupportedConfig hG hGc hconn hL
  refine ⟨δ, hδ, fun S e he R _ D W hSL hRM hW ε₀ hε hεδ U hU hcrit u ↦ ?_⟩
  rw [SupportField.toSupported_gauge D.toSeqDom D.size_eq_N0 U u]
  exact hcov hSL hRM hW hε hεδ _ _ (fun _ ↦ (u _).2) _ (mem_supportedDataFibre_layerData _ _ _)
    ((supportedRegularField_toSupported_iff hG ε₀ U hε).2 hU) hcrit

/-- **`lem:problem-covariance`, the critical clause**: if the critical condition on `W` is gauge
invariant at `ε₀` (`SupportedCriticalGaugeInvariant`), then `U^u` is critical in
`𝔘_W(ε₀) ∩ 𝔙_W(V^u)` if and only if `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)`, for all data `V` and
every gauge transformation `u`; the group is connected. -/
theorem isCritical_gauge_iff (hr : G.IsLogRadius r) (hconn : IsConnected (G.carrier : Set GLN))
    (hinv : SupportedCriticalGaugeInvariant G hG ε₀ D W) (V : Data G S) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    IsCritical hr D W hG ε₀ (V.gauge u) (U.gauge u) ↔ IsCritical hr D W hG ε₀ V U := by
  rw [isCritical_iff, isCritical_iff,
    gauge_mem_constraintSet_iff hr D W G.isClosed_mats hconn hG ε₀ V U u]
  refine and_congr_right fun hCS ↦ ⟨fun hc ↦ ?_, fun hc ↦ hinv hCS.1 hc u⟩
  have h' := hinv (gauge_mem_regularFields G.isClosed_mats hconn hCS.1 u) hc u⁻¹
  rwa [SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one] at h'

/-- **The critical fields are invariant under `𝒢_𝐁`** (Core, `lem:problem-covariance`, the last
sentence, on a support by `thm:support`): if the critical condition on `W` is gauge invariant at
`ε₀`, `W` contains the blocks of the bonds of its layers and `2L ≤ RM`, then for `U` critical in
`𝔘_W(ε₀) ∩ 𝔙_W(V)` so is `U^u`, for every `u ∈ 𝒢_𝐁` (for which `𝔙_W(V^u) = 𝔙_W(V)`,
`fieldsWithData_gauge_of_mem_detGauges`). -/
theorem IsCritical.gauge_of_mem_detGauges (hr : G.IsLogRadius r)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hinv : SupportedCriticalGaugeInvariant G hG ε₀ D W)
    {V : Data G S} {U : SupportField G W} (h : IsCritical hr D W hG ε₀ V U)
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) :
    IsCritical hr D W hG ε₀ V (U.gauge u) := by
  have h' := (isCritical_gauge_iff hr hconn hinv V U u).2 h
  have hV := fieldsWithData_gauge_of_mem_detGauges hr hRM hWL V hu
  exact ⟨⟨h'.1.1, hV ▸ h'.1.2⟩, h'.2⟩

/-- **The critical fields form a union of orbits of `𝒢_𝐁`** (Core, `lem:problem-covariance`, the
last sentence, on a support): under the hypotheses of `IsCritical.gauge_of_mem_detGauges`, every
field of the orbit of a critical field under `𝒢_𝐁` is critical. -/
theorem IsCritical.of_mem_orbit (hr : G.IsLogRadius r) (hconn : IsConnected (G.carrier : Set GLN))
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hWL : D.ContainsLayerBlocks W)
    (hinv : SupportedCriticalGaugeInvariant G hG ε₀ D W) {V : Data G S}
    {U U' : SupportField G W} (h : IsCritical hr D W hG ε₀ V U)
    (hU' : U' ∈ MulAction.orbit (D.detGauges G) U) : IsCritical hr D W hG ε₀ V U' := by
  obtain ⟨u, hu, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hU'
  exact h.gauge_of_mem_detGauges hr hconn hRM hWL hinv hu

/-! ### The critical fields form a union of orbits of `𝒢_𝐁` -/

/-- **The critical fields form a union of orbits of `𝒢_𝐁`** on `W` (Core, `lem:problem-covariance`,
the last sentence), as a property of `W` and `ε₀`: for all data `V`, every field of the orbit
under `𝒢_𝐁` of a field critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` is critical. -/
def CriticalFieldsOrbitClosed (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (hG : G.LieInput) (ε₀ : ℝ) : Prop :=
  ∀ (V : Data G S) (U U' : SupportField G W), IsCritical hr D W hG ε₀ V U →
    U' ∈ MulAction.orbit (D.detGauges G) U → IsCritical hr D W hG ε₀ V U'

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

/-- `lem:problem-covariance` on a support: under the hypotheses of `IsCritical.of_mem_orbit`, the
critical fields form a union of orbits of `𝒢_𝐁`. -/
theorem criticalFieldsOrbitClosed (hr : G.IsLogRadius r)
    (hconn : IsConnected (G.carrier : Set GLN)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hinv : SupportedCriticalGaugeInvariant G hG ε₀ D W) :
    CriticalFieldsOrbitClosed hr D W hG ε₀ :=
  fun _ _ _ h hU' ↦ h.of_mem_orbit hr hconn hRM hWL hinv hU'

/-! ### On every set with upstream's collar -/

namespace HoldsOnCollaredAt

variable {κ L : ℕ} {δ : ℝ}

/-- **`lem:problem-covariance`, the critical clause, on every set with the collar**: where the
critical condition is gauge invariant below `δ`, `U^u` is critical for `V^u` if and only if `U` is
critical for `V`, below `δ`. -/
theorem isCritical_gauge_iff (hr : G.IsLogRadius r) (hconn : IsConnected (G.carrier : Set GLN))
    (h : HoldsOnCollaredAt κ L fun D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → SupportedCriticalGaugeInvariant G hG ε₀ D W) :
    HoldsOnCollaredAt κ L @fun S _ _ _ _ D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → ∀ (V : Data G S) (U : SupportField G W)
        (u : Site S.size → G.carrier),
        IsCritical hr D W hG ε₀ (V.gauge u) (U.gauge u) ↔ IsCritical hr D W hG ε₀ V U :=
  h.mono (fun _ _ h' _ hε hεδ ↦ WilsonLoop.isCritical_gauge_iff hr hconn (h' hε hεδ)) le_rfl

/-- **The critical fields form a union of orbits of `𝒢_𝐁` on every set with the collar** (Core,
`lem:problem-covariance`, the last sentence): for `κ ≥ 2`, where the critical condition is gauge
invariant below `δ`, `CriticalFieldsOrbitClosed` holds below `δ`.  A set with upstream's collar
contains the blocks of the bonds of its layers
(`DomainSeq.containsLayerBlocks_of_supportCollar`). -/
theorem criticalFieldsOrbitClosed (hr : G.IsLogRadius r)
    (hconn : IsConnected (G.carrier : Set GLN)) (hκ : 2 ≤ κ)
    (h : HoldsOnCollaredAt κ L fun D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → SupportedCriticalGaugeInvariant G hG ε₀ D W) :
    HoldsOnCollaredAt κ L fun D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → CriticalFieldsOrbitClosed hr D W hG ε₀ := by
  intro S e he R _ D W hSL hRM hW ε₀ hε hεδ
  have hRM₂ : 2 * S.L ≤ R * S.L ^ e := (Nat.mul_le_mul_right _ hκ).trans hRM
  exact WilsonLoop.criticalFieldsOrbitClosed hr hconn hRM₂
    (DomainSeq.containsLayerBlocks_of_supportCollar hRM₂ hW) (h D W hSL hRM hW hε hεδ)

end HoldsOnCollaredAt

/-- **`lem:problem-covariance`, the critical clause, in the Core's form**: for a connected gauge
group with a Lie input and `L ≥ 3` there is `δ > 0` such that, on every set with upstream's collar
of a sequence with the scale factor `L` and `2L ≤ RM`, for `0 ≤ ε₀ ≤ δ`, `U^u` is critical in
`𝔘_W(ε₀) ∩ 𝔙_W(V^u)` if and only if `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)`.  From
`exists_supportedCriticalGaugeInvariant` (`δ` standing for `L⁻² c'₄`, ledger #162). -/
theorem exists_isCritical_gauge_iff (hr : G.IsLogRadius r)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ HoldsOnCollaredAt 2 L @fun S _ _ _ _ D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → ∀ (V : Data G S) (U : SupportField G W)
        (u : Site S.size → G.carrier),
        IsCritical hr D W hG ε₀ (V.gauge u) (U.gauge u) ↔ IsCritical hr D W hG ε₀ V U :=
  have ⟨δ, hδ, h⟩ := exists_supportedCriticalGaugeInvariant G.isClosed_mats hconn hG hL
  ⟨δ, hδ, h.isCritical_gauge_iff hr hconn⟩

/-- **`lem:problem-covariance`, the critical clause, for `4L ≤ RM`**: the statement of
`exists_isCritical_gauge_iff` on the sets with upstream's collar of the sequences with
`4L ≤ RM`, below upstream's threshold `δ = min {ε_b, ε/L²}` (the part of `min {c_b, L⁻² c'₄}`,
ledger #143), from `exists_supportedCriticalGaugeInvariant_of_four_mul_le`. -/
theorem exists_isCritical_gauge_iff_of_four_mul_le (hr : G.IsLogRadius r)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ HoldsOnCollaredAt 4 L @fun S _ _ _ _ D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → ∀ (V : Data G S) (U : SupportField G W)
        (u : Site S.size → G.carrier),
        IsCritical hr D W hG ε₀ (V.gauge u) (U.gauge u) ↔ IsCritical hr D W hG ε₀ V U :=
  have ⟨δ, hδ, h⟩ :=
    exists_supportedCriticalGaugeInvariant_of_four_mul_le G.isClosed_mats hconn hG hL
  ⟨δ, hδ, h.isCritical_gauge_iff hr hconn⟩

/-- **The critical fields form a union of orbits of `𝒢_𝐁`, in the Core's form** (Core,
`lem:problem-covariance`, the last sentence, on a support by `thm:support`): for a connected gauge
group with a Lie input and `L ≥ 3` there is `δ > 0` such that `CriticalFieldsOrbitClosed` holds at
every `0 ≤ ε₀ ≤ δ` on every set with upstream's collar of a sequence with the scale factor `L` and
`2L ≤ RM`.  From `exists_supportedCriticalGaugeInvariant` (ledger #162). -/
theorem exists_criticalFieldsOrbitClosed (hr : G.IsLogRadius r)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ HoldsOnCollaredAt 2 L fun D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → CriticalFieldsOrbitClosed hr D W hG ε₀ :=
  have ⟨δ, hδ, h⟩ := exists_supportedCriticalGaugeInvariant G.isClosed_mats hconn hG hL
  ⟨δ, hδ, h.criticalFieldsOrbitClosed hr hconn le_rfl⟩

/-- **The critical fields form a union of orbits of `𝒢_𝐁`, for `4L ≤ RM`**: the statement of
`exists_criticalFieldsOrbitClosed` on the sets with upstream's collar of the sequences with
`4L ≤ RM`, below upstream's threshold `δ = min {ε_b, ε/L²}` (the part of `min {c_b, L⁻² c'₄}`,
ledger #143), from `exists_supportedCriticalGaugeInvariant_of_four_mul_le`.  This is the form
which `thm:minimiser` uses (`Core/Minimiser.lean`). -/
theorem exists_criticalFieldsOrbitClosed_of_four_mul_le (hr : G.IsLogRadius r)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ HoldsOnCollaredAt 4 L fun D W ↦
      ∀ ⦃ε₀ : ℝ⦄, 0 ≤ ε₀ → ε₀ ≤ δ → CriticalFieldsOrbitClosed hr D W hG ε₀ :=
  have ⟨δ, hδ, h⟩ :=
    exists_supportedCriticalGaugeInvariant_of_four_mul_le G.isClosed_mats hconn hG hL
  ⟨δ, hδ, h.criticalFieldsOrbitClosed hr hconn (by norm_num)⟩

end WilsonLoop

end CoreLean
