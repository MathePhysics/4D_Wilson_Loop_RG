module

public import CoreLean.WilsonLoop.Core.CriticalFields
public import CoreLean.WilsonLoop.Core.MinimiserExistence

/-!
# The critical fields form a closed set — `def:minimal`(i)

A field `U` is critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` (Core, `def:minimal`(i), `def:support`(iii);
`CoreLean.WilsonLoop.IsCritical`) if it lies in this set and its current annihilates the real
`1`-forms of `W` in the kernel of `Q(U)`.  The first condition is closed in the pair `(V, U)`
(`isClosed_minimiserGraph`), on the range `ε₀ ≤ c₂` where the constraint set lies in the domain of
the averages (`constraintSet_subset_avgDomainOn`).  The second does not involve the data: it is a
condition on `U ∈ 𝔘_W(ε₀)` alone, closed on the small fields, those with
`ε₀ ≤ criticalMarginConst G L` (`isClosed_regularCriticalFields`).

## Main definitions

* `CoreLean.WilsonLoop.regularCriticalFields`: the fields of `𝔘_W(ε₀)` whose supported
  configuration is upstream's `SupportedCriticalField`, the part of the definition of the critical
  fields which does not involve the data.

## Main statements

* `CoreLean.WilsonLoop.isClosed_setOf_isCritical_and_mem_regularFields`: if the regular critical
  fields of `𝔘_W(ε₀)` form a closed set, so do the pairs of a parameter `x` and a field of `𝔘_W(ε₀)`
  critical in `𝔘_W(α) ∩ 𝔙_W(d x)`, for data `d x` continuous in `x`.
* `CoreLean.WilsonLoop.isClosed_regularCriticalFields`: for `ε₀ ≤ criticalMarginConst G L`,
  `regularCriticalFields D W hG ε₀` is closed, on every set `W` with upstream's `SupportCollar`, for
  `RM ≥ 4L`.

## Implementation notes

`isClosed_regularCriticalFields` is the statement on upstream's supported configurations
(`isClosed_inter_setOf_supportedCriticalField`, from `Core/SupportedCriticalClosed.lean`), on the
image of `𝔘_W(ε₀)`, which is compact and consists of small fields
(`supportedRegularField_toSupported_iff`).  There, at small plaquettes, `Q(U)` maps the real forms
of `W` onto the real data of the layers (Core, `prop:constraint-chart`(iii), carried to `W` by
(v)), and `Q(U)` and the supported current depend continuously on `U`; at a limit `U` of critical
fields `Uₙ`, every real form `A` with `Q(U) A = 0` is the limit of forms `Aₙ` in the kernel of
`Q(Uₙ)`, and `⟨A, J(U)⟩ = lim ⟨Aₙ, J(Uₙ)⟩ = 0`.

## References

* Core, `def:minimal`(i), `def:support`(iii), `prop:constraint-chart`(iii), (v).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

section RegularCriticalFields

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The regular critical fields**: the fields `U ∈ 𝔘_W(ε₀)` whose current `J_W(U)` annihilates the
real `1`-forms of `W` in the kernel of `Q(U)` (Core, `def:minimal`(i), `def:support`(iii);
upstream's `SupportedCriticalField` of the supported configuration of `U`).  The Core defines the
critical fields for given data `V`; they are the regular critical fields in `𝔙_W(V)`
(`isCritical_iff_mem_regularCriticalFields`), so this set is the part of the definition which does
not involve the data. -/
def regularCriticalFields (D : DomainSeq S e he R) (W : Finset (Site S.size)) (hG : G.LieInput)
    (ε₀ : ℝ) : Set (SupportField G W) :=
  {U | U ∈ regularFields D W hG ε₀ ∧
    SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0)}

variable {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput} {ε₀ : ℝ}

/-- Unfolding `regularCriticalFields`: the bounds of `𝔘_W(ε₀)` and upstream's
`SupportedCriticalField`. -/
theorem mem_regularCriticalFields_iff {U : SupportField G W} :
    U ∈ regularCriticalFields D W hG ε₀ ↔ U ∈ regularFields D W hG ε₀ ∧
      SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (U.toSupported D.toSeqDom D.size_eq_N0) :=
  Iff.rfl

/-- **The critical fields for the data `V` are the regular critical fields in `𝔙_W(V)`** (Core,
`def:minimal`(i), `def:support`(iii)). -/
theorem isCritical_iff_mem_regularCriticalFields [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {V : Data G S} {U : SupportField G W} :
    IsCritical hr D W hG ε₀ V U ↔
      U ∈ regularCriticalFields D W hG ε₀ ∧ U ∈ fieldsWithData hr D W V :=
  and_right_comm

/-- **The critical pairs form a closed set if the regular critical fields do** (Core,
`def:minimal`(i), `def:support`(iii)): let the data `d x` depend continuously on a parameter `x` at
the orders `i ≤ j`, `Ω_{j+1} = ∅`, and let the constraint sets `𝔘_W(α) ∩ 𝔙_W(V)` lie in the domain
`𝒪_W` of the averages (`constraintSet_subset_avgDomainOn`).  If the critical fields of `𝔘_W(ε₀)`
form a closed set (`regularCriticalFields`), then so do the pairs `(x, U)` with `U ∈ 𝔘_W(ε₀)`
critical in `𝔘_W(α) ∩ 𝔙_W(d x)`: they are the pairs of the closed graph of the variational problem
(`isClosed_preimage_minimiserGraph`) with `U` a regular critical field.  The two constants differ in
the applications: the problem has `α = a^v_0`, and the minimisers lie in the smaller
`𝔘_W(B₃ a^v_1)`. -/
theorem isClosed_setOf_isCritical_and_mem_regularFields [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {α : ℝ}
    (hO : ∀ V, constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V)
    (hC : IsClosed (regularCriticalFields D W hG ε₀)) {X : Type*} [TopologicalSpace X]
    {d : X → Data G S} {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) (hd : ∀ i ≤ j, Continuous fun x ↦ d x i) :
    IsClosed {p : X × SupportField G W |
      IsCritical hr D W hG α (d p.1) p.2 ∧ p.2 ∈ regularFields D W hG ε₀} := by
  convert (isClosed_preimage_minimiserGraph (hr := hr) (hG := hG) hΩ hd α).inter
    (hC.preimage continuous_snd) using 1
  ext ⟨x, U⟩
  refine Iff.trans ?_ (and_congr_left' (mk_mem_minimiserGraph_iff (hO (d x)))).symm
  exact ⟨fun h ↦ ⟨h.1.mem_constraintSet,
      (isCritical_iff_mem_regularCriticalFields.1 (h.1.of_mem_regularFields h.2)).1⟩,
    fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- **The regular critical fields form a closed set** (Core, `def:minimal`(i), `def:support`(iii),
with the surjectivity of `Q(U)` on the real forms of `prop:constraint-chart`(iii), carried to `W` by
(v)): for a sequence of domains with `RM ≥ 4L`, a set `W` of fine sites with upstream's
`SupportCollar` and `ε₀ ≤ criticalMarginConst G L`, the number in the role of the Core's `c_b`, the
fields `U ∈ 𝔘_W(ε₀)` whose current annihilates the real forms of `W` in the kernel of `Q(U)` form a
closed set.

The Core does not state it; it is the closedness on which the continuity of the minimiser
(`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`, and up to gauge
`Core/FreeMinimiserContinuity.lean`) rests.  It is `isClosed_inter_setOf_supportedCriticalField` on
the image of `𝔘_W(ε₀)`, a compact set of small configurations.  The group need not be connected. -/
theorem isClosed_regularCriticalFields [CompactSpace G.carrier] [NeZero N]
    (hRM : 4 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hc : ε₀ ≤ criticalMarginConst G S.L) : IsClosed (regularCriticalFields D W hG ε₀) := by
  -- the regular fields, as upstream's supported configurations: a compact set of small fields
  let s := SupportField.toSupported D.toSeqDom D.size_eq_N0 '' regularFields D W hG ε₀
  have hs : IsClosed s := ((isCompact_regularFields D W hG ε₀).image
    (SupportField.continuous_toSupported _ _)).isClosed
  -- `0 ≤ ε₀` is not assumed: the plaquettes are bounded with `max ε₀ 0`
  have hsmall : ∀ V ∈ s, (∀ b, V b ∈ G.carrier) ∧ SupportedChartPlaquettes D.toSeqDom
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) V (max ε₀ 0) := by
    rintro _ ⟨U, hU, rfl⟩
    exact ⟨SupportField.toSupported_mem _ _ U,
      ((supportedRegularField_toSupported_iff hG _ U (le_max_right _ _)).2
        (regularFields_mono (le_max_left _ _) hU)).supportedChartPlaquettes⟩
  have h : regularCriticalFields D W hG ε₀ =
      SupportField.toSupported D.toSeqDom D.size_eq_N0 ⁻¹'
        (s ∩ {V | SupportedCriticalField D.toSeqDom hG
          (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) V}) := by
    ext U
    simp only [mem_regularCriticalFields_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_inter_iff, s, (SupportField.toSupported_injective _ _).mem_set_image]
  rw [h]
  exact (isClosed_inter_setOf_supportedCriticalField hG (S := D.toSeqDom) hRM hW (le_max_right _ _)
    (max_le hc (criticalMarginConst_pos G S.L).le) hs hsmall).preimage
    (SupportField.continuous_toSupported _ _)

end RegularCriticalFields

end WilsonLoop

end CoreLean
