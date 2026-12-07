import CoreLean.WilsonLoop.Core.Variational

/-!
# Closedness of the constraint sets and existence of minimal fields on a support

The constraints of `𝔙_W(V)` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:regular-fields`(ii), `def:support`) read the average `M^i(U)(c)` at the bonds `c` of the
layers with both ends in `W`, which is continuous on the closed domain `layerAvgDomain`
(`CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain`, `Core/FieldAverageDomain.lean`).
So `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is compact, for every sequence of domains and every set `W`, and the
action attains its minimum on it.  This gives a minimal field (`def:minimal`(ii)) whenever the
constraint set is nonempty and lies in `𝒪_W`; the nonemptiness for regular data is
`thm:minimiser`(i) (`CoreLean.WilsonLoop.MinimiserExists`, stated at the Core's numbers in
`CoreLean.WilsonLoop.exists_isCriticalOrbit`).

## Main definitions

* `CoreLean.WilsonLoop.avgDomainOn`: the domain `𝒪_W` of the averages read by the constraints of
  the layers, for fields on `W` continued by the datum `V₀`.

## Main statements

* `CoreLean.WilsonLoop.isClosed_constraintSet_inter`,
  `CoreLean.WilsonLoop.isCompact_constraintSet_inter`: `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is compact.
* `CoreLean.WilsonLoop.exists_isMinOn_constraintSet_inter`: the action attains its minimum on it
  when it is nonempty.
* `CoreLean.WilsonLoop.exists_isMinimal_of_nonempty`: if `𝔘_W(α) ∩ 𝔙_W(V)` is nonempty and lies in
  `𝒪_W`, a minimal field exists.
* `CoreLean.WilsonLoop.isCompact_setOf_isMinimal`: the minimal fields then form a compact set.

## References

* Core, `def:average`, `def:regular-fields`(ii), `def:minimal`, `def:support`,
  `thm:minimiser`(i), `thm:support`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

section Problem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- The fields on `W` whose continuation by `V₀` lies in the domain `layerAvgDomain` of the
averages read by the constraints of `𝔙_W(V)`, on which these constraints are continuous. -/
def avgDomainOn (V : Data G S) : Set (SupportField G W) :=
  {U | U.extend V.background ∈ layerAvgDomain hr D W}


variable {hr D W}

theorem isClosed_avgDomainOn (V : Data G S) : IsClosed (avgDomainOn hr D W V) :=
  (isClosed_layerAvgDomain hr D W).preimage (SupportField.continuous_extend _)

/-- `𝔙_W(V) ∩ 𝒪_W` is closed. -/
theorem isClosed_avgDomainOn_inter_fieldsWithData (V : Data G S) :
    IsClosed (avgDomainOn hr D W V ∩ fieldsWithData hr D W V) := by
  have hA := isClosed_avgDomainOn (hr := hr) (D := D) (W := W) V
  simp only [fieldsWithData, Set.ofPred_forall]
  refine isClosed_inter_iInter_of_inter hA fun i ↦ isClosed_inter_iInter_of_inter hA fun hi ↦
    isClosed_inter_iInter_of_inter hA fun b ↦ isClosed_inter_iInter_of_inter hA fun hb ↦
    isClosed_inter_iInter_of_inter hA fun hb1 ↦ isClosed_inter_iInter_of_inter hA fun hb2 ↦ ?_
  have hc : ContinuousOn (fun U : SupportField G W ↦
      fieldAverage S hr i hi (U.extend V.background) b.1 b.2) (avgDomainOn hr D W V) :=
    (continuousOn_fieldAverage_layerAvgDomain hi hb hb1 hb2).comp
      (SupportField.continuous_extend V.background).continuousOn fun _ hU ↦ hU
  exact hc.preimage_isClosed_of_isClosed hA (isClosed_singleton (x := V i b.1 b.2))

/-- `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is closed. -/
theorem isClosed_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S) :
    IsClosed (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V) := by
  rw [constraintSet, Set.inter_assoc, Set.inter_comm (fieldsWithData _ _ _ _)]
  exact (isClosed_regularFields D W hG α).inter (isClosed_avgDomainOn_inter_fieldsWithData V)

/-- `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is compact. -/
theorem isCompact_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S) :
    IsCompact (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V) :=
  (isClosed_constraintSet_inter hG α V).isCompact

/-- The action attains its minimum on `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` when this set is nonempty. -/
theorem exists_isMinOn_constraintSet_inter (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hne : (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V).Nonempty) :
    ∃ U ∈ constraintSet hr D W hG α V ∩ avgDomainOn hr D W V,
      IsMinOn SupportField.action (constraintSet hr D W hG α V ∩ avgDomainOn hr D W V) U :=
  (isCompact_constraintSet_inter hG α V).exists_isMinOn hne
    SupportField.continuous_action.continuousOn

/-- A minimal field exists (Core, `def:minimal`(ii)) when the constraint set `𝔘_W(α) ∩ 𝔙_W(V)`
is nonempty and lies in the domain `𝒪_W` of the averages read by the constraints.  The
nonemptiness for regular data is `thm:minimiser`(i) (`CoreLean.WilsonLoop.MinimiserExists`). -/
theorem exists_isMinimal_of_nonempty (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hsub : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V)
    (hne : (constraintSet hr D W hG α V).Nonempty) :
    ∃ U, IsMinimal hr D W hG α V U := by
  rw [← Set.inter_eq_left.2 hsub] at hne
  obtain ⟨U, hU, hmin⟩ := exists_isMinOn_constraintSet_inter hG α V hne
  rw [Set.inter_eq_left.2 hsub] at hU hmin
  exact ⟨U, hU, hmin⟩

/-- The minimal fields of a constraint set inside `𝒪_W` form a compact set. -/
theorem isCompact_setOf_isMinimal (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (hsub : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V) :
    IsCompact {U | IsMinimal hr D W hG α V U} := by
  have hK : IsCompact (constraintSet hr D W hG α V) := by
    rw [← Set.inter_eq_left.2 hsub]
    exact isCompact_constraintSet_inter hG α V
  rcases (constraintSet hr D W hG α V).eq_empty_or_nonempty with h | h
  · have : {U | IsMinimal hr D W hG α V U} = ∅ := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, IsMinimal, h, false_and]
    rw [this]
    exact isCompact_empty
  · obtain ⟨U₀, hU₀, hmin₀⟩ := hK.exists_isMinOn h SupportField.continuous_action.continuousOn
    have e : {U | IsMinimal hr D W hG α V U} =
        constraintSet hr D W hG α V ∩ SupportField.action ⁻¹' Set.Iic (SupportField.action U₀) := by
      ext U
      refine ⟨fun hU ↦ ⟨hU.1, isMinOn_iff.1 hU.2 U₀ hU₀⟩,
        fun hU ↦ ⟨hU.1, isMinOn_iff.2 fun U' hU' ↦ ?_⟩⟩
      exact (Set.mem_Iic.1 hU.2).trans (isMinOn_iff.1 hmin₀ U' hU')
    rw [e]
    exact hK.inter_right (isClosed_Iic.preimage SupportField.continuous_action)

end Problem

end WilsonLoop

end CoreLean
