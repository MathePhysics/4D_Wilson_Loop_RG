module

public import CoreLean.WilsonLoop.Core.Variational

@[expose] public section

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
* `CoreLean.WilsonLoop.minimiserGraph`: the graph `{(V, U) | U ∈ 𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W}` of the
  variational problem on `W`, on the space of all data.

## Main statements

* `CoreLean.WilsonLoop.isClosed_constraintSet_inter`,
  `CoreLean.WilsonLoop.isCompact_constraintSet_inter`: `𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` is compact.
* `CoreLean.WilsonLoop.exists_isMinOn_constraintSet_inter`: the action attains its minimum on it
  when it is nonempty.
* `CoreLean.WilsonLoop.exists_isMinimal_of_nonempty`: if `𝔘_W(α) ∩ 𝔙_W(V)` is nonempty and lies in
  `𝒪_W`, a minimal field exists.
* `CoreLean.WilsonLoop.isCompact_setOf_isMinimal`: the minimal fields then form a compact set.
* `CoreLean.WilsonLoop.isClosed_preimage_minimiserGraph`, `isClosed_minimiserGraph`: the graph is
  closed, also for data which depend continuously on a parameter at the orders the sequence reads.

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

/-! ### Continuity of the continuation of a field -/

section Aux

/-- A closed set meets the set where two functions continuous on it agree in a closed set. -/
theorem isClosed_inter_setOf_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] {K : Set X} {f g : X → Z} (hK : IsClosed K) (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) : IsClosed (K ∩ {x | f x = g x}) :=
  (hf.prodMk hg).preimage_isClosed_of_isClosed hK isClosed_diagonal

end Aux

namespace SupportField

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] {D : Finset (Site n)}

/-- The extension of a field on `D` by a background depends continuously on both. -/
theorem continuous_extend_prod :
    Continuous fun p : GField G n × SupportField G D ↦ p.2.extend p.1 := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  by_cases h : (μ, x) ∈ bondsIn D
  · simp only [extend, h, ↓reduceDIte]
    exact (continuous_apply _).comp continuous_snd
  · simp only [extend, h, ↓reduceDIte]
    exact (continuous_apply x).comp ((continuous_apply μ).comp continuous_fst)

end SupportField

section Extend

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] {D : Finset (Site n)} {X : Type*}
  {f : X → GField G n} {g : X → SupportField G D}

/-- The extension of a field on `D` by a background, both continuous in a parameter, is
continuous in it. -/
theorem _root_.Continuous.supportFieldExtend [TopologicalSpace X] (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ (g x).extend (f x) :=
  SupportField.continuous_extend_prod.comp (hf.prodMk hg)

/-- The extension of a field on `D` by a background, both continuous on a set, is continuous on
it. -/
theorem _root_.ContinuousOn.supportFieldExtend [TopologicalSpace X] {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ (g x).extend (f x)) s :=
  -- The functions are given explicitly: unifying with the goal would unfold `SupportField.extend`.
  Continuous.comp_continuousOn (g := fun p : GField G n × SupportField G D ↦ p.2.extend p.1)
    (f := fun x ↦ (f x, g x)) SupportField.continuous_extend_prod (hf.prodMk hg)

/-- The extension of a field on `D` by a background, both measurable in a parameter, is
measurable in it. -/
theorem _root_.Measurable.supportFieldExtend [MeasurableSpace X] (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ (g x).extend (f x) :=
  SupportField.continuous_extend_prod.measurable.comp (hf.prodMk hg)

end Extend

/-! ### The graph of the problem -/

section Graph

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))
  (hG : G.LieInput)

/-- **The graph of the variational problem on `W`**, on the space of all data: the pairs `(V, U)`
with `U ∈ 𝔘_W(α) ∩ 𝔙_W(V) ∩ 𝒪_W` (Core, `def:minimal`, `def:support`), where `𝒪_W`
(`CoreLean.WilsonLoop.avgDomainOn`) is the domain on which the averages read by the constraints
are continuous.  Where `𝔘_W(α) ∩ 𝔙_W(V) ⊆ 𝒪_W` its fibre over `V` is the constraint set of the
Core (`mk_mem_minimiserGraph_iff`). -/
def minimiserGraph (α : ℝ) : SetRel (Data G S) (SupportField G W) :=
  {p | p.2 ∈ constraintSet hr D W hG α p.1 ∩ avgDomainOn hr D W p.1}

variable {hr D W hG}

/-- **The graph of a variational problem with data depending on a parameter is closed**: for a
sequence `D` with no domain of the order `j + 1` and data `d x` which depend continuously on `x`
at the orders `i ≤ j`, the pairs `(x, U)` with `U ∈ 𝔘_W(α) ∩ 𝔙_W(d x) ∩ 𝒪_W` form a closed set.
The constraints read the data at the layers only (`DomainSeq.notMem_layerBonds_of_lt`), the
averages they read are continuous on `𝒪_W`
(`CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain`), and the continuation of a field
by the datum `V₀` is continuous in both. -/
theorem isClosed_preimage_minimiserGraph {X : Type*} [TopologicalSpace X] {d : X → Data G S}
    {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) (hd : ∀ i ≤ j, Continuous fun x ↦ d x i) (α : ℝ) :
    IsClosed {p : X × SupportField G W | (d p.1, p.2) ∈ minimiserGraph hr D W hG α} := by
  set E : X × SupportField G W → GField G S.size := fun p ↦ p.2.extend (d p.1).background
    with hE_def
  have hb : Continuous fun x ↦ (d x).background :=
    (GField.continuous_cast _).comp (hd 0 (Nat.zero_le _))
  have hE : Continuous E := (hb.comp continuous_fst).supportFieldExtend continuous_snd
  set K := {p : X × SupportField G W | E p ∈ layerAvgDomain hr D W}
  have hK : IsClosed K := (isClosed_layerAvgDomain hr D W).preimage hE
  have e : {p : X × SupportField G W | (d p.1, p.2) ∈ minimiserGraph hr D W hG α} =
      (K ∩ {p | ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W →
        (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
          fieldAverage S hr i hi (E p) b.1 b.2 = d p.1 i b.1 b.2}) ∩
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
  rcases Nat.lt_or_ge j i with hji | hij
  · exact absurd hb (D.notMem_layerBonds_of_lt hΩ hi hji b)
  refine isClosed_inter_setOf_eq hK ?_ ?_
  · exact (continuousOn_fieldAverage_layerAvgDomain hi hb hb1 hb2).comp
      hE.continuousOn fun p hp ↦ hp
  · exact ((continuous_apply b.2).comp ((continuous_apply b.1).comp
      ((hd i hij).comp continuous_fst))).continuousOn

variable (hr D W hG) in
/-- **The graph of the variational problem is closed** (`isClosed_preimage_minimiserGraph` for the
identity of the data). -/
theorem isClosed_minimiserGraph (α : ℝ) : IsClosed (minimiserGraph hr D W hG α) :=
  isClosed_preimage_minimiserGraph (d := id) (D.Ω_eq_empty _ S.k.lt_succ_self)
    (fun i _ ↦ continuous_apply i) α

/-- Where the constraint set lies in `𝒪_W`, the fibre of the graph is the constraint set
`𝔘_W(α) ∩ 𝔙_W(V)` of the Core. -/
theorem mk_mem_minimiserGraph_iff {α : ℝ} {V : Data G S}
    (hO : constraintSet hr D W hG α V ⊆ avgDomainOn hr D W V) {U : SupportField G W} :
    (V, U) ∈ minimiserGraph hr D W hG α ↔ U ∈ constraintSet hr D W hG α V :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, hO h⟩⟩

end Graph

end WilsonLoop

end CoreLean
