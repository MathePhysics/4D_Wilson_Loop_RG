module

public import CoreLean.WilsonLoop.Core.LocalisationGroups
public import CoreLean.WilsonLoop.Core.LoopWord
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.FiniteDimensional

@[expose] public section

/-!
# The expansion of the word of a family in the localisation parameters

[WL] `lem:word-expansion` for the words of the loops (`CoreLean.WilsonLoop.familyLoopsWord`).  The
word of a family `𝔅` of groups at the configuration `e^{iηH(s, B')}U_{k+1}` is a multilinear
function `Φ(s)` of its *factors*: the transports along the fine bonds of the loops outside the
intervals of the members, and the insertions of the members.  The factors are tensors on the sets
`b a` of places of the word of the loops (`CoreLean.WilsonLoop.loopsWord`), which form an indexed
partition of the places: one place for a transport, the places of the intervals of a member for its
insertion.  A component of a set of cubes of the grid `π_k` of the parameters changes a factor only
if its interior meets the set on which the factor depends (property (b) of the parameters and the
remark after `eq:parameter-expansion`): the bond of a transport, and the dependence set `X^+_W` of
a member `W`.  For a member these are the cubes which share a site with `X^+_W`
(`CubeGrid.meeting`); for a transport they are a set `D t` of cubes given with it, in [WL] the cube
in which its bond lies, or more generously the cubes which meet the bond (`CubeGrid.bondCubes`)
(`CubeGrid.wordFactorCubes`).

The abstract expansion `ParamExp.apply_one_eq_sum_componentFamiliesMeeting` applies to the word of
the family as a multilinear map of its factors, with the splitting of the word through the tensor
products of the groups of factors, and gives [WL] `eq:word-expansion`:
`Φ(1) = Σ_𝔜 w(𝔅, 𝔜)`, the sum over the finite sets `𝔜` of connected unions of cubes of `π_k`
which are active for `𝔅` and pairwise separated (`familyLoopsWord_apply_one_eq_sum`).  The term
`w(𝔅, 𝔜)` is the word formed from the tensors `Y_G` of the groups `G` of factors: on products of
elementary tensors it is the word of the loops at their factors
(`ofPiTensorProduct_familyLoopsWord_glue_tprod_tprod`), and it is defined from these values by
multilinearity, as the words of [WL] `sec:dressed-loops`(c).

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.wordFactorCubes`: the cubes of `π_k` on which the factors of the
  word of a family depend: a given set of cubes for each transport, and the cubes which meet the
  dependence set of a member.

## Main statements

* `CoreLean.WilsonLoop.ofPiTensorProduct_loopsWord_glue`: the map of a partition of the places is
  the word of the family of its parts.
* `CoreLean.WilsonLoop.ofPiTensorProduct_familyLoopsWord_glue_tprod_tprod`: the word formed from
  tensors on the groups of factors is, on products of elementary tensors, the word of the loops at
  their factors; `CoreLean.WilsonLoop.norm_ofPiTensorProduct_familyLoopsWord_glue_apply_le`: it is
  bounded by `Π_c ‖τ_c‖ Π_j ‖T_{c,j}‖ Π_G ‖Y_G‖`, and by `Π_G ‖Y_G‖` for functionals and
  transports of norm at most one
  (`CoreLean.WilsonLoop.norm_ofPiTensorProduct_familyLoopsWord_glue_apply_le_of_norm_le_one`, [WL]
  `lem:word-norm`).
* `CoreLean.WilsonLoop.CubeGrid.not_disjoint_biUnion_wordFactorCubes_iff`: a set of cubes is
  *active* iff it meets the cubes of a transport or touches a member.
* `CoreLean.WilsonLoop.CubeGrid.mem_part_factorGroups_wordFactorCubes_iff`: the groups of factors
  are those of [WL], the components being linked through the members alone, when the cubes of each
  transport are a clique of the graph of the walls (a single cube, or the cubes which meet a fine
  bond, `CubeGrid.isClique_bondCubes`).
* `CoreLean.WilsonLoop.familyLoopsWord_apply_one_eq_sum`: `eq:word-expansion` of [WL]
  `lem:word-expansion`, for abstract local analytic factors (the instance at the factors of a
  family is `IsArcFamily.word_one_eq_sum`, at the transports of a local field
  `IsArcFamily.word_moveTransport_one_eq_sum`);
  `CoreLean.WilsonLoop.loopsWord_apply_one_eq_sum`: when every factor is one
  operator, the terms are the words of the families of the groups of places (`familyLoopsWord`).

## Implementation notes

* **The factors are tensors on sets of places.**  The word of a family with arbitrary insertions
  is a multilinear map of its insertions, which are tensors over the intervals of the members, not
  of single operators.  So the factors of the expansion are the tensors `y a ∈ ⨂_{p ∈ b a} 𝒜_p` on
  the parts `b a` of an indexed partition of the places of the word of the loops, and the word is
  `familyLoopsWord τ T b 𝔐` as a function of them.  A transport is a factor on one place.  The word
  of [WL] is the case `T = 1`, every transport between two places being a factor of its own; the
  statements hold for all `T`.  The places of a family, its loops read on the fine lattice with
  the intervals of its members collapsed, are built in `Core/FamilyPlaces.lean`
  (`CoreLean.WilsonLoop.familyFactorPlaces`).
* **Active.**  [WL] calls a component active if it "contains a fine bond of a loop or touches a
  member".  The term of a set of cubes whose components do not all meet the set of a factor
  vanishes because the word does not depend on their parameters, so the range of the sum is fixed
  by the sets `D t` of cubes whose parameters the transports read.  These are a parameter: a set
  is active if it meets the cubes `D t` of a transport or touches a member
  (`CubeGrid.not_disjoint_biUnion_wordFactorCubes_iff`).  For transports at a field local in [WL]'s
  sense (b), which reads at a bond the parameters of the component containing the bond, `D t` is
  the cube in which the bond lies, and the range is [WL]'s; for transports which may read every
  cube meeting their closed bond it is `CubeGrid.bondCubes`, a larger range.
* **The linking.**  The abstract expansion links two components through the sets of all the
  factors; for the transports these are cliques of the graph of the walls, so the linking is that
  of [WL], through the members (`CubeGrid.sup_fromSets_wordFactorCubes`).
* The parameters are indexed by the cubes of a grid `g` (in [WL] the grid `π_k` of the step), with
  the graph of their walls (`CoreLean.wallGraph`).  The dependence sets of the members are sets of
  fine sites (`InsertionGroup.dependenceSet` for a group made at an earlier step `j`, on the grid
  `π_j`), and are a parameter `dep`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section
  `sec:localisation-expansion`: the parameters, `eq:parameter-expansion` and the remarks after it,
  "Arcs and groups", `lem:word-expansion`; Section `sec:dressed-loops`(a)–(c), `lem:word-norm`.
-/

open Finset Metric PiTensorProduct SimpleGraph ContinuousMultilinearMap.PartitionSplitting

open scoped TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The words formed from tensors on groups of factors -/

section Words

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {q : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]

/-- **The map of a partition of the places is the word of its parts** ([WL]
`sec:dressed-loops`(c)): for the splitting of the word of the loops through the tensor products,
the map `J_𝔓` of a partition `𝔓` of the places is the word of the family of the parts of `𝔓`,
each part carrying a tensor on its places. -/
theorem ofPiTensorProduct_loopsWord_glue (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (q c + 1) → 𝒜 c)
    (𝔓 : Finpartition (univ : Finset (Σ c, Fin (q c)))) :
    (ofPiTensorProduct (loopsWord τ T)).glue 𝔓 = familyLoopsWord τ T id 𝔓.parts :=
  (ofPiTensorProduct_glueAlong_parts _ 𝔓).symm

variable {α : Type*} [DecidableEq α] {b : α → Finset (Σ c, Fin (q c))} {𝔐 : Finset α}

/-- **The word formed from the tensors of groups of factors, on elementary tensors** ([WL]
`lem:word-expansion`, the term `w(𝔅, 𝔜)`): for an indexed partition of the places into the sets
`b a`, `a ∈ 𝔐`, of the factors of the word of a family, and a partition `𝔓` of the factors into
groups, the map `J_𝔓` of the splitting of the word of the family through the tensor products of
the groups is the word of the loops on the products over the groups of elementary tensors,
`J_𝔓((⨂ₜ_{a ∈ G} ⨂ₜ_{p ∈ b a} A_p)_G) = w(A)`; it is defined from these values by multilinearity,
as the words of [WL] `sec:dressed-loops`(c). -/
theorem ofPiTensorProduct_familyLoopsWord_glue_tprod_tprod (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (T : ∀ c, Fin (q c + 1) → 𝒜 c) (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set (Σ c, Fin (q c))))
    (𝔓 : Finpartition (univ : Finset 𝔐)) (A : ∀ p : Σ c, Fin (q c), 𝒜 p.1) :
    (ofPiTensorProduct (familyLoopsWord τ T b 𝔐)).glue 𝔓
      (fun G ↦ ⨂ₜ[𝕜] a : G.1, ⨂ₜ[𝕜] p : b a, A p) = loopsWord τ T A :=
  ofPiTensorProduct_glueAlong_glue_tprod_tprod _ P 𝔓 A

/-- **The word formed from the tensors of groups of factors is bounded by their projective
norms** ([WL] `lem:word-norm` and the remark after it, for the terms of `eq:word-expansion`):
`|J_𝔓((Y_G)_G)| ≤ Π_c ‖τ_c‖ Π_j ‖T_{c,j}‖ · Π_G ‖Y_G‖`. -/
theorem norm_ofPiTensorProduct_familyLoopsWord_glue_apply_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (T : ∀ c, Fin (q c + 1) → 𝒜 c) (𝔓 : Finpartition (univ : Finset 𝔐))
    (Y : ∀ G : 𝔓.parts, ⨂[𝕜] a : G.1, ⨂[𝕜] p : b a, 𝒜 p.1.1) :
    ‖(ofPiTensorProduct (familyLoopsWord τ T b 𝔐)).glue 𝔓 Y‖ ≤
      (∏ c, (‖τ c‖ * ∏ j, ‖T c j‖)) * ∏ G, ‖Y G‖ :=
  ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (((norm_ofPiTensorProduct_glue_le _ 𝔓).trans (norm_familyLoopsWord_le τ T b 𝔐)).trans
      (norm_loopsWord_le τ T)) fun _ ↦ le_rfl

/-- **[WL] `lem:word-norm` for the words formed from the tensors of groups of factors**: if the
functionals and the transports have norm at most one, `|J_𝔓((Y_G)_G)| ≤ Π_G ‖Y_G‖`. -/
theorem norm_ofPiTensorProduct_familyLoopsWord_glue_apply_le_of_norm_le_one
    {τ : ∀ c, 𝒜 c →L[𝕜] 𝕜} {T : ∀ c, Fin (q c + 1) → 𝒜 c} (hτ : ∀ c, ‖τ c‖ ≤ 1)
    (hT : ∀ c j, ‖T c j‖ ≤ 1) (𝔓 : Finpartition (univ : Finset 𝔐))
    (Y : ∀ G : 𝔓.parts, ⨂[𝕜] a : G.1, ⨂[𝕜] p : b a, 𝒜 p.1.1) :
    ‖(ofPiTensorProduct (familyLoopsWord τ T b 𝔐)).glue 𝔓 Y‖ ≤ ∏ G, ‖Y G‖ := by
  simpa using ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (((norm_ofPiTensorProduct_glue_le _ 𝔓).trans (norm_familyLoopsWord_le τ T b 𝔐)).trans
      (norm_loopsWord_le_one hτ hT)) fun G ↦ le_refl ‖Y G‖

end Words

/-! ### The cubes on which the factors of a word depend -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {β μ : Type*} (D : β → Finset g.Idx)
  (dep : μ → Finset (Site n))

/-- **The cubes on which the factors of the word of a family depend** ([WL]
`sec:localisation-expansion`, the remark after `eq:parameter-expansion`): the factors are the
transports `t : β` along fine bonds, and the insertions of the members `W : μ`, which depend on
the configuration on their dependence sets `dep W` (`X^+_W`).  A component of cubes of the grid
changes a factor if its interior meets the set on which the factor depends: for a transport, if it
contains a cube of the set `D t` of cubes whose parameters the transport reads (in [WL] the cube in
which its bond lies; `CubeGrid.bondCubes` for the cubes which meet the bond), and for a member, if
it contains a cube which shares a site with `X^+_W` (`CubeGrid.meeting`), that is, if it *touches*
the member. -/
def wordFactorCubes : β ⊕ μ → Finset g.Idx :=
  Sum.elim D fun W ↦ g.meeting (dep W)

@[simp]
theorem wordFactorCubes_inl (t : β) : g.wordFactorCubes D dep (.inl t) = D t :=
  rfl

@[simp]
theorem wordFactorCubes_inr (W : μ) : g.wordFactorCubes D dep (.inr W) = g.meeting (dep W) :=
  rfl

variable {g D dep}

/-- **Active sets of cubes** ([WL] `sec:localisation-expansion`: a component is *active* for `𝔅`
if it contains a fine bond of a loop or touches a member of `𝔅`): a set `Y` of cubes meets the
cubes on which a factor depends iff it meets the cubes `D t` of a transport or touches a member,
that is, shares a cube with the cubes which meet its dependence set. -/
theorem not_disjoint_biUnion_wordFactorCubes_iff {𝔐 : Finset (β ⊕ μ)} {Y : Finset g.Idx} :
    ¬Disjoint Y (𝔐.biUnion (g.wordFactorCubes D dep)) ↔
      (∃ t, .inl t ∈ 𝔐 ∧ ¬Disjoint Y (D t)) ∨
        ∃ W, .inr W ∈ 𝔐 ∧ ¬Disjoint Y (g.meeting (dep W)) := by
  simp only [disjoint_biUnion_right, not_forall, exists_prop, Sum.exists, wordFactorCubes_inl,
    wordFactorCubes_inr]

/-- **The components are linked through the members** (the proof of [WL] `lem:word-expansion`:
"two active components are linked if they touch a common member of `𝔅`"): if the cubes on which
each transport depends are a clique of the graph of the walls (a single cube, or the cubes which
meet a fine bond, `CubeGrid.isClique_bondCubes`), the linking through the sets of all the factors
is the linking through the sets of the members. -/
theorem sup_fromSets_wordFactorCubes
    (hD : ∀ t, (wallGraph (ZMod g.num)).IsClique (D t : Set g.Idx)) (𝔐 : Finset (β ⊕ μ)) :
    wallGraph (ZMod g.num) ⊔ fromSets (fun a : 𝔐 ↦ g.wordFactorCubes D dep a) =
      wallGraph (ZMod g.num) ⊔ fromSets fun W : {W // Sum.inr W ∈ 𝔐} ↦ g.meeting (dep W) := by
  rw [sup_fromSets_eq_of_isClique (p := fun a : 𝔐 ↦ a.1.isRight)]
  · congr 1
    ext x y
    simp only [fromSets_adj, Subtype.exists]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨a, ha, hr, hx, hy⟩
      obtain ⟨W, rfl⟩ := Sum.isRight_iff.1 hr
      exact ⟨W, ha, hx, hy⟩
    · rintro ⟨W, hW, hx, hy⟩
      exact ⟨.inr W, hW, rfl, hx, hy⟩
  · rintro ⟨a | W, ha⟩ hr
    · exact hD a
    · simp at hr

/-- **The groups of factors** ([WL] sec:localisation-expansion, the paragraph "Arcs and groups"
before `lem:word-expansion`: "the groups `G` of the term are the classes of the equivalence
relation which this generates"): if the cubes on which each transport depends are a clique of
the graph of the walls, two factors lie in one group iff they touch the same class of components
of `S` linked through the members. -/
theorem mem_part_factorGroups_wordFactorCubes_iff [DecidableEq β] [DecidableEq μ]
    (hD : ∀ t, (wallGraph (ZMod g.num)).IsClique (D t : Set g.Idx)) {𝔐 : Finset (β ⊕ μ)}
    {S : Finset g.Idx} {a a' : 𝔐} :
    a' ∈ (ParamExp.factorGroups (wallGraph (ZMod g.num)) S
        fun a : 𝔐 ↦ g.wordFactorCubes D dep a).part a ↔
      (wallGraph (ZMod g.num) ⊔ fromSets fun W : {W // Sum.inr W ∈ 𝔐} ↦ g.meeting (dep W)
        ).touchingPart S (g.wordFactorCubes D dep a) =
      (wallGraph (ZMod g.num) ⊔ fromSets fun W : {W // Sum.inr W ∈ 𝔐} ↦ g.meeting (dep W)
        ).touchingPart S (g.wordFactorCubes D dep a') := by
  rw [ParamExp.mem_part_factorGroups, sup_fromSets_wordFactorCubes hD]

end CubeGrid

/-! ### The expansion -/

section Expansion

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {β μ : Type*} (D : β → Finset g.Idx)
  (dep : μ → Finset (Site n)) {κ : Type*} [Fintype κ] [DecidableEq κ] {q : κ → ℕ}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)]
  [∀ c, FiniteDimensional ℂ (𝒜 c)] [DecidableEq β] [DecidableEq μ]
  {b : β ⊕ μ → Finset (Σ c, Fin (q c))} {𝔐 : Finset (β ⊕ μ)}

/-- **`eq:word-expansion` of [WL] `lem:word-expansion`, for abstract local analytic factors**:
the word of a family at the configuration
of integration, `Φ(1) = Σ_𝔜 w(𝔅, 𝔜)`, the sum over the finite sets `𝔜` of connected unions of cubes
of the grid `π_k` (`g`) which are active for `𝔅` and pairwise separated (no two have a cube or a
wall in common), the empty set included.

The word is that of the loops, `familyLoopsWord τ T b 𝔐`, as a function of its factors
`y a (s) ∈ ⨂_{p ∈ b a} 𝒜_p`, `a ∈ 𝔐`: the transports `t` and the insertions of the members `W`,
which depend on the parameters `s` of the components touching their sets `D t` of cubes and the
cubes meeting their dependence sets `dep W` (`CubeGrid.wordFactorCubes`), and are analytic on the
polydisc of a radius `r > 1`.  The term `w(𝔅, 𝔜)` is the word formed from the
tensors `Y_G` of the groups `G` of factors (`CubeGrid.mem_part_factorGroups_wordFactorCubes_iff`)
and the untouched factors at the base point: `Y_G` is the coefficient over the components of `G`
of the tensor product of the factors of `G`, and the word formed from such tensors is the word of
the loops on products of elementary tensors
(`CoreLean.WilsonLoop.ofPiTensorProduct_familyLoopsWord_glue_tprod_tprod`).  The term of `𝔜 = ∅`
is the word at the base point (`ParamExp.expansionTerm_empty`).

The family's factors and their places are a parameter here, with their dependence on the
parameters as a hypothesis (`ParamExp.DependsOnTouching`), which [WL] derives from property (b) of
the parameters and `def:dressed-loop`(iii): the instance at the factors of a family is
`IsArcFamily.word_one_eq_sum`, and at the transports of a local field
`IsArcFamily.word_moveTransport_one_eq_sum`, where the lemma's last assertion is proved for the
fluctuation field (`IsArcFamily.groupTensor_moveTransport_congr_right`; the dependence on `U_{k+1}`
is not stated).  A set of cubes is active if it meets the cubes `D t` of a
transport or touches a member (`CubeGrid.not_disjoint_biUnion_wordFactorCubes_iff`). -/
theorem familyLoopsWord_apply_one_eq_sum [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (T : ∀ c, Fin (q c + 1) → 𝒜 c)
    {y : ∀ a : 𝔐, (g.Idx → ℂ) → ⨂[ℂ] p : b a, 𝒜 p.1.1}
    (hy : ∀ a : 𝔐, ParamExp.DependsOnTouching (wallGraph (ZMod g.num))
      (g.wordFactorCubes D dep a) (y a))
    {r : ℝ} (hr : 1 < r) (hya : ∀ a, AnalyticOnNhd ℂ (y a) (ball 0 r)) :
    familyLoopsWord τ T b 𝔐 (fun a ↦ y a 1) =
      ∑ 𝔜 ∈ (wallGraph (ZMod g.num)).componentFamiliesMeeting
          (𝔐.biUnion (g.wordFactorCubes D dep)),
        ParamExp.expansionTerm (wallGraph (ZMod g.num))
          (ofPiTensorProduct (familyLoopsWord τ T b 𝔐)) (fun a : 𝔐 ↦ g.wordFactorCubes D dep a) y
          (𝔜.sup id) := by
  have h := ParamExp.apply_one_eq_sum_componentFamiliesMeeting (wallGraph (ZMod g.num))
    (ofPiTensorProduct (familyLoopsWord τ T b 𝔐)) hy hr hya
  have e : (univ : Finset 𝔐).biUnion (fun a ↦ g.wordFactorCubes D dep a) =
      𝔐.biUnion (g.wordFactorCubes D dep) := by
    ext
    simp
  simp only [e] at h
  exact h

/-- **The expansion of the word of the loops in the operators at its places**
(`familyLoopsWord_apply_one_eq_sum` when every factor is a single operator, for any graph `Γ` of
the parameters and sets `D p` on which the operators depend): the terms are the words of the
families of the groups of places (`familyLoopsWord`), with the tensors `Y_G` of the groups,
`w(1) = Σ_𝔜 w_{(G)}((Y_G)_G)` (`ofPiTensorProduct_loopsWord_glue`). -/
theorem loopsWord_apply_one_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : SimpleGraph ι)
    [DecidablePred Γ.IsComponentFamily] (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (T : ∀ c, Fin (q c + 1) → 𝒜 c)
    {D : (Σ c, Fin (q c)) → Finset ι} {x : ∀ p : Σ c, Fin (q c), (ι → ℂ) → 𝒜 p.1}
    (hx : ∀ p, ParamExp.DependsOnTouching Γ (D p) (x p)) {r : ℝ} (hr : 1 < r)
    (hxa : ∀ p, AnalyticOnNhd ℂ (x p) (ball 0 r)) :
    loopsWord τ T (fun p ↦ x p 1) =
      ∑ 𝔜 ∈ Γ.componentFamiliesMeeting (univ.biUnion D),
        familyLoopsWord τ T id (ParamExp.factorGroups Γ (𝔜.sup id) D).parts
          (ParamExp.groupTensor Γ (ofPiTensorProduct (loopsWord τ T)) D x (𝔜.sup id)) := by
  rw [ParamExp.apply_one_eq_sum_componentFamiliesMeeting Γ (ofPiTensorProduct (loopsWord τ T)) hx
    hr hxa]
  simp only [ParamExp.expansionTerm, ofPiTensorProduct_loopsWord_glue]

end Expansion

end CoreLean.WilsonLoop
