module

public import CoreLean.WilsonLoop.Core.LocalisationExpansion
public import CoreLean.WilsonLoop.Core.ParameterCoefficientMultilinear
public import CoreLean.WilsonLoop.ForMathlib.Order.Setoid.Basic
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.PartitionSplitting

@[expose] public section

/-!
# The factorisation of the coefficients over the groups of factors

`[WL]`, the proof of `lem:word-expansion`: in the term of a set `𝔖` of cubes all of whose
components are active, two components are *linked* if they "touch a common member of `𝔅`", the
*groups* are the classes of the equivalence relation which this generates, and the operations
`∫_0^1 ds(Δ) ∂_{s(Δ)}` of the cubes of a group act only on the factors which the group touches.
Since the word is multilinear in its factors, its coefficient is the word formed from the tensors
`Y_G`, the coefficients over the groups `G` of the products of the factors which they touch, and
the untouched factors at the base point.

This file proves this for a function `Φ(s) = m((g k)(s))_k` of the parameters `s ∈ ℂ^ι` attached to
the vertices of a graph `Γ` (the cubes of a grid with the graph of their walls), `m` a continuous
multilinear map of factors `g k` each of which depends on the parameters of the components touching
a set `D k` (`ParamExp.DependsOnTouching`).  The tensor products are those of a splitting of `m`
over the partitions of the factors (`ContinuousMultilinearMap.PartitionSplitting`).  Here the
components are linked through the sets `D k` of all the factors, members and transports alike; the
two linkings agree when the sets of the factors other than the members are cliques of `Γ`
(see the implementation notes).

## Main definitions

* `ParamExp.factorGroups Γ S D`: the partition of the factors by the class of `Γ ⊔ fromSets D` in
  `S` which they touch (`SimpleGraph.touchingPart`): the factors touched by each group, and the
  untouched factors (those whose sets miss `S`), which form one part if there are any.
* `ParamExp.groupTensor Γ sp D g S`: the tensors `Y_G` of the groups, the coefficients over `G`
  of the products of the factors which `G` touches.
* `ParamExp.expansionTerm Γ sp D g S`: the term of the expansion, the word formed from the tensors
  `Y_G` and the untouched factors at the base point (`[WL]`'s `w(𝔅, 𝔜)` for `S = ⋃𝔜`).

## Main statements

* `ParamExp.coeff_touchingPart_eq_glue`: **the factorisation over any partition of the factors**
  whose parts touch disjoint parts of `S`: the coefficient of `Φ` over the part of `S` touched by
  the factors is the map `J_𝔓` of the coefficients of the products of the parts.
* `ParamExp.pairwise_disjoint_touchingPart_factorGroups`: the groups touch disjoint parts of `S`;
  `ParamExp.touchingPart_biUnion_factorGroups_eq`: if every component of `S` is active, the part of
  `S` touched by the factors of a group is a class of `Γ ⊔ fromSets D` in `S`, the group `G`.
* `ParamExp.coeff_eq_expansionTerm`: if every component of `S` is active,
  `Φ_S = J((Y_G)_G, (g k)(0)_{k untouched})`, the term of `S`.
* `ParamExp.apply_one_eq_sum_expansionTerm`,
  `ParamExp.apply_one_eq_sum_componentFamiliesMeeting`: **the abstract `lem:word-expansion`**,
  `Φ(1) = Σ_𝔜 w(𝔜)`, the sum over the families `𝔜` of connected, pairwise separated, active sets
  of vertices (`SimpleGraph.componentFamiliesMeeting`), `w(𝔜)` the term of `⋃𝔜`.
* `ParamExp.expansionTerm_empty`: the term of `𝔜 = ∅` is the word at the base point.
* `ParamExp.groupTensor_congr`: the tensor `Y_G` reads its factors on the box of the components
  of `G` only.
* `ParamExp.touchingPart_biUnion_mem_parts`: the groups are classes of `Γ ⊔ fromSets D` in `S`;
  `ParamExp.touchingPart_biUnion_part_factorGroups_eq_empty_iff`: the untouched factors are those
  whose sets miss `S`.
* `ParamExp.mem_part_factorGroups_iff_of_isClique`: the linking may be taken through a subfamily
  of the factors, if the sets of the others are cliques of `Γ`.

## Implementation notes

* **The linking.**  `[WL]` links two active components when they touch a common *member* of the
  family, not a common transport.  Here the components are linked through the sets `D k` of all
  the factors, the classes of `Γ ⊔ fromSets D` in `S` (`SimpleGraph.reachableIn_sup_fromSets_iff`).
  The two agree when the sets of the other factors are cliques of `Γ`
  (`ParamExp.mem_part_factorGroups_iff_of_isClique`): for a transport along a fine bond, the
  cubes containing the sites of the bond share a wall.
* **The untouched factors** are one part of the partition, with the coefficient over the empty set
  of parameters, which is the value at the base point (`ParamExp.coeff_empty`).
* The partition of the factors is `Finpartition.ofSetoid` of the kernel of the map which sends a
  factor to the class of `Γ ⊔ fromSets D` in `S` which it touches (empty if none).

## References

* `[WL]` (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), the definitions of the
  arcs, the groups and `Y_G` before `lem:word-expansion`, the lemma and its proof.
* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii), the
  same factorisation for the marked factors of the activities.
-/

open Function Finset Metric SimpleGraph

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι] (Γ : SimpleGraph ι) {K : Type*} [DecidableEq K] [Fintype K]

/-! ### The groups -/

section Groups

variable (S : Finset ι) (D : K → Finset ι)

/-- **The groups of factors** (`[WL]`, the proof of `lem:word-expansion`): the partition of the
factors by the class of `Γ ⊔ fromSets D` in `S` which they touch, a class being a group `G`, the
union of active components linked through common factors; the factors whose sets miss `S` touch
nothing and form one part, the untouched factors. -/
def factorGroups : Finpartition (univ : Finset K) :=
  .ofSetoid (Setoid.ker fun k ↦ (Γ ⊔ fromSets D).touchingPart S (D k))

variable {Γ S D}

/-- Two factors are in one group iff they touch the same class of `Γ ⊔ fromSets D` in `S` (or
both touch none). -/
theorem mem_part_factorGroups {k k' : K} :
    k' ∈ (factorGroups Γ S D).part k ↔
      (Γ ⊔ fromSets D).touchingPart S (D k) = (Γ ⊔ fromSets D).touchingPart S (D k') :=
  Finpartition.mem_part_ofSetoid_iff_rel

/-- The part of `S` touched by the factors of a group lies in the class of `Γ ⊔ fromSets D`
touched by any of them. -/
theorem touchingPart_biUnion_subset_of_mem_factorGroups {P : Finset K}
    (hP : P ∈ (factorGroups Γ S D).parts)
    {k : K} (hk : k ∈ P) :
    Γ.touchingPart S (P.biUnion D) ⊆ (Γ ⊔ fromSets D).touchingPart S (D k) := by
  rw [touchingPart_biUnion]
  refine biUnion_subset.2 fun k' hk' ↦
    (touchingPart_mono_graph (Γ' := Γ ⊔ fromSets D) le_sup_left).trans ?_
  rw [← (factorGroups Γ S D).part_eq_of_mem hP hk] at hk'
  exact (mem_part_factorGroups.1 hk').symm.le

/-- **The groups touch disjoint parts of `S`**: the classes of `Γ ⊔ fromSets D` which two factors
touch are equal or disjoint, the sets `D k` being cliques of `fromSets D`. -/
theorem pairwise_disjoint_touchingPart_factorGroups :
    Pairwise (Disjoint on fun P : (factorGroups Γ S D).parts ↦
      Γ.touchingPart S (P.1.biUnion D)) := by
  intro P P' hPP'
  obtain ⟨k, hk⟩ := (factorGroups Γ S D).nonempty_of_mem_parts P.2
  obtain ⟨k', hk'⟩ := (factorGroups Γ S D).nonempty_of_mem_parts P'.2
  refine Disjoint.mono (touchingPart_biUnion_subset_of_mem_factorGroups P.2 hk)
    (touchingPart_biUnion_subset_of_mem_factorGroups P'.2 hk') ?_
  refine (touchingPart_eq_or_disjoint_of_isClique (isClique_sup_fromSets k)
    (isClique_sup_fromSets k')).resolve_left
    fun h ↦ hPP' (Subtype.ext ?_)
  rw [← (factorGroups Γ S D).part_eq_of_mem P.2 hk, ← (factorGroups Γ S D).part_eq_of_mem P'.2 hk']
  exact ((factorGroups Γ S D).part_eq_of_mem ((factorGroups Γ S D).part_mem.2 (mem_univ k))
    (mem_part_factorGroups.2 h)).symm

/-- **The part of `S` touched by a group is a class of `Γ ⊔ fromSets D`**, the group `G`, if every
component of `S` is active: a component of the class meets some `D k'`, and `k'` touches the class,
so it belongs to the group. -/
theorem touchingPart_biUnion_factorGroups_eq (hS : Γ.ComponentsMeet S (univ.biUnion D))
    {P : Finset K} (hP : P ∈ (factorGroups Γ S D).parts) {k : K} (hk : k ∈ P) :
    Γ.touchingPart S (P.biUnion D) = (Γ ⊔ fromSets D).touchingPart S (D k) := by
  refine (touchingPart_biUnion_subset_of_mem_factorGroups hP hk).antisymm fun b hb ↦ ?_
  have hbS : b ∈ S := touchingPart_subset hb
  -- the component of `b` in `Γ` is active
  obtain ⟨k', hk'⟩ : ∃ k', ¬Disjoint ((Γ.componentsIn S).part b) (D k') := by
    have := hS _ ((Γ.componentsIn S).part_mem.2 hbS)
    simpa [disjoint_biUnion_right] using this
  have hb' : b ∈ (Γ ⊔ fromSets D).touchingPart S (D k') :=
    mem_touchingPart.2 ⟨hbS, fun hd ↦ hk' (hd.mono_left (part_componentsIn_mono le_sup_left b))⟩
  have heq : (Γ ⊔ fromSets D).touchingPart S (D k) = (Γ ⊔ fromSets D).touchingPart S (D k') :=
    (touchingPart_eq_or_disjoint_of_isClique (isClique_sup_fromSets k)
      (isClique_sup_fromSets k')).resolve_right
      fun hd ↦ Finset.disjoint_left.1 hd hb hb'
  have hk'P : k' ∈ P := (factorGroups Γ S D).part_eq_of_mem hP hk ▸ mem_part_factorGroups.2 heq
  rw [touchingPart_biUnion]
  exact mem_biUnion.2 ⟨k', hk'P, mem_touchingPart.2 ⟨hbS, hk'⟩⟩

/-- **The groups are classes of `Γ ⊔ fromSets D` in `S`**, if every component of `S` is active:
the part of `S` touched by a group with a factor whose set meets `S` is a class. -/
theorem touchingPart_biUnion_mem_parts (hS : Γ.ComponentsMeet S (univ.biUnion D))
    {P : Finset K} (hP : P ∈ (factorGroups Γ S D).parts) {k : K} (hk : k ∈ P)
    (hkS : ¬Disjoint S (D k)) :
    Γ.touchingPart S (P.biUnion D) ∈ ((Γ ⊔ fromSets D).componentsIn S).parts := by
  obtain ⟨a, haS, hak⟩ := not_disjoint_iff.1 hkS
  rw [touchingPart_biUnion_factorGroups_eq hS hP hk,
    touchingPart_eq_part_of_isClique (isClique_sup_fromSets k) haS hak]
  exact ((Γ ⊔ fromSets D).componentsIn S).part_mem.2 haS

/-- **The untouched factors**: the group of a factor touches nothing iff the set of the factor
misses `S`. -/
theorem touchingPart_biUnion_part_factorGroups_eq_empty_iff {k : K} :
    Γ.touchingPart S (((factorGroups Γ S D).part k).biUnion D) = ∅ ↔ Disjoint S (D k) := by
  rw [touchingPart_eq_empty_iff, disjoint_biUnion_right]
  refine ⟨fun h ↦ h k ((factorGroups Γ S D).mem_part_self.2 (mem_univ k)), fun h k' hk' ↦ ?_⟩
  rw [← touchingPart_eq_empty_iff (Γ := Γ ⊔ fromSets D)] at h ⊢
  rw [← mem_part_factorGroups.1 hk', h]

/-- **The linking through a subfamily of the factors** (`[WL]` links the components through the
members of the family only): if the sets `D k` of the factors outside a subfamily `L` are cliques
of `Γ` (for a transport along a fine bond, the cubes of its sites share a wall), two factors are in
one group iff they touch one class of the linking through the sets of `L`. -/
theorem mem_part_factorGroups_iff_of_isClique {L : K → Prop}
    (hL : ∀ k, ¬L k → Γ.IsClique (D k : Set ι)) {k k' : K} :
    k' ∈ (factorGroups Γ S D).part k ↔
      (Γ ⊔ fromSets fun l : {l // L l} ↦ D l).touchingPart S (D k) =
        (Γ ⊔ fromSets fun l : {l // L l} ↦ D l).touchingPart S (D k') := by
  rw [mem_part_factorGroups, sup_fromSets_eq_of_isClique (D := D) (p := L) hL]

end Groups

/-! ### The factorisation over a partition of the factors -/

section Analytic

variable [Fintype ι] {E : K → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℂ (E k)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {m : ContinuousMultilinearMap ℂ E F} {B : Finset K → Type*} [∀ P, NormedAddCommGroup (B P)]
  [∀ P, NormedSpace ℂ (B P)] [∀ P, CompleteSpace (B P)]

/-- **The coefficient of a multilinear map of local factors over a partition of the factors**
(`[WL]`, the proof of `lem:word-expansion`: "the operations `∫_0^1 ds(Δ) ∂_{s(Δ)}` of the cubes of
a component act only on the factors of its group, and the word is multilinear in its factors"):
for factors `g k` which depend on the parameters of the components of `S` touching `D k`, and a
partition `𝔓` of the factors whose parts touch pairwise disjoint parts of `S`, the coefficient of
`Φ = m ∘ (g k)_k` over the part of `S` touched by all the factors is `J_𝔓` of the coefficients of
the products of the parts, each over the part of `S` which it touches. -/
theorem coeff_touchingPart_eq_glue (sp : m.PartitionSplitting B)
    (𝔓 : Finpartition (univ : Finset K)) {S : Finset ι} {D : K → Finset ι}
    {g : ∀ k, (ι → ℂ) → E k} (hg : ∀ k, DependsOnTouching Γ (D k) (g k))
    (hga : ∀ k, AnalyticOnNhd ℂ (g k) (unitBox S 0))
    (h𝔓 : Pairwise (Disjoint on fun P : 𝔓.parts ↦ Γ.touchingPart S (P.1.biUnion D))) :
    coeff (Γ.touchingPart S (univ.biUnion D)) (fun p ↦ m fun k ↦ g k p) 0 =
      sp.glue 𝔓 fun P ↦
        coeff (Γ.touchingPart S (P.1.biUnion D)) (fun p ↦ sp.blockProd P fun i ↦ g i p) 0 := by
  set σ : 𝔓.parts → Finset ι := fun P ↦ Γ.touchingPart S (P.1.biUnion D)
  have hT : univ.biUnion σ = Γ.touchingPart S (univ.biUnion D) := by
    ext a
    simp only [σ, mem_biUnion, mem_univ, true_and, touchingPart_biUnion, Subtype.exists]
    constructor
    · rintro ⟨P, -, k, -, ha⟩
      exact ⟨k, ha⟩
    · rintro ⟨k, ha⟩
      exact ⟨_, 𝔓.part_mem.2 (mem_univ k), k, 𝔓.mem_part_self.2 (mem_univ k), ha⟩
  have hσS P : σ P ⊆ S := touchingPart_subset
  have hTS : Γ.touchingPart S (univ.biUnion D) ⊆ S := touchingPart_subset
  -- the products of the parts are analytic
  have hprod (P : 𝔓.parts) {T : Finset ι} (hT : T ⊆ S) :
      AnalyticOnNhd ℂ (fun p ↦ sp.blockProd P fun i ↦ g i p) (unitBox T 0) := fun p hp ↦
    ((sp.blockProd P).analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun i ↦ hga i p (unitBox_zero_mono hT hp))
  have hΦ : AnalyticOnNhd ℂ (fun p ↦ m fun k ↦ g k p)
      (unitBox (Γ.touchingPart S (univ.biUnion D)) 0) := fun p hp ↦
    (m.analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun k ↦ hga k p (unitBox_zero_mono hTS hp))
  rw [← hT] at hΦ ⊢
  refine coeff_eq_multilinear_of_eqOn (sp.glue 𝔓) h𝔓 hΦ (fun P ↦ hprod P (hσS P)) fun p hp ↦ ?_
  -- each factor reads the parameters of the part of `S` touched by its part only
  have hpS : p ∈ unitBox S 0 := unitBox_zero_mono (hT ▸ hTS) hp
  have hk (k : K) : g k p = g k ((Γ.touchingPart S ((𝔓.part k).biUnion D)).piecewise p 0) :=
    (hg k).apply_eq_piecewise (touchingPart_mono (subset_biUnion_of_mem D
      (𝔓.mem_part_self.2 (mem_univ k)))) hpS
  rw [funext hk, sp.apply_eq_glue 𝔓]
  refine congrArg (sp.glue 𝔓) (funext fun P ↦ congrArg (sp.blockProd P) (funext fun i ↦ ?_))
  rw [𝔓.part_eq_of_mem P.2 i.2]

/-! ### The expansion of the word -/

variable {D : K → Finset ι} {g : ∀ k, (ι → ℂ) → E k}

section Term

omit [Fintype ι] [CompleteSpace F]

/-- **The tensor `Y_G` of a group** (`[WL]`, "Arcs and groups" before `lem:word-expansion`: "we
define the tensor `Y_G` by applying the operations `Π_{Y ∈ G} Π_{Δ ⊂ Y} ∫_0^1 ds(Δ) ∂_{s(Δ)}` to
the ordered products … of the insertions … and of the transports … at `s(Δ) = 0` for every cube
outside the components of `G`"): for a part `P` of the groups of factors over `S`, the coefficient
at the base point `0`, over the part of `S` which the factors of `P` touch, of the product
`sp.blockProd P` of these factors.  For the part of the untouched factors it is their product at
the base point (`ParamExp.groupTensor_eq_of_touchingPart_eq_empty`).

A block of `factorGroups` holds every factor whose set `D k` meets the class, for instance a
transport whose bond has only one end's cube in the group, so the tensor can differ from [WL]'s
`Y_G`, whose block holds the factors on the pieces of the group; the term `w(𝔅, 𝔜)` they form
(`ParamExp.expansionTerm`) is the same. -/
def groupTensor (sp : m.PartitionSplitting B) (D : K → Finset ι) (g : ∀ k, (ι → ℂ) → E k)
    (S : Finset ι) (P : (factorGroups Γ S D).parts) : B P :=
  coeff (Γ.touchingPart S (P.1.biUnion D)) (fun p ↦ sp.blockProd P fun i ↦ g i p) 0

/-- **The term of the expansion over a set of parameters** (`[WL]` `lem:word-expansion`, the term
`w(𝔅, 𝔜)` for `S = ⋃𝔜`): the word `J` of the splitting, over the partition of the factors into
the groups over `S`, formed from the tensors `Y_G` of the groups (`ParamExp.groupTensor`) and the
product of the untouched factors at the base point.  It is defined for every set `S`; [WL]'s term
of a family `𝔜` is the term of `S = ⋃𝔜`. -/
def expansionTerm (sp : m.PartitionSplitting B) (D : K → Finset ι) (g : ∀ k, (ι → ℂ) → E k)
    (S : Finset ι) : F :=
  sp.glue (factorGroups Γ S D) (groupTensor Γ sp D g S)

/-- The tensor of a part which touches no parameter of `S` is the product of its factors at the
base point. -/
theorem groupTensor_eq_of_touchingPart_eq_empty (sp : m.PartitionSplitting B) {S : Finset ι}
    {P : (factorGroups Γ S D).parts}
    (hP : Γ.touchingPart S (P.1.biUnion D) = ∅) :
    groupTensor Γ sp D g S P = sp.blockProd P fun i ↦ g i 0 := by
  rw [groupTensor, hP, coeff_empty]

variable (D g) in
/-- **The term of the empty family** (`[WL]`, `lem:word-expansion`: "the term `𝔜 = ∅` is the
word of `𝔅` at `U_{k+1}`", the base point): over `S = ∅` every factor is untouched, and the term
is the word `m((g k)(0))_k`, whatever the graph `Γ` and the sets `D k`. -/
theorem expansionTerm_empty (sp : m.PartitionSplitting B) :
    expansionTerm Γ sp D g ∅ = m fun k ↦ g k 0 := by
  rw [expansionTerm, sp.apply_eq_glue (factorGroups Γ ∅ D) fun k ↦ g k 0]
  exact congrArg _ (funext fun P ↦
    groupTensor_eq_of_touchingPart_eq_empty Γ sp (subset_empty.1 touchingPart_subset))

end Term

omit [CompleteSpace F] in
/-- **The tensor of a group reads its factors on the box of its components only** (`[WL]`
`lem:word-expansion`: "each `Y_G` depends on the fluctuation field and on the parameters only on
the components of `G`"): two families of factors which agree, at the factors of the part `P`, on
the unit box at `0` of the union `T` of the components of `S` which `P` touches (the parameters in
`[0, 1]` on `T` and `0` elsewhere), and are analytic there, give the same tensor `Y_G`.  For
factors which depend on further variables, such as the fluctuation field, this is the locality of
`Y_G` in them, given that of the factors at parameters vanishing outside `T`. -/
theorem groupTensor_congr (sp : m.PartitionSplitting B) {S : Finset ι}
    {P : (factorGroups Γ S D).parts} {g' : ∀ k, (ι → ℂ) → E k}
    (hga : ∀ k ∈ P.1, AnalyticOnNhd ℂ (g k) (unitBox (Γ.touchingPart S (P.1.biUnion D)) 0))
    (hga' : ∀ k ∈ P.1, AnalyticOnNhd ℂ (g' k) (unitBox (Γ.touchingPart S (P.1.biUnion D)) 0))
    (h : ∀ k ∈ P.1, Set.EqOn (g k) (g' k) (unitBox (Γ.touchingPart S (P.1.biUnion D)) 0)) :
    groupTensor Γ sp D g S P = groupTensor Γ sp D g' S P :=
  coeff_congr_of_eqOn
    (fun p hp ↦ ((sp.blockProd P).analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun i ↦ hga i i.2 p hp))
    (fun p hp ↦ ((sp.blockProd P).analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun i ↦ hga' i i.2 p hp))
    fun _ hp ↦ congrArg (sp.blockProd P) (funext fun i ↦ h i i.2 hp)

/-- **The coefficient of the word over a set of active components** (`[WL]`, the proof of
`lem:word-expansion`): if every component of `S` meets a set `D k`, the coefficient of
`Φ = m ∘ (g k)_k` over `S` is the term `ParamExp.expansionTerm`, the word `J` formed from the
tensors `Y_G`, the coefficients over the groups `G` of the products of the factors which they
touch (`ParamExp.touchingPart_biUnion_factorGroups_eq`), and the product of the untouched factors
at the base point. -/
theorem coeff_eq_expansionTerm (sp : m.PartitionSplitting B) {S : Finset ι}
    (hg : ∀ k, DependsOnTouching Γ (D k) (g k)) (hga : ∀ k, AnalyticOnNhd ℂ (g k) (unitBox S 0))
    (hS : Γ.ComponentsMeet S (univ.biUnion D)) :
    coeff S (fun p ↦ m fun k ↦ g k p) 0 = expansionTerm Γ sp D g S := by
  have h := coeff_touchingPart_eq_glue Γ sp _ hg hga pairwise_disjoint_touchingPart_factorGroups
  rwa [touchingPart_eq_self_iff.2 hS] at h

/-- **The abstract `lem:word-expansion`**, over the sets of active components: for local factors
`g k` analytic on the open polydisc of a radius `r > 1`,
`Φ(1) = Σ_S J((Y_G)_G, (g k)(0)_{k untouched})`, the sum over the sets `S` of vertices every
component of which meets a set `D k`.  The term of `S = ∅` is the word at the base point
(`ParamExp.expansionTerm_empty`). -/
theorem apply_one_eq_sum_expansionTerm (sp : m.PartitionSplitting B)
    (hg : ∀ k, DependsOnTouching Γ (D k) (g k)) {r : ℝ} (hr : 1 < r)
    (hga : ∀ k, AnalyticOnNhd ℂ (g k) (ball 0 r)) :
    m (fun k ↦ g k 1) =
      ∑ S with Γ.ComponentsMeet S (univ.biUnion D), expansionTerm Γ sp D g S := by
  have hΦ : AnalyticOnNhd ℂ (fun p ↦ m fun k ↦ g k p) (ball 0 r) := fun p hp ↦
    (m.analyticOnNhd _ (Set.mem_univ _)).comp (AnalyticAt.pi fun k ↦ hga k p hp)
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) r := mem_ball_self (by linarith)
  rw [(DependsOnTouching.comp hg fun x ↦ m x).apply_one_eq_sum_coeff hr hΦ]
  refine sum_congr rfl fun S hS ↦ coeff_eq_expansionTerm Γ sp hg
    (fun k ↦ (hga k).mono (unitBox_subset_ball hr h0)) (mem_filter.1 hS).2

/-- **The abstract `lem:word-expansion`** (`[WL]`, `eq:word-expansion`): `Φ(1) = Σ_𝔜 w(𝔜)`, the
sum over the families `𝔜` of connected, pairwise separated sets of vertices of `Γ` each of which
meets a set `D k` (is active, `SimpleGraph.componentFamiliesMeeting`), `w(𝔜)` the word formed from
the tensors `Y_G` of the groups of `⋃𝔜` and the untouched factors at the base point
(`ParamExp.expansionTerm`).

Of the lemma, this is `eq:word-expansion`; the term of `𝔜 = ∅` is the word at the base point
(`ParamExp.expansionTerm_empty`), and `Y_G` depends only on the parameters of `G` by
construction, being a coefficient over `G` (`ParamExp.groupTensor`). -/
theorem apply_one_eq_sum_componentFamiliesMeeting [DecidablePred Γ.IsComponentFamily]
    (sp : m.PartitionSplitting B) (hg : ∀ k, DependsOnTouching Γ (D k) (g k)) {r : ℝ}
    (hr : 1 < r) (hga : ∀ k, AnalyticOnNhd ℂ (g k) (ball 0 r)) :
    m (fun k ↦ g k 1) =
      ∑ 𝔜 ∈ Γ.componentFamiliesMeeting (univ.biUnion D), expansionTerm Γ sp D g (𝔜.sup id) := by
  rw [apply_one_eq_sum_expansionTerm Γ sp hg hr hga,
    Γ.sum_componentsMeet_eq_sum_componentFamiliesMeeting]

end Analytic

end CoreLean.ParamExp
