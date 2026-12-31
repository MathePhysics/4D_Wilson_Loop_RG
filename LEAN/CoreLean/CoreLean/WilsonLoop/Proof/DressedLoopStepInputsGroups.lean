module

import CoreLean.WilsonLoop.Core.OperationExpansion
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.MergeClasses
public import CoreLean.WilsonLoop.Proof.CollarActivity
public import CoreLean.WilsonLoop.Proof.ComponentMemberEncoding
public import CoreLean.WilsonLoop.Proof.GroupWeight
public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.MarkedComponentContact
public import CoreLean.WilsonLoop.Proof.MarkedIncidence
public import CoreLean.WilsonLoop.Proof.MarkedReferenceActivity
public import CoreLean.WilsonLoop.Proof.MemberlessVertices
public import CoreLean.WilsonLoop.Proof.NewInsertions
public import CoreLean.WilsonLoop.Proof.OccurrenceRegrouping
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices
public import CoreLean.WilsonLoop.Proof.OperationLetters
import CoreLean.WilsonLoop.Proof.OperationPieceDomains
public import CoreLean.WilsonLoop.Proof.PolymerComponentSum
import CoreLean.WilsonLoop.Proof.PolymerExponent
public import CoreLean.WilsonLoop.Proof.PolymerRootReduction
public import CoreLean.WilsonLoop.Proof.PolymerVertexSum
public import CoreLean.WilsonLoop.Proof.PreGroupingSum
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.ProductionConstant
public import CoreLean.WilsonLoop.Proof.StepGroup
public import CoreLean.WilsonLoop.Proof.StepGroupSize
import CoreLean.WilsonLoop.Proof.StepRootedTotals
import CoreLean.WilsonLoop.Proof.UniformClusterWeights
import CoreLean.WilsonLoop.Proof.VacuumClusterSums

/-!
# Groups of the step — [WL] `def:groups-of-step`, `prop:regrouping`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): add new
`have _ := @…` lines here, in the group of their source label.
Cite new groups in `dressedLoopStepInputs_groups` at the end of the file.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-! ## Size and production -/

/-- Clause (vii), `eq:production-clause` for the groups made at the step (`cor:production-bound`):
the count of `sec:count` sums over the groups as connected sets of vertices by the tree bound
(`lem:tree-bound`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_connected_sets : True := by
  have _ := @SimpleGraph.tsum_prod_erase_le_exp_of_tree_condition.{0}
  have _ := @SimpleGraph.tsum_marked_le_mul_exp_of_tree_condition.{0}
  trivial

/-- The rooted sums bound connected vertex sets at a cube, supplying `tsum_production_le`
([WL] `thm:size-bound`). Adding E'α gives the bracket of `eq:collar-count` for
`StepGroup` only. Collar occurrences, exterior tensors and suprema over outer fields
and the collar space remain open. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_size_bound : True := by
  have _ := @StepGroup.exists_sizeBound_of_rootedSumLE.{0, 0}
  -- `eq:rooted-totals`: the dependent total `E_o` on the flat step, from the old sum and
  -- `prop:rooted-sums`(ii)–(iii); the polymer weights and their total `E_f` are inputs ((iv), (v)).
  have _ := @DressedLoopForm.IsDressed.exists_rootedTotals.{0}
  trivial

/-- Clauses (iii) and (vii) on the small-field term. Contract the factors on the
restricted pair space (`lem:new-insertions`), subtract the flat transport and use
the cube estimate of `thm:size-bound` at each root (`cor:production-bound`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_new_insertions : True := by
  have _ := @PairOn.HolomorphicOn.continuousMultilinearMap_comp.{0, 0, 0}
  have _ := @IsCovariantInsertion.continuousMultilinearMap_comp.{0, 0, 0}
  have _ := @InsertionGroup.prodSize_le.{0, 0, 0, 0, 0}
  have _ := @StepGroup.tsum_production_le.{0}
  have _ := @ClassParameterConstants.eventually_productionBound_le
  trivial

/-! ## Merge classes and rooted sums -/

/-- `def:groups-of-step`, `prop:regrouping`: the groups of the step `n + 1` on a term of
`eq:pre-grouping` are the merge classes of its constituents (ties, arc sets which share a
bond, absorption of a member), and a sum over the pairwise admissible sets of constituents is
a sum over the families of compatible groups (`R` the admissibility of two constituents in
one term, not the compatibility of their domains).  The conditions of validity which are not
pairwise (`T ⊆ 𝔐`, `s(𝒞)`) are local to the groups (`TermConstituent.IsValidTerm`, below);
`thm:size-bound` gives the convergence. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_merge_classes : True := by
  have _ := @Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily.{0, 0}
  have _ := @Finset.summable_pairwise_iff_isCompatibleMergeFamily.{0, 0}
  trivial

/-- With the factor of a term multiplicative over its groups and its validity local to them, the
sum over the valid pairwise admissible sets is the sum over the families of compatible groups
of the products of the factors of the valid groups (the form of `eq:regrouped`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_local_validity : True := by
  have _ := @Finset.tsum_pairwise_mul_eq_tsum_isCompatibleMergeFamily.{0, 0}
  have _ := @Finset.tsum_pairwise_ite_mul_eq_tsum_isCompatibleMergeFamily.{0, 0}
  trivial

/-- `lem:coarse-cubes`: the domain of a group made at a step `j ≤ n`, a touch-connected union of
`N` cubes of `π_j`, has a diameter of at most `N M / L` and meets at most `625 (1 + N / L)`
cubes of `π_{n+1}`; this bounds the cube sets of the constituents (`lem:cube-set-sizes`(i)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_coarse_cubes : True := by
  have _ := @CubeSystem.mul_dinf_le_of_isTouchConn
  have _ := @CubeSystem.mul_card_meet_le_of_isTouchConn
  trivial

/-- `lem:cube-set-sizes`(i): a group `W` of the step `n` has `d(W) ≤ (σ(W) + 1) M / L` and
`s(W) = |K(W)| + n(W)/M ≤ 3000 Λ̄ + 3 · 10⁴ Λ̄ σ(W) / L` (the loops read at the step `n + 1`,
`IsStepLoops`), and its cube set lies near its traversals of the step `n`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cube_set_sizes : True := by
  have _ := @TermGroup.reach_le_size.{0}
  have _ := @TermGroup.cubeSize_le.{0}
  have _ := @TermGroup.exists_traversal_near_of_mem_cubeSet.{0}
  trivial

/-- `lem:stopping-index`, `eq:lengths-at-step`: the loops of the ensemble, read at the step
`n + 1`, are loops at a step (`IsStepLoops`), which the counts of `sec:count` use; refined,
they are the loops read at the step `n`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_loops : True := by
  have _ := @ChainRunSetting.IsInductiveStepSetting.isStepLoops
  have _ := @IsStepLoops.refine.{0}
  trivial

/-- `prop:rooted-sums`(i)–(ii): the member vertices at a cube of `π_{n+1}`, from the old sum
`𝖤_n` (`eq:old-sum`) and the production clause. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_member_vertices : True := by
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_cubeSet_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_productionSize_cubeSet_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_memberWeight_cubeSet_le.{0}
  trivial

/-- `prop:rooted-sums`(iii): the occurrence vertices at a cube of `π_{n+1}`, the clusters of the
reference gas of the step `n` with their multiplicities, by the rooted bound of Kotecký and
Preiss and the production clause.  The numbers `φ_n(Γ)` are those of the interactions of the
form (`DressedLoopForm.clusterNumber`), so that (iii) bounds the old occurrences of
`eq:old-occurrences`; it is the bound of the dependent vertices of the tree bound
(`SimpleGraph.tsum_prod_le_of_rootedSumLE`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_occurrence_vertices : True := by
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_occurrenceWeight.{0}
  trivial

/-- [WL] `eq:root-reduction` in `prop:rooted-sums`(iv),(v). For both rooted totals,
move the root from the window to the polymer before summing its clusters,
components and touched members. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_root_reduction : True := by
  have _ := @Real.summable_pow_mul_exp_neg_mul_max_sub
  have _ := @SimpleGraph.RootedSumLE.of_summable_tsum_le.{0, 0}
  have _ := @polymerRootWeight_apply.{0}
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_polymerWeight.{0}
  -- The display after `eq:root-reduction`: the exponent of the weight at a polymer cube is
  -- distributed over the polymer, its clusters and its members, giving `Cubes.polymerMajorant`.
  have _ := @DressedLoopForm.IsDressed.polymerWeight_mul_exp_le.{0}
  have _ := @DressedLoopForm.IsDressed.summable_and_tsum_polymerWeight_le.{0}
  -- [WL] `prop:rooted-sums`(iv),(v) after `eq:root-reduction`: at a fixed polymer whose fine
  -- cubes meet every connected component, one factor `L⁴ e^{-κ'} e^{-(r - 3) #P}` for each
  -- component `P`, the input of the sum over coarse components in (v).
  have _ := @Cubes.sum_polymerMajorant_le_of_sum_exp_le.{0, 0}
  have _ := @Cubes.sum_polymerMajorant_le_prod_components.{0}
  -- `prop:rooted-sums`(iv): the occurring vertices without touched members have a connected
  -- polymer and are encoded by it, the union of their components and their retained clusters.
  have _ := @StepGroup.exists_memberlessVertexData.{0}
  -- `prop:rooted-sums`(v): the connected components of the polymer of a vertex and its touched
  -- members form a connected graph, the vertex sets of the tree bound (`lem:tree-bound`(ii)).
  have _ := @MarkedConstituent.IsMarked.connected_induce_components_touched.{0}
  -- `prop:rooted-sums`(v): each connected component of the polymer contains a cube of the union
  -- of the components (the hit condition), and meets the dependence set of each member touched by
  -- a component with a cube in it, which gives the edges of the incidence graph of the tree bound.
  have _ := @MarkedConstituent.IsMarked.component_contact.{0}
  have _ := @MarkedConstituent.IsMarked.connected_induce_components_meeting.{0}
  -- `prop:rooted-sums`(v): the sum over the connected vertex sets of components and members with
  -- a member (`lem:tree-bound`(ii)) bounds the sum over the pairs of a marked polymer and its
  -- touched members, of the products over its components and members.
  have _ := @MarkedConstituent.rootedSumLE_polymer_touched.{0}
  trivial

/-! ## Old occurrences -/

/-- `eq:old-occurrences`: on every term of the class, `Q_n(𝔅)` is the absolutely
convergent sum over the multiplicities `μ` of the old clusters (the clusters of the reference
gas incompatible with a member of `𝔅`) of `Π_Γ (-φ_n(Γ))^{μ(Γ)} / μ(Γ)!`, and the norm of a
term is the product of the activities of its occurrence vertices `(Γ, μ(Γ))`, the graph of
`μ`.  Over the graphs, a term is a finite set of occurrence vertices `(Γ, n)` of pairwise
distinct old clusters (`hasSum_interaction_occurrenceVertices`), a pairwise condition, the
input form of `Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily`: each old cluster carries
one vertex, which goes whole to one group of the step, in place of the factor `m! / ∏ m_𝒢!`
of the sequences. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_old_occurrences : True := by
  have _ := @DressedLoopForm.IsDressed.hasSum_interaction.{0}
  have _ := @DressedLoopForm.IsDressed.hasSum_interaction_occurrenceVertices.{0}
  have _ := @DressedLoopForm.summable_norm_occurrenceVertices.{0}
  have _ := @DressedLoopForm.summable_norm_oldOccurrence.{0}
  have _ := @DressedLoopForm.norm_oldOccurrence_eq_prod_graph.{0}
  trivial

/-- The remark after `def:groups-of-step`: the groups of one old occurrence lie in one group of
the step `n + 1` (the incompatibility graph of a cluster is connected and (v) ties its
incompatible groups), and so do the copies of one cluster ((v) ties every copy to the member
the cluster occurs in); this is why a cluster with its multiplicity, an occurrence vertex,
goes whole to one group. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cluster_merging : True := by
  have _ := @HardCoreGas.IsCluster.mergeSetoid.{0, 0}
  have _ := @HardCoreGas.IsCluster.mergeSetoid_of_copies.{0, 0, 0}
  trivial

/-- `eq:old-occurrences` inserted into `eq:pre-grouping`: `Σ_𝔅 Q_n(𝔅) g(𝔅)`, `g(𝔅) = Σ_τ h(𝔅, τ)`,
is the sum over the terms `(𝔅, V, τ)` when it converges absolutely (the hypothesis of
`prop:regrouping`); the data `τ = (𝔜, 𝔐, 𝓛, 𝒪)` of the step `n + 1` are still free, as the
link and vacuum expansions (`eq:link-expansion`, `eq:vacuum-occurrences`) and the marked
polymers of a term are not yet formalised.  On the dressed loop itself, the expansion of its
value. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_occurrence_sum : True := by
  have _ := @DressedLoopForm.IsDressed.hasSum_sigma_occurrenceFactor_mul.{0, 0}
  have _ := @DressedLoopForm.value_eq_tsum_occurrenceFactor_mul.{0}
  trivial

/-- `prop:regrouping` on the members and the occurrence vertices: for a merging condition which
ties a vertex to the members with which its cluster is incompatible (`def:groups-of-step`(v)),
the sum over the pairs `(𝔅, V)` is the sum over the families of compatible groups, each with
the factor of its own vertices, valid for its own members. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_occurrence_regrouping : True := by
  have _ := @DressedLoopForm.IsDressed.tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily.{0}
  trivial

/-! ## Groups of constituents -/

/-- `def:groups-of-step`: the constituents of a term of the step `n + 1` (the members, the
occurrence vertices, and the marked polymers with the links and vacuum occurrences which they
carry), the ties (i)–(v), and the rule: ties, or meeting arc sets (filled within the
traversals); [WL]'s absorption of a member is implied.  The rule ties the occurrence vertices
to the members, so the regrouping above applies to it.  The pieces and the added arcs are
[WL]'s, with the properties which `prop:regrouping` and `lem:group-covering` use: (a) the
pieces of a marked polymer contain the places occupied by its groups, and its arc begins and
ends at such places; (b) an added arc is the gap between arcs of the two constituents; (c) it
is shorter than their distance along the loop.  Still to do: the factorisation of the word
over the groups (`Finset.IsMergeFamily.disjoint_arcSet`), and `lem:group-covering`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_group_arcs : True := by
  have _ := @DressedLoopForm.tiesOccurrences_mergeComap_inl_merging.{0}
  have _ := @ArcMergeData.mergeSetoid_of_subset_arcSet.{0, 0}
  have _ := @ArcMergeData.mergeSetoid_of_reachableIn.{0, 0}
  have _ := @ArcMergeData.isMergeClosed_merging.{0, 0}
  have _ := @Finset.IsMergeFamily.disjoint_pieces_arcSet.{0, 0}
  have _ := @MarkedConstituent.occupied_subset_pieces.{0}
  have _ := @MarkedConstituent.start_mem_of_loopArc_eq_some.{0}
  have _ := @MarkedConstituent.pos_pred_len_mem_of_loopArc_eq_some.{0}
  have _ := @MarkedConstituent.len_le_of_loopArc_eq_some.{0}
  have _ := @TermConstituent.exists_mem_arcGap_of_mem_gap.{0}
  have _ := @CyclicArc.arcGap_eq_empty_or.{0}
  have _ := @CyclicArc.pos_len_gapAfter
  have _ := @CyclicArc.card_arcGap_lt.{0}
  trivial

/-- The classes of `prop:regrouping` and their geometry for the count and the new form
(`lem:group-covering`(iii)–(iv)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_group_covering : True := by
  have _ := @StepGroup.ofFamily.{0}
  have _ := @StepGroup.maximal_interval.{0}
  have _ := @StepGroup.connected_pointGraph.{0}
  have _ := @StepGroup.isTouchConn_domain.{0}
  have _ := @StepGroup.card_domain_le.{0}
  have _ := @StepGroup.traversals_le.{0}
  have _ := @StepGroup.extent_le.{0}
  trivial

/-- Polymer vertices for the rooted sums (`lem:cube-set-sizes`(ii)) and the reduction
to connected sets with a product of vertex weights (`lem:group-weight`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_polymer_vertices : True := by
  have _ := @StepGroup.reach_le_reachHat.{0}
  have _ := @StepGroup.polymerCubeSize_le.{0}
  have _ := @StepGroup.exists_dinf_le_of_mem_vertexCubes.{0}
  have _ := @StepGroup.vertexSize_vertexOf_le.{0}
  have _ := @StepGroup.connected_vertexSet.{0}
  trivial

/-- [WL] `lem:group-weight`. Core `lem:fluctuation-kp`(iv) gives `ClusterBounds` for the
weights `B = |φ̄|` of a common majorant of the vacuum activities at the reference point and
on the evaluation set, given the vacuum bound and `κ ≥ 2⁹ (2 + 16 log 2)`. It remains to
supply `hH` from [WL] `prop:marked-size` and Core `lem:fluctuation-kp`(ii) with `R` as in
`eq:polymer-activity` without the clusters. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_group_weight : True := by
  have _ := @StepGroup.tsum_weight_vertexSet_le.{0, 0}
  have _ := @CubeGrid.exists_clusterWeight_majorant.{0}
  have _ := @StepGroup.clusterBounds_of_weightedClusterBound.{0}
  have _ := @StepGroup.exists_clusterBounds_clusterWeight.{0}
  -- `hH`: the marked activity times `e^{-Ψ_∘(M)}` at the reference activities, bounded by `R`
  have _ := @MarkedWord.norm_exp_neg_psi_smul_le.{0, 0}
  have _ := @MarkedWord.norm_exp_neg_psi_smul_markedActivity_le.{0, 0, 0}
  trivial

/-- `prop:regrouping`, the bijection `t ↦ 𝔉`: for groups whose links, vacuum occurrences and old
occurrences are carried validly, [WL]'s compatibility of two groups is the condition between
two members of a family of compatible merge classes (not merged, admissible across), so that
the families of compatible merge classes of the constituents are [WL]'s sets of pairwise
compatible groups. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_compatible_groups : True := by
  have _ := @TermConstituent.groupsCompatible_iff.{0}
  have _ := @TermConstituent.isCompatibleMergeFamily_iff_groupsCompatible.{0}
  trivial

/-- `prop:regrouping`, the rearrangement: for a validity of the terms local to their groups
(`IsLocalValidity`), `t ↦ 𝔉` is a bijection from the valid terms onto [WL]'s sets of
pairwise compatible groups (`IsGroupFamily`), and a sum over the terms of a factor
multiplicative over the groups times the word is the sum over these sets of the products of
the factors of the groups times the word (`eq:regrouped`).  The validity of a term between
its constituents (carriers, nonempty marked polymers, `T ⊆ 𝔐`, `s(𝒞) ≥ 2`) is local to its
groups (`isLocalValidity_isValidTerm`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_regrouping : True := by
  have _ := @TermConstituent.groupFamilyEquiv.{0}
  have _ := @TermConstituent.isLocalValidity_isValidTerm.{0}
  have _ := @TermConstituent.tsum_eq_tsum_isGroupFamily.{0, 0}
  have _ := @TermConstituent.summable_iff_isGroupFamily.{0, 0}
  have _ := @TermConstituent.tsum_mul_eq_tsum_isGroupFamily.{0, 0}
  trivial

/-! ## The sum before regrouping -/

/-- `prop:regrouping` on the terms of `eq:pre-grouping`: the terms `(𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))` with
the expansions `eq:link-expansion`, `eq:vacuum-occurrences`, `eq:old-occurrences` inserted
(`PreGroupingTerm`), valid in [WL]'s sense with the conditions of `prop:marked-polymers` and
`lem:word-expansion` (`PreGroupingTerm.IsValid`; the clusters of the old occurrences, links
and vacuum occurrences are clusters for the predicates `IsOld`, `IsVac`, to be instantiated
with the clusters of the reference gas of the step `n` and of the vacuum polymers), are the
valid sets of constituents (`constituentsEquiv`), whose validity is local to the groups
through the tie (i) (`isLocalValidity_isTerm`); so `t ↦ 𝔉` is a bijection onto [WL]'s sets
of pairwise compatible groups (`groupsEquiv`), and under the convergence of the sum over the
terms the sum over these sets converges to it (`hasSum_regrouping_of_summable_norm`,
`hasSum_regrouping_mul_of_summable_norm`).  Still to do: the word of a term as the word
`w_{k+1}(𝔉)` of the insertions `Y_𝒢` of its groups (`eq:regrouped`), the word of
`eq:pre-grouping` (below), and the convergence itself (`thm:size-bound`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_terms : True := by
  have _ := @TermConstituent.isLocalValidity_isTerm.{0}
  have _ := @PreGroupingTerm.groupsEquiv.{0}
  trivial

/-- The groups of a marked polymer of a valid term, computed within it, are [WL]'s groups
`G ∈ 𝔊(M)` of `lem:word-expansion`: the classes of the linked graph of the expansion of the
words (`ParamExp.factorGroups`) in the union of the components. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_marked_groups : True := by
  have _ := @PreGroupingTerm.IsValid.mem_part_groups_marked_iff.{0}
  have _ := @MarkedConstituent.sup_eq_part_componentsIn.{0}
  have _ := @PreGroupingTerm.hasSum_regrouping_of_summable_norm.{0, 0}
  have _ := @PreGroupingTerm.hasSum_regrouping_mul_of_summable_norm.{0, 0}
  trivial

/-- The numerical factors of a term (`u_λ / #T` of its links, `v_𝒞 / s(𝒞)` of its vacuum
occurrences, `(-φ_n(Γ))ᵐ / m!` of its occurrence vertices; `eq:link-factor`,
`eq:vacuum-occurrences`, `eq:old-occurrences`) are multiplicative over its groups, `s(𝒞)`
being the same in the term as in the group of the carrier (tie (ii)); so the rearrangement
distributes them over the groups, as the insertions `Y_𝒢` of `def:groups-of-step` do.  The
tensors `e^{-Ψ_∘(M)} H̃(M)` and the insertions of the members are the word `h`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_term_factors : True := by
  have _ := @linkFactor.{0, 0}
  have _ := @vacuumOccurrenceFactor.{0}
  have _ := @TermConstituent.termFactor_sup_of_isGroupFamily.{0, 0}
  have _ := @DressedLoopForm.termFactor_clusterNumber.{0}
  have _ := @PreGroupingTerm.IsValid.termFactor_toConstituents.{0, 0}
  have _ := @PreGroupingTerm.hasSum_regrouping_termFactor_mul_of_summable_norm.{0, 0}
  trivial

/-- The expansions of the soft interaction of the marked polymers (`eq:link-expansion`,
`eq:vacuum-occurrences`), for upstream's `Ψ`, `Q` of the vacuum polymers with
vacuum-bounded activities: `Π_M e^{-Ψ(M)} Q(𝔐) = Π_M e^{-Ψ_∘(M)} Q_∘(𝔐) Σ_𝓛 Π_λ u_λ` and
`Q_∘(𝔐) = Σ_𝒪 Π_𝒞 v_𝒞`, with the weights of the clusters as multisets of unions of cubes
(`Cubes.clusterWeight`, `eq:vacuum-cluster-weight`); the clusters `Cubes.IsCluster P` are the
predicate `IsVac`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_vacuum_occurrences : True := by
  have _ := @CubeGrid.IsVacuumBounded.hasSum_linkExpansion
  have _ := @CubeGrid.IsVacuumBounded.hasSum_vacuumOccurrences
  have _ := @Cubes.isCluster_map_val_iff
  have _ := @Cubes.clusterWeight_eq_zero_of_not_isCluster
  trivial

/-- [WL] `eq:link-factor` and `prop:regrouping`.
The choices of the carriers of the links and the vacuum occurrences (weights `1 / #T`,
`1 / s(𝒞)` of sum one): the carriers of a valid term are a choice, every choice gives a valid
term, and summing the factors of the terms over the choices gives `Π_λ u_λ Π_𝒞 v_𝒞`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_carriers : True := by
  have _ := @PreGroupingTerm.IsValid.links_mem_choiceGraphs.{0}
  have _ := @PreGroupingTerm.IsValid.vacuum_mem_choiceGraphs.{0}
  have _ := @PreGroupingTerm.IsValid.withCarriers.{0}
  have _ := @PreGroupingTerm.IsValid.sum_termFactor_withCarriers.{0, 0}
  trivial

/-- `eq:pre-grouping` with the expansions inserted: a valid term is a valid base `(𝔅, 𝔜, 𝔐)`,
data valid for it (occurrence vertices, links, vacuum occurrences) and a choice of the
carriers (`isValid_iff`, `dataEquiv`); so, if the sum over the terms of the factors times a
contribution `h` of the base converges absolutely, the sum over the bases of `h` times the sums
of the three expansions converges to it (`hasSum_base_of_summable_norm`).  For the reference
gas these sums are `Q_n(𝔅)` (`eq:old-occurrences`, `hasSum_oldData`), and for the vacuum gas
`Π_M e^{-Ψ(M)} Q(𝔐) / (Π_M e^{-Ψ_∘(M)} Q_∘(𝔐))` and `Q_∘(𝔐)` (`hasSum_linkData`,
`hasSum_vacuumData`); with `h = Π_M e^{-Ψ_∘(M)} w`, the sum over the bases is
`Σ Q_n(𝔅) Π_M e^{-Ψ(M)} Q_{n+1}(𝔐) w(𝔅, 𝔜, 𝔐)` (`hasSum_preGrouping_of_summable_norm`, for
any word `w` of the bases).  Still to do: the word `w(𝔅, 𝔜, 𝔐)` of `lem:word-expansion` and
`prop:marked-polymers`, so that this sum is `⟨F⟩`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_sum : True := by
  have _ := @PreGroupingTerm.isValid_iff.{0}
  have _ := @PreGroupingTerm.dataEquiv.{0}
  have _ := @PreGroupingTerm.hasSum_base_of_summable_norm.{0, 0}
  have _ := @CubeGrid.IsVacuumBounded.hasSum_linkData
  have _ := @CubeGrid.IsVacuumBounded.hasSum_vacuumData
  have _ := @DressedLoopForm.IsDressed.hasSum_oldData.{0}
  have _ := @DressedLoopForm.IsDressed.hasSum_preGrouping_of_summable_norm.{0}
  trivial

/-- [WL] `def:dressed-loop`.
The clause `summable_clusterNumber` at the step `n + 1`: the condition of Kotecký and Preiss
for the reference gas of the step `n + 1` (as `IsDressed.kp_referenceGas` gives it at the step
`n` on the terms without large-field regions) makes `Σ_Γ |φ_{n+1}(Γ)|` finite, the weighted
subtracted numbers being summable by the production clause. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cluster_numbers : True := by
  have _ := @DressedLoopForm.summable_norm_clusterNumber_of_kp.{0}
  have _ := @DressedLoopForm.IsDressed.summable_norm_clusterNumber_of_noLargeFields.{0}
  trivial

/-! ## The operation and the collar -/

/-- Before collecting the groups (Supplement `def:letters`, `lem:letter-pieces`(i),
`eq:operation-expansion`). Apply chain reality and covariance to the readings of the
input letters, including the plain chain at the empty triple. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_letter_pieces : True := by
  have _ := @mem_traversalBonds.{0}
  have _ := @DressedLoopForm.Letter.eval_traversal_eq_prod
  have _ := @DressedLoopForm.Letter.eval_insertion
  have _ := @DressedLoopForm.Letter.atBackground_traversal
  have _ := @DressedLoopForm.Letter.atBackground_insertion
  have _ := @DressedLoopForm.Letter.norm_eval_traversal_le
  have _ := @DressedLoopForm.Letter.ends_subset_cubes_traversal
  have _ := @DressedLoopForm.Letter.ends_subset_cubes_insertion
  have _ := @DressedLoopForm.Letter.CoversOuter.subset_readingSet
  have _ := @Label.letterDomains_eq_pieceStages_iff
  have _ := @DressedLoopForm.Letter.letterDomains_Y
  have _ := @DressedLoopForm.Letter.domain_subset_enlargeIter_indexDomain
  have _ := @DressedLoopForm.Letter.piece_empty_of_meets
  have _ := @DressedLoopForm.Letter.sum_piece_eq_atBackground
  have _ := @DressedLoopForm.Letter.norm_piece_le
  have _ := @DressedLoopForm.Letter.norm_piece_empty_le_of_away
  trivial

/-- Remove distant seeds before comparing the chains (Supplement `lem:piece-locality`).
The inner cubes agree on the common domain, and the exceptional piece reads the argument. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_piece_locality : True := by
  have _ {A : Type} := @DressedLoopForm.Letter.domains_eq_of_not_notSim (A := A)
  have _ := @DressedLoopForm.Letter.mem_innerCubes_iff_of_bodyDistance
  have _ := @DressedLoopForm.Letter.away_iff_of_bodyDistance
  have _ := @DressedLoopForm.Letter.piece_empty_eq_of_bodyDistance
  trivial

/-- Expand the links and the quotient for each local factor (Supplement `def:letter-parts`(iii),
`lem:marked-seeds`, `eq:operation-expansion`), then sum the weights of the domains in H
at a cube (`eq:seed-variation`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_operation_expansion : True := by
  have _ := @exp_sum_eq_mul_sum_powerset_link.{0, 0}
  have _ := @CubeGrid.inv_partitionFunction_smul_sum_eq_sum_powerset_markedIntegral.{0, 0, 0}
  have _ := @CubeGrid.sum_exp_card_mul_norm_exp_neg_polymerLog_sub_one_le_of_rate.{0, 0}
  trivial

/-- The groups at the collar of a new region ([WL] `prop:collar-size`): the marked activity with
the mean of the inner integral, for `prop:collar-count` and the expansion at an old region.
Still to do: the data and the mean at the pairs of the collar space. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_activity : True := by
  have _ := @MarkedWord.norm_markedActivityWithMean_le.{0, 0, 0}
  have _ := @MarkedWord.TensorEstimates.groupEstimates.{0, 0}
  have _ := @FluctuationData.markedActivityWithMean_eq_shift.{0, 0}
  trivial

/-- Expand the change of vacuum gas by [WL] `eq:collar-occurrences`. For polymers without
members use `eq:root-reduction` and add the totals of `prop:rooted-sums`(iv) and
`eq:collar-total` in `prop:collar-count`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_occurrences : True := by
  have _ := @CubeGrid.IsVacuumBounded.hasSum_collarOccurrences
  have _ := @norm_collarFactor_le
  have _ := @Cubes.collar_cost_le_one
  have _ := @Cubes.PolymerKPInput.of_forall
  -- The uniform KP bounds of `PolymerKPInput.of_forall` at the vacuum clusters of the step: Core
  -- `lem:fluctuation-kp`(iv) on the finite families of clusters incompatible with each union.
  have _ := @CubeGrid.IsVacuumBounded.weightedClusterBound
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_polymerWeight_on.{0}
  have _ := @Cubes.rootedSumLE_collar.{0, 0}
  trivial

/-! ## Inputs to the inductive step -/

/-- Groups and their production for [WL] `def:groups-of-step` and `prop:regrouping`. -/
theorem dressedLoopStepInputs_groups : True := by
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_connected_sets
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_size_bound
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_new_insertions
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_merge_classes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_local_validity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_coarse_cubes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cube_set_sizes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_loops
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_member_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_reduction
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_old_occurrences
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_merging
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_regrouping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_arcs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_covering
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_polymer_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_weight
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_compatible_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_regrouping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_terms
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_marked_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_term_factors
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_vacuum_occurrences
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carriers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_numbers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_letter_pieces
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_piece_locality
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_operation_expansion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_activity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_occurrences
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
