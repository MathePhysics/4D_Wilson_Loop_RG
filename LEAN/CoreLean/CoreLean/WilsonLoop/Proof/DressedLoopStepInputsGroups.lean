module

import CoreLean.WilsonLoop.Cluster.FamilySplit
import CoreLean.WilsonLoop.Core.OperationExpansion
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.MergeClasses
import CoreLean.WilsonLoop.Proof.ArcWordSplit
public import CoreLean.WilsonLoop.Proof.CollarActivity
import CoreLean.WilsonLoop.Proof.CommonFlatMovedFamily
public import CoreLean.WilsonLoop.Proof.ComponentMemberEncoding
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsArcGroupTensorPair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsBentSites
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCarriedPointwise
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsClusterDiameter
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsClusterPairs
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCollarCount
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCollarCountPair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCollarGroups
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCollarTotalsStopping
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCornerMatch
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCountWeights
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCountWeightTotals
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCovariantInsertion
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCoverAllocation
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsDeviationPair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsEmbeddingCost
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFlatFieldBackground
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFlatFamilyMajorant
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFamilyWordContinuity
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsDressedValueContinuity
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFlatPart
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsGroupInsertionPair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsInsertionContinuity
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsJointLaw
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsLoopLiftComparison
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsMarkedSizePair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsOperationRoot
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsPairedCovers
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRootPairs
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsPairRootBound
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsProductionNearOne
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryRefinement
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsReferenceValueContinuity
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsTorusGasTail
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRegionLinkExpansion
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSquareGases
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSquareRemainder
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsStepGroupGas
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsStepGroupKP
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsStepGroupNetwork
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsStepGroupPairKP
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySquareBound
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySquareGeometry
import CoreLean.WilsonLoop.Proof.GroupContractionBound
public import CoreLean.WilsonLoop.Proof.GroupFactorBound
import CoreLean.WilsonLoop.Proof.GroupFamilyWord
import CoreLean.WilsonLoop.Proof.GroupInsertion
public import CoreLean.WilsonLoop.Proof.GroupProductionSize
import CoreLean.WilsonLoop.Proof.GroupTransportPlaces
import CoreLean.WilsonLoop.Proof.HolomorphicTransportTensor
import CoreLean.WilsonLoop.Proof.CovariantInsertionDisc
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFlatSum
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRootComparison
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsShortArcHull
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSingleLoopFlatValue
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRootMatch
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsDilation
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryChainTori
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryFlatRatio
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryLogs
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySampleObservables
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySquareLevel
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySmallness
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySymmetry
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsWordSymmetry
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSingleLoopObservable
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSummedEndpointContinuity
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSummedEndpointValue
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSummedFlatRatio
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsVacuumPair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsVertexTotals
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsWeightedAmplitudes
import CoreLean.WilsonLoop.Proof.FlatTermOrigin
public import CoreLean.WilsonLoop.Proof.GroupWeight
public import CoreLean.WilsonLoop.Proof.InductiveStepData
import CoreLean.WilsonLoop.Proof.InsertionTransport
import CoreLean.WilsonLoop.Proof.LastStepScalars
public import CoreLean.WilsonLoop.Proof.MarkedComponentContact
public import CoreLean.WilsonLoop.Proof.MarkedIncidence
public import CoreLean.WilsonLoop.Proof.MarkedReferenceActivity
public import CoreLean.WilsonLoop.Proof.MemberlessPlaces
public import CoreLean.WilsonLoop.Proof.MemberlessQuadruples
public import CoreLean.WilsonLoop.Proof.MemberlessVertices
public import CoreLean.WilsonLoop.Proof.MemberlessWindow
public import CoreLean.WilsonLoop.Proof.MemberlessWindowSum
public import CoreLean.WilsonLoop.Proof.NewInsertions
public import CoreLean.WilsonLoop.Proof.OccurrenceRegrouping
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices
public import CoreLean.WilsonLoop.Proof.OperationLetters
import CoreLean.WilsonLoop.Proof.OperationPieceDomains
public import CoreLean.WilsonLoop.Proof.PolymerComponentSum
import CoreLean.WilsonLoop.Proof.PolymerExponent
import CoreLean.WilsonLoop.Proof.PolymerNeighbourSums
public import CoreLean.WilsonLoop.Proof.PolymerRootReduction
import CoreLean.WilsonLoop.Proof.PolymerRootedTotals
public import CoreLean.WilsonLoop.Proof.PolymerVertexSum
import CoreLean.WilsonLoop.Proof.PolymerWeightMajorant
import CoreLean.WilsonLoop.Proof.PreGroupingConvergence
public import CoreLean.WilsonLoop.Proof.PreGroupingSum
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.ProductionConstant
import CoreLean.WilsonLoop.Proof.ProductionFlatSubtraction
import CoreLean.WilsonLoop.Proof.SingletonFlatInsertion
public import CoreLean.WilsonLoop.Proof.RegroupingMajorant
import CoreLean.WilsonLoop.Proof.RetainedMarks
import CoreLean.WilsonLoop.Proof.SizedInductiveStep
import CoreLean.WilsonLoop.Proof.StepCountTotals
public import CoreLean.WilsonLoop.Proof.StepGroup
public import CoreLean.WilsonLoop.Proof.StepGroupSize
public import CoreLean.WilsonLoop.Proof.StepGroupTotal
import CoreLean.WilsonLoop.Proof.StepRootedTotals
import CoreLean.WilsonLoop.Proof.StepTransportMove
import CoreLean.WilsonLoop.Proof.SummedEndpointFamily
import CoreLean.WilsonLoop.Proof.CanonicalLoops
import CoreLean.WilsonLoop.Proof.TaggedStepProduction
import CoreLean.WilsonLoop.Proof.TermTensorWeight
import CoreLean.WilsonLoop.Proof.TouchedPolymerFiber
import CoreLean.WilsonLoop.Proof.TouchedPolymerSum
import CoreLean.WilsonLoop.Proof.TransportDescent
import CoreLean.WilsonLoop.Proof.TransportFlatSubtraction
import CoreLean.WilsonLoop.Proof.TransportTensorGauge
import CoreLean.WilsonLoop.Proof.UniformClusterWeights
import CoreLean.WilsonLoop.Proof.UpdateOldForm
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
`StepGroup`: see `exists_isFullyDressedLoop_newLoop_inputs_collar_count`. The collar occurrences are
not a separate datum of `StepGroup`: for reference data of the term without regions they are among
the links (`exists_isFullyDressedLoop_newLoop_inputs_region_link_expansion`). Exterior tensors,
suprema over the collar space on the domain of each group and the bounds of the marked activities
remain open. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_size_bound : True := by
  have _ := @StepGroup.exists_sizeBound_of_rootedSumLE.{0, 0}
  -- `eq:rooted-totals`: the dependent total `E_o` on the flat step, from the old sum and
  -- `prop:rooted-sums`(ii)–(iii); here the polymer weights and their total `E_f` are
  -- inputs, supplied by the next theorem.
  have _ := @DressedLoopForm.IsDressed.exists_rootedTotals.{0}
  -- `cor:production-bound`: the same products `P(𝒢)` bound the sizes after the flat subtraction.
  -- The bound `eq:group-sup` of the insertions before it is an input.
  have _ := @StepGroup.exists_sizeBound_and_prodSize_le.{0, 0, 0}
  have _ := @StepGroup.tsum_prodSize_le.{0, 0, 0}
  -- the convergence: the sum of the products over all the groups, the single old members by the
  -- old sum at each traversal and the others by the cube estimate; it is finite with the old sum.
  have _ := @StepGroup.tsum_le_of_sizeBound.{0}
  have _ := @StepGroup.tsum_ne_top_of_sizeBound.{0}
  -- `eq:rooted-totals` in full: `prop:rooted-sums`(iv),(v) give the free total `E_α + E_β` for any
  -- activities `R` below `eq:polymer-activity`, as `exists_sizeBound_of_rootedSumLE` asks.
  have _ := @DressedLoopForm.IsDressed.exists_rootedTotals_of_polymer_le.{0}
  -- `sec:assembly`: apply `eq:count-conditions` on the flat term, then use the old form
  -- and the vacuum cluster weights to obtain the products of `eq:size-bound-new`.
  have _ := @DressedLoopForm.IsDressed.exists_rootedTotals_of_countConditions.{0}
  have _ := @ChainRunSetting.InductiveStepData.exists_sizeBound_oldForm.{0}
  -- For `cor:production-bound` with the factor `e^{7/16 ν σ}`, assume the cube estimate and
  -- the budget. Each group in the sum at a cube or traversal must have a witness among the
  -- groups of the step there, with the bounds on `θ` and production size for that witness.
  have _ := @DressedLoopForm.enhancedProduction_of_stepGroups.{0}
  trivial

/-- Clauses (iii) and (vii) on the small-field term. Contract the factors on the
restricted pair space (`lem:new-insertions`), subtract the flat transport and use
the cube estimate of `thm:size-bound` at each root (`cor:production-bound`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_new_insertions : True := by
  have _ := @PairOn.HolomorphicOn.continuousMultilinearMap_comp.{0, 0, 0}
  have _ := @IsCovariantInsertion.continuousMultilinearMap_comp.{0, 0, 0}
  -- "Covariance": the tensor of the transports along arcs satisfies `eq:covariance-law` at the
  -- ends of the arcs, for the transport factors of a group before the contraction.
  have _ := @UnitaryRep.tprod_transportC_gauge.{0}
  -- "Analyticity": the tensor of the transports, in the extensions of the representations to the
  -- Zariski closure of `G`, is holomorphic in the pair on every set of pairs whose oriented links
  -- along the arcs lie in the closure.
  have _ := @UnitaryRep.holomorphicOn_tprod_transport_of_extension.{0}
  -- The transports are functions of the pair: along a path they read the oriented links only, for
  -- every presentation of the configuration, and the law holds for any two presentations.
  have _ := @UnitaryRep.transportC_eq_prod_of_extension
  have _ := @UnitaryRep.transportC_eq_conj_of_eqOn_gauge
  -- "Analyticity": the tensor of the transports, in the extensions of the representations to the
  -- Zariski closure of `G`, is holomorphic in the pair on every set of pairs whose oriented links
  -- along the arcs lie in the closure.
  have _ := @UnitaryRep.holomorphicOn_tprod_transport_of_extension.{0}
  -- For `prop:new-deviation`, use the insertion after flat subtraction on the disc
  -- about the trivial pair and recover its norm at the original pair by covariance.
  have _ := @IsCovariantInsertion.exists_disc_of_expMul.{0}
  -- "The flat parts": the flat value of a group with one interval is `c_W • ⨂ₜ 1`, and
  -- `Y_W - c_W T` with the transport `T` vanishes at the flat data and stays covariant.
  have _ := @IsCovariantInsertion.existsUnique_flatScalar.{0}
  have _ := @IsCovariantInsertion.exists_flatSubtraction.{0}
  have _ := @PairOn.HolomorphicOn.sub_smul.{0}
  -- For one interval and the transport of the pair itself, `π(𝐔(I_W))`: one function of the links
  -- has the covariance, the holomorphy, the flat value and the bound, for `Y_W` on the sets
  -- `eq:production-space`, whose links are in the Zariski closure of `G`.
  have _ := @InsertionGroup.exists_flatSubtraction_transport.{0}
  have _ := @UnitaryRep.prod_map_val_eq_apply_hol
  have _ := @PairOn.MemComplexified.val_mem_zariskiClosure
  -- On the domain `𝒟_W` of `eq:production-space` of a form, the union over the real configurations
  -- of the step: one `c_W` for all the sets `𝒮_j(U)|_{X^+_W}`, with the joint bound of
  -- `sup_{𝒟_W} ‖Y_W - c_W V‖ + |c_W|`.
  have _ := @exists_flatSubtraction_on_productionSpace.{0}
  have _ := @InsertionGroup.prodSize_le.{0, 0, 0, 0, 0}
  -- `eq:group-product`: the transports between the factors of a contraction cost `e^{a r n(W)}`,
  -- each traversal once; along all the intervals this bounds the subtracted transport.
  have _ := @InsertionGroup.norm_tprod_transportC_le.{0}
  have _ := @StepGroup.prodSize_transport_le.{0, 0}
  -- `eq:group-sup`: a contraction of the transports, the untouched members and the marked tensors
  -- which does not increase the product of the norms is at most `P(𝒢)`, at a point of the space of
  -- the step and for the supremum over it; this is the bound of `Y` in `prodSize_transport_le`.
  have _ := @StepGroup.eNorm_contraction_le_groupProduct.{0, 0, 0, 0, 0}
  have _ := @StepGroup.iSup_eNorm_contraction_le_groupProduct.{0, 0, 0, 0, 0}
  have _ := @StepGroup.eNorm_contraction_tprod_le_groupProduct.{0, 0, 0, 0, 0}
  -- Their hypotheses on the moves at a point of `𝒮_{k+1}(U)`: one move, at the radius
  -- `𝖺_{k+1} ≤ ĝ_{k+1}^{1/2}`; from the Hilbert–Schmidt norm the radius takes the factor `√N`.
  have _ := @exists_transportMove_of_mem_stepNbhd
  have _ := @exists_singleton_moves_of_mem_stepNbhd
  have _ := @PreCouplingConstants.eventually_stepRadius_le_sqrt_ref
  have _ := @sum_norm_singleton_le_sqrt_mul_div
  -- `def:groups-of-step`: the insertion `Y_𝒢` is such a contraction, in the order of each loop, of
  -- its one-bond transports, its untouched members and its marked tensors; so `eq:group-sup`
  -- holds for `Y_𝒢` itself.
  have _ := @CyclicArc.elems_single.{0, 0}
  have _ := @StepGroup.contraction_transport.{0}
  have _ := @StepGroup.insertion_tprod.{0}
  have _ := @StepGroup.exists_contraction_insertion.{0}
  have _ := @StepGroup.iSup_eNorm_insertion_le_groupProduct.{0, 0}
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
  -- In `prop:rooted-sums`(iv),(v), sum the fine components and retained clusters at each
  -- fixed polymer and set of touched members before summing over these pairs.
  have _ := @StepGroup.sum_polymerMajorant_mul_le_of_touched_eq.{0}
  -- `prop:rooted-sums`(iv): the occurring vertices without touched members have a connected
  -- polymer and are encoded by it, the union of their components and their retained clusters.
  have _ := @StepGroup.exists_memberlessVertexData.{0}
  -- `prop:rooted-sums`(iv) at a polymer cube `Δ₀`: the sum of `Cubes.polymerMajorant` over any
  -- set of polymer vertices without members, occurring or not, is at most `2 α L⁴ e^{-κ'}`.
  have _ := @MarkedConstituent.rootedSumLE_memberless_majorant.{0}
  have _ := @MarkedConstituent.summable_and_tsum_memberless_majorant_le.{0}
  -- `prop:rooted-sums`(iv) at a cube `Δ` of the cube sets: the sum of `w(v) e^{2 b(v)}` over any
  -- set of polymer vertices without members at `Δ`, occurring or not, is at most
  -- `C_root · 2 α L⁴ e^{-κ'}`; the last line is the case of the vacuum cluster weights.
  have _ := @MarkedConstituent.isMemberlessQuadruple_iff.{0}
  have _ := @MarkedConstituent.rootedSumLE_memberless_window.{0}
  have _ := @MarkedConstituent.summable_and_tsum_memberless_window_le.{0}
  have _ := @MarkedConstituent.rootedSumLE_memberless_window_clusterWeight.{0}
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
  -- `prop:rooted-sums`(v) supplies both neighbour sums for `lem:tree-bound`(ii)
  -- on coarse components and touched members.
  have _ := @DressedLoopForm.IsDressed.polymer_neighbour_sums.{0}
  -- `prop:rooted-sums`(v) at Δ₀: sum the majorants of vertices touching old members
  -- before moving the root back to the window cube by `eq:root-reduction`.
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_touched_majorant.{0}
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
  -- `eq:group-product`: the places of a group outside its untouched members and the places of its
  -- marked polymers are disjoint arcs of one bond, the transports of the contraction `eq:group-sup`
  have _ := @StepGroup.exists_transport_arcs.{0}
  -- `eq:multilinear-split` absorbs transports after the refinement of `prop:regrouping`.
  have _ := @IsArcFamily.word_smul_transportTensor_add.{0, 0, 0, 0, 0}
  trivial

/-- The classes of `prop:regrouping` and their geometry for the count and the new form
(`lem:group-covering`(i)–(iv)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_group_covering : True := by
  have _ := @StepGroup.ofFamily.{0}
  have _ := @StepGroup.hullPlaces_arcSet.{0}
  have _ := @StepGroup.connected_bodySites.{0}
  have _ := @StepGroup.exists_mem_window.{0}
  have _ := @StepGroup.exists_mem_window_of_mem_arcGap.{0}
  have _ := @IsStepLoops.card_arcGap_le.{0}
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
  have _ := @StepGroup.reach_le_sum_reach.{0}
  have _ := @StepGroup.card_vertexCubes_sdiff_add_le.{0}
  have _ := @StepGroup.exists_near_body_of_mem_vertexCubes.{0}
  have _ := @StepGroup.reach_le_reachHat.{0}
  have _ := @StepGroup.polymerCubeSize_le.{0}
  have _ := @StepGroup.exists_dinf_le_of_mem_vertexCubes.{0}
  have _ := @StepGroup.vertexSize_vertexOf_le.{0}
  have _ := @StepGroup.connected_vertexSet.{0}
  -- `prop:rooted-sums`(iv): the bonds, distances and traversals of the vertices without members
  -- which the count sums over, without an occurrence in a term
  have _ := @MarkedConstituent.occupied_bounds_of_touched_eq_empty.{0}
  have _ := @MarkedConstituent.IsMemberlessQuadruple.occupied_bounds.{0}
  -- the length of the arc of a vertex on one loop, and the window of a vertex across loops
  have _ := @MarkedConstituent.len_le_of_touched_eq_empty.{0}
  have _ := @MarkedConstituent.placeCubes_window_subset_enlarge_polymer.{0}
  have _ := @MarkedConstituent.placeTraversals_window_subset_biUnion_polymer.{0}
  -- the size of these vertices and the distance of their cubes from the polymer
  -- (`eq:polymer-cube-set`, `eq:root-reduction`), again without an occurrence
  have _ := @MarkedConstituent.window_bounds_of_touched_eq_empty.{0}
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
  -- Use the same polymer weight for `lem:group-weight` and the bound after `eq:root-reduction`.
  have _ := @DressedLoopForm.IsDressed.exists_polymerWeight_majorant.{0}
  trivial

/-- `prop:regrouping`, the bijection `t ↦ 𝔉`: for groups whose links, vacuum occurrences and old
occurrences are carried validly, [WL]'s compatibility of two groups is the condition between
two members of a family of compatible merge classes (not merged, admissible across), so that
the families of compatible merge classes of the constituents are [WL]'s sets of pairwise
compatible groups. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_compatible_groups : True := by
  have _ := @TermConstituent.groupsCompatible_iff.{0}
  have _ := @TermConstituent.isCompatibleMergeFamily_iff_groupsCompatible.{0}
  have _ := @StepGroup.IsCompatibleFamily.word_insertion.{0}
  trivial

/-- `prop:regrouping`, the rearrangement: for a validity of the terms local to their groups
(`IsLocalValidity`), `t ↦ 𝔉` is a bijection from the valid terms onto [WL]'s sets of
pairwise compatible groups (`IsGroupFamily`), and a sum over the terms of a factor
multiplicative over the groups times the word is the sum over these sets of the products of
the factors of the groups times the word (`eq:regrouped`).  The validity of a term between
its constituents (carriers, nonempty marked polymers, `T ⊆ 𝔐`, `s(𝒞) ≥ 2`) is local to its
groups (`isLocalValidity_isValidTerm`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_regrouping : True := by
  -- [WL] `sec:assembly`, `cor:dressed-every-step`. Carry the production sizes together
  -- with the endpoint choice when constructing inputs on the same run.
  have _ := @ChainRunSetting.IsInductiveStepSetting.exists_sizedFamily
  have _ := @NewSizedLoopFor.newLoop_of_controlsOldSizes
  have _ := @InductiveStepAt.endpointRegrouping_of_sizedStep
  have _ := @TermConstituent.groupFamilyEquiv.{0}
  have _ := @TermConstituent.isLocalValidity_isValidTerm.{0}
  have _ := @TermConstituent.tsum_eq_tsum_isGroupFamily.{0, 0}
  have _ := @TermConstituent.summable_iff_isGroupFamily.{0, 0}
  have _ := @TermConstituent.tsum_mul_eq_tsum_isGroupFamily.{0, 0}
  -- The convergence assumed in `prop:regrouping`, as in the proof of `thm:size-bound`: a weight of
  -- the terms bounded by the products over their groups sums to at most the exponential of the
  -- sum over the groups of the step.
  have _ := @PreGroupingTerm.tsum_le_exp_tsum_groups.{0}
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
`hasSum_regrouping_mul_of_summable_norm`). For `PreGroupingTerm.word` the regrouped sum
is the sum of the words of the insertions `Y_𝒢` (`eq:regrouped`). The identification of
the concrete tensors in `eq:pre-grouping` remains open. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_terms : True := by
  have _ := @TermConstituent.isLocalValidity_isTerm.{0}
  have _ := @PreGroupingTerm.groupsEquiv.{0}
  have _ := @StepGroup.isCompatibleFamily_iff.{0}
  have _ := @StepGroup.existsUnique_isCompatibleFamily.{0}
  have _ := @StepGroup.IsCompatibleFamily.word_base.{0}
  have _ := @StepGroup.hasSum_word_insertion.{0}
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
tensors `e^{-Ψ_∘(M)} H̃(M)` and the insertions of the members are the word `h`; a weight of the
untouched members times a weight of the marked polymers (`TermConstituent.tensorWeight`, the
norms of `eq:group-product`) is multiplicative over the groups as well. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_term_factors : True := by
  have _ := @linkFactor.{0, 0}
  have _ := @vacuumOccurrenceFactor.{0}
  have _ := @TermConstituent.termFactor_sup_of_isGroupFamily.{0, 0}
  have _ := @DressedLoopForm.termFactor_clusterNumber.{0}
  have _ := @PreGroupingTerm.IsValid.termFactor_toConstituents.{0, 0}
  have _ := @PreGroupingTerm.hasSum_regrouping_termFactor_mul_of_summable_norm.{0, 0}
  -- The norms of the factors of one group are at most the product of `eq:group-product`,
  -- before the transports (`lem:group-weight`).
  have _ := @StepGroup.eNorm_termFactor_mul_le_factorProduct.{0, 0}
  -- `eq:group-product`: the weight of the tensors (untouched members, marked polymers) and its
  -- product with the norm of the numerical factor are multiplicative over the groups; the bound
  -- of the products of the absolute factors of the terms substitutes `‖Y_W‖_{(k)}` and the
  -- suprema of the marked tensors and splits them over the groups of `groupsEquiv`.
  have _ := @TermConstituent.tensorWeight_sup_of_isGroupFamily.{0, 0}
  have _ := @TermConstituent.eNorm_numericalFactor_mul_tensorWeight_sup_of_isGroupFamily.{0}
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
  -- For the word in `lem:word-expansion`, bound the moved insertions on a common flat
  -- term before `eq:parameter-expansion`. At order zero the word has no insertions.
  have _ := @ChainRunSetting.eventually_commonFlat_movedPairsMemDomains.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.movedPairsMemDomains_and_prod_le_zero.{0, 0}
  -- The absolute convergence (`thm:size-bound`), from the cube estimate `eq:size-bound-new` and a
  -- word bounded by the norms of its tensors (`lem:word-norm` at a real background); with it, the
  -- sum over the terms is the sum over the bases and over the sets of compatible groups.
  have _ := @DressedLoopForm.IsDressed.summable_norm_preGrouping_of_sizeBound.{0, 0}
  have _ := @DressedLoopForm.IsDressed.hasSum_preGrouping_of_sizeBound.{0, 0}
  have _ := @DressedLoopForm.IsDressed.hasSum_regrouping_of_sizeBound.{0, 0}
  trivial

/-- [WL] `def:dressed-loop`, `lem:root-bound`, `eq:exact-factorisation`.
On a term without large fields at step `n + 1`, the production estimates and smallness
condition suffice for `summable_clusterNumber` by
`HasRootBoundInputs.summable_norm_clusterNumber_of_noLargeFields`. This establishes
summability before clause (i) of the new class. For the scalar parts of the word,
`HardCoreGas.hasSum_compat_sum_powerset` gives the sum under absolute convergence. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cluster_numbers : True := by
  have _ := @DressedLoopForm.summable_norm_clusterNumber_of_kp.{0}
  have _ := @DressedLoopForm.HasRootBoundInputs.summable_norm_clusterNumber_of_noLargeFields.{0}
  -- [WL] `eq:exact-factorisation`, `eq:interaction-ratio`. Sum the scalar parts and
  -- express the compatible partition function through the excluded clusters.
  have _ := @HardCoreGas.hasSum_compat_sum_powerset.{0, 0}
  have _ := @HardCoreGas.partitionFunction_compatibleWith_eq_mul_exp.{0}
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

/-- The change of vacuum gas ([WL] `eq:collar-occurrences`): its expansion at one marked polymer and
the bounds of the clusters at the collar. The sum over the terms does not expand it separately: the
collar occurrences are among the links of the expansion at the reference data of the term without
regions (`exists_isFullyDressedLoop_newLoop_inputs_region_link_expansion`). For polymers without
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

/-- [WL] `lem:background-averages`, `eq:carried-step`, `prop:old-regions`(ii). The groups carried
to a term are those of the form on its term of origin. The fields of a flat term lift along the
chain of common flat terms when its term of origin is flat. Replacing the old form on a flat
term preserves the new term, loop and normalisation. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_term_of_origin : True := by
  have _ := @RunData.nextFactor_congr
  have _ := @RunData.noLargeFields_parent_or
  have _ := @RunData.hasFlatFreshTerm_iff
  have _ := @RunData.eq_of_nextParent_eq'
  have _ := @ChainRunSetting.IsPositiveAtFlatAverages.of_parent
  have _ := @PreCouplingConstants.eventually_exists_chain_isCommonFlatTerm
  have _ := @ChainRunSetting.IsCommonFlatTerm.lift_of_parent
  -- `prop:old-regions`(ii): the flat witness of an old form takes the place of the old form on its
  -- term, at the same new term, loop and normalisation.
  have _ := @ChainRunSetting.InductiveStepData.oldForm_updateOldForm_self
  have _ := @ChainRunSetting.InductiveStepData.oldForm_updateOldForm_of_ne
  have _ := @ChainRunSetting.InductiveStepData.newTerm_updateOldForm
  have _ := @ChainRunSetting.InductiveStepData.newLoop_updateOldForm
  have _ := @ChainRunSetting.InductiveStepData.newNormalisation_updateOldForm
  have _ := @ChainRunSetting.InductiveStepData.recoveredStepFactor_updateOldForm
  trivial

/-- [WL] `eq:scalar-bounds`, `eq:step-identity`, `eq:recover-step`. Given the last scalar bounds
and the two logarithm identities, a regrouped form yields a new form in the strong class. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_scalars : True := by
  have _ := @FullDressedLoopForm.IsLastScalarBound.zero.{0}
  have _ := @FullDressedLoopForm.IsFullyDressedAtEndpoint.withScalars.{0}
  have _ := @ChainRunSetting.InductiveStepData.hasFlatPart_of_exp_eq
  have _ := @ChainRunSetting.InductiveStepData.IsRegroupedForm.hasFlatPart_of_lastScalarBound
  have _ := @ChainRunSetting.InductiveStepData.IsRegroupedForm.exists_isNewForm_of_lastScalarBound
  trivial

/-- Core `lem:operation-seeds`, `eq:r-exponentiation`, Supplement `prop:ensemble-operation`. The
label of a term of a run and its marks, without those of the first class and without the
orientations of the untreated components. The label and these marks of a fresh term determine the
components on which the next operation acts; nothing is claimed here on its kernel. The sums over
the terms with a key are compared in the group cited last
(`exists_isFullyDressedLoop_newLoop_inputs_joint_law`), which includes the reduction to transport
through the step and operation. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_retained_marks : True := by
  have _ := @RunData.retainedKey
  have _ := @StepFrame.operationIndex_eq_retainedMark
  have _ := @RunData.isRemaining_retainedMarks_iff
  have _ := @RunData.retainedMarks_succ
  have _ := @RunData.oldComponents_eq_of_label_eq_of_freshMarks_eq
  have _ := @RunData.fresh_eq_of_retainedKey_eq
  have _ := @IsRunData.oldComponents_retainedMarks
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_joint_law
  trivial

/-! ## Inputs to the inductive step -/

/-- [WL] `thm:inductive-step`, `eq:flat-value-ratio`, Supplement `prop:ensemble-operation`. After an
operation the source has a dressed form of the quotient `Ξ^𝒞 / Ξ`, a loop with the sums of the
carried loops over the histories with one key. The class of such forms, its base at the step `0`,
and the reduction of `exists_summedLoopFor` to one dressed loop at each order. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_summed_loop : True := by
  have _ := @ChainRunSetting.retainedKey_fst
  have _ := @ChainRunSetting.isSummedEndpointFamily_zero
  have _ := @ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_label
  have _ := @ChainRunSetting.IsSummedEndpointFamily.sameKeyLaw
  have _ := @exists_summedLoopFor
  trivial

/-- Groups and their production for [WL] `def:groups-of-step` and `prop:regrouping`. -/
theorem dressedLoopStepInputs_groups : True := by
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_connected_sets
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_size_bound
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_new_insertions
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_covariant_insertion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_production_near_one
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_insertion_continuity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_merge_classes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_local_validity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_coarse_cubes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cube_set_sizes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_loops
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_dilation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_member_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_count_weights
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_count_weight_totals
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_reduction
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_old_occurrences
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_merging
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_regrouping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_arcs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_short_arc_hull
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_covering
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_polymer_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_weight
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_compatible_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_group_gas
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_group_kp
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_group_network
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_group_pair_kp
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_regrouping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_terms
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_marked_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_term_factors
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_vacuum_occurrences
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carriers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_numbers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_diameter
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_bent_sites
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_torus_gas_tail
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_paired_covers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_pairs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_pairs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_embedding_cost
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_letter_pieces
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_piece_locality
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_operation_expansion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_activity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_occurrences
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_region_link_expansion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_count
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_count_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_term_of_origin
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_scalars
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_retained_marks
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_part
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_insertion_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_family_majorant
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_family_word_continuity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_dressed_value_continuity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_reference_value_continuity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_single_loop_flat_value
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_field_background
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_summed_loop
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_value
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_continuity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_summed_flat_ratio
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_operation_root
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pair_root_bound
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_match
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_corner_match
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_comparison
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_square_gases
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_square_remainder
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cover_allocation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_square_bound
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_chain_tori
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_flat_ratio
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_logs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_smallness
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_refinement
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_sample_observables
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_single_loop_observable
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_weighted_amplitudes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_loop_lift_comparison
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_square_level
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_symmetry
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_word_symmetry
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_marked_size_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_vacuum_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_vertex_totals
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_square_geometry
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_deviation_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_pointwise
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_arc_group_tensor_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_totals_stopping
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
