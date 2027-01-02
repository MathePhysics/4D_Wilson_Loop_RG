module

import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsBentSites
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCarriedPointwise
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsClusterDiameter
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsClusterPairs
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCollarCountPair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCornerMatch
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCoverAllocation
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsDilation
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsEmbeddingCost
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFlatFieldBackground
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFlatPart
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFlatSum
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsLoopLiftComparison
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsMarkedSizePair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsOperationRoot
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsPairRootBound
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsPairedCovers
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsProductionNearOne
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryChainTori
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryFlatRatio
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryLogs
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoveryRefinement
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySampleObservables
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySmallness
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySquareBound
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySquareGeometry
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRecoverySquareLevel
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRootComparison
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRootMatch
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRootPairs
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSingleLoopFlatValue
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSingleLoopObservable
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSquareGases
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSquareRemainder
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsStepGroupPairKP
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSummedEndpointValue
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSummedFlatRatio
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsTorusGasTail
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsVacuumPair
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsWeightedAmplitudes
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCovariantInsertion

/-!
# Inputs of the recovery of the step factor — [WL] `eq:recover-step`

The identity `eq:recover-step`, which gives the step factors of a single loop from the ratios of its
conditional words, is one of the defining identities of the construction
(`RGConstruction.IsWLConstruction.hasRunRecoveredStepFactorsAt`).  This file collects the
results from which it is to be derived, for the existence of the construction
(`Proof/RGExistence.lean`).

## Main statement

* `stepFactorRecoveryInputs` cites the groups of these results, by label.

## Implementation notes

The groups are among those of the inductive step `exists_isFullyDressedLoop_newLoop` and concern the
recovery and its sources; the group of its symmetries serves `cor:symmetries`(iii) and is left out.
They are cited one by one and not through `dressedLoopStepInputs_groups`, which also collects
results that rest on statements not yet proved.  The groups here do not: the ratio of consecutive
words from the summed families has the continuity of the density of the flat part at the trivial
field as a hypothesis (`TubeSetting.HasContinuousFlatSum`), which the densities of `thm:densities`
give (`ChainRunSetting.HasStepDensities.hasContinuousFlatSum`).

## References

* [WL] `def:step-factor`, `eq:recover-step`, `lem:coefficients`, `prop:torus-consistency`,
  `thm:flat-part`, `prop:r-flat-part`, `lem:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs of [WL] `eq:recover-step`, the recovery of the step factors (`def:step-factor`) from the
words of a single loop: the loops of the tests and their observables, the limits along squares and
dilations, the principal logarithms, the flat values (`lem:flat-values`), the flat part
(`thm:flat-part`, `prop:r-flat-part`), the coefficients (`lem:coefficients`) and the comparison of
the tori (`prop:torus-consistency`).  This theorem only records the groups of results; the
docstring of each group says what its results assume and what remains.  The identity itself for the
words of a run is not proved here. -/
theorem stepFactorRecoveryInputs : True := by
  -- [WL] `eq:recover-step`, the loops of the tests: the settings on the tori of the covers, the
  -- level and the geometry of the sampled squares, the refinements, and the observables of a single
  -- loop (`def:loop-ensemble`).
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_chain_tori
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_square_level
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_square_geometry
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_refinement
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_sample_observables
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_single_loop_observable
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_loop_lift_comparison
  -- [WL] `eq:recover-step`, the ratios of consecutive words and their limits along squares and
  -- dilations, with the allocation `eq:allocation` of a fixed square on the covers.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_flat_ratio
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_square_bound
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_square_remainder
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cover_allocation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_dilation
  -- [WL] `eq:recover-step`, the logarithms are principal at small coupling.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_logs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_recovery_smallness
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_weighted_amplitudes
  -- [WL] `lem:flat-values`, `eq:flat-value-ratio`: the flat terms at the reference data.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_single_loop_flat_value
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_field_background
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_production_near_one
  -- [WL] `eq:flat-value-ratio`, `thm:densities`: the word at a summed endpoint, and the continuity
  -- of the density of the flat part from the densities of the run.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_value
  -- [WL] `eq:step-factor`, `eq:flat-value-ratio`: the ratio of consecutive words.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_summed_flat_ratio
  -- [WL] `thm:flat-part`, `eq:density-comparison`: the sum of the densities over a closed path.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_part
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_match
  -- [WL] `lem:coefficients`(ii), `eq:network-diameter`: the coefficients of the step factor
  -- (`def:step-factor`), from the gases of the line and of the bent path.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_corner_match
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_bent_sites
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_diameter
  -- [WL] `prop:torus-consistency`(i), `eq:torus-comparison`: the weights on two tori.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_comparison
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_embedding_cost
  -- [WL] `prop:torus-consistency`(ii), `eq:torus-limit`: the limits along successive covers.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_square_gases
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_torus_gas_tail
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_paired_covers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_pairs
  -- [WL] `prop:torus-consistency`(iii), `eq:root-bound-pair`, `eq:vacuum-factor-pair`: the pairs.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_pairs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pair_root_bound
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_group_pair_kp
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_vacuum_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_marked_size_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_count_pair
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_pointwise
  -- [WL] `prop:r-flat-part`, `eq:operation-root`: the clusters with a group of the `𝐑`-operation.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_operation_root
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_covariant_insertion
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
