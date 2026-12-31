module

public import CoreLean.WilsonLoop.Proof.ArcGroupTensorMembers
public import CoreLean.WilsonLoop.Proof.AttachedCarry
public import CoreLean.WilsonLoop.Proof.BackgroundAveragesRun
public import CoreLean.WilsonLoop.Proof.BackgroundHistory
public import CoreLean.WilsonLoop.Proof.CarriedStepBounds
public import CoreLean.WilsonLoop.Proof.CarriedSup
public import CoreLean.WilsonLoop.Proof.ConstantConditions
import CoreLean.WilsonLoop.Proof.ConstituentWord
public import CoreLean.WilsonLoop.Proof.CouplingSums
public import CoreLean.WilsonLoop.Proof.CrossWrappingRun
public import CoreLean.WilsonLoop.Proof.CurvatureGauge
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.FramePolarisation
import CoreLean.WilsonLoop.Proof.HistoryBoundaryCost
import CoreLean.WilsonLoop.Proof.HistoryRegularCost
import CoreLean.WilsonLoop.Proof.HistoryCutoffAction
public import CoreLean.WilsonLoop.Proof.HistoryRunMajorants
public import CoreLean.WilsonLoop.Proof.HistoryRunMass
public import CoreLean.WilsonLoop.Proof.HistoryRunAgreement
public import CoreLean.WilsonLoop.Proof.HistoryRunExtension
public import CoreLean.WilsonLoop.Proof.HistoryStepLimit
public import CoreLean.WilsonLoop.Proof.HistoryTermMajorant
public import CoreLean.WilsonLoop.Proof.InductiveStepConditions
public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.InteriorGroups
public import CoreLean.WilsonLoop.Proof.LocalisationRun
public import CoreLean.WilsonLoop.Proof.MarkedSize
public import CoreLean.WilsonLoop.Proof.NewGroupTail
public import CoreLean.WilsonLoop.Proof.NewInsertionDeviation
public import CoreLean.WilsonLoop.Proof.RegionAttachment
public import CoreLean.WilsonLoop.Proof.RegionsOfTerm
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
public import CoreLean.WilsonLoop.Proof.StepLoopsSetting
public import CoreLean.WilsonLoop.Proof.TorusEmbedding
public import CoreLean.WilsonLoop.Proof.TorusLift
public import CoreLean.WilsonLoop.Proof.TorusTerms
import CoreLean.WilsonLoop.Proof.TwinBirthLabels

/-!
# The dressed loop at a new term — [WL] `thm:inductive-step`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): add new
`have _ := @…` lines here, in the group of their source label.
Cite new groups in `dressedLoopStepInputs_runs` at the end of the file.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-! ## Run histories -/

/-- Replay of the run prefixes for [WL] `lem:matched-decomposition`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_matched_decomposition : True := by
  have _ := @exists_replaysWith_historyDensity
  trivial

/-- For the formulation on Core runs, compare the families entering the step on the covers
by [WL] `lem:infinite-volume`(ii) once the construction choices agree. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_families_on_covers : True := by
  have _ := @HistoryRun.agree_and_freshAgree
  trivial

/-- Start at order zero, then recover each step from the preceding orders with its
operation and the same two coefficients of [WL] `eq:history-factor`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_history_prefixes : True := by
  have _ := @StepFrame.Run.isWLPrefix_zero
  have _ := @HistoryRun.IsWL.isWLPrefix
  have _ := @StepFrame.Run.IsWLPrefix.truncate
  have _ := @StepFrame.Run.IsWLPrefix.snoc
  have _ := @StepFrame.Run.snoc_truncate
  -- At each prefix, normalise the labelled terms of [WL] `thm:stopping-identity` once
  -- `eq:numerator-integral` identifies the integral of the dressed loop.
  have _ := @HistoryRun.IsWL.hasSum_weight_of_isFlow
  have _ := @HistoryRun.IsWL.numerator_div_tsum_mass_of_isFlow
  trivial

/-! ## Localisation and the marked word -/

/-- Inputs: the expansion of the words at the step (`lem:word-expansion`) and the factor which a
step and an operation carry. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_word_expansion : True := by
  have _ :=
    @HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong.{0, 0}
  trivial

/-- The locality of the field `B'(A)` of a fluctuation (`sec:localisation-expansion`): the
analytic numbers are chosen before the minimiser constants; with `O` fixed as in the choice of
the run, small `γ` puts the whole fluctuation domain inside both radii. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_localisation_radii : True := by
  have _ := fun {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
      [ConnectedSpace G.carrier] (Z : ZeroCouplingSetting G L)
      (C : PreCouplingConstants L) (O : OldTestsConstants) (κ₁ : ℝ) ↦
    let h := exists_stepLocalisationField Z.isLogRadius G.lieInput_of_compactSpace
      Z.twentyEight_le_L
    LocalisationNumbers.Holds.eventually_word_oldBackground_fibreStep_eq_sum.{0, 0}
      h.choose_spec C O Z.K κ₁
  trivial

/-- [WL] `sec:localisation-expansion`.
The locality of `B'(A)` itself: on the bonds within a union `Y` of cells of `T^{(n+1)}` it
reads the fluctuation and the reference field within `Y` only, which makes the variables `B'`
of the components of the expansion local. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_move_field_locality : True := by
  have _ := @HistoryTests.stepMoveField_apply_congr
  trivial

/-- [WL] `lem:tensor-size`, `lem:tensor-parity`, `lem:tensor-members` for the blocks of
`lem:word-expansion`. Count free places and restrict the field before estimating the marks. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_tensor_members : True := by
  have _ := @LocalisationField.moveTransportOver_zero.{0, 0}
  have _ := @IsArcFamily.card_groupPlace.{0, 0}
  have _ := @IsArcFamily.groupArcLength_le.{0, 0}
  have _ := @IsArcFamily.groupTensor_eq_localisationGroupTensor.{0, 0}
  trivial

/-- [WL] `lem:tensor-size` and `lem:tensor-parity`.
Take a smaller field radius for the closed field ball needed in the size estimate. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_tensor_radius : True := by
  have _ := @LocalisationField.isTensorRadius_of_lt.{0}
  have _ := @IsArcFamily.norm_groupTensor_le.{0, 0}
  have _ := @IsArcFamily.norm_groupTensor_parity.{0, 0, 0}
  trivial

/-- On the support of the marks the component discs have the radii of eq:member-radius. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_member_radius : True := by
  have _ := @mem_tensorDisc_iff.{0}
  have _ := @IsArcFamily.norm_groupTensor_le_prod_members.{0, 0}
  trivial

/-- [WL] `prop:marked-polymers`, `prop:marked-size` on ℓ₀.
Identify the two inner integrals for the same word, then bound its activity at
the background and at case (b) pairs using the preceding tensor estimates. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_marked_polymers : True := by
  have _ := @MarkedScales.markedExpansion.{0, 0}
  have _ := @Cubes.IsMarkedFamily.isInternallyMarked.{0}
  -- the word of an occurring polymer vertex, with its counts and internal marking
  have _ := @MarkedConstituent.IsMarked.exists_markedWord.{0}
  have _ := @StepGroup.touchesSites_of_mem_occurringVertices.{0}
  have _ := @MarkedWord.cover_support.{0, 0}
  have _ := @MarkedWord.norm_markedActivity_le.{0, 0, 0}
  have _ := @MarkedScales.singleAmplitude_le_amplitudeConst_mul_rho
  trivial

/-! ## Large-field regions -/

/-- The rate `κ ≥ 2⁹ (2 + 16 log 2)` of `lem:group-weight` (`app:conditions`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_group_weight_rate : True := by
  have _ := @WLConstantConditions.two_pow_nine_mul_le_κ
  have _ := @carriedLoop_succ
  trivial

/-- The marks of the run are taken in the collar of `2(⌊R_n/8⌋ + 1)` layers, which contains
[WL]'s collar of `2𝗊_n` layers (`lem:regions`(iii)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_width : True := by
  have _ := @stepRange_le_cubeRange
  trivial

/-- `lem:regions`(ii), (iii): the field which a step integrates, on the bonds of `Ω_{m+1}`, is far
from the large-field regions of the earlier steps and from the collars about them. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_separated_regions : True := by
  have _ := @Label.Separated.mem_compl_Ω_succ_of_dinf_le
  have _ := @Label.Separated.collar_subset_compl_Ω_succ
  trivial

/-- Interior groups on the term with a new region (`sec:new-region`). Compare the tensors,
activities and clusters (`lem:interior-constituents`), then use the same contraction on
the flat group and the union of the two evaluation spaces (`prop:interior-groups`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_interior_groups : True := by
  have _ := @IsArcFamily.groupTensor_moveTransport_eq_of_interior.{0, 0}
  have _ := @FluctuationGeometry.activity_pairSum_comapBonds_eq_of_interior.{0, 0, 0, 0, 0}
  have _ := @FluctuationGeometry.activity_pairSum_eq_of_interior.{0, 0, 0, 0}
  have _ := @TermConstituent.termFactor_congr.{0}
  have _ := @StepGroup.constituents_toFlat.{0}
  have _ := @StepGroup.toInsertionGroup_toFlat.{0}
  have _ := @StepGroup.isAtCollar_of_sub_ne_zero.{0}
  have _ := @StepGroup.isInterior_univ.{0}
  have _ := @StepGroup.IsInterior.siteNbhd_domain_subset.{0}
  have _ := @StepGroup.IsInterior.numericalFactor_smul_eq.{0, 0, 0}
  have _ := @StepGroup.tsum_interior_le.{0}
  have _ := @StepGroup.tsum_production_interior_le.{0, 0, 0}
  trivial

/-- [WL] `prop:region-attached`. Before the operation take Z = Ω_{n+1}ᶜ and spend a quarter
of the extent in the old supremum sum and the interior production sum of clause (ii). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_region_attachment : True := by
  have _ := @DressedLoopForm.IsDressed.tsum_attached_carried_le.{0}
  have _ := @StepGroup.tsum_attached_made_le.{0, 0, 0}
  trivial

/-! ## Insertions and production -/

/-- Clause (ii), first term: `eq:per-insertion` and `eq:tail-clause` at the step `n + 1` give the
weighted sum of the deviation species (`lem:tail-to-sum`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_deviation_tail : True := by
  have _ := @DressedLoopForm.IsDressed.tsum_deviationGroups_le.{0}
  -- `eq:new-tail` for the groups made at the step `n + 1`: the spare exponent of
  -- `cor:production-bound` pays the tail weight `W_t` (`prop:new-deviation`, "The tails").
  have _ := @StepGroup.tsum_weightedSize_le_mul_tailSum.{0}
  have _ := @StepGroup.tsum_weightedSize_le_tailSum_mul.{0}
  trivial

/-- `prop:carried-real`(ii): a carried group at a traversal `𝔫'` of the step `n + 1` has a
traversal `𝔫 ⊂ 𝔫'` of the step `n` with `t^{(n)}_𝔫(W) ≥ t^{(n+1)}_{𝔫'}(W)`, which carries the
tail clause from a step to the next. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_carried_reach : True := by
  have _ := @TermGroup.exists_stepReachIndex_le.{0}
  trivial

/-- Clause (ii): a regular group with one interval is of the deviation or of the wrapping species,
whose weighted sums give the first and the last term of `eq:insertion-bound`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_regular_species : True := by
  have _ := @DressedLoopForm.isDeviationSpecies_or_isWrappingSpecies.{0}
  trivial

/-- Clause (vii): `eq:sup-clause` bounds the insertions at the backgrounds of the term. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_background_supremum : True := by
  have _ := @DressedLoopForm.IsDressed.enorm_insertionAt_le_stepNorm.{0}
  trivial

/-- Clause (vii). The strong class records `eq:production-clause` and `eq:species-production`
at every step `j ≤ n`, with the same `θ(W)` fixed at production as in `prop:carried-sup`.
At step `n` the class of [WL] also bounds the sums with the size read at that step. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_species_production : True := by
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_made_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_cross_made_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_wrapping_made_le.{0}
  trivial

/-- `lem:space-inclusion`: the supremum over a larger set of pairs bounds `‖Y_W‖_{(k)}`, which
compares `‖Y_W‖_{(n+1)}` with `‖Y_W‖_{(j)}` (`lem:cross-wrapping`(ii)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_norm : True := by
  have _ := @DressedLoopForm.stepNorm_mono.{0}
  trivial

/-- `lem:cross-wrapping`(ii): `x ≥ 2` through `d_k ≥ a_k ≥ 1` in the units of the scale `k`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_loop_distance : True := by
  have _ := @Ensemble.one_le_loopDist
  trivial

/-- `lem:cross-wrapping`(i)–(iii). Spend the reserve of `cor:production-bound` at production.
Space inclusion transfers both species bounds with `e^{θ(W)}` intact to `eq:species-sums`
and to the sum over the cross groups of each generation. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cross_wrapping : True := by
  have _ := @mul_loopDist_le_dinf_loopPath
  have _ := @DressedLoopForm.crossProduction_le.{0}
  have _ := @DressedLoopForm.wrapProduction_le.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.productionSize_le_madeSize.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.tsum_madeWeight_le.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.hasWeightedSpeciesProduction.{0}
  have _ := @tsum_species_runBounds_le
  have _ := @tsum_crossGroups_runBounds_le
  trivial

/-- [WL] `lem:cross-wrapping`.
The old sum and the cross term at reduced size rates also admit the θ-free inputs. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_reduced_rates : True := by
  have _ := @FullDressedLoopForm.IsFullyDressed.hasSpeciesProduction.{0}
  have _ := @oldSum_runBounds_le
  have _ := @tsum_crossWeight_runBounds_le
  trivial

/-! ## The space of the step -/

/-- Clause (vii): the space of the step contains the sets `𝒮_{n+1}(U)` of `eq:space-of-step`
about the real configurations of the step, on which the estimates of Schwarz of
`prop:new-deviation` and `prop:one-carried` are made; `lem:space-inclusion`(i) puts
`𝒮_{n+1}(U)` in `𝒮_j(U)` (`sec:carried-complex`), with the radii compared through
`eq:tube-two-eight`, for the exponent `q₀ > 0` of stage 0 of `app:constants`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_space_inclusion : True := by
  have _ := @DressedLoopForm.IsDressed.enorm_insertion_le_stepNorm_of_mem_stepNbhd.{0}
  have _ := @stepNbhd_runBounds_subset
  have _ := @ConstructionExponents.IsStageZero.q₀_pos
  trivial

/-- For Schwarz in `prop:one-carried`, `lem:space-inclusion`(iii) gives the linear and
quadratic factors at j. Use degree three for the real current with K = ψ = 0. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_carried_radius : True := by
  have _ := @mem_stepNbhd_runBounds_mul
  have _ := @mem_stepNbhd_runBounds_mul_carriedRadiusConstant
  have _ := @runBounds_stepRadius_mul_inv_pow_le
  have _ := @carriedKappa_mul_inv_pow_le
  trivial

/-- `sec:carried-complex`: the sets `𝒮_n(U)` are gauge covariant, so are the pairs of the space
of the step about the real configurations (`lem:complexified-covariance` starts from it), and
`(b)`: the background with its current is a point of `𝒮_{n+1}(U_{n+1})` for `γ` small, on the
terms without large-field regions.  On the terms with large-field regions the background pair
lies in the space of the step by its definition (Core `prop:chain-membership`(i), [WL]
`sec:old-regions`), not in `𝒮_{n+1}(U_{n+1})`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_background_pairs : True := by
  have _ := @smul_stepNbhd
  have _ := @CoreTerm.smul_mem_stepNbhdPoints
  have _ := @ChainRunSetting.exists_ofCurrent_mem_stepNbhd
  have _ := @CoreTerm.ofCurrent_mem_stepNbhdPoints
  trivial

/-- The bounds of the dressed loops of `F_{n+1} T ϱ^h_n`, before the operation of the step `n + 1`
(`eq:cross-bound`, `prop:r-flat-part`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_bounds_before_operation : True := by
  have _ := @runBoundsBeforeOperation
  trivial

/-! ## Backgrounds and the strong class -/

/-- The strong class of the old forms (`D.isEnsembleFullyDressedAt_oldForm`): on the term without
large-field regions the real configurations of the steps `j ≤ n` contain the reference data
and the backgrounds of the support, about which the Schwarz estimates of `prop:new-deviation`
and `prop:one-carried` are made; the insertions and the subtracted numbers of the groups are
bounded by their sizes at the production on the domains `𝒟_W` (`prop:carried-sup`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_old_forms : True := by
  have _ := @FullDressedLoopForm.IsFullyDressed.one_mem_realConf.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.mem_realConf_of_integrand_ne_zero.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.enorm_insertion_le_madeSize.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.enorm_subtracted_le_madeSize.{0}
  trivial

/-- For the Schwarz estimate of `prop:new-deviation`, put the background on the cube of
the new group in a gauge bounded by its local curvature (`lem:background-gauge`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_background_gauge : True := by
  have _ := @exists_gauge_background_norm_le
  -- the Schwarz estimate on the disc `|z| x < c_an ᾱ` and `eq:local-field-size`, to be applied
  -- to the gauged insertion `f(z) = Y^d_𝒢(e^{i z ξ A}, z R(u) J)` (`eq:new-per-insertion`)
  have _ := @InsertionGroup.norm_le_mul_insertionDeviation.{0, 0}
  trivial

/-- [WL] `lem:background-averages`, first half: the background of the term without large-field
regions is the background of every earlier order for its averages, which satisfy the
hypotheses of Core `lem:old-tests` there for small `γ`.  With the descent of the tests it
places the averages among the fields at which the clauses of the old forms are read
(`prop:new-deviation`, `prop:carried-real`(i), `prop:one-carried`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_background_averages : True := by
  have _ := @ChainRunSetting.TermField.plaqDev_backgroundField_le
  have _ := @ChainRunSetting.TermField.plaqDev_averages_le_flatAverageConst
  have _ := @ChainRunSetting.TermField.isRegularData_averages
  have _ := @ChainRunSetting.TermField.isMinimal_restrict_backgroundField
  have _ := @ChainRunSetting.TermField.backgroundField_averages_eq
  have _ := @PreCouplingConstants.eventually_flatData_le
  trivial

/-- [WL] `def:groups-of-step`.
The groups made at the step `n + 1` are at the places of that step (`IsMadeAtStep` at the new
order is `IsMadeAt`); a group of an ordinary step has its geometric size (`u_⋆ = 1`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_new_groups : True := by
  have _ := @TermGroup.isMadeAtStep_iff_isMadeAt.{0}
  have _ := @InsertionGroup.toTaggedGroup.{0, 0}
  have _ := @InsertionGroup.geomSize_toTaggedGroup.{0, 0}
  trivial

/-! ## The run and its coefficients -/

/-- [WL] `thm:inductive-step`.
The terms of the run have no outer variables, so that the real points of a term
are its backgrounds with the outer variables `0`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_outer_variables : True := by
  have _ := @RunData.outerVariables_run_eq_zero
  trivial

/-- For the coupling of the underlying density step, identify the first family's real
moment in the chart of the frame ([WL] `lem:infinite-volume`(iii)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_polarisation : True := by
  have _ := @DensityConstants.im_familyCoeff_realPart
  have _ := @TorusStep.im_familyCoeff_E
  have _ := @StepFrame.HasStepWith.exists_isCoefficient_first
  have _ := @StepFrame.IsCoefficient.exists_isPolarisationCoeff
  have _ := @StepWorld.familyCoeff_eq_ofReal_natCast_mul_re_polBeta
  trivial

/-- The limit on covers supplies the history coefficient of this density step
on the original torus as well ([WL] `lem:infinite-volume`(i)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_history_coefficient : True := by
  have _ := @ParameterConstants.TubeSetting.matchesStepMoment_ofFrame
  have _ := @ZeroCouplingSetting.exists_isCoefficient_historyStepBeta
  trivial

/-- The new loop is the factor which the step and the operation carry from the old loop
(`eq:carried-step`, `carriedLoop_succ`); for the ensemble at the step `n + 1` this is
`isEnsembleDressedAt_succ_iff` (`IsEnsembleDressedNext`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_carried_loop : True := by
  have _ := @isEnsembleDressedAt_succ_iff
  trivial

/-! ## Comparison on covers -/

/-- Clause (vi) of `def:dressed-loop` at the step `n + 1` (`prop:torus-consistency`(iii)).
Periodic pullback gives valid cutoffs and pulls back the coupling. It remains to show
that the density's term ℓ♯ uses these cutoffs and to identify the families made by the run.
Compare the regular and 𝐑-terms through any common shift (`lem:action-two-tori`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_torus_consistency : True := by
  have _ := @RetainedVariational.injOn_criticalRegularPeriodReduction
  have _ := @Label.lift_top
  have _ := @Label.mem_lift_relic_iff
  have _ := @Label.AreCutoffs.lift
  have _ := @invCouplingSq_comp
  trivial

/-- [WL] `prop:torus-consistency`.
Install the cutoffs while keeping the other data of the action on the cover. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_lifted_cutoffs : True := by
  have _ := @TermAction.liftCutoffs.{0, 0}
  have _ := @TermAction.liftCutoffs_cutoff_apply.{0, 0}
  have _ := @TermAction.liftCutoffs_R.{0, 0}
  have _ := @TermAction.liftCutoffs_collected.{0, 0}
  have _ := @TermAction.liftCutoffs_B.{0, 0}
  have _ := @TermAction.liftCutoffs_const.{0, 0}
  have _ := @TermAction.liftCutoffs_relic.{0, 0}
  have _ := @TermAction.areCutoffs_lift.{0, 0}
  have _ := @TermAction.invCouplingSq_lift.{0, 0}
  have _ := @CubeSystem.Embeds.exists_localShift_onTorus
  have _ := @StepFrame.FamiliesAgree.exists_termsAgreeOn
  trivial

/-- For the comparison of ℓ₀ on both tori, follow its trivial marks through the step
and the operation (Core `lem:numbers-form`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_trivial_marks : True := by
  have _ := @historyMarks_succ
  have _ := @RunData.hasTrivialTopTerm_run
  trivial

/-- [WL] `prop:torus-consistency`.
Clusters of `Ψ⁰_∘(M)` that fail to embed have diameter at least `ι_{T,k}/8`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_torus_margin : True := by
  have _ := @TubeSetting.torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds
  have _ := @TubeSetting.embeds_singleton
  trivial

/-! ## Induction and history estimates -/

/-- The conditions of the step (`eq:expansion-condition`, `eq:count-conditions`), for
large `κ₁` and then small `γ`; their first two count conditions are the hypotheses of
`prop:rooted-sums`(ii) (`IsDressed.tsum_memberWeight_cubeSet_le`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_conditions : True := by
  have _ := @eventually_stepConditions
  have _ := @CountConditions.ν_le
  have _ := @CountConditions.le_L
  trivial

/-- The flat term ℓ₀ of [WL] `sec:reference-gas` at the successor order. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flat_term : True := by
  have _ := @ChainRunSetting.exists_noLargeFields_density_succ
  trivial

/-- [WL] `prop:old-regions`(ii). The step has a new term without large-field regions,
and on it a new form is its own flat witness. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flat_witness : True := by
  have _ := @ChainRunSetting.InductiveStepData.exists_noLargeFields
  have _ := @ChainRunSetting.InductiveStepData.HasNewFlatRegularPart.of_noLargeFields
  trivial

/-- Core `eq:countable` supplies the boundary estimate on the whole stopping label
for [WL] `eq:term-majorant`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_term_majorant : True := by
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_regular_action
  -- Its regular premise: the first family with the actual cut-off functions, the part of
  -- `φ_j` outside `(Λ_j^{∼-1})^∼` paid by the layer `j` ([WL] `prop:large-field-weight`).
  have _ := @DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_isNested.{0}
  -- Without the collar part when the term's `φ_j` vanish outside `(Λ_j^{∼-1})^∼`.
  have _ := @DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_isRegionCutoff.{0}
  -- Integrate the component bounds for the large-field terms of the run (`eq:term-majorant`).
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_estimates
  have _ := @StepFrame.Run.hasTermMajorants_of_hasPointwiseMajorant
  -- The regular premise of `hasPointwiseMajorant_of_regular_action`: the three clauses of
  -- Core `eq:theorem-two` summed over the scales against the numbers `𝖤(X)`.
  have _ := @CoreTerm.re_regularPart_add_re_rPart_le_sum_cellCost
  have _ := @CoreTerm.re_regularPart_add_re_rPart_le_sum_cellCost_of_scales
  trivial

/-- [WL] `eq:history-payment` for the continued histories of the post-operation terms. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_history_payment : True := by
  have _ := @StepFrame.Run.tsum_prod_weightedFactor_le_one
  -- [WL] `prop:large-field-weight` on the selected run, retaining the volume of
  -- second-class components in the sum over indices.
  have _ := @HistoryRun.IsWL.hasHistoryMajorants_of_isSummedSystem
  trivial

/-- Supplement `prop:attached` (ii), (iv) for [WL] `prop:old-regions`. Use the coupling
sums for the losses, then sum the fibres from `eq:composite-mass` at a fixed family
and charge each new atom its inflation once in the ordinary iteration. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_attached_carry : True := by
  have _ := @exists_cross_carry_rate_ge
  have _ := @exists_carry_prod_le
  have _ := @fixed_family_le.{0, 0, 0}
  have _ := @attached_slot_factor_le
  have _ := @cross_carry_le.{0}
  have _ := @carry_bound
  trivial

/-- [WL] `prop:carried-sup`: use production with θ at the earlier steps, the real
backgrounds at this step, then add the newly made groups for `eq:sup-clause`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_carried_supremum : True := by
  have _ := @FullDressedLoopForm.tsum_excess_le.{0}
  have _ := @DressedLoopForm.tsum_supMultiplier_le_of_perInsertion.{0}
  have _ := @FullDressedLoopForm.tsum_carried_sup_le.{0}
  have _ := @FullDressedLoopForm.tsum_sup_clause_le.{0}
  trivial

/-- The averages `V*_i = M^i(U_{n+1})` of the background of the flat term are fields of the flat
terms of the orders `i ≤ n`, at which the clauses of the old forms are read
(`lem:background-averages`, for small `γ`): the test functions are one there, `U_{n+1}` is the
background of the averages, the fine plaquettes obey the sharp bound, and a flat term has a
field over them, with a history along its formation, at which its integrand does not vanish. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flat_history : True := by
  have _ := @PreCouplingConstants.eventually_hasBackgroundAverages
  have _ := @Label.Formation.exists_isFlat
  have _ := @Label.NoLargeFields.backgroundField_eq
  have _ := @HistoryTests.IsFlatBackground.mono
  have _ := @HistoryTests.IsFlatBackground.labelTest_eq_one
  have _ := @HistoryTests.IsFlatBackground.plaqDev_le
  have _ := @HistoryTests.IsFlatBackground.hasHistory
  have _ := @ChainRunSetting.exists_integrand_ne_zero_of_isFlatBackground
  trivial

/-! ## Inputs to the inductive step -/

/-- Run histories, fields and bounds for [WL] `thm:inductive-step`. -/
theorem dressedLoopStepInputs_runs : True := by
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_matched_decomposition
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_families_on_covers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_history_prefixes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_word_expansion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_localisation_radii
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_move_field_locality
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_tensor_members
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_tensor_radius
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_member_radius
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_marked_polymers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_weight_rate
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_width
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_separated_regions
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_interior_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_region_attachment
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_deviation_tail
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_reach
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_regular_species
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_supremum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_species_production
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_norm
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_loop_distance
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cross_wrapping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_reduced_rates
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_space_inclusion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_radius
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_pairs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_bounds_before_operation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_old_forms
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_gauge
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_averages
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_new_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_outer_variables
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_polarisation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_history_coefficient
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_loop
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_torus_consistency
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_lifted_cutoffs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_trivial_marks
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_torus_margin
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_conditions
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_term
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_witness
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_term_majorant
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_history_payment
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_attached_carry
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_supremum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_history
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
