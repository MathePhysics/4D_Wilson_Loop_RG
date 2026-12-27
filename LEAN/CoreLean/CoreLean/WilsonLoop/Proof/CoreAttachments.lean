module

public import CoreLean.WilsonLoop.Proof.RGInductionImports

/-!
# Results on the Core which wait for the step that uses them

`CoreLean.WilsonLoop.coreAttachments` cites proved results on the terms of the densities, the
`𝐑`-operation, the components and the chain of configurations (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`), for which the step of the proof that uses them is not
stated yet.  Two of the three statements from which
`CoreLean.WilsonLoop.exists_isWLConstruction_stoppingTermEstimates_of_window` is proved cite this
theorem, so that the dependency graph shows them below these: the existence of the construction
with its densities, `CoreLean.WilsonLoop.exists_isWLConstruction_hasDensities_of_window`
(`Proof/RGExistence.lean`), and the estimates at the stopping step,
`CoreLean.WilsonLoop.exists_eventually_hasStoppingTermEstimates_of_hasDensities`
(`Proof/RGInduction.lean`).

A result leaves the list when a cited result or a stated step uses it.  The theorem itself says
nothing.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **Bookkeeping**: the proof cites the results built for the RG induction which no stated step
uses yet.  See the module docstring. -/
theorem coreAttachments : True := by
  -- iterating the step needs the terms of `𝐑 F T ϱ` carried by their history sets (`StepTermHyp`),
  -- from those of `T ϱ` and the tests of `lem:box-tests` which the step leaves in them
  have _ := @RunData.hasHistorySupport_term_next
  -- the terms of `𝐑` are terms of a density (Core `def:density`(iv), `thm:r-operation`(i)): their
  -- data have a history on the history set, in which almost every field lies at which the test
  -- function does not vanish; for the first the state has to be local component by component
  have _ := @DensityTerm.ComponentForm.ROperationData.IsConstruction.hasHistories_rCoreTerm
  have _ := @DensityTerm.ComponentForm.ROperationData.IsConstruction.ae_history_rCoreTerm
  have _ := @ParameterConstants.TubeSetting.componentLocal_historyForm
  -- they have the complex measures of the parts which keep the old fields (`eq:r-term`)
  have _ := @DensityTerm.ComponentForm.ROperationData.IsConstruction.complexMeasure_rCoreTerm
  have _ := @Density.historyFactor_term_step
  have _ := @ParameterConstants.TubeSetting.complexIntegral_numeratorDensity_succ.{0}
  have _ := @ParameterConstants.TubeSetting.complexIntegral_numeratorDensity
  have _ := @CoreTerm.StepTermHyp.complexIntegral_mulIntegrand_eq_sum
  -- def:construction characterised by its defining identities (`RGConstruction.IsWLConstruction`):
  -- the construction is to be exhibited through `FlowData.isWLConstruction_rgConstructionOfSteps`,
  -- and the proofs of the estimates use the identities: the coupling flow, the flow from the bare
  -- coupling, the recovery.
  have _ := @FlowData.isWLConstruction_rgConstructionOfSteps
  have _ := @RGConstruction.IsWLConstruction.couplingFlow
  have _ := @RGConstruction.IsWLConstruction.exists_eq_rgConstruction
  have _ := @RGConstruction.IsWLConstruction.invSq_zero_mem_flowSolutions
  have _ := @RGConstruction.IsWLConstruction.stepFactor_eq_of_runningCoupling_eq
  have _ := @RGConstruction.IsWLConstruction.stepFactor_eq_of_constants_eq_of_runningCoupling_eq
  have _ := @RGConstruction.IsWLConstruction.runningCoupling_eq_of_runningCoupling_zero_eq
  -- the run data of the construction and the bounds of its families (fields of the predicate,
  -- which the graph tools do not follow)
  have _ := @ParameterConstants.RunFamily.IsWLRun.r_eq
  have _ := @ParameterConstants.RunFamily.HasTermBounds.Ec_eq
  -- the bounds of the second family are at most `E₀` (Core `thm:collected-step`), by the condition
  -- `E^c_0 γ^{κ₀ - 4} ≤ E₀` on `γ` (Core `eq:collected-constant`)
  have _ := @RGConstruction.IsWLConstruction.Ec_le_E₀
  -- the construction forces the layer condition on the setting, so the statement is over the
  -- settings of `wlRegime` (which exist), not of `regime`, where it fails frequently
  have _ := @RGConstruction.IsWLConstruction.layerCondition
  have _ := @ZeroCouplingSetting.eventually_layerCondition
  have _ := @ZeroCouplingSetting.wlRegime_neBot
  have _ := @ZeroCouplingSetting.frequently_not_layerCondition_regime
  -- the layer condition is the one the constants of the densities need of a setting
  have _ := @ZeroCouplingSetting.LayerCondition.exists_eMc
  -- the step factors are the recovered ones on every loop of the ensembles of thm:main: these
  -- loops are loops of the chain (def:stopping-index, lem:tube-cubes(ii))
  have _ := @RGConstruction.IsWLConstruction.isChainLoopAt
  -- the coefficient `β^c` of the second family (ledger #2114): [WL] `eq:beta-definition` defines it
  -- as the limit of `β(𝐄^{(k+1)}_{c,m})` (`RegularFamily.torusMoment`) of the second family of the
  -- step (`CubeSystem.secondFamily`, Core `eq:collected-step`), whose collected part is the
  -- collected family of the `𝐑`-terms (`RTermFamily.collect`, `eq:collected-terms`) and has the
  -- coefficient of their sum over the domains (`lem:collected-terms`(iii)); the bound of
  -- `IsCollectedCoeff` is `norm_torusMoment_le` (the proof of `prop:coefficients`(i)), with the
  -- decay of the kernel of the second family which the constants `C₉`, `δ₄` of the terms give
  -- once they are those of Core `prop:polarisation`(i) (`TermConstants.HasPolarisationDecay`)
  have _ := @CubeSystem.secondFamily
  have _ := @RTermFamily.collect
  have _ := @CubeSystem.torusMoment_secondFamily.{0}
  have _ := @RTermFamily.torusMoment_collect.{0}
  have _ := @RegularFamily.norm_torusMoment_le.{0}
  have _ := @TermConstants.HasPolarisationDecay.hasKernelDecay.{0}
  have _ := @TermConstants.HasPolarisationDecay.norm_torusMoment_le.{0}
  have _ := @RegularFamily.minimalCoeff_eq_torusMoment_torusBackground
  -- the sets `𝔓` at which those constants are asked are formed from the pairs of the
  -- constructions of Core `def:evaluation-pairs`, which satisfy its explicit conditions (E1)–(E4)
  -- and so lie in the spaces of several scales, invariantly under the gauge transformations
  have _ := @IsLayerPairRep.mem_layerPairSpace_of_plusBounds
  have _ := @IsLayerPairRep.plusBounds_of_scaledBounds
  have _ := @IsLayerPairRep.gauge
  -- the pairs of the constructions: the moved pairs of `eq:moved-pair` with the numbers of
  -- `eq:shift-domain` (iii), the free-field pairs (iv), and the minimisers (i), which are gauge
  -- transforms of moved pairs over the base
  have _ := @PairOn.IsMovedPair
  have _ := @PairOn.IsMoveBy
  have _ := @IsShiftOfSize.of_scale_le
  have _ := @PairOn.IsFreeFieldPair
  have _ := @IsFieldOfSize.add
  -- the remainder of the current of a moved pair is bounded by upstream's `current_remainder`,
  -- whose moved pairs are ours
  have _ := @norm_currentRemainder_le
  have _ := @RetainedSmallField.movedSecond_eq
  -- the moved pairs of the pairs of the spaces lie in the spaces (`prop:space-stability`(i))
  have _ := @IsPairSpaceRep.exists_move
  -- and the moved pairs of the pairs of the spaces with half the constants lie in the spaces
  -- (`prop:space-stability`(ii))
  have _ := @exists_spaceStability_ii
  -- the sets `𝔈°_m(X̂; ρ̄)` of the pairs of the constructions with fixed radii (the sets before
  -- Core `prop:deep-membership`), at which `𝔓_m` and `𝒜_m` of `def:derived-terms` are formed: they
  -- lie in the spaces of several scales, grow with the radii, restrict to the finer scales
  -- (`prop:deep-membership`), and their moved pairs are moves to which `prop:space-stability`(ii)
  -- applies
  have _ := @evaluationPairs_subset_layerPairSpace
  have _ := @IsEvaluationPair.mono
  have _ := @IsEvaluationPair.exists_restrict
  -- the Core forms these sets along holomorphic families on connected domains meeting the real
  -- points (`def:evaluation-pairs`, "Continuation along a formation"): the pairs of the families
  -- lie in the pointwise sets, the families are holomorphic and real at real parameters, survive
  -- the substitutions of the parameters, and agree when they agree at the real parameters
  have _ := @evaluationFamilyPairs_subset_evaluationPairs
  have _ := @scaledEvaluationFamilyPairs_subset_scaledEvaluationPairs
  have _ := @IsEvaluationFamily.isFormationFamily.{0}
  have _ := @IsEvaluationFamily.comp.{0, 0}
  have _ := @IsFormationFamily.eqOn.{0, 0, 0}
  -- the restriction of a family of these pairs to a finer scale is a family of such pairs
  -- (`prop:deep-membership` for families)
  have _ := @IsEvaluationFamily.exists_restrict.{0}
  have _ := @exists_mem_scaledEvaluationFamilyPairs_restrict
  -- the Core forms these sets on the localisation domains `𝐃_j` (`def:localisation`(iv)), the
  -- family `C.domainSites` of the parameter `D`; a domain of `𝐃_m` is a domain of `𝐃_j` for
  -- `j ≤ m`, and a domain of `𝐃_j` lies in a domain of `𝐃_m`, so the restrictions to the domains
  -- of a finer scale stay in the sets (the `𝔈°` analogue of the geometric step of [WL]
  -- lem:space-inclusion(ii))
  have _ := @CubeSystem.domainSites
  have _ := @CubeSystem.antitone_domainSites
  have _ := @CubeSystem.mem_domainSites_iff_isLocDomain
  have _ := @exists_mem_scaledEvaluationFamilyPairs_self_of_lt
  have _ := @exists_mem_scaledEvaluationFamilyPairs_restrict_of_isUnion
  -- the full sets `𝔈_j(X; ρ)`, `𝔈_j(X; θρ)` of def:evaluation-pairs (the five kinds, with the
  -- field of the move of eq:anchor-move and the current of the base of lem:base-current), over the
  -- classes of the minimisers, the chain configurations and the twists; the restriction to a
  -- domain of a finer scale is a moved pair (the remark after prop:membership-step), whence the
  -- geometric step of [WL] lem:space-inclusion(ii) for the space of a step; the roots of the
  -- third form of the sets `𝔈°` are the restrictions of their pairs
  have _ := @IsConstructionPair
  have _ := @scaledConstructionPairs
  have _ := @IsConstructionPair.moveField_eq_zero
  have _ := @IsConstructionPair.restrict_of_le
  have _ := @restrict_mem_scaledConstructionPairs_of_isUnion
  -- the restrictions by the step with the zero field have the explicit conditions with the radii
  -- `θρ` (`prop:membership-step`), the labels are separated, and our pairs and moves are upstream's
  -- `PairData` and fields of a move; the open input is (E2), the gauges on the cubes of the
  -- restriction (`lem:layer-gauges`)
  have _ := @restrict_mem_scaledConstructionPairs_of_isUnion_of_stepRadii
  have _ := @Label.isStepSeparated
  have _ := @PairOn.isExplicit_toPairData_iff
  have _ := @PairOn.isSeparated_toPairData_iff
  have _ := @PairOn.IsMoveBy.isMoveField
  -- every pair of the sets 𝔈_j(X; ρ), 𝔈_j(X; θρ) agrees on X with an evaluation pair of
  -- upstream's (`EvalPair`, the input of lem:step-pairs(i)), over the roots of the kinds other
  -- than (iii); open: the invariance of upstream's conditions under the G-transforms
  have _ := @exists_evalPair_of_mem_constructionPairs
  have _ := @exists_evalPair_of_mem_scaledConstructionPairs
  have _ := @EvaluationRoots.withConstructionPairs
  have _ := @PairOn.IsMoveBy.isHalfRepMove
  -- the roots of the sets `𝔈°`: the first representatives of the minimisers over the trivial gauge
  -- field of upstream's charts (`ZoneChart`), with the weighted supremum of `eq:weighted-data`,
  -- which restrict to roots on the subsets at the lower scales
  have _ := @EvaluationRoots.ofZone
  have _ := @zoneRoots_restrict
  -- the roots of the first form satisfy the explicit conditions (E1)–(E4) of
  -- def:evaluation-pairs and are pairs of `𝔈°`, for data small against the radii
  have _ := @isEvaluationPair_ofZone_zoneE
  -- lem:space-pairs: a root of the first form which is a representative of `𝔘^c_m(X̂; α₀, α₁)`
  -- with the real part `1` is a pair of `𝔈°_m(X̂; θρ̄)`; the pairs of `W^Z_m(B'')` near `X̂` on the
  -- polydisc of prop:near-derivatives(iv) are roots of the first form under
  -- eq:space-pairs-weighted, and they form a holomorphic family
  have _ := @ofCurrent_zoneE_mem_scaledEvaluationPairs
  have _ := @ofCurrent_zoneE_mem_scaledEvaluationPairs_of_near
  have _ := @isHolomorphic_map_ofCurrent_zoneE
  have _ := @weightedSup_le.{0}
  have _ := @PairOn.move_ofCurrent_J
  have _ := @RetainedVariational.IsBackgroundFieldOn.ofCurrent_J
  have _ := @ofCurrent_zoneE_J
  -- the large-field factors of Core §14.6, from which `lem:step-component-factor` and
  -- `prop:large-field-factors` bound the factors of the components after a step: the factor of a
  -- large fluctuation (`lem:fluctuation-factor`), the action of a failed plaquette test
  -- (`lem:plaquette-test-action`, from `lem:coarse-plaquette-action`), two fields with the same
  -- average on a coarse bond (`lem:block-bond-comparison`, for `lem:deviation-test-action`), the
  -- step "the field of the layer `n` and the gauge fixing" of `lem:step-component-factor`, from
  -- both parts of `lem:gauge-fixing-weight`, with a radius `r_σ` of the Haar density, and the
  -- upper bound of `z(g, ε)` of `lem:gauge-fixing-weight`(i)
  have _ := @GaugeGroup.LieSpace.integral_prod_indicator_mul_exp_neg_le.{0}
  have _ := @HistoryTests.MinimiserSetting.plaquetteTestAction
  have _ := @exists_norm_mul_inv_sub_one_le_of_stepAverage_eq
  have _ := @TransportRule.lintegral_gaugeFixingWeight_mul_axialCutoff_le
  have _ := @exists_isHaarDensityRadius
  have _ := @gaugeNormalisation_le
  -- the action and the weight of the gauge fixing at a failed deviation test
  -- (`lem:deviation-test-action`), with the constant `a_𝖰` (`eq:deviation-a-star`) and the radius
  -- `r_𝖰` (`eq:deviation-radius`), for the numbers `Q` whose rate `Q.δ₂` is at most that of
  -- `thm:background-field`(iv)
  have _ := @HistoryTests.exists_mul_sq_le_regionAction_add_gaugeFixingFunction
  have _ := @DomainSeq.exists_d1_le_of_mem_deviationNbhd
  have _ := @exists_pos_deviationActionConstants
  -- the action along the stages of the operation `𝐑` (`lem:stage-action`), at the data of the
  -- stages: the input of `lem:stage-test-action` and `prop:operation-failures`
  have _ := @Label.IsSmallOld.action_le_of_stageData
  -- the factor `e^{-a_Z}` of a component (`def:component-factor`), which the backgrounds of the
  -- later labels do not undercut (`lem:component-factor-monotone`(i)) and which a step does not
  -- increase (`lem:component-factor-monotone`(ii)); the configuration `c^{(0)}_X` of a small and
  -- old component is one of those over which `a_Z` is the infimum
  -- (`lem:component-factor-monotone`(iii))
  have _ := @Label.componentFactorExponent_le_of_separated
  have _ := @Label.sum_componentFactorExponent_add_le_step
  have _ := @HasSupportMovedMinimiser.exists_realLabelConfig_mem_componentConfigs
  -- the numbers `Ĉ` and `𝔗_n(Z)` of `def:component-factor`, including the bound by the real
  -- supremum, independence of the splitting and the bound after integrating the outer field
  have _ := @BoundaryFamily.IsRelicTerm.relicReadSup_le.{0}
  have _ := @DensityTerm.ComponentForm.le_relicSup
  have _ := @CoreTerm.IsDensityTerm.exists_relicFactor_le
  have _ := @DensityTerm.ComponentForm.componentExponent_eq
  have _ := @DensityTerm.ComponentForm.isComponentWeight_one
  have _ := @DensityTerm.ComponentForm.componentFactor_ofNotRelic
  have _ := @DensityTerm.ComponentForm.OuterSplitting.componentFactor_eq
  have _ := @DensityTerm.ComponentForm.OuterSplitting.lintegral_iSup_le_componentFactor
  have _ := @DensityTerm.ComponentForm.OuterSplitting.componentFactor_le
  have _ := @DensityTerm.ComponentForm.OuterSplitting.componentFactor_pos
  have _ := @DensityTerm.ComponentForm.OuterSplitting.componentFactor_pos_of_outerBonds_eq_empty
  have _ := @DensityTerm.ComponentForm.factorIntegrand_ne_zero
  -- a term which keeps the relic terms of an older one does not increase `Ĉ`
  -- (for the second display of `lem:old-region-factor`)
  have _ := @DensityTerm.ComponentForm.KeepsRelicTerms.refl
  have _ := @DensityTerm.ComponentForm.KeepsRelicTerms.relicSup_le
  -- lem:treated-coupling: the coupling function of a term in a treated component
  have _ := @Label.invCouplingSq_le_oldCouplingBound
  have _ := @Label.IsSmallOld.sum_card_oldLayerPoints_mul_le
  have _ := @Label.IsSmallOld.abs_invCouplingSq_sub_le
  -- lem:old-region-configuration: the configurations of a term in the old region
  -- (eq:old-region-field), and the action there (eq:old-region-action)
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_oldRegionAction
  -- the last sentence of the lemma: the configurations `c^{(m)}_X` of `def:label-data`
  have _ := @HasSupportMovedMinimiser.exists_isOldRegionConfig_realLabelConfig
  have _ := @HasSupportMovedMinimiser.exists_oldRegionAction_realLabelConfig
  -- lem:old-region-factor, the first display: the action of the old region is bounded below by the
  -- number `a_Z` of its component, for admissible systems with small couplings
  have _ := @HasSupportMovedMinimiser.exists_componentFactorExponent_le_of_isAdmissible
  -- numbers of lem:old-tests and prop:comparison at the rate of thm:background-field, for all
  -- numbers of thm:minimiser at once (the Core's single rate δ₂; for lem:join-plaquettes).  The
  -- construction meets the Core's single rate as an inequality: it chooses a rate `δ₂` after the
  -- numbers `K` of `thm:minimiser`, and the numbers `Q` of a step with `Q.O.δ₂ ≤ δ₂`
  -- (`ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le`); `lem:two-minimisers`
  -- (`MinimiserConstants.eventually_exists_twoMinimisersComparison`) and `lem:old-tests` use the
  -- rate monotonically, so a smaller rate of the step is no gap.
  have _ := @exists_isTorusBackgroundField_exists_isOldTestsConstants
  have _ := @ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le
  -- the terms which a treated component leaves behind are holomorphic functions of the pair
  -- (`prop:r-local-terms`(ii), and with it the analyticity of the new terms in `thm:r-operation`):
  -- the logarithm of the denominator of a box extends to the averages of the pairs
  -- (`prop:box-denominator`, the last clause)
  have _ := @box_denominator_extension
  -- (β) the exponentiation of an operation over its seeds (Core `prop:seed-exponentiation`): unions
  -- of connected pieces (`lem:piece-union`) and the sums over the connected sets of pieces which
  -- contain a given one (`lem:piece-sum`)
  have _ := @CubeGrid.linSize_union_le
  have _ := @Cubes.connected_pieceGraph_induce.{0}
  have _ := @CubeGrid.linSize_biUnion_le.{0}
  have _ := @Cubes.sum_connected_pieces_le.{0}
  -- the sum over the admissible families of seeds is the polymer sum of the activities
  -- (`prop:seed-exponentiation`(i))
  have _ := @Cubes.SeedSystem.IsLocalData.partitionFunction_eq_polymerSum.{0, 0}
  -- the bound of the activities, the logarithm of the sum over the seeds and its holomorphic
  -- dependence on parameters (`prop:seed-exponentiation`(ii)-(iv))
  have _ := @CubeGrid.seed_exponentiation.{0, 0}
  have _ := @CubeGrid.seed_exponentiation_holomorphic.{0, 0, 0}
  -- the terms of the lower scales read on domains of the scale `n` (`lem:lower-scale-domains`, with
  -- the sum `eq:lower-scale-sum`)
  have _ := @CubeSystem.scaleDomain_mem_domains
  have _ := @CubeSystem.unionSites_enlargeIter_three_subset_scaleDomain
  have _ := @CubeSystem.exists_dinf_le_of_mem_scaleDomain
  have _ := @CubeSystem.scaleRatio_inv_pow_mul_le
  have _ := @CubeSystem.sum_sum_exp_neg_linSize_scaleDomain_le
  -- the numbers of the cubes and of the components about a component (`lem:component-geometry`)
  have _ := @CubeGrid.card_refine_enlargeIter_le
  have _ := @CubeGrid.side_div_side_le_linSize_of_notMem_enlargeIter
  have _ := @CubeGrid.card_isSmall_mem_enlargeIter_le
  have _ := @CubeGrid.card_isBox_isSmall_mem_enlargeIter_le
  -- prop:step-locality: the region and the weight of a step component by component
  -- (lem:region-components, lem:step-weight-components), the gluing of the labels of a step
  -- (lem:step-gluing), the widths of the densities, and the constant of a step as a sum over the
  -- cubes (lem:step-constant-locality)
  have _ := @CubeSystem.cascadeRegion_eq_iff_touchComponents
  have _ := @CubeSystem.pieceRegion_eq_iff_of_agree
  -- the indicator of the region as a product over the components (lem:region-components)
  have _ := @CubeSystem.regionIndicator_eq_mul_prod_touchComponents
  have _ := @Label.AreSmallOld.regionIndicator_eq_mul_prod
  have _ := @Label.RegionsOfCubes.step
  have _ := @Label.RegionsOfCubes.rLabel
  have _ := @HistoryTests.stepZeta_eq_prod_touchComponents
  have _ := @Label.glue_mem_newRegions
  have _ := @Density.HistoryIndexing.glues_step_of_le
  have _ := @Density.HistoryIndexing.IsLocal.glues_and_labelsLocal_step
  have _ := @Density.HistoryIndexing.labelsLocal_initialIndexing
  have _ := @CubeSystem.stepWidth_le_of_R_eq
  have _ := @CubeSystem.stepWidth_of_R_eq_mul
  have _ := @sum_stepConstantAt
  have _ := @stepConstantAt_congr
  -- eq:step-numbers-bound, and the bound of the constants of the relic regions
  have _ := @exists_abs_stepConstantAt_sub_le
  have _ := @Label.IsSmallOld.abs_boxGaussianLog_le
  -- the terms of the scales `j < n` by cells (`def:lower-cells`): the cell term is a function of
  -- the pair on the cube `Q_*` of the cell, which contains the near domains, and the terms of one
  -- scale of the regular part are the cell terms, the far terms and those of the second family
  have _ := @Label.centre_notMem_Ω
  have _ := @Label.cellCube_subset_Λ
  have _ := @Label.cellCube_subset_unionSites_cellDomain
  have _ := @Label.isConn_cellDomain
  have _ := @TermAction.cellTerm_congr.{0}
  have _ := @TermAction.regularSummand_eq_sum_cellTerm.{0}
  have _ := @CubeSystem.hat_cells
  have _ := @CubeGrid.hat_nonneg
  have _ := @CubeGrid.hat_le_one
  -- the terms of the lower scales read in pieces (Core `def:term-pieces`, `lem:term-pieces`): the
  -- domains of a piece and its index domain, which is connected up to gaps of two layers
  have _ := @Cubes.enlarge_pieceDomain_subset.{0}
  have _ := @Cubes.subset_pieceDomain_of_nonempty_inter.{0}
  have _ := @Cubes.enlarge_pieceBase_subset.{0}
  have _ := @Cubes.pieceDomain_subset_enlargeIter_indexDomain.{0}
  -- the expansion of one stage in the outer parameters, the inner ones kept equal to one
  have _ := @ParamExp.apply_one_eq_sum_outerCoeff.{0, 0}
  have _ := @ParamExp.outerCoeff_one_eq_sum.{0, 0}
  have _ := @ParamExp.DependsOnReached.inter.{0, 0}
  have _ := @ParamExp.DependsOnReached.mono.{0, 0}
  have _ := @ParamExp.DependsOnReached.dependsOnTouching.{0, 0}
  -- the coefficients of all stages: what they read, their holomorphy, their bound
  -- `‖T‖ e^{-(κ₁ - 1) q}`, their vanishing, and the index domain
  have _ := @ParamExp.stagesCoeff_congr.{0, 0}
  have _ := @ParamExp.analyticOnNhd_stagesCoeff.{0, 0, 0}
  have _ := @ParamExp.norm_stagesCoeff_le_exp_joinNumber.{0, 0}
  have _ := @ParamExp.stagesCoeff_eq_zero.{0, 0}
  have _ := @ParamExp.exists_card_eq_joinNumber.{0}
  have _ := @ParamExp.joinNumber_empty.{0}
  have _ := @Cubes.connected_nearGraph_indexDomain_of_stagesCoeff_ne_zero.{0, 0}
  -- the sum of the pieces is the value at the parameters one, for one function and for the
  -- functions of the three expansions, each formed after those before it (`lem:term-pieces`(i))
  have _ := @ParamExp.sum_stagesCoeff.{0, 0}
  have _ := @ParamExp.sum_stagesCoeff_three.{0, 0}
  -- the clusters of a piece and the linkings of a finite set of connected sets
  -- (`lem:piece-domain`)
  have _ := @Cubes.IsMinimalJoin.sum_card_components.{0}
  have _ := @Cubes.IsMinimalJoin.lt_card.{0}
  have _ := @SimpleGraph.linkings_nonempty_and_card_le.{0}
  have _ := @SimpleGraph.map_mem_linkings_iff.{0, 0}
  -- the domains of the linkings of a piece (`lem:piece-domain`(i)–(iii))
  have _ := @Cubes.PieceGeometry.linkedUnion_spec.{0}
  have _ := @Cubes.PieceGeometry.inter_linkedUnion_nonempty.{0}
  have _ := @CubeGrid.linSize_linkedUnion_le.{0}
  have _ := @CubeGrid.lt_pieceCount.{0}
  -- and their covariance under the symmetries of the torus (`lem:piece-domain`(iv))
  have _ := @Cubes.isMinimalJoin_image_site_iff.{0}
  have _ := @Cubes.image_mem_pieceLinkings_iff.{0}
  -- Core §15.1, the chain from the old background to the new one (lem:chain-sequences): the
  -- cut sequence, made minimal on the two sides of `∂𝒲₂`, and its outer and inner parts with
  -- their supports `𝒴` and `𝒲₂`; the layer `0` next to `∂𝒲₂` separates the two parts
  have _ := @Label.AreSmallOld.chainInnerSupport
  have _ := @Label.AreSmallOld.chainOuterSeq_Ω
  have _ := @Label.AreSmallOld.chainInnerSeq_Ω
  have _ := @Label.AreSmallOld.mem_chainCutΩ_of_mem_chainNbhd_one
  have _ := @Label.AreSmallOld.mem_chainCutΩ_of_notMem_chainNbhd_three
  have _ := @Label.AreSmallOld.notMem_chainCutΩ_one_of_dinf_le
  have _ := @Label.AreSmallOld.mem_layerBonds_zero_chainCutSeq
  -- the inclusions `Ω^c ⊂ Ω'' ⊂ Ω^n`; `Ω ⊂ Ω''` is used in the regularity of `V''` below
  have _ := @Label.chainCutΩ_subset_chainOldΩ
  have _ := @Label.chainOldΩ_subset_chainNewΩ
  -- def:chain-members: the data `𝖵^c`, `𝖵^Λ` and the members `U_{1,2}`, `U_1`, `U_2`, `U_{n,Λ}`,
  -- `U_n` of the chain, and the remark after it: the data are meaningful (the other bonds are of
  -- the layers of the old sequence, and carry `V''`); `𝖵^c`, `𝖵^Λ`, `V''` are regular
  have _ := @Label.AreSmallOld.chainCutMember
  have _ := @Label.AreSmallOld.chainOuterMember
  have _ := @Label.AreSmallOld.chainInnerMember
  have _ := @Label.AreSmallOld.chainBoxMember
  have _ := @Label.RChoice.chainNewMember
  have _ := @AdmissibleConstants.exists_isRegularData_chainOldData
  have _ := @PreCouplingConstants.eventually_isRegularData_chainOldData
  have _ := @Label.RChoice.IsInGaugeOfBoxes.isRegularData_chainBoxData
  have _ := @Label.newData_self_eq_chainBoxData_self
  have _ := @Label.RChoice.treatedBoxBonds_eq_chainBoxBonds
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainCutSeq
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainNewSeq
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainNewSeq_self
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainNewSeq_self_of_notMem
  -- the backgrounds of the labels, of which `U_n` is one, are regular in the layers, which the
  -- membership of the chain's pairs in their spaces reads (`prop:history-regular`(ii); its open
  -- step is `lem:join-plaquettes` over a block of orders, the leaf
  -- `MinimiserConstants.eventually_exists_blockLayerIncrement`; its hypotheses on the numbers hold
  -- along the runs for small `γ`)
  have _ := @MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants
  have _ := @PreCouplingConstants.eventually_isHistoryPlaquetteNumbers
  -- prop:chain-identities: the hypotheses (H1)-(H3), under which the members are minimal
  -- configurations of their data, and part (iii): off `Λ_𝒳` the averages `𝖵^Λ_𝒴` of `U_{n,Λ}` are
  -- the data `𝖵^c`, so that `B_1` vanishes there
  have _ := @Label.RChoice.ChainHyp
  have _ := @Label.RChoice.ChainHyp.isMinimal_chainCutMember
  have _ := @Label.RChoice.ChainHyp.isMinimal_chainBoxMember
  have _ := @Label.RChoice.ChainHyp.isMinimal_chainNewMember
  have _ := @Label.AreSmallOld.chainOuterField_eq_zero
  -- prop:chain-identities (i), (ii): the background field `𝓗` of def:background-field on the
  -- supports `𝒴 ∩ W` and `W⁺ ∪ 𝒵` (thm:background-field with thm:support), with upstream's
  -- supported background as one, pinned on the polydisc by the uniqueness of thm:critical(ii),
  -- and whose moved configuration is minimal on the support
  have _ := @RetainedVariational.isLandauFamilyOn_retainedSupportedComparisonSolution
  have _ := @RetainedVariational.isLandauUniqueOn_of_retainedPlaquetteCriticalSupportedConclusion
  have _ := @RetainedVariational.IsLandauFamilyOn.supportedMinimalField
  have _ := @DomainSeq.supportMovedConfig_eq
  -- at one base the moved configuration at the rows `(1/i) log(V V₀⁻¹)` of two data is minimal
  -- for `V`
  have _ := @HasSupportBackgroundField.isSupportBackgroundBase
  -- a continuation with the bounds of lem:base-setting, by a field close to the base in the
  -- layer `0` (lem:support-continuation)
  have _ := @SupportField.restrict_extend_mem_regularFields_of_close
  have _ := @DomainSeq.IsSupportBackgroundBase.supportedMinimalField_dataRows
  -- the transformation `w_B` of the moved minimiser is real at the real rows
  -- (thm:background-field(iii)), from upstream's gauge chart on the blocks
  have _ := @RetainedVariational.exists_principalAdmissibleTransformation_moveC_mem_carrier
  -- the conditions of lem:base-setting on `R₁` (`RM ≥ 6LR₁M₁`) and of the chain's `W⁺` as a set
  -- `𝒩` (`20 + 5R₁ ≤ R₂`, `M_c ≥ 6R₁M₁`), from the numbers of `HasSupportBackgroundField`
  have _ := @PropagatorNumbers.six_mul_le_mul
  have _ := @PropagatorNumbers.twenty_add_five_mul_le_R₂
  have _ := @PropagatorNumbers.six_mul_le_of_mul_le
  -- the supports at which it is read: `W` (or `W⁺`) for the old and the cut sequence, `𝒴 ∩ W`
  -- (the support of (i)) for the outer part (the remark after def:chain-members)
  have _ := @Label.exists_support_toDomainSeq_eq_support
  have _ := @Label.AreSmallOld.chainOldSupport
  have _ := @Label.AreSmallOld.chainCutSupport
  have _ := @DomainSeq.dataRows_mem_rowPolydisc
  -- the rows of (i) and (ii) lie in the polydisc `‖B‖_∞ ≤ C_dε₁` of (H2); the members have the
  -- numbers of thm:minimiser (`BoundaryParams.IsOfMinimiser`), so that `a^v_1 ≤ r_G` and
  -- `C_dε₁ ≤ r_G`, and `ε₁ ≤ ε_⋆` of lem:two-minimisers gives `C'_dε₁ ≤ a^v_1`
  have _ := @BoundaryParams.IsOfMinimiser.a₁v_le_r
  have _ := @MinimiserConstants.le_εStar_iff
  have _ := @BoundaryParams.IsOfMinimiser.Cd'_mul_le_of_le_εStar
  have _ := @Label.RChoice.ChainHyp.norm_dataRows_chainBoxData_newData_le
  have _ := @Label.RChoice.ChainHyp.norm_dataRows_chainCutData_chainOuterAverages_le
  -- the base of (i) (the remark after def:chain-members): `W⁺` is a set `𝒩` for the Dirichlet
  -- domain `𝒴 ∩ W`, a continuation of `U_{n,Λ}` has the bounds eq:base-setting on it, and the
  -- restriction of `U_{n,Λ}` to `𝒴 ∩ W` is minimal for the outer part (prop:comparison(i))
  have _ := @Label.RChoice.ChainHyp.retainedBaseFieldBounds_chainOuterSeq_supportPlus
  have _ := @Label.RChoice.ChainHyp.isMinimal_restrict_chainOuter
  have _ := @Label.RChoice.ChainHyp.isSupportBackgroundBase_chainOuter
  -- the base of (ii) (prop:chain-identities(ii) with the convention at the end of thm:support):
  -- `W⁺ ∪ 𝒵` is a set `𝒩` for the Dirichlet domain `W ∪ 𝒵`, a continuation of `U_n` has the
  -- bounds eq:base-setting on it, and the restriction of `U_n` to `W ∪ 𝒵` is minimal
  have _ := @Label.AreSmallOld.retainedBaseNeighbourhood_chainNewSeq_chainNewSupport
  have _ := @Label.RChoice.ChainHyp.retainedBaseFieldBounds_chainNewSeq_chainNewSupport
  have _ := @Label.RChoice.ChainHyp.isMinimal_restrict_chainNew
  have _ := @Label.RChoice.ChainHyp.isSupportBackgroundBase_chainNew
  -- the numbers of the members are those of thm:minimiser at a density
  have _ := @DensityConstants.isOfMinimiser_boundaryParams
  -- the identities (i) and (ii), and both under `HasSupportBackgroundField`
  have _ := @Label.RChoice.ChainHyp.exists_chainOuterMember_eq_of_hasSupportBackgroundField
  have _ := @Label.RChoice.ChainHyp.exists_chainOuterMember_eq
  have _ := @Label.RChoice.ChainHyp.exists_restrict_chainCutMember_eq_of_restrict_eq
  have _ := @Label.RChoice.ChainHyp.exists_chainBoxMember_eq_of_hasSupportBackgroundField
  have _ := @Label.RChoice.ChainHyp.exists_chainBoxMember_eq
  -- def:background-field: at a critical base the background field is the expansion field
  have _ := @RetainedVariational.backgroundFieldOn_eqOn_expansionFieldOn
  -- lem:cut-source in the chain (with lem:average-chain-rule), with functions of def:chain-fields;
  -- the pair data hold at every regular base, and its averages preserve the forms valued in `𝔤`
  have _ := @exists_hasPairData
  have _ := @Label.exists_isChainCut
  have _ := @exists_hasLieValuedAverages
  -- the lift of the data of the source (def:chain-fields), a right inverse of the averages
  have _ := @SequenceOperators.exists_hasBondLift
  have _ := @RelativeAverage.norm_inverse_faceMean_le_of_norm_sub_le
  have _ := @RelativeAverage.faceLift_gauge
  have _ := @RelativeAverage.faceLift_gauge_of_meanDomainAt
  have _ := @RelativeAverage.isTransCovariantAt_of_norm_Ad_le
  -- at `U = 1` it is the face spread, with bonds at which the averages do not vanish on the lift
  have _ := @MultiscaleAverages.spreadStep_single
  have _ := @SequenceOperators.bondLift_one
  have _ := @SequenceOperators.exists_Qseq_one_bondLift_ne_zero
  have _ := @SequenceOperators.transpose_bondLiftSum_apply_eq
  -- and it preserves the values in the complexified Lie algebra, so that the source is the current
  -- of the bilinear form, read by the lift
  have _ := @SequenceOperators.exists_hasLieValuedBondLift
  have _ := @SequenceOperators.bondLiftAdjoint_eq_of_eq_QseqStar
  -- lem:third-link-identity: `U_{1,2}` at the sequence of the label, and the support of the
  -- constraint field `𝔟^{(0)}_{1,2}`
  have _ := @Label.RChoice.ChainHyp.principalConstraintField_label_eq_zero
  -- the background of the term before the operation is a move of `U_{1,2}` by the expansion field;
  -- that it is the gauged move enters the chain at the new background below
  have _ := @Label.RChoice.ChainHyp.exists_background_eq_gauge
  -- def:gauged-move: the members of the chain at a pair are gauged moves (cor:chain-gauged,
  -- def:chain-pair): the axial gauge, the locality, the holomorphy, and the averages on the layers
  have _ := @DomainSeq.axialOnBlock_gaugedMove
  have _ := @RetainedVariational.inAxialGauge_constraintChartMove
  have _ := @RetainedVariational.principalAdmissibleTransformation_chain
  have _ := @DomainSeq.analyticAt_gaugedMove.{0}
  have _ := @DomainSeq.layerData_gaugedMove
  have _ := @RetainedVariational.principalRelativeRatio_eq_expU
  -- def:chain-pair(ii): the minimiser in the axial gauge at complex data, of which the
  -- configurations of the chain at a pair are formed; `U_{n,Λ}` and `U_1` are of this form, and the
  -- transformations of prop:chain-identities are those of the gauged moves (cor:chain-gauged)
  have _ := @DomainSeq.IsComplexAxialMinimiserDefined.analyticAt.{0}
  have _ := @Label.RChoice.ChainHyp.chainBoxMember_eq_gauge_moveGauge
  have _ := @Label.RChoice.ChainHyp.chainOuterMember_eq_gauge_moveGauge
  -- def:label-data, of which the third configuration of the chain at a pair is formed: the outer
  -- bonds of the localisation in (i), and the data of a stage at a complex reference field in (iii)
  have _ := @Scales.analyticAt_complexStraightData.{0}
  have _ := @Label.complexStageData_congr
  have _ := @Label.IsSmallOld.toComplex_stageFieldData
  -- the recursion of def:label-data, and its value at the real centre
  have _ := @Label.IsSmallOld.pairLabelData_apply_of_mem_layerBonds
  -- lem:label-data-background at a term, from the last stage to all data and configurations
  have _ := @MinimiserConstants.IsStageFieldConstant.realLabelData_eqOnLayers
  have _ := @MinimiserConstants.IsStageFieldConstant.realLabelConfig_eq
  -- the lemma, wherever the field `B'` is defined, and `B'` in the gauge of the box
  have _ := @Label.IsSmallOld.norm_bondRows_boxPairReferenceAt_lt
  have _ := @MinimiserConstants.IsStageFieldConstant.exists_labelData_newBackground
  -- the gauge of the box, reached by a transformation which does not change the factor `Π^Θ_X`
  have _ := @MinimiserConstants.IsStageFieldConstant.exists_gauge_labelData_newBackground
  -- for the numbers of the chain see `ZeroCouplingSetting.exists_eventually_chainRunConstants`;
  -- lem:critical-expansion has the smallness of lem:admissible-explicit(iv) at these numbers
  have _ := @MinimiserConstants.IsExpansionNumbers.exists_isSmall
  -- lem:label-data-complex, with lem:label-data-real(i) for its real centre: the data and the
  -- configurations of the label at a complex pair near a real one
  have _ := @HasSupportMovedMinimiser.exists_labelData_complex_of_isRealFields
  have _ := @Label.IsSmallOld.isNearRealFields_and_analyticAt
  -- cor:label-data-orders(i), with lem:label-data-real(ii) for the plaquettes of the real centre
  have _ := @HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le
  have _ := @Label.IsSmallOld.norm_quadraticTail_sub_zero_le  -- cor:label-data-orders(ii)
  have _ := @Scales.complexGaugeFixing_toConfig
  -- cor:label-data-orders(iii) at a real pair, for the sum over the stages
  have _ := @HasSupportMovedMinimiser.exists_norm_sum_pairStage_sub_le
  -- and that the logarithm of def:left-behind(K6) is holomorphic in the pair, one of its statements
  -- (the universe of the parameter space is given, as nothing in `have _` determines it)
  have _ := @Label.IsSmallOld.differentiableOn_logFluctJacobianAt.{0}
  have _ := @Label.IsSmallOld.log_fluctJacobian_eq_realStageStep -- def:left-behind(K6)
  -- the gauge of the boxes, in which the data are regular at the fields of `τ_{t,𝒳}` along the runs
  -- (`IsChainRegularTerm`, below), does not change `U_n` and moves the background of the term
  have _ := @Label.RChoice.chainNewMember_gauge
  have _ := @Label.backgroundField_gauge
  -- the hypotheses of the chain on `U_n`, `U_{n,Λ}` and `B_1` do not see this transformation
  have _ := @Label.RChoice.chainInvariantHyp_gauge_iff
  -- lem:label-data-background, which the chain at the new background uses, holds for small numbers
  have _ := @MinimiserConstants.exists_isLabelPairConstant
  -- a link of the chain at a pair (def:chain-pair(iii)-(v)): its value at the centre, and at the
  -- averages of a minimal configuration (the step of prop:chain-real)
  have _ := @DomainSeq.exists_averagesAgree
  have _ := @DomainSeq.linkMinimiser_zero
  -- the chain at a pair (def:chain-pair): the data of the label on its bonds, and the three
  -- configurations at the centre and, for a pair on the torus, on the supports of the text
  have _ := @Label.AreSmallOld.thirdConfig_centre
  have _ := @Label.AreSmallOld.firstConfig_univ
  have _ := @Label.AreSmallOld.secondConfig_univ
  have _ := @Label.AreSmallOld.thirdConfig_univ
  -- there is one regular centre of the three links, at which the first two configurations at the
  -- new background are the members, and the third is the background of the term, with the data of
  -- lem:label-data-background (prop:chain-real); this uses lem:third-link-identity,
  -- cor:chain-gauged and thm:minimiser on the supports of the chain.  The hypotheses are asked in
  -- the gauge of the boxes, as far as they depend on it; the conclusion is on the term's fields.
  -- There are run data of the construction at whose terms they all hold (prop:chain-regular, and
  -- lem:third-link-identity for the bound `α₁` of (H3))
  have _ := @PreCouplingConstants.exists_eventually_exists_isWLRun_hasChainRealTerms
  -- the hypotheses at every field after the operation are not empty: there is one at such a term
  have _ := @Label.RChoice.exists_isOperationField
  -- the pairs of the chain are then those of the members with their currents (prop:chain-entries),
  -- and the current of a configuration in a frame (def:chain-entries(i), (iii))
  have _ := @Label.AreSmallOld.IsChainOf.eqOnInterior
  have _ := @IsFrame.current_eq
  -- the third field at the new background is that of lem:third-link-identity (the last sentence of
  -- lem:cut-source), with the source `𝔧` in the fixed point, and the fixed point exists
  have _ := @Label.RChoice.ChainHyp.thirdLinkForm_eq_solution_chainLiftSource
  -- lem:boundary-field-third will use that the sources of the third field are far from the
  -- complement of the component
  have _ := @Label.distGE_siteNbhd_componentInterior_two
  have _ := @Label.RChoice.ChainHyp.exists_isFixedPointPair_chainCutField
  -- the centres of the links of the chain (def:chain-pair(ii), prop:chain-real): data near the
  -- averages of a regular field and their minimal configuration, on a localised sequence
  have _ := @exists_isCentreFor_localisedSeq
  -- one centre for the first two links at the new background, at numbers with a large `C'_d`
  have _ := @Label.RChoice.ChainHyp.exists_isCentreFor_firstLink_secondLink
  -- the numbers of the chain, small enough for one regular centre of its three links, and those of
  -- the run at the same numbers of thm:minimiser, and the run data with both (eq:chain-constants)
  have _ := @ZeroCouplingSetting.exists_eventually_chainRunConstants
  -- the data of the label in the components are those of the recursion of def:label-data
  have _ := @Label.ChainCentre.HasLabelData.exists_arguments
  -- the members of the chain on a domain (prop:chain-domains): minimal for their averages, the data
  -- of the member on the inner bonds and the averages of the next one, moved, near the boundary
  have _ := @DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds
  have _ := @Label.RChoice.ChainHyp.exists_averages_chainCutField_of_notMem
  have _ := @Label.RChoice.ChainHyp.exists_averages_chainBoxField_of_notMem
  -- the comparison of the members of the chain (sec:chain-estimates): the setting of the text for a
  -- localised sequence, in which the spacing and the unit change slowly in the weighted distance,
  -- the weighted sums compose, a path of bonds of the length `r(d)` joins two sites, near the
  -- support for sites of the support, and the exponential pays for the ratio of the spacing and the
  -- unit (lem:collar-geometry), for lem:chain-link
  have _ := @DomainSeq.localisedSetting
  have _ := @LocalisedSetting.spacingAt_le_mul_exp
  have _ := @LocalisedSetting.unitAt_le_mul_exp
  have _ := @DomainSeq.sum_one_add_siteDist_pow_mul_exp_le
  have _ := @DomainSeq.weightedSum_weightedSum_le
  have _ := @LocalisedSetting.exists_bondPathIn_pathBound
  have _ := @LocalisedSetting.exists_bondPathIn_plusSites
  have _ := @LocalisedSetting.exp_neg_siteDist_le
  -- the gain across the layers (lem:layer-gain), for the comparison of the members next to the
  -- surface (eq:cut-trivial) and near the boundary of a domain, with the criteria for its paths
  have _ := @IsRestrictionComparison.exists_isComparisonMove_layerGain
  have _ := @DomainSeq.PathsMeet.of_mem
  have _ := @DomainSeq.PathsMeet.of_neighbours
  -- the configuration U_{1,2} next to the surface (eq:cut-trivial), and its numbers
  have _ := @Label.AreSmallOld.exists_chainCutMember_eq_spacingMove_one
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_hasTrivialDataBound
  have _ := @ComparisonConstants.eventually_layerCondition
  -- prop:chain-regular: (H3), U_{1,2} ∈ 𝔘(C a) of the old sequence; and the hypotheses of the third
  -- link but `α₁`
  have _ := @Label.AreSmallOld.chainCutMember_mem_regularFields
  have _ := @Label.AreSmallOld.restrict_chainCutMember_mem_regularFields
  have _ := @Label.RChoice.thirdLinkHyp_chainOldData
  -- def:component-measure: the measure of a treated component, the masses of its factors, its
  -- support, the integral over the disjoint union of the signed permutations, the integrals over
  -- the old fields which are formed with it, its outer variables in the new terms of a step, and
  -- its factors of the indicator of the region of a step
  have _ := @Label.IsSmallOld.boxVariableMeasure_univ_le_one
  have _ := @Label.stageVariableMeasure_univ
  have _ := @Label.cplVariableMeasure_le
  have _ := @Label.OldRegionFields.measure_le
  have _ := @Label.OldRegionFields.ofComponentForm
  have _ := @Label.extendsIn_step
  have _ := @Label.extendsIn_rLabel
  have _ := @Label.ExtendsIn.trans
  have _ := @Label.ExtendsIn.mono
  have _ := @Label.IsSmallOld.ae_treatedMeasure
  have _ := @DensityTerm.ComponentForm.ComponentIntegral.mass_ofTreatedMeasure
  have _ := @CoreTerm.stepVarComponent_outer_eq_iff_mem_componentOuterBonds
  have _ := @Label.AreSmallOld.regionIndicator_eq_mul_prod_extendByZero
  -- def:component-measure, lem:operation-seeds: the measure depends on the label in the component
  -- only, and the fields of the old region from one ancestor are the same for two labels
  have _ := @Label.IsSmallOld.measurePreserving_treatedVariablesEquivSigma
  have _ := @Label.IsSmallOld.treatedVariablesEquiv_apply
  have _ := @Label.OldRegionFields.sameFields_ofComponentForm
  have _ := @Label.ExtendsIn.symm
  have _ := @Label.regionsOfCubes_top
  -- lem:local-density-seeds: the admissible families of small and old components over a term of a
  -- local density are the seeds of the exponentiation of an operation (def:seed-data), and the
  -- indices of the terms of the families agree near the components and away from the bodies
  have _ := @Label.IsSmallOld.refine_cover
  have _ := @Density.HistoryIndexing.IsSeedTerm.unique
  have _ := @Density.HistoryIndexing.isSeedFamily_empty
  have _ := @Density.HistoryIndexing.isSeedFamily_union_iff
  have _ := @Density.HistoryIndexing.seedFamilies
  have _ := @Density.HistoryIndexing.IsSeedFamily.exists_map_eq
  have _ := @Density.HistoryIndexing.Seed.card_body_le
  have _ := @Density.HistoryIndexing.isSeedTerm_oldSeeds_iff
  have _ := @Label.isRemaining_operationIndex_iff_notMem_plain
  have _ := @CubeSystem.hasNoRemainingMarks_iff_plain
  have _ := @Density.HistoryIndexing.IsSeedTerm.nonempty_sameOn_component
  have _ := @Density.HistoryIndexing.IsSeedTerm.nonempty_sameOn_base
  have _ := @Density.HistoryIndexing.IsSeedTerm.mem_rDomains_and_sameTermAt
  have _ := @Density.HistoryIndexing.IsSeedTerm.mem_boundaryDomains_and_support_eq
  have _ := @Density.HistoryIndexing.IsSeedTerm.exists_relicTerm_support_eq
  -- lem:operation-gluing: the small and old components are decided near them, and the labels which
  -- an operation forms agree where the old ones and the treated regions do
  have _ := @Label.AgreeIn.isSmallOld_iff_of_freeCollar
  have _ := @Label.AgreeIn.rLabel
  -- def:local-density, lem:operation-gluing: the index of one term after an operation determines
  -- the old index and the choice, and the treated regions are read from it
  have _ := @Label.eq_of_operationIndex_eq
  have _ := @Label.mem_region_iff_of_operationIndex_eq
  -- prop:operation-locality: the indices of the terms after an operation can be glued
  -- (lem:operation-gluing), and the sets of their labels are local; the density after a step has
  -- the hypothesis on the marks; the widths stay bounded
  have _ := @Density.HistoryIndexing.operation_locality
  have _ := @Density.HistoryIndexing.isFresh_step
  have _ := @Density.StepMarks.historyMark_mem_plain
  have _ := @CubeSystem.width_le
  have _ := @CubeSystem.stepWidth_le_stepWidth_succ
  -- lem:numbers-form: the numbers of a label after a step and after an operation, their values away
  -- from the large fields, and the term of small fields
  have _ := @Label.numberAt_eq_of_disjoint_Z
  have _ := @Label.numberAt_step_castSucc
  have _ := @Label.numberAt_step_last
  have _ := @Label.numberAt_rLabel
  have _ := @Label.sum_relicShare
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.initial
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.step
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.operation
  -- def:treated-components(iv) as a condition on the marks of the index of a term
  have _ := @Label.isRemaining_operationIndex_iff
  have _ := @Density.HistoryIndexing.IsSeedTerm.hasNoRemainingMarks
  have _ := @CubeSystem.HasNoRemainingMarks.congr
  -- and as the condition on the remaining components of the earlier orders
  have _ := @Label.mem_components_remainingCubes_operationIndex
  have _ := @Label.remainingMarksIn_operationIndex
  have _ := @Label.StepTermIndex.remainingMarksIn_index
  have _ := @CubeSystem.remainingMarksIn_zero
  have _ := @CubeSystem.RemainingMarksIn.hasNoRemainingMarks_iff
  -- the operations of the run act on the small and old components (i)-(v) of the terms, whose
  -- condition (iv) is that of the Core, and prop:operation-locality for the operation on them
  have _ := @RunData.hasRemainingMarksIn_run
  have _ := @ParameterConstants.TubeSetting.IsRunData.mem_oldComponents_historyDensity_iff
  have _ := @RunData.IsConstructionSetting.mem_oldComponents_run_iff
  -- the common radii of the boundary and relic terms of the densities are those of
  -- thm:step-density in the setting of the construction, and do not depend on the order
  have _ := @RunData.IsConstructionSetting.rotationRadius_succ
  have _ := @RunData.IsConstructionSetting.fieldRadius_succ
  have _ := @DensityConstants.rotationRadius_congr
  have _ := @DensityConstants.fieldRadius_congr
  have _ := @Density.HistoryIndexing.index_step_eq
  have _ := @Density.HistoryIndexing.index_operation_eq
  have _ := @Density.HistoryIndexing.operation_locality_markedOldComponents
  -- the box of a small and old component at a pair (`def:box-pair`), at a gauge field
  have _ := @CubeTestParams.isFreeDataFamily_freeDataFamily
  have _ := @CubeTestParams.IsFreeDataFamily.eq
  -- the background of the box in the Landau gauge (prop:box-general(iii)): for the
  -- numbers of the box, and the values in G of the gauge transformation of the move
  have _ := @HasSupportMovedMinimiser.exists_isBoxLandauConstants
  have _ := @CubeTestParams.IsLandauSetting.moveGauge_boxForm_mem
  have _ := @CubeTestParams.boxPairBackground_of_rows_eq
  have _ := @CubeTestParams.IsBoxPairCentre.boxPairConfig_eq
  have _ := @Label.IsSmallOld.exists_boxPairReference_eq_averages
  -- prop:last-tests, not yet stated: waits for the reference field of def:box-fluctuation with u₀
  have _ := @HasSupportMovedMinimiser.exists_isBoxGaugeAt
  have _ := @CubeTestParams.gauge_gauge_boxGauge
  have _ := @Label.IsSmallOld.boxFactor_gauge
  have _ := @MinimiserConstants.TwoMinimisersComparison.exists_isBoxPlaquetteConstants
  have _ := @Label.IsSmallOld.mem_boxHoleSeq_Ω_iff_mem_reducedΩ
  have _ := @Label.IsSmallOld.le_siteDist_boxHoleSeq
  have _ := @Label.IsSmallOld.le_siteDist_boxHalfSeq
  have _ := @Label.IsSmallOld.mem_layerBonds_or_isBoundaryBond_boxHoleSeq
  have _ := @Label.IsSmallOld.mem_layerBonds_or_isBoundaryBond_boxHalfSeq
  -- the box at a pair: its four objects are defined and near those of the box (prop:box-pair), with
  -- a centre which exists by lem:support-moved-minimiser
  have _ := @MinimiserConstants.eventually_exists_boxPairProperty
  -- the numbers of the box at a pair exist
  have _ := @MinimiserConstants.eventually_exists_isBoxPairConstants
  -- the four objects of the box at a pair are holomorphic
  have _ := @CubeTestParams.IsBoxPairDefined.analyticAt_boxPairReference.{0}
  -- Keep the [WL] form of lem:depth(ii) for the depth of the Core on a tube.
  have _ := @ParameterConstants.TubeSetting.pow_depth_cubeSystem_le
  -- the tests of a stage imply the earlier ones (prop:preparatory-tests, prop:preparatory)
  have _ := @MinimiserConstants.eventually_exists_isPreparatoryConstants
  have _ := @MinimiserConstants.IsPreparatoryConstants.exists_earlierTestsPass
  -- lem:two-minimisers-near, for lem:wilson-tail and prop:lumped-real
  have _ := @MinimiserConstants.TwoMinimisersComparison.abs_action_sub_le
  -- The restriction and continuation of eq:response-operator for lem:collar-response.
  have _ := @responseOperator_piF1
  have _ := @continuedResponseOperator_sub_eq_zero
  have _ := @continuedResponseOperator_eq_responseOperator
  have _ := @continuedResponseOperator_apply_eq_responseOperator
  -- The response and its boundary cuts (lem:collar-kernels(i), (ii)) for lem:collar-flow
  -- and lem:chain-link.
  have _ := @HasResponseOperators.of_chart
  have _ := @responseOperator_eq
  have _ := @responseRemainder_eq_zero
  have _ := @RsD_Gp_eq_zero
  have _ := @RsD_eq_zero
  have _ := @responseRemainder_gradient
  have _ := @responseRemainder_gradient_of_current
  have _ := @responseRemainder_curl_cut
  have _ := @RsD_divergence_cut
  have _ := @responseRemainder_hessian_cut
  have _ := @responseRemainder_two_cut
  have _ := @RsD_Gp_cut
  -- lem:wilson-tail at a real pair, for prop:lumped-real.
  have _ := @MinimiserConstants.exists_norm_wilsonPart_sub_local_le_of_cascadeFactorBounds
  -- its data at the new background agree on the shell (lem:component-hypotheses(ii)), for the
  -- instance of its hypotheses there
  have _ := @Label.RChoice.ChainHyp.exists_wilsonTailDataAgree
  -- lem:component-hypotheses(ii): the five configurations are minimisers for regular data
  have _ := @Label.RChoice.ChainHyp.wilsonTailMinimisers
  have _ := @Label.AreSmallOld.wilsonTailRegular
  -- the bound of the plaquettes of `c₁` there, at the terms of a run (prop:history-regular(ii))
  have _ := @ParameterConstants.TubeSetting.layerPlaquettesLE_backgroundField_fresh
  -- the same bound for the new background, (E1), in every gauge
  have _ := @ParameterConstants.TubeSetting.layerPlaquettesLE_of_chainNewMember_fresh
  have _ := @DensityTerm.ComponentForm.ROperationData.layerPlaquettesLE_of_chainNewMember
  have _ := @Label.LayerPlaquettesLE.gauge
  have _ := @Label.LayerPlaquettesLE.plaqDev_le
  have _ := @Label.AreSmallOld.WilsonTailRegular.isWilsonTailAt
  have _ := @HasSupportMovedMinimiser.exists_isRegularData_labelSeqOn
  -- Core prop:wilson-local-complex applies lem:holomorphic-estimates(v) twice in Step B,
  -- to the action difference in (B0) and to the first order in the fields in (B1)(ii).
  have _ := @norm_le_of_real_bonds.{0, 0}
  -- the tests of the box imply the last tests (prop:last-tests), whose conditions hold at small
  -- couplings (lem:last-tests-conditions)
  have _ := @MinimiserConstants.eventually_exists_isLastTestsConstants
  have _ := @MinimiserConstants.IsLastTestsConstants.exists_cascadeFunction_eq_one
  -- on `T^r_0` and `𝐁_0` the reference field of the box at a pair, at the centre, is `V_0`
  have _ := @Label.IsBoxPairCentreAt.boxPairReferenceAt_eq_boxReferenceData
  -- the last stage against the background of the box away from the old region (prop:last-tests,
  -- eq:wilson-base-plaquettes)
  have _ := @HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_zero_le
  have _ := @Label.DenominatorHyp.plaqDev_boxMinimiserAt_le
  -- the Wilson part of a component (def:wilson-part): what it reads, and its value at the new
  -- background at the terms of the runs (lem:wilson-part)
  have _ := @Label.AreSmallOld.wilsonPart_congr
  have _ := @PreCouplingConstants.exists_eventually_exists_isWLRun_hasWilsonPartTerms
  -- the fields with parameters of the chain (def:chain-fields), for the dependence of the Wilson
  -- part on the pair through the forms (lem:wilson-part)
  have _ := @Label.IsChainParameters.fieldCubes₃_subset
  have _ := @Label.IsChainParameters.fieldCubes₂_subset
  have _ := @Label.IsChainParameters.fieldCubes₁_subset
  have _ := @LocalisationWalkConstants.SuppliesFamilies.exists_reblock
  -- lem:operation-tests: where the tests of the box and of the coordinates do not vanish, the other
  -- functions of the factor of a component equal one, by prop:preparatory-tests, prop:last-tests
  -- and the regularity of the data of the stages (lem:label-data-real(i))
  have _ := @MinimiserConstants.eventually_exists_isOperationTestsConstants
  -- lem:step-factors-component: the factors of the steps in a component which read a field outside
  -- `W_h^{∼1}` are one or functions of the outer variable, but for those which prop:preparatory
  -- excepts
  have _ := @MinimiserConstants.eventually_exists_isStepFactorsConstants
  -- the representative `F^d` of the box, for the data `𝖥^Λ` of the first field (def:chain-fields)
  have _ := @CubeTestParams.IsBoxPairCentre.exists_boxPairMatchedField_eq
  -- the first two fields of the chain with parameters (def:chain-fields)
  have _ := @Label.AreSmallOld.cutRows_firstFieldRows
  have _ := @Label.RChoice.IsInGaugeOfBoxes.exists_matchedBoxData_eq
  -- the representative of the box at a pair on the entry bonds (def:chain-fields)
  have _ := @CubeTestParams.boxPairMatch_add_unit
  have _ := @CubeTestParams.eq_boxPairMatch
  have _ := @CubeTestParams.forestGauge_boxPairMatchedField_smul
  have _ := @CubeTestParams.IsBoxPairCentre.boxPairMatch_eq_one
  have _ := @CubeTestParams.boxPairMatchedField_apply_of_mem_entryLines
  have _ := @CubeTestParams.boxPairMatchedField_apply_of_notMem_bondsMeeting
  have _ := @CubeTestParams.boxPairMatch_apply_of_notMem
  -- the pair and the source of the third field of the chain (def:chain-fields)
  have _ := @Label.cutPairEntry_apply_eq_current
  have _ := @Label.AreSmallOld.cast_pairSource_chainCutField
  have _ := @Label.AreSmallOld.pairSource_apply_eq_zero_of_notMem
  -- the third field of the chain with parameters (def:chain-fields)
  have _ := @PairFrame.pairEntry_eq_cast
  have _ := @Label.AreSmallOld.thirdField_eq_of_cutPair
  -- the Wilson part depends on the pair on `𝖻_X^3` only (lem:wilson-part, first statement)
  have _ := @Label.AreSmallOld.wilsonPartOf_congr
  -- the fields with parameters vanish off the cubes on which they are formed (def:chain-fields)
  have _ := @DomainSeq.paramCubeField_apply_eq_zero
  have _ := @DomainSeq.paramCubeSourceField_apply_eq_zero
  have _ := @ParameterFamilies.framedField_one
  -- the conditions on the fields of the chain can be met (def:chain-fields)
  have _ := @Label.exists_chainFamilies
  have _ := @Label.AreSmallOld.exists_areBodyFrames
  have _ := @Label.AreSmallOld.AgreeOnBody.refl
  -- the hypotheses of `wilsonPartOf_congr` hold together at the trivial pair (lem:wilson-part)
  have _ := @Label.AreSmallOld.exists_isBodyDefined_areBodyFrames
  -- the first field of the chain near the boundary of its domain (lem:boundary-field-first)
  have _ := @MinimiserConstants.IsFreeDataConstants.exists_firstField_boundary
  -- the steps of the proof of prop:wilson-terms: the expansion of the action of a moved plaquette
  have _ := @norm_plaquetteActionOn_expMul_sub_le
  -- prop:wilson-terms at a general real field, whose consumer prop:lumped-real is not stated; its
  -- hypotheses on the numbers hold together, and those on the fields hold at the trivial fields
  have _ := @HasSupportMovedMinimiser.exists_wilsonTerms
  -- prop:wilson-terms at the fields of the term, by the case of a general real field, whose
  -- consumer prop:lumped-real is not stated; its hypotheses on the numbers hold together
  have _ := @HasSupportMovedMinimiser.exists_wilsonTerms_of_boxFactor_ne_zero
  have _ := @MinimiserConstants.eventually_exists_wilsonTermsNumbers
  -- and its bound tends to zero with the coupling
  have _ := @AdmissibleConstants.exists_wilsonTermsBound_le
  -- the bound (P2) of its proof, which the proof here does not use
  have _ := @norm_fderiv_actionTerm_expMul_le_of_small
  -- prop:wilson-local-complex, Step 0: the plaquettes of the real configurations of the stages near
  -- the old region; the proposition, for prop:component-integral-complex, is not stated yet
  have _ := @HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_le
  have _ := @Label.boxHalfTest_le_half_of_softChi_ne_zero
  -- prop:wilson-local-complex, Step 1: the comparison at complex data (prop:comparison)
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_isComplexComparisonMove
  -- the second line of eq:comparison, for the rows of the averages of this Step
  have _ := @HasComparisonBounds.size_le_of_rowGrowthLE
  have _ := @HasComparisonBounds.norm_gauge_sub_one_le_of_rowGrowthLE
  have _ := @DomainSeq.rowGrowthLE_of_le_spacing
  -- lem:wilson-configurations, for lem:wilson-tail-complex: a configuration at complex data against
  -- its centre, and two configurations which are moves of one centre
  have _ := @HasSupportMovedMinimiser.exists_isSmoothLayerMove_centre
  have _ := @DomainSeq.IsMovedConfig.exists_isSmoothLayerMove
  have _ := @DomainSeq.IsLayerMove.exists_relative
  -- the averages of a pair against those of the gauge field of its base, by (E3), and the
  -- configurations `U_{n,X}(M^n(𝐔))`, `c₃^full` and `U^r_0[𝐔]` against their centres
  have _ := @IsLayerPairRep.exists_isMoveOn_averages
  have _ := @IsLayerPairRep.isRegularData_averages
  have _ := @IsLayerPairRep.plaqSmallOn_averages
  have _ := @HasSupportMovedMinimiser.exists_isMovedConfig_freeConfig
  have _ := @HasSupportMovedMinimiser.exists_isMovedConfig_fullConfig
  have _ := @HasSupportMovedMinimiser.exists_isMovedConfig_boxConfig
  -- lem:wilson-configurations for these and for `c^{(0)}_X[𝐔]`: at one pair against the centres,
  -- and at two pairs with the same gauge field
  have _ := @HasSupportMovedMinimiser.exists_isWilsonCentreAt
  have _ := @HasSupportMovedMinimiser.exists_hasWilsonMoves
  have _ := @Label.AreSmallOld.HasWilsonMoves.isLayerMove
  -- the configurations of the stages at zero coordinates are the minimiser of the last stage
  have _ := @HasSupportMovedMinimiser.exists_pairLabelConfig_zero_eq
  -- the data of the stages at the averages `e^{i𝔠}V` against those at `V`
  have _ := @HasSupportMovedMinimiser.exists_labelDataFamily_eq
  -- the averages of a form on the bonds which cross a face, and the weight of the correction fields
  have _ := @SequenceOperators.Qseq_eq_zero_of_crosses
  have _ := @SequenceOperators.Qt_faceWeight
  -- the correction of a linearised average at one bond, and the derivative of the action along it
  have _ := @SequenceOperators.exists_isFaceCorrection
  have _ := @SequenceOperators.IsFaceCorrection.average_eq_zero
  have _ := @SequenceOperators.IsFaceCorrection.norm_fderiv_plaquetteActionOn_le
  -- Step A of prop:wilson-local-complex: the first variation of a part of the action of a
  -- stationary field, by the plaquettes away from the part
  have _ := @RetainedVariational.exists_norm_fderiv_plaquetteActionOn_le_of_critical_of_cut
  -- Step A of prop:wilson-local-complex: the averages and the bound of the linearised move
  have _ := @RetainedVariational.exists_Qseq_fderiv_eq_zero
  have _ := @RetainedVariational.IsSupportedComparisonOn.isPlaquetteFormBound_fderiv
  have _ := @RetainedVariational.IsSupportedComparisonOn.fderiv_mem_lie
  -- Step A of prop:wilson-local-complex: the action along the moves, to the first order in the rows
  have _ := @RetainedVariational.IsSupportedComparisonOn.norm_plaquetteActionOn_sub_le
  have _ := @RetainedVariational.IsSupportedComparisonOn.norm_plaquetteActionOn_sub_fderiv_le
  -- Step A of prop:wilson-local-complex: the first variation of the plaquettes which meet a region
  have _ := @RetainedVariational.exists_norm_fderiv_plaquetteActionOn_meetWeight_le
  -- Step A of prop:wilson-local-complex at one stage: the action of the plaquettes which meet a
  -- region where the complex rows vanish
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_meetWeight_sub_le
  -- Step A of prop:wilson-local-complex at one stage: the action of the plaquettes in a
  -- neighbourhood of the region
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_one_sub_le
  -- the first stage of the label near the old region: its layers, and the bonds far from it
  -- (Step A of prop:wilson-local-complex)
  have _ := @Label.IsSmallOld.eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero
  have _ := @Label.IsSmallOld.card_oldCollarBonds_le
  have _ := @Label.IsSmallOld.exists_distance_sum_exp_le
  -- prop:wilson-local-complex, Step A at the label: the action in W_h^{~3} at complex data
  -- which vanish near the old region
  have _ := @HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_oldNbhd_sub_le
  -- prop:wilson-local-complex, Step A: the action in W_h^{~3} with the coupling function
  have _ := @HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_oldNbhd_weight_sub_le
  -- prop:wilson-local-complex, Step 1: the first stage at the averages e^{ic}V is a move of the
  -- one at V, with the rows of IsFirstStageMove
  have _ := @HasSupportMovedMinimiser.exists_isFirstStageMove
  -- prop:wilson-local-complex, Step A: the action in W_h^{~3} at e^{ic}V and at V
  have _ := @HasSupportMovedMinimiser.exists_norm_action_labelConfigFamily_sub_le
  -- prop:wilson-local-complex, Step A: the action of the background of the box in W_h^{~3}
  have _ := @HasSupportMovedMinimiser.exists_norm_action_pairBoxConfig_sub_le
  -- the lumped action on the polydisc of the data, and its part of the order at least two
  -- (`prop:wilson-local-complex`, (B2))
  have _ := @HasSupportMovedMinimiser.exists_quadraticTail_action_sub_le
  -- the first order of the action on X in the fields of the stages vanishes, at every average
  -- (`prop:wilson-local-complex`, (B1)(i))
  have _ := @HasSupportMovedMinimiser.exists_hasFDerivAt_lumpedAction_stage
  -- the first order of the action in B' near W_h^{~2} on the plaquettes outside W_h^{~3}, and in
  -- B' away from it and B_j on those inside (`prop:wilson-local-complex`, (B1)(iii), (iv))
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_oldNbhd_le
  -- the first order of the action with the weights g_n^{-2}, e(p) of the plaquettes inside and
  -- outside W_h^{~3} (`prop:wilson-local-complex`, (B1)(iii)-(v))
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_weight_le
  -- the first order of the action outside W_h^{~3}, up to that on all of X in the direction B'
  -- away from W_h^{~2} (`prop:wilson-local-complex`, (B1), the sum of (i), (iii)-(v))
  have _ := @HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_farWeight_le
  -- the second field near the boundary of its domain (lem:boundary-field-second)
  have _ := @exists_secondField_boundary
  -- the third field near the boundary of its domain (lem:boundary-field-third)
  have _ := @Label.AreSmallOld.exists_unit_thirdField_le
  have _ := @Label.AreSmallOld.thirdField_boundary_hypotheses_one
  -- the statements on a link of a chain (lem:collar-flow, lem:chain-link)
  have _ := @MinimiserConstants.CollarFlow
  have _ := @MinimiserConstants.ChainLink
  have _ := @LocalisedSetting.exists_isBoundaryCutoff
  -- the first configuration of the chain over a base (prop:first-configuration)
  have _ := @MinimiserConstants.IsFreeDataConstants.exists_isFirstConfig
  have _ := @Label.AreSmallOld.exists_isFirstCentre_isFirstArgument_one
  -- the sequences of the second and of the third link (lem:second-sequence, lem:third-sequence)
  have _ := @Label.AreSmallOld.isRefinement_secondSetting
  have _ := @Label.AreSmallOld.isSupport_outerSetting
  have _ := @Label.AreSmallOld.exists_end_or_mem_bondsWithin_secondSetting
  have _ := @Label.AreSmallOld.isHoleRefinement_thirdSetting
  -- the function `θ_∂` of the second link (prop:second-configuration(iv))
  have _ := @exists_isHoleCutoff
  -- the field in a box and the form `𝒜°` (prop:second-configuration(i), (iv))
  have _ := @gauge_eq_expU_frameForm
  have _ := @unitNorm_frameForm_le
  have _ := @sq_mul_gradIncrement_frameForm_le
  have _ := @gauge_expMul_innerForm
  have _ := @innerForm_mem
  have _ := @innerForm_eq_zero
  have _ := @unitNorm_innerForm_le
  have _ := @sq_mul_gradIncrement_innerForm_le
  -- the two gauges of a box (eq:box-gauges-close)
  have _ := @CubeSystem.IsFreeDataRegion.exists_boxGauges_close
  -- the averages of a minimiser at complex data (prop:second-configuration)
  have _ := @DomainSeq.exists_complexAverages_minimiserAt_eq
  -- the gauged move of a transform (lem:gauged-covariance)
  have _ := @DomainSeq.exists_gaugedMove_gauge
  -- the bonds of the second link and the blocks of a sequence (prop:second-configuration)
  have _ := @Label.AreSmallOld.notMem_siteNbhd_of_notMem_bondsWithin_chainReducedRegion
  have _ := @Label.AreSmallOld.exists_bondCells_subset_treatedBox
  have _ := @Label.AreSmallOld.mem_bondsWithin_chainReducedRegion_of_lt
  have _ := @Label.AreSmallOld.notMem_bondsWithin_chainReducedRegion_self
  have _ := @Label.AreSmallOld.mem_layerBonds_newSeqOn_of_chainOuterSeq
  have _ := @CubeSystem.bondCells_subset_siteNbhd_six
  have _ := @Label.AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_mem_boundaryBonds
  have _ := @Label.AreSmallOld.sc_chainOuterSeq_eq_of_mem_boundaryBonds
  have _ := @DomainSeq.gaugedMove_congr_seq
  -- the data of the second configuration as those of a link (prop:second-configuration)
  have _ := @Label.AreSmallOld.IsSecondFrame.exists_secondExponent
  have _ := @Label.AreSmallOld.IsSecondFrame.linkData_eq_transform
  -- the first configuration in the domain of the second (prop:second-configuration)
  have _ := @Label.AreSmallOld.IsFirstArgument.isFirstFrame
  -- the gauges of the reference field in the boxes (prop:second-configuration (b))
  have _ := @IsBoxFrame.gauge_frameForm
  have _ := @Label.AreSmallOld.exists_boxFrames
  -- the frame of the second link (prop:second-configuration)
  have _ := @Label.AreSmallOld.exists_isSecondBoxes
  have _ := @Label.AreSmallOld.exists_isSecondFrame
  -- the bounds (i) of the second link, and the field of the first link in its norms
  have _ := @Label.AreSmallOld.IsFirstFrame.innerForm_le
  have _ := @Label.AreSmallOld.IsFirstConfig.weightedUnitNorm_le
  -- the transformations into the axial gauge (lem:collar-flow, prop:second-configuration)
  have _ := @CoreLean.WilsonLoop.LocalisedSetting.exists_norm_gauge_sub_one_le
  -- the outer bonds of the second link (prop:second-configuration)
  have _ := @CoreLean.WilsonLoop.Label.AreSmallOld.exists_gaugedMove_eq_gauge_of_mem_boundaryBonds
  -- the transformation (iii) and the hypotheses of the second link (prop:second-configuration)
  have _ := @Label.AreSmallOld.IsFirstFrame.exists_secondTransform_eq
  have _ := @Label.AreSmallOld.secondReference_mem
  have _ := @Label.AreSmallOld.IsFirstFrame.norm_Ad_le
  have _ := @Label.AreSmallOld.IsSecondFrame.isLinkArgument
  -- the hypotheses of the first proposition at the centre (prop:second-configuration)
  have _ := @CoreLean.WilsonLoop.LocalisedSetting.IsFlowBase.congr
  have _ := @Label.AreSmallOld.exists_isFirstArgument_arguments
  -- the regular data of the second link (prop:second-configuration)
  have _ := @Label.AreSmallOld.exists_isLinkCentre_secondLink
  -- the second configuration of the chain in one setting (`prop:second-configuration`)
  have _ := @WilsonLoop.Label.AreSmallOld.IsFirstConfig.isSecondConfig
  -- the data of the second link at a pair (`prop:second-configuration`)
  have _ := @WilsonLoop.Label.AreSmallOld.exists_isSecondSource
  -- what the second link uses of the first configuration (`prop:second-configuration`)
  have _ := @WilsonLoop.MinimiserConstants.exists_isFirstOutput
  have _ := @WilsonLoop.MinimiserConstants.IsCollarFlowConstants.hasCollarFlow_secondSetting
  have _ := @WilsonLoop.MinimiserConstants.IsChainLinkConstants.hasChainLink_secondSetting
  have _ := @WilsonLoop.Label.AreSmallOld.IsFirstCentre.chainStep_secondSetting_eq_one
  trivial

end CoreLean.WilsonLoop
