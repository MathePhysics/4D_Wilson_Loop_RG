import CoreLean.WilsonLoop.Core.CompressedInverseRetract
import CoreLean.WilsonLoop.Core.RetainedLayerInverse

/-!
# Axiom guards: CoreRetainedOperators

The guards of the identification of upstream's two formalisations of the operators of
`def:landau-operators` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`): the compressed inverse
through a model of the range of the projection (`Core/CompressedInverseRetract.lean`) and the
retained layer inverse as a compressed inverse (`Core/RetainedLayerInverse.lean`).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of the
declaration changes.
-/

/-! ### `Core.CompressedInverseRetract` -/

/--
info: 'CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp_of_eq

/--
info: 'CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp_of_eq

/--
info: 'CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp

/--
info: 'CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp

/-! ### `Core.RetainedLayerInverse` -/

/--
info: 'CoreLean.SequenceOperators.piFunOn_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piFunOn_idem

/--
info: 'CoreLean.SequenceOperators.piFunOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piFunOn_univ

/--
info: 'CoreLean.SequenceOperators.piF0_eq_piFunOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piF0_eq_piFunOn

/--
info: 'CoreLean.SequenceOperators.piFunOn_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piFunOn_symm

/--
info: 'CoreLean.SFBounds.piB_eq_piFunOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFBounds.piB_eq_piFunOn

/--
info: 'CoreLean.BlockFormDirichlet.retainedLayerBonds_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockFormDirichlet.retainedLayerBonds_univ

/--
info: 'CoreLean.WalkLocal.retainedLayerExtendL_eq_extendLayerData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerExtendL_eq_extendLayerData

/--
info: 'CoreLean.WalkLocal.kerLin_retainedLayerGreenKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.kerLin_retainedLayerGreenKernel

/--
info: 'CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_iff

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_eq_cinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_eq_cinv

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_univ

/--
info: 'CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_univ_iff
