import CoreLean.WilsonLoop.ForMathlib.Algebra.DirectSum.LinearMap
import CoreLean.WilsonLoop.ForMathlib.Analysis.Fourier.FiniteAbelian.CharacterIdempotents
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Basic
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Isotypic
import CoreLean.WilsonLoop.ForMathlib.RingTheory.Idempotents

/-!
# Axiom guards: characters, isotypic components and Bloch cosets

`#guard_msgs` checks of `#print axioms` for the representation theory of finite abelian groups
used by the Bloch decomposition of the fields on a torus (Supplement `S-sec:symbols`, "Cosets"):
the determinant of a map which respects a direct sum, complete orthogonal idempotents,
intertwining maps, the character idempotents of the group algebra and isotypic components
(`ForMathlib/Algebra/DirectSum/LinearMap.lean`, `ForMathlib/RingTheory/Idempotents.lean`,
`ForMathlib/Analysis/Fourier/FiniteAbelian/`, `ForMathlib/RepresentationTheory/`).
None of them rests on `sorryAx`.  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Algebra.DirectSum.LinearMap` -/

/--
info: 'Matrix.det_blockDiagonal'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.det_blockDiagonal'

/--
info: 'LinearMap.det_eq_prod_det_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_eq_prod_det_restrict

/-! ### `ForMathlib.RingTheory.Idempotents` -/

/--
info: 'OrthogonalIdempotents.sum_fiberwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthogonalIdempotents.sum_fiberwise

/--
info: 'CompleteOrthogonalIdempotents.sum_fiberwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompleteOrthogonalIdempotents.sum_fiberwise

/--
info: 'OrthogonalIdempotents.range_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthogonalIdempotents.range_sum

/--
info: 'Commute.mapsTo_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Commute.mapsTo_range

/--
info: 'CompleteOrthogonalIdempotents.isInternal_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompleteOrthogonalIdempotents.isInternal_range

/--
info: 'CompleteOrthogonalIdempotents.det_eq_prod_det_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompleteOrthogonalIdempotents.det_eq_prod_det_restrict

/--
info: 'LinearMap.det_restrict_eq_one_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_restrict_eq_one_of_eq_zero

/-! ### `ForMathlib.RepresentationTheory.Basic` -/

/--
info: 'Representation.isIntertwiningMap_iff_comp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isIntertwiningMap_iff_comp

/--
info: 'Representation.isIntertwiningMap_iff_commute' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isIntertwiningMap_iff_commute

/--
info: 'Representation.IsIntertwiningMap.comp_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.IsIntertwiningMap.comp_eq

/--
info: 'Representation.IsIntertwiningMap.comp_monoidHom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.IsIntertwiningMap.comp_monoidHom

/--
info: 'Representation.IsIntertwiningMap.comp_asAlgebraHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.IsIntertwiningMap.comp_asAlgebraHom

/--
info: 'Representation.IsIntertwiningMap.apply_asAlgebraHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.IsIntertwiningMap.apply_asAlgebraHom

/--
info: 'Representation.commute_asAlgebraHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.commute_asAlgebraHom

/--
info: 'Representation.asAlgebraHom_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.asAlgebraHom_comp

/--
info: 'Representation.asAlgebraHom_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.asAlgebraHom_comp_apply

/--
info: 'Representation.isIntertwiningMap_comp_subtype_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isIntertwiningMap_comp_subtype_iff

/-! ### `ForMathlib.Analysis.Fourier.FiniteAbelian.CharacterIdempotents` -/

/--
info: 'AddChar.idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.idempotent

/--
info: 'AddChar.idempotent_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.idempotent_eq_sum

/--
info: 'AddChar.coeff_sum_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.coeff_sum_idempotent

/--
info: 'AddChar.coeff_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.coeff_idempotent

/--
info: 'AddChar.single_mul_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.single_mul_idempotent

/--
info: 'AddChar.lift_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.lift_idempotent

/--
info: 'AddChar.mapDomain_idempotent_mul_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.mapDomain_idempotent_mul_idempotent

/--
info: 'AddChar.idempotent_mul_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.idempotent_mul_idempotent

/--
info: 'AddChar.orthogonalIdempotents_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.orthogonalIdempotents_idempotent

/--
info: 'AddChar.idempotent_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.idempotent_zero

/--
info: 'AddChar.sum_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.sum_idempotent

/--
info: 'AddChar.completeOrthogonalIdempotents_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.completeOrthogonalIdempotents_idempotent

/--
info: 'AddChar.mapDomain_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.mapDomain_idempotent

/--
info: 'AddChar.sum_idempotent_eq_mapDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.sum_idempotent_eq_mapDomain

/--
info: 'AddChar.realIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.realIdempotent

/--
info: 'AddChar.realIdempotent_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.realIdempotent_empty

/--
info: 'AddChar.map_ofReal_realIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.map_ofReal_realIdempotent

/--
info: 'AddChar.isIdempotentElem_realIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.isIdempotentElem_realIdempotent

/--
info: 'AddChar.realIdempotent_eq_mapDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.realIdempotent_eq_mapDomain

/--
info: 'AddChar.completeOrthogonalIdempotents_realIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AddChar.completeOrthogonalIdempotents_realIdempotent

/-! ### `ForMathlib.RepresentationTheory.Isotypic` -/

/--
info: 'Representation.isotypic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isotypic

/--
info: 'Representation.mem_isotypic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.mem_isotypic

/--
info: 'Representation.asAlgebraHom_apply_of_mem_isotypic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.asAlgebraHom_apply_of_mem_isotypic

/--
info: 'Representation.mapsTo_isotypic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.mapsTo_isotypic

/--
info: 'Representation.isotypic_eq_iInf_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isotypic_eq_iInf_eigenspace

/--
info: 'Representation.isotypic_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isotypic_zero

/--
info: 'Representation.isotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isotypicProj

/--
info: 'Representation.isotypicProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isotypicProj_apply

/--
info: 'Representation.commute_isotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.commute_isotypicProj

/--
info: 'Representation.isotypicProj_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isotypicProj_zero

/--
info: 'Representation.orthogonalIdempotents_isotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.orthogonalIdempotents_isotypicProj

/--
info: 'Representation.range_isotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.range_isotypicProj

/--
info: 'Representation.completeOrthogonalIdempotents_isotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.completeOrthogonalIdempotents_isotypicProj

/--
info: 'Representation.isInternal_isotypic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isInternal_isotypic

/--
info: 'Representation.det_eq_prod_det_isotypic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.det_eq_prod_det_isotypic

/--
info: 'Representation.isotypicProj_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isotypicProj_comp

/--
info: 'Representation.realIsotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.realIsotypicProj

/--
info: 'Representation.realIsotypicProj_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.realIsotypicProj_empty

/--
info: 'Representation.isIdempotentElem_realIsotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.isIdempotentElem_realIsotypicProj

/--
info: 'Representation.completeOrthogonalIdempotents_realIsotypicProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Representation.completeOrthogonalIdempotents_realIsotypicProj

/--
info: 'Representation.commute_realIsotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.commute_realIsotypicProj

/--
info: 'Representation.det_eq_prod_det_realIsotypic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.det_eq_prod_det_realIsotypic

/--
info: 'Representation.realIsotypicProj_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.realIsotypicProj_eq_comp

/--
info: 'Representation.map_asAlgebraHom_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.map_asAlgebraHom_ofReal

/--
info: 'Representation.map_realIsotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.map_realIsotypicProj

/--
info: 'Representation.range_realIsotypicProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.range_realIsotypicProj

/--
info: 'Representation.mem_range_realIsotypicProj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Representation.mem_range_realIsotypicProj_iff
