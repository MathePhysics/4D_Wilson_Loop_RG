module

public import CoreLean.WalkTA1
public import CoreLean.SFAnalyticOps
public import CoreLean.SequenceSymmetry
public import CoreLean.PairDirichletBackgroundOperatorAnalytic

@[expose] public section

/-! # The transposition for the trace pairing and the holomorphy of the transposed walks

BALABAN_CORE.tex, l. 9826 ((W2) of the second statement of `lem:scalar-walk-expansion`). The trace pairing `P₀` of the
sources is nondegenerate and symmetric, so every operator `T` has a transpose `Tᵀ` with `P₀(Tᵀv, w) = P₀(v, Tw)`
(`transpP`, from `leftAdjointOfNondegenerate`), linear in `T` and hence continuous on the finite-dimensional space of
operators (`transpC`). The transposed walk term is the transpose of the walk term (`walkT_eq_transpP`, from
`scalar_dirichlet_walk_transpose_pairing`), so it is holomorphic wherever the walk term is (`walkT_analyticAt`). -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse SFAnalytic SequenceSymmetry
open scoped Matrix.Norms.L2Operator

section Transpose

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transpose of an operator for the trace pairing.** -/
noncomputable def transpP (T : Module.End ℂ (Site n → Mat)) : Module.End ℂ (Site n → Mat) :=
  (P0 (N := N) (n := n)).leftAdjointOfNondegenerate P0_nondeg T

lemma transpP_spec (T : Module.End ℂ (Site n → Mat)) (v w : Site n → Mat) :
    P0 (transpP T v) w = P0 v (T w) :=
  LinearMap.BilinForm.isAdjointPairLeftAdjointOfNondegenerate _ _ T v w

/-- The transpose is the only operator with the property of the transpose. -/
lemma transpP_unique {T S : Module.End ℂ (Site n → Mat)} (h : ∀ v w, P0 (S v) w = P0 v (T w)) :
    S = transpP T := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.1
  refine P0_nondeg.1 _ fun w => ?_
  rw [map_sub, LinearMap.sub_apply, h, transpP_spec, sub_self]

/-- **The transpose in a basis and its dual basis**: `Tᵀv = Σ_i P₀(v, Tb_i) d_i`. -/
lemma transpP_apply_eq (T : Module.End ℂ (Site n → Mat)) (v : Site n → Mat) :
    let b := Module.finBasis ℂ (Site n → Mat)
    let d := (P0 (N := N) (n := n)).dualBasis P0_nondeg b
    transpP T v = ∑ i, P0 v (T (b i)) • d i := by
  intro b d
  conv_lhs => rw [← d.sum_repr (transpP T v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply, transpP_spec]

open SFAnalytic in
/-- **The transposes of a holomorphic family of operators are holomorphic.** -/
lemma transpP_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E → Module.End ℂ (Site n → Mat)} {p₀ : E} (h : AnalyticAt ℂ (fun p => eclm (T p)) p₀) :
    AnalyticAt ℂ (fun p => eclm (transpP (T p))) p₀ := by
  refine eclm_analyticAt fun v => ?_
  let b := Module.finBasis ℂ (Site n → Mat)
  let d := (P0 (N := N) (n := n)).dualBasis P0_nondeg b
  have he : (fun p => transpP (T p) v) = fun p => ∑ i, P0 v (T p (b i)) • d i := funext fun p =>
    transpP_apply_eq (T p) v
  rw [he]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hTi : AnalyticAt ℂ (fun p => T p (b i)) p₀ :=
    (clm_apply_analyticAt h analyticAt_const).congr (Filter.Eventually.of_forall fun p => rfl)
  have hs : AnalyticAt ℂ (fun p => P0 v (T p (b i))) p₀ :=
    analyticAt_linearMap_apply (T := fun _ => P0 v) (fun _ => analyticAt_const) hTi
  exact hs.smul analyticAt_const

end Transpose

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The transposed walk term is the transpose of the walk term.** -/
lemma walkT_eq_transpP (U : Config N (SequenceAverages.N0 S)) (q : Cube) (l : List Cube) :
    scalarDirichletWalkTLinear hM hR hme heM hD U q l =
      transpP (WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l) := by
  refine transpP_unique fun v w => ?_
  rw [scalar_dirichlet_walkT_linear_apply, pairForm0_symm,
    ← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD U q l w v, pairForm0_symm]

omit [NeZero N] in
/-- **The transposed walk terms are holomorphic wherever the walk terms are.** -/
lemma walkT_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : E → Config N (SequenceAverages.N0 S))
    (p₀ : E) (q : Cube) (l : List Cube)
    (h : AnalyticAt ℂ (fun p => eclm (WalksG.walkTerm (DeltaS S.toDomSeq (U p) (Wf S (U p)))
      (hCDir (N := N) S hM hR hD)
      (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD (U p) r))
      q l)) p₀) :
    AnalyticAt ℂ (fun p => eclm (scalarDirichletWalkTLinear hM hR hme heM hD (U p) q l)) p₀ := by
  have heq : (fun p => eclm (scalarDirichletWalkTLinear hM hR hme heM hD (U p) q l)) =
      fun p => eclm (transpP (WalksG.walkTerm (DeltaS S.toDomSeq (U p) (Wf S (U p)))
        (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD (U p) r))
        q l)) := by
    funext p
    rw [walkT_eq_transpP]
  rw [heq]
  exact transpP_analyticAt h

end CoreLean.WalkLocal
