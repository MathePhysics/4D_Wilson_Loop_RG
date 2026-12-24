module

public import CoreLean.WalkTA7a
public import CoreLean.WalkW2Holo
public import CoreLean.RelativeAverageAnalytic

@[expose] public section

/-! # Holomorphy of the transposed walk terms `k ↦ (0, a₀G'^T_ωD^*_{𝐔,μ}k, 0)`

BALABAN_CORE.tex, l. 9826 ((W2) of the second statement of `lem:scalar-walk-expansion`). Along a complex-linear family
of moves `w ↦ (Quad.move U (v + φw)).U` the links of the configuration are holomorphic (`move_link_analyticAt`), so
the backward difference `D^*_{𝐔,μ}` is (`DbwL_move_analyticAt`, from `Dbw_analyticAt_of_links`); the transposed walk
term is holomorphic wherever the walk term is (`walkT_analyticAt`), and the operator `k ↦ (0, a₀G'^T_ωD^*k, 0)` is the
composition of `a₀G'^T_ωD^*` with a fixed embedding (`prodMid_analyticAt`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The links of the moved configuration are holomorphic along a complex-linear family of moves.** -/
lemma move_link_analyticAt (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) (μ : Fin 4) (z : Fine) :
    AnalyticAt ℂ (fun w => ((Quad.move U (v + φ w)).U μ z : Mat)) 0 := by
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have hB : AnalyticAt ℂ (fun w : W => a0c • (v + φ w).1) 0 := by
    have h0 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
    have h1 : AnalyticAt ℂ (fun w : W => (v + φ w).1) 0 :=
      ((ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S))
        (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))).analyticAt
        _).comp h0
    exact h1.fun_const_smul (c := a0c)
  exact (RelativeAverage.moveC_analyticAt U (a0c • (v + φ 0).1) μ z).comp_of_eq hB rfl

/-- **The backward difference is holomorphic along a complex-linear family of moves.** -/
lemma DbwL_move_analyticAt (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) (μ : Fin 4) :
    AnalyticAt ℂ (fun w => eclm (DbwL S (Quad.move U (v + φ w)).U μ)) 0 := by
  refine eclm_analyticAt fun g => ?_
  refine analyticAt_pi_iff.2 fun x => ?_
  have h := Dbw_analyticAt_of_links (1 : ℂ) (U := fun w => (Quad.move U (v + φ w)).U) (f := fun _ => g)
    (move_link_analyticAt U v φ) (fun _ => analyticAt_const) μ x
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  exact (DbwL_apply S (Quad.move U (v + φ w)).U μ g x).symm

omit [NeZero N] in
/-- The operator `T ↦ (0, T, 0)`. -/
lemma prodMid_eq {E F F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (T : E →L[ℂ] F) :
    (0 : E →L[ℂ] F₂).prod (T.prod (0 : E →L[ℂ] F₁)) =
      ((0 : F →L[ℂ] F₂).prod ((ContinuousLinearMap.id ℂ F).prod (0 : F →L[ℂ] F₁))).comp T := by
  ext x <;> simp

omit [NeZero N] in
/-- **`T ↦ (0, T, 0)` preserves holomorphy.** -/
lemma prodMid_analyticAt {E F F₁ F₂ W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {T : W → E →L[ℂ] F} {w₀ : W} (hT : AnalyticAt ℂ T w₀) :
    AnalyticAt ℂ (fun w => (0 : E →L[ℂ] F₂).prod ((T w).prod (0 : E →L[ℂ] F₁))) w₀ := by
  let ι : F →L[ℂ] F₂ × F × F₁ := (0 : F →L[ℂ] F₂).prod ((ContinuousLinearMap.id ℂ F).prod (0 : F →L[ℂ] F₁))
  have heq : (fun w => (0 : E →L[ℂ] F₂).prod ((T w).prod (0 : E →L[ℂ] F₁))) = fun w => ι.comp (T w) :=
    funext fun w => prodMid_eq (T w)
  rw [heq]
  exact (ContinuousLinearMap.compL ℂ E F (F₂ × F × F₁) ι).analyticAt _ |>.comp hT

end CoreLean.WalkFamilies
