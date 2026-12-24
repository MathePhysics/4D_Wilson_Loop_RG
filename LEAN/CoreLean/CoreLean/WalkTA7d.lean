module

public import CoreLean.WalkTA7b
public import CoreLean.WalkTA7c

@[expose] public section

/-! # Holomorphy of the transposed walk terms along the moved quadruples

BALABAN_CORE.tex, l. 9826 ((W2) of the second statement of `lem:scalar-walk-expansion`). The reversed walk has the
same cubes as the walk, so the same set `X(ω)` (`scalarWalkRev_X`), and admissibility on the one is admissibility on
the other. Where the walk term `a₀²G'_ω` is holomorphic along `w ↦ Quad.move U (v + φw)` (`walk_holo`), so is its
transpose (`walkT_analyticAt`); the backward difference is (`DbwL_move_analyticAt`), hence so is the product
`a₀G'^T_ωD^*_{𝐔,μ}` and its embedding `k ↦ (0, a₀G'^T_ωD^*k, 0)` (`transposed_holo`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The reversed walk covers the same set as the walk.** -/
lemma scalarWalkRev_X {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc) :
    (scalarWalkRev hD RW hwide q l hq hc).X = (scalarWalk hD RW hwide q l hq hc).X := by
  ext x
  simp only [RWalk.X, Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc', hx⟩
    exact ⟨c, List.mem_reverse.1 hc', hx⟩
  · rintro ⟨c, hc', hx⟩
    exact ⟨c, List.mem_reverse.2 hc', hx⟩

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **(W2) holomorphy of the transposed walk terms** `k ↦ (0, a₀G'^T_ωD^*_{𝐔,μ}k, 0)` along `w ↦ Quad.move U (v + φw)`,
wherever the walk term `a₀²G'_ω` is holomorphic along it. -/
theorem transposed_holo {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (μ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (h : AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • WalksG.walkTerm
        (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0) :
    AnalyticAt ℂ (fun w =>
      (0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (((SequenceAverages.a0 S : ℝ) : ℂ) •
          scalarDirichletWalkTLinear hM hR hme heM hD (Quad.move U (v + φ w)).U q l *
            DbwL S (Quad.move U (v + φ w)).U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) 0 := by
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha : a0c ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
  have h1 : AnalyticAt ℂ (fun w => eclm (WalksG.walkTerm
      (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
      (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
        (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0 := by
    refine (h.const_smul (c := (a0c ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun w => ?_)
    ext f : 1
    simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, eclm_apply, smul_smul, a0c, inv_mul_cancel₀ (pow_ne_zero 2 ha), one_smul]
  have h2 := walkT_analyticAt hM hR hme heM hD (fun w => (Quad.move U (v + φ w)).U) 0 q l h1
  have h3 := DbwL_move_analyticAt U v φ μ
  have h4 : AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap (a0c •
      scalarDirichletWalkTLinear hM hR hme heM hD (Quad.move U (v + φ w)).U q l *
        DbwL S (Quad.move U (v + φ w)).U μ)) 0 := by
    refine ((h2.const_smul (c := a0c)).mul h3).congr (Filter.Eventually.of_forall fun w => ?_)
    ext f : 1
    simp only [Pi.mul_apply, Pi.smul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      LinearMap.coe_toContinuousLinearMap', eclm_apply, mul_apply_eq_comp, LinearMap.smul_apply]
  exact prodMid_analyticAt h4

end CoreLean.WalkFamilies
