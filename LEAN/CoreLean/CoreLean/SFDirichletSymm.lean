/-
The symmetry of the operators of a Dirichlet domain (BALABAN_CORE.tex, the remark after `def:landau-operators`) with the
compression of the block operator onto the functions on `𝐁_D`: the block inverse, `R_D`, `DR_DD^*`, `Δ_{𝖺,D}` on the
compressed forms, and `G_D` are symmetric; the proofs are those of `SequenceSymmetry` with `π_B` (`piB`), which is
symmetric for the pairing of the functions on `𝐁`.

* `piB_symm`, `UnitMD`, `MinvD_symm`, `RsD_symm`, `DRDD_symm`, `DAD_symm`, `GsD_symm`.
-/
module

public import CoreLean.SFDirichletOps
public import CoreLean.SequenceSymmetry

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SequenceIndex ConcretePairing SequenceAverages SequenceOperators CompressedInverse PairConcrete
  CriticalSequence SequenceSymmetry

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

/-- `π_B` is symmetric for the pairing of the functions on `𝐁`. -/
lemma piB_symm (u v : BPt S → Mat) : pairB S N (piB S hG d.ΩD u) v = pairB S N u (piB S hG d.ΩD v) := by
  simp only [pairB, CriticalConcrete.pairF, wpair_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [piB_apply, piB_apply]
  split_ifs
  · rw [ntr_proj_symm hG]
  · simp [ntr]

/-- The hypothesis that `(Q'G'^2Q'^*)^{-1}` exists on the compressed functions on `𝐁_D`. -/
abbrev UnitMD : Prop := IsUnit (ckern (piB S hG d.ΩD)
  (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U) (QpseqStar S d.inN d.log d.U)))

lemma MinvD_symm (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (u v : BPt S → Mat) :
    pairB S N (cinv (piB S hG d.ΩD) (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U)
      (QpseqStar S d.inN d.log d.U)) u) v =
    pairB S N u (cinv (piB S hG d.ΩD) (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U)
      (QpseqStar S d.inN d.log d.U)) v) :=
  cinv_symm _ (piB_idem S hG d.ΩD) (piB_symm S hG d) (fun a b _ _ => Mop_symm S hG d hK0 a b) hKM u v

lemma RsD_symm (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (l l' : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) (RsD S hG d.inN d.log d.U d.aa d.ΩD l) l' =
      pairForm0 (aC S) l (RsD S hG d.inN d.log d.U d.aa d.ΩD l') := by
  set G' := Gp S hG d.inN d.log d.U d.aa d.ΩD
  set Qp := Qpseq S d.inN d.log d.U
  set Qps := QpseqStar S d.inN d.log d.U
  set Mi := cinv (piB S hG d.ΩD) (Mop G' Qp Qps)
  have hX : ∀ l l', pairForm0 (aC S) (G' (Qps (Mi (Qp (G' l))))) l' =
      pairForm0 (aC S) l (G' (Qps (Mi (Qp (G' l'))))) := fun l l' => by
    calc pairForm0 (aC S) (G' (Qps (Mi (Qp (G' l))))) l' = pairForm0 (aC S) (Qps (Mi (Qp (G' l)))) (G' l') :=
          Gp_symm S hG d hK0 _ _
      _ = pairB S N (Mi (Qp (G' l))) (Qp (G' l')) := QpseqStar_spec S _ _ _ _ _
      _ = pairB S N (Qp (G' l)) (Mi (Qp (G' l'))) := MinvD_symm S hG d hK0 hKM _ _
      _ = pairB S N (Mi (Qp (G' l'))) (Qp (G' l)) := wpair_symm _ _ _
      _ = pairForm0 (aC S) (Qps (Mi (Qp (G' l')))) (G' l) := (QpseqStar_spec S _ _ _ _ _).symm
      _ = pairForm0 (aC S) (G' (Qps (Mi (Qp (G' l'))))) l := (Gp_symm S hG d hK0 _ _).symm
      _ = pairForm0 (aC S) l (G' (Qps (Mi (Qp (G' l'))))) := pairForm0_symm _ _ _
  show pairForm0 (aC S) (piF0 hG d.ΩD l - G' (Qps (Mi (Qp (G' l))))) l' =
    pairForm0 (aC S) l (piF0 hG d.ΩD l' - G' (Qps (Mi (Qp (G' l')))))
  rw [map_sub, LinearMap.sub_apply, map_sub, piF0_symm hG d.ΩD, hX]

lemma DRDD_symm (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (A B : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (D0L (aC S) d.U (RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U A))) B =
      pairForm1 (aC S) A (D0L (aC S) d.U (RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U B))) := by
  set R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  calc pairForm1 (aC S) (D0L (aC S) d.U (R (Ds1L (aC S) d.U A))) B
      = pairForm0 (aC S) (R (Ds1L (aC S) d.U A)) (Ds1L (aC S) d.U B) := D0L_transpose _ _ _ _
    _ = pairForm0 (aC S) (Ds1L (aC S) d.U A) (R (Ds1L (aC S) d.U B)) := RsD_symm S hG d hK0 hKM _ _
    _ = pairForm0 (aC S) (R (Ds1L (aC S) d.U B)) (Ds1L (aC S) d.U A) := pairForm0_symm _ _ _
    _ = pairForm1 (aC S) (D0L (aC S) d.U (R (Ds1L (aC S) d.U B))) A := (D0L_transpose _ _ _ _).symm
    _ = pairForm1 (aC S) A (D0L (aC S) d.U (R (Ds1L (aC S) d.U B))) := pairForm1_symm _ _ _

lemma DAD_symm (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d) (A B : Form1 N (SequenceAverages.N0 S))
    (hA : piF1 hG d.ΩD A = A) (hB : piF1 hG d.ΩD B = B) :
    pairForm1 (aC S) (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) A) B =
      pairForm1 (aC S) A (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) B) := by
  simp only [DeltaAD, LinearMap.add_apply, map_add, LinearMap.comp_apply]
  rw [hess_symm S hG d A B hA hB, constraintOp_symm S d A B, DRDD_symm S hG d hK0 hKM A B]

/-- **`G_D` is symmetric** for the pairing of `1`-forms. -/
lemma GsD_symm (hK0 : UnitG' S hG d) (hKM : UnitMD S hG d)
    (hKG : IsUnit (ckern (piF1 hG d.ΩD) (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S))))
    (A B : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) A) B =
      pairForm1 (aC S) A (GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) B) :=
  cinv_symm _ (piF1_idem hG d.ΩD) (piF1_symm hG d.ΩD _) (fun a b ha hb => DAD_symm S hG d hK0 hKM a b ha hb) hKG A B

end SFBounds
end CoreLean

end
