module

public import CoreLean.GD14
public import CoreLean.VW4d1
public import CoreLean.MW2e1

@[expose] public section

/-! # `lem:minimiser-walks`: the transpose identity for the actual operators

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iii) (l. 10427): `s ↦ (QG_πQ^*)^{-1}QG_πf_s` is `H^Tf_s`, i.e.
`⟨ν, (QG_πQ^*)^{-1}QG_πA⟩ = ⟨Hν, A⟩` with `H = G_πQ^*(QG_πQ^*)^{-1}`, because `G_π` and `(QG_πQ^*)^{-1}` are symmetric
and `Q^*` is the transpose of `Q`. The compressed inverses of the formalisation vanish where the compressed kernel is not
invertible (`cinv = Π·Ring.inverse(·)`), so every symmetry holds at every quadruple (`cinv_symm_all`): `G'` (`Gp`), the block
operator and its inverse on `𝐁_D`, `R_D`, `DR_DD^*`, `Δ_{𝖺,D}` on the compressed forms, and `G_π`.
* `cinv_symm_all`, `Gp_symm_all`, `Mop_symm_all`, `MinvD_symm_all`, `RsD_symm_all`, `DRDD_symm_all`, `DAD_symm_all`,
  `gpiD_symm`, `qgq_symm`, `qgqInv_symm`, `minimiser_transpose`. -/

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

namespace CompressedInverse

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {P T : Module.End ℂ V}

/-- **A compressed inverse of a symmetric operator is symmetric**, invertible or not (it is `0` if the compressed kernel is
not invertible). -/
theorem cinv_symm_all (B : LinearMap.BilinForm ℂ V) (hP : ∀ x, P (P x) = P x) (hPs : ∀ x y, B (P x) y = B x (P y))
    (hT : ∀ a b, P a = a → P b = b → B (T a) b = B a (T b)) (x y : V) :
    B (cinv P T x) y = B x (cinv P T y) := by
  by_cases hK : IsUnit (ckern P T)
  · exact cinv_symm B hP hPs hT hK x y
  · have h0 : cinv P T = 0 := by simp only [cinv, Ring.inverse_non_unit _ hK, mul_zero]
    simp only [h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end CompressedInverse

namespace SFBounds

open Lattices SequenceIndex ConcretePairing SequenceAverages SequenceOperators CompressedInverse PairConcrete
  CriticalSequence SequenceSymmetry

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

lemma Gp_symm_all (l l' : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) (Gp S hG d.inN d.log d.U d.aa d.ΩD l) l' =
      pairForm0 (aC S) l (Gp S hG d.inN d.log d.U d.aa d.ΩD l') :=
  cinv_symm_all _ (piF0_idem hG d.ΩD) (piF0_symm hG d.ΩD _) (fun a b _ _ => DeltaP_symm S d a b) l l'

lemma Mop_symm_all (u v : BPt S → Mat) :
    pairB S N (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U) (QpseqStar S d.inN d.log d.U) u) v =
      pairB S N u (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U) (QpseqStar S d.inN d.log d.U) v) := by
  set G' := Gp S hG d.inN d.log d.U d.aa d.ΩD
  set Qp := Qpseq S d.inN d.log d.U
  set Qps := QpseqStar S d.inN d.log d.U
  show pairB S N (Qp (G' (G' (Qps u)))) v = pairB S N u (Qp (G' (G' (Qps v))))
  calc pairB S N (Qp (G' (G' (Qps u)))) v = pairB S N v (Qp (G' (G' (Qps u)))) := wpair_symm _ _ _
    _ = pairForm0 (aC S) (Qps v) (G' (G' (Qps u))) := (QpseqStar_spec S _ _ _ _ _).symm
    _ = pairForm0 (aC S) (G' (Qps v)) (G' (Qps u)) := (Gp_symm_all S hG d _ _).symm
    _ = pairForm0 (aC S) (G' (G' (Qps v))) (Qps u) := (Gp_symm_all S hG d _ _).symm
    _ = pairForm0 (aC S) (Qps u) (G' (G' (Qps v))) := pairForm0_symm _ _ _
    _ = pairB S N u (Qp (G' (G' (Qps v)))) := QpseqStar_spec S _ _ _ _ _

lemma MinvD_symm_all (u v : BPt S → Mat) :
    pairB S N (cinv (piB S hG d.ΩD) (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U)
      (QpseqStar S d.inN d.log d.U)) u) v =
    pairB S N u (cinv (piB S hG d.ΩD) (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U)
      (QpseqStar S d.inN d.log d.U)) v) :=
  cinv_symm_all _ (piB_idem S hG d.ΩD) (piB_symm S hG d) (fun a b _ _ => Mop_symm_all S hG d a b) u v

lemma RsD_symm_all (l l' : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) (RsD S hG d.inN d.log d.U d.aa d.ΩD l) l' =
      pairForm0 (aC S) l (RsD S hG d.inN d.log d.U d.aa d.ΩD l') := by
  set G' := Gp S hG d.inN d.log d.U d.aa d.ΩD
  set Qp := Qpseq S d.inN d.log d.U
  set Qps := QpseqStar S d.inN d.log d.U
  set Mi := cinv (piB S hG d.ΩD) (Mop G' Qp Qps)
  have hX : ∀ l l', pairForm0 (aC S) (G' (Qps (Mi (Qp (G' l))))) l' =
      pairForm0 (aC S) l (G' (Qps (Mi (Qp (G' l'))))) := fun l l' => by
    calc pairForm0 (aC S) (G' (Qps (Mi (Qp (G' l))))) l' = pairForm0 (aC S) (Qps (Mi (Qp (G' l)))) (G' l') :=
          Gp_symm_all S hG d _ _
      _ = pairB S N (Mi (Qp (G' l))) (Qp (G' l')) := QpseqStar_spec S _ _ _ _ _
      _ = pairB S N (Qp (G' l)) (Mi (Qp (G' l'))) := MinvD_symm_all S hG d _ _
      _ = pairB S N (Mi (Qp (G' l'))) (Qp (G' l)) := wpair_symm _ _ _
      _ = pairForm0 (aC S) (Qps (Mi (Qp (G' l')))) (G' l) := (QpseqStar_spec S _ _ _ _ _).symm
      _ = pairForm0 (aC S) (G' (Qps (Mi (Qp (G' l'))))) l := (Gp_symm_all S hG d _ _).symm
      _ = pairForm0 (aC S) l (G' (Qps (Mi (Qp (G' l'))))) := pairForm0_symm _ _ _
  show pairForm0 (aC S) (piF0 hG d.ΩD l - G' (Qps (Mi (Qp (G' l))))) l' =
    pairForm0 (aC S) l (piF0 hG d.ΩD l' - G' (Qps (Mi (Qp (G' l')))))
  rw [map_sub, LinearMap.sub_apply, map_sub, piF0_symm hG d.ΩD, hX]

lemma DRDD_symm_all (A B : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (D0L (aC S) d.U (RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U A))) B =
      pairForm1 (aC S) A (D0L (aC S) d.U (RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U B))) := by
  set R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  calc pairForm1 (aC S) (D0L (aC S) d.U (R (Ds1L (aC S) d.U A))) B
      = pairForm0 (aC S) (R (Ds1L (aC S) d.U A)) (Ds1L (aC S) d.U B) := D0L_transpose _ _ _ _
    _ = pairForm0 (aC S) (Ds1L (aC S) d.U A) (R (Ds1L (aC S) d.U B)) := RsD_symm_all S hG d _ _
    _ = pairForm0 (aC S) (R (Ds1L (aC S) d.U B)) (Ds1L (aC S) d.U A) := pairForm0_symm _ _ _
    _ = pairForm1 (aC S) (D0L (aC S) d.U (R (Ds1L (aC S) d.U B))) A := (D0L_transpose _ _ _ _).symm
    _ = pairForm1 (aC S) A (D0L (aC S) d.U (R (Ds1L (aC S) d.U B))) := pairForm1_symm _ _ _

lemma DAD_symm_all (A B : Form1 N (SequenceAverages.N0 S))
    (hA : piF1 hG d.ΩD A = A) (hB : piF1 hG d.ΩD B = B) :
    pairForm1 (aC S) (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) A) B =
      pairForm1 (aC S) A (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) B) := by
  simp only [DeltaAD, LinearMap.add_apply, map_add, LinearMap.comp_apply]
  rw [hess_symm S hG d A B hA hB, constraintOp_symm S d A B, DRDD_symm_all S hG d A B]

end SFBounds

namespace WalkFamilies

open Lattices SequenceIndex ConcretePairing SequenceAverages SequenceOperators CompressedInverse PairConcrete
  CriticalSequence

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`G_π` is symmetric** at every quadruple. -/
lemma gpiD_symm {G : GaugeGroup N} (hG : G.LieInput) (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N)
    (A B : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (gpiD hG D Φ A) B = pairForm1 (aC S) A (gpiD hG D Φ B) := by
  refine cinv_symm_all _ (piF1_idem hG D) (piF1_symm hG D _) (fun a b ha hb => ?_) A B
  have h1 := SFBounds.DAD_symm_all S hG (quadData D Φ) a b ha hb
  have h2 := PairConcrete.deltaPiFor_symm S (quadData D Φ) (lamD hG D Φ) a b
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, map_sub]
  exact congrArg₂ (· - ·) h1 h2

/-- **`QG_πQ^*` is symmetric** for the pairing of the data on the layers. -/
lemma qgq_symm {G : GaugeGroup N} (hG : G.LieInput) (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N)
    (u v : LBond S → Mat) :
    pairLB S N ((Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
        QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) u) v =
      pairLB S N u ((Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
        QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) v) := by
  set Qa := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
  set Qsa := QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
  set Gπ := gpiD hG D Φ
  show pairLB S N (Qa (Gπ (Qsa u))) v = pairLB S N u (Qa (Gπ (Qsa v)))
  calc pairLB S N (Qa (Gπ (Qsa u))) v = pairLB S N v (Qa (Gπ (Qsa u))) := pairLB_symm S N _ _
    _ = pairForm1 (aC S) (Qsa v) (Gπ (Qsa u)) := (QseqStar_spec S _ _ _ _ _).symm
    _ = pairForm1 (aC S) (Gπ (Qsa v)) (Qsa u) := (gpiD_symm hG D Φ _ _).symm
    _ = pairForm1 (aC S) (Qsa u) (Gπ (Qsa v)) := pairForm1_symm _ _ _
    _ = pairLB S N u (Qa (Gπ (Qsa v))) := QseqStar_spec S _ _ _ _ _

/-- **`(QG_πQ^*)^{-1}` is symmetric** for the pairing of the data on the layers. -/
lemma qgqInv_symm {G : GaugeGroup N} (hG : G.LieInput) (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N)
    (u v : LBond S → Mat) :
    pairLB S N (cinv (BlockFormDirichlet.piRet hG S (S.ef '' D)) (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
        QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) u) v =
      pairLB S N u (cinv (BlockFormDirichlet.piRet hG S (S.ef '' D)) (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
        gpiD hG D Φ ∘ₗ QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) v) :=
  cinv_symm_all _ (BlockFormDirichlet.piRet_idem hG) (fun x y => BlockFormDirichlet.piRet_symm hG _ x y) (fun a b _ _ => qgq_symm hG D Φ a b) u v

/-- **The transpose identity** `⟨ν, (QG_πQ^*)^{-1}QG_πA⟩ = ⟨Hν, A⟩` for the actual operators, at every quadruple, in the
normalisation of `dataFunctional`: `2Σ_ca_c⁴ tr ν(c)((QG_πQ^*)^{-1}QG_πA)(c) = 2⟨H ν, A⟩`. -/
theorem minimiser_transpose {G : GaugeGroup N} (hG : G.LieInput) (D : Set (Site (SequenceAverages.N0 S)))
    (Φ : Quad S N) (ν : LBond S → Mat) (A : Form1 N (SequenceAverages.N0 S)) :
    let Qa := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
    let Qsa := QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
    dataFunctional ν (cinv (BlockFormDirichlet.piRet hG S (S.ef '' D)) (Qa ∘ₗ gpiD hG D Φ ∘ₗ Qsa) (Qa (gpiD hG D Φ A))) =
      2 * pairForm1 (aC S) (hpiD hG D Φ ν) A := by
  intro Qa Qsa
  set M := cinv (BlockFormDirichlet.piRet hG S (S.ef '' D)) (Qa ∘ₗ gpiD hG D Φ ∘ₗ Qsa)
  rw [dataFunctional_eq]
  congr 1
  calc pairLB S N ν (M (Qa (gpiD hG D Φ A))) = pairLB S N (M ν) (Qa (gpiD hG D Φ A)) := (qgqInv_symm hG D Φ _ _).symm
    _ = pairForm1 (aC S) (Qsa (M ν)) (gpiD hG D Φ A) := (QseqStar_spec S _ _ _ _ _).symm
    _ = pairForm1 (aC S) (gpiD hG D Φ (Qsa (M ν))) A := (gpiD_symm hG D Φ _ _).symm
    _ = pairForm1 (aC S) (hpiD hG D Φ ν) A := rfl

/-- The transpose identity with the layer bonds of `Ω_D`. -/
theorem minimiser_transpose_dir {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (Φ : Quad S N) (ν : LBond S → Mat) (A : Form1 N (SequenceAverages.N0 S)) :
    let Qa := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
    let Qsa := QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
    dataFunctional ν (cinv (BlockFormDirichlet.piRet hG S ΩD) (Qa ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ Qsa)
      (Qa (gpiD hG (S.ef ⁻¹' ΩD) Φ A))) = 2 * pairForm1 (aC S) (hpiD hG (S.ef ⁻¹' ΩD) Φ ν) A := by
  have h := minimiser_transpose hG (S.ef ⁻¹' ΩD) Φ ν A
  rwa [BlockFormDirichlet.piRet_image hG S ΩD] at h

end WalkFamilies

end CoreLean

end
