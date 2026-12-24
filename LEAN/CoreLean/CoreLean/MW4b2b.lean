module

public import CoreLean.MW4b2a

@[expose] public section

/-! # `lem:minimiser-walks`: `H` and `(QG_πQ^*)^{-1}QG_π` through the shifted inverse

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(i), (iii) (l. 10421, 10427). With `Inv` the two-sided inverse of
`QG_πQ^* + Σ𝒵` (the operator expanded by the family of `cor:landau-block-inverse`(ii)), `H = G_πQ^*(QG_πQ^*)^{-1}` is
`G_πQ^*Inv` (`hpiD_eq_inv`), and `(QG_πQ^*)^{-1}QG_π = Inv∘QG_π` (`tOp_eq_inv`): the compressed inverse is `Inv∘π`
(`cinv_eq_shifted`), `G_πQ^*Inv = G_πQ^*Inv∘π` (`fqs_inv_pi`), and `QG_π` has values in `𝔤^c` (`pi_qf`).
* `hpiD_eq_inv`, `tOp_eq_inv`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

variable (hG : G.LieInput)

/-- **`H = G_πQ^*Inv`** for the two-sided inverse `Inv` of `QG_πQ^* + Σ𝒵`. -/
theorem hpiD_eq_inv (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM Φ.U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (h1 : (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD).comp Inv = ContinuousLinearMap.id ℂ _)
    (h2 : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD) = ContinuousLinearMap.id ℂ _) :
    LinearMap.toContinuousLinearMap (hpiD hG D Φ) =
      (LinearMap.toContinuousLinearMap (gpiD hG D Φ)).comp
        ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM Φ.U)).comp Inv) := by
  have hc : cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) = (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * piFun hG (LBond S) :=
    cinv_eq_shifted hG m hD Φ.U D _ hQ Inv h1 h2
  refine ContinuousLinearMap.ext fun ν => ?_
  show gpiD hG D Φ (QseqStar S (fun _ => True) logM Φ.U
      (cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) ν)) =
    gpiD hG D Φ (QseqStar S (fun _ => True) logM Φ.U (Inv ν))
  rw [hc]
  exact (fqs_inv_pi hG m hD Φ.U D _ hQ Inv h1 h2 ν).symm

/-- **`(QG_πQ^*)^{-1}QG_π f_𝔰 = Inv QG_π f_𝔰`** for the two-sided inverse `Inv` of `QG_πQ^* + Σ𝒵`. -/
theorem tOp_eq_inv (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM Φ.U (piF1 hG D x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (h1 : (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD).comp Inv = ContinuousLinearMap.id ℂ _)
    (h2 : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD) = ContinuousLinearMap.id ℂ _) :
    LinearMap.toContinuousLinearMap (cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) ∘ₗ Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ fSource Φ.U) =
      Inv.comp ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U)).comp
        ((LinearMap.toContinuousLinearMap (gpiD hG D Φ)).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))) := by
  have hc : cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) = (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * piFun hG (LBond S) :=
    cinv_eq_shifted hG m hD Φ.U D _ hQ Inv h1 h2
  refine ContinuousLinearMap.ext fun s => ?_
  show cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG D Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) (Qseq S (fun _ => True) logM Φ.U (gpiD hG D Φ (fSource Φ.U s))) =
    Inv (Qseq S (fun _ => True) logM Φ.U (gpiD hG D Φ (fSource Φ.U s)))
  rw [hc]
  show Inv (piFun hG (LBond S) (Qseq S (fun _ => True) logM Φ.U (gpiD hG D Φ (fSource Φ.U s)))) = _
  exact congrArg Inv (pi_qf hG Φ.U D _ hQ _)

end WalkFamilies
end CoreLean

end
