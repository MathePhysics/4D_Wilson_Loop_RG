module

public import CoreLean.RetainedBondProjection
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
theorem hpiD_eq_inv (m : ℝ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (Φ : Quad S N)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM Φ.U (piF1 hG (S.ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD) Inv) :
    LinearMap.toContinuousLinearMap (hpiD hG (S.ef ⁻¹' ΩD) Φ) =
      (LinearMap.toContinuousLinearMap (gpiD hG (S.ef ⁻¹' ΩD) Φ)).comp
        ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) logM Φ.U)).comp Inv) := by
  have hc : cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) = (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * BlockFormDirichlet.piRet hG S ΩD :=
    cinv_eq_shifted hG m hD Φ.U (S.ef ⁻¹' ΩD) _ hQ Inv hInv
  refine ContinuousLinearMap.ext fun ν => ?_
  rw [← BlockFormDirichlet.piRet_image hG S ΩD] at hc
  show gpiD hG (S.ef ⁻¹' ΩD) Φ (QseqStar S (fun _ => True) logM Φ.U
      (cinv (BlockFormDirichlet.piRet hG S (S.ef '' (S.ef ⁻¹' ΩD))) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) ν)) =
    gpiD hG (S.ef ⁻¹' ΩD) Φ (QseqStar S (fun _ => True) logM Φ.U (Inv ν))
  rw [hc]
  rw [BlockFormDirichlet.piRet_image hG S ΩD]
  exact (fqs_inv_pi hG m hD Φ.U (S.ef ⁻¹' ΩD) _ hQ Inv hInv ν).symm

/-- **`(QG_πQ^*)^{-1}QG_π f_𝔰 = Inv QG_π f_𝔰`** for the two-sided inverse `Inv` of `QG_πQ^* + Σ𝒵`. -/
theorem tOp_eq_inv (m : ℝ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (Φ : Quad S N)
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM Φ.U (piF1 hG (S.ef ⁻¹' ΩD) x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD) Inv) :
    LinearMap.toContinuousLinearMap (cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) ∘ₗ Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ fSource Φ.U) =
      Inv.comp ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U)).comp
        ((LinearMap.toContinuousLinearMap (gpiD hG (S.ef ⁻¹' ΩD) Φ)).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))) := by
  have hc : cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) = (Inv : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * BlockFormDirichlet.piRet hG S ΩD :=
    cinv_eq_shifted hG m hD Φ.U (S.ef ⁻¹' ΩD) _ hQ Inv hInv
  refine ContinuousLinearMap.ext fun s => ?_
  show cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) (Qseq S (fun _ => True) logM Φ.U (gpiD hG (S.ef ⁻¹' ΩD) Φ (fSource Φ.U s))) =
    Inv (Qseq S (fun _ => True) logM Φ.U (gpiD hG (S.ef ⁻¹' ΩD) Φ (fSource Φ.U s)))
  rw [hc]
  show Inv (BlockFormDirichlet.piRet hG S ΩD (Qseq S (fun _ => True) logM Φ.U (gpiD hG (S.ef ⁻¹' ΩD) Φ (fSource Φ.U s)))) = _
  refine (congrArg Inv (pi_qf hG ΩD Φ.U (S.ef ⁻¹' ΩD) _ hQ _)).trans ?_
  have hR : Inv.comp (restrBonds (BlockFormDirichlet.retainedLayerBonds S ΩD)) = Inv := by
    conv_lhs => rw [hInv.supp]
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, (restr_restr subset_rfl).1]
    exact hInv.supp.symm
  exact congrArg (fun T => T (Qseq S (fun _ => True) logM Φ.U (gpiD hG (S.ef ⁻¹' ΩD) Φ (fSource Φ.U s)))) hR

end WalkFamilies
end CoreLean

end
