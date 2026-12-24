module

public import CoreLean.US6c

@[expose] public section

/-! # `lem:unit-second-entry`, US7a: `G₁` is symmetric, and `H₁^T𝐉 = (QG₁Q^*)^{-1}QG₁𝐉`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The transpose of `H₁` on the second entry": the family of
`(QG₁Q^*)^{-1}Qh²` and of `𝔰 ↦ G₁f_𝔰` is an expansion of `𝔰 ↦ (QG₁Q^*)^{-1}QG₁f_𝔰 = H₁^Tf_𝔰`, "the operator
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π` being symmetric with respect to `eq:pairing`, as in the proof of `lem:minimiser-walks`(iii)".
`𝒫^T` is the transpose of `𝒫` (`pcalTD_transpose`, with the symmetry of `R_D` and `G'` at every quadruple), `Δ^{(2)}` is
symmetric (`symOp`), so `G₁ = cinv π(Δ_𝖺 - Δ'_π - 𝒫^TΔ^{(2)}𝒫)` is symmetric at every quadruple (`g1D_symm`,
`cinv_symm_all`), and so are `QG₁Q^*` and its compressed inverse (`qg1q_symm`, `qg1qInv_symm`). Hence, where the layer
inverse of `QG₁Q^*` is `Inv₁∘π` and the compressed inverse is `Inv₁π`, `⟨H₁x, 𝐉⟩ = ⟨x, Inv₁QG₁𝐉⟩` (`h1_current`), `H₁`
being the operator `dirichletH1` of the form of the unit lattice.
* `pcalTD_transpose`, `g1D_symm`, `qg1q_symm`, `qg1qInv_symm`, `h1_current`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **`𝒫^T` is the transpose of `𝒫`** at every quadruple. -/
lemma pcalTD_transpose (D : Set Fine) (Φ : Quad S N) (A B : F1) :
    pairForm1 (aC S) (pcalTD hG D Φ A) B = pairForm1 (aC S) A (pcalD hG D Φ B) := by
  set R := RsD S hG (fun _ => True) logM Φ.U 1 D
  set F := Gp S hG (fun _ => True) logM Φ.U 1 D
  set Dd := D0L (aC S) Φ.U
  set Ds := Ds1L (aC S) Φ.U
  have h : pairForm1 (aC S) (Dd (R (F (Ds A)))) B = pairForm1 (aC S) A (Dd (F (R (Ds B)))) := by
    calc pairForm1 (aC S) (Dd (R (F (Ds A)))) B = pairForm0 (aC S) (R (F (Ds A))) (Ds B) := D0L_transpose _ _ _ _
      _ = pairForm0 (aC S) (F (Ds A)) (R (Ds B)) := SFBounds.RsD_symm_all S hG (quadData D Φ) _ _
      _ = pairForm0 (aC S) (Ds A) (F (R (Ds B))) := SFBounds.Gp_symm_all S hG (quadData D Φ) _ _
      _ = pairForm0 (aC S) (F (R (Ds B))) (Ds A) := SequenceSymmetry.pairForm0_symm _ _ _
      _ = pairForm1 (aC S) (Dd (F (R (Ds B)))) A := (D0L_transpose _ _ _ _).symm
      _ = pairForm1 (aC S) A (Dd (F (R (Ds B)))) := pairForm1_symm _ _ _
  change pairForm1 (aC S) (A - Dd (R (F (Ds A)))) B = pairForm1 (aC S) A (B - Dd (F (R (Ds B))))
  rw [map_sub, LinearMap.sub_apply, map_sub, h]

/-- **`G₁` is symmetric** at every quadruple. -/
lemma g1D_symm (D : Set Fine) (Φ : Quad S N) (A B : F1) :
    pairForm1 (aC S) (g1D hG D Φ A) B = pairForm1 (aC S) A (g1D hG D Φ B) := by
  refine cinv_symm_all _ (piF1_idem hG D) (CriticalSequence.piF1_symm hG D _) (fun a b ha hb => ?_) A B
  have h1 := SFBounds.DAD_symm_all S hG (quadData D Φ) a b ha hb
  have h2 := PairConcrete.deltaPiFor_symm S (quadData D Φ) (lamD hG D Φ) a b
  have h3 : pairForm1 (aC S) (pcalTD hG D Φ (delta2D hG D Φ (pcalD hG D Φ a))) b =
      pairForm1 (aC S) a (pcalTD hG D Φ (delta2D hG D Φ (pcalD hG D Φ b))) := by
    calc pairForm1 (aC S) (pcalTD hG D Φ (delta2D hG D Φ (pcalD hG D Φ a))) b
        = pairForm1 (aC S) (delta2D hG D Φ (pcalD hG D Φ a)) (pcalD hG D Φ b) := pcalTD_transpose hG D Φ _ _
      _ = pairForm1 (aC S) (pcalD hG D Φ a) (delta2D hG D Φ (pcalD hG D Φ b)) :=
          symOp_symm (pairForm1_symm _) _ _
      _ = pairForm1 (aC S) (delta2D hG D Φ (pcalD hG D Φ b)) (pcalD hG D Φ a) := pairForm1_symm _ _ _
      _ = pairForm1 (aC S) (pcalTD hG D Φ (delta2D hG D Φ (pcalD hG D Φ b))) a :=
          (pcalTD_transpose hG D Φ _ _).symm
      _ = _ := pairForm1_symm _ _ _
  simp only [LinearMap.sub_apply, map_sub, LinearMap.comp_apply]
  change pairForm1 (aC S) (DeltaAD S hG (fun _ => True) logM Φ.U 1 D (aC_ne S) a) b -
      pairForm1 (aC S) (deltaPiD hG D Φ a) b -
      pairForm1 (aC S) (pcalTD hG D Φ (delta2D hG D Φ (pcalD hG D Φ a))) b =
    pairForm1 (aC S) a (DeltaAD S hG (fun _ => True) logM Φ.U 1 D (aC_ne S) b) -
      pairForm1 (aC S) a (deltaPiD hG D Φ b) -
      pairForm1 (aC S) a (pcalTD hG D Φ (delta2D hG D Φ (pcalD hG D Φ b)))
  exact congrArg₂ (fun x y => x - y) (congrArg₂ (fun x y => x - y) h1 h2) h3

/-- **`QG₁Q^*` is symmetric** for the pairing of the data on the layers. -/
lemma qg1q_symm (D : Set Fine) (Φ : Quad S N) (u v : LBond S → Mat) :
    pairLB S N ((Qseq S (fun _ => True) logM Φ.U ∘ₗ g1D hG D Φ ∘ₗ QseqStar S (fun _ => True) logM Φ.U) u) v =
      pairLB S N u ((Qseq S (fun _ => True) logM Φ.U ∘ₗ g1D hG D Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) v) := by
  set Qa := Qseq S (fun _ => True) logM Φ.U
  set Qsa := QseqStar S (fun _ => True) logM Φ.U
  set G1 := g1D hG D Φ
  show pairLB S N (Qa (G1 (Qsa u))) v = pairLB S N u (Qa (G1 (Qsa v)))
  calc pairLB S N (Qa (G1 (Qsa u))) v = pairLB S N v (Qa (G1 (Qsa u))) := pairLB_symm S N _ _
    _ = pairForm1 (aC S) (Qsa v) (G1 (Qsa u)) := (QseqStar_spec S _ _ _ _ _).symm
    _ = pairForm1 (aC S) (G1 (Qsa v)) (Qsa u) := (g1D_symm hG D Φ _ _).symm
    _ = pairForm1 (aC S) (Qsa u) (G1 (Qsa v)) := pairForm1_symm _ _ _
    _ = pairLB S N u (Qa (G1 (Qsa v))) := QseqStar_spec S _ _ _ _ _

/-- **`(QG₁Q^*)^{-1}` is symmetric** for the pairing of the data on the layers. -/
lemma qg1qInv_symm (D : Set Fine) (Φ : Quad S N) (u v : LBond S → Mat) :
    pairLB S N (cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ g1D hG D Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) u) v =
      pairLB S N u (cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ g1D hG D Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) v) :=
  cinv_symm_all _ (piFun_idem hG _) (fun x y => CriticalSequence.piFun_symm hG _ x y) (fun a b _ _ => qg1q_symm hG D Φ a b) u v

local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`⟨H₁x, 𝐉⟩ = ⟨x, Inv₁QG₁𝐉⟩`**, `H₁ = G₁Q^*(QG₁Q^*)^{-1}` with the layer inverse (the operator of the form of the
unit lattice), where `G₁` of the form is that of the statement, the layer inverse of `QG₁Q^*` is `Inv₁∘π`, the compressed
inverse is `Inv₁π`, and `Q` maps the compressed forms to `𝔤^c`. -/
theorem h1_current (Φ : Quad S N) (hd : dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG DD Φ)
    (Inv₁ : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hl : ∀ ν, retainedLayerInverseL hG Set.univ Φ.U (g1D hG DD Φ) ν = Inv₁ (projD hG S ν))
    (hc : cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ g1D hG DD Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) = (Inv₁ : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat)) * piFun hG (LBond S))
    (hQ : ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) logM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    (x : LBond S → Mat) :
    pairForm1 (aC S) (dirichletH1 hG Set.univ Φ.U Φ.J x) Φ.J =
      pairLB S N x (Inv₁ (Qseq S (fun _ => True) logM Φ.U (g1D hG DD Φ Φ.J))) := by
  set Qa := Qseq S (fun _ => True) logM Φ.U
  set Qsa := QseqStar S (fun _ => True) logM Φ.U
  set G1 := g1D hG DD Φ
  set C := cinv (piFun hG (LBond S)) (Qa ∘ₗ G1 ∘ₗ Qsa)
  have hC : ∀ ν, C ν = Inv₁ (projD hG S ν) := fun ν => by
    show C ν = Inv₁ (piFun hG (LBond S) ν)
    rw [hc]
    rfl
  have e1 : dirichletH1 hG Set.univ Φ.U Φ.J x = G1 (Qsa (C x)) := by
    simp only [dirichletH1, LinearMap.comp_apply, hd, hl, hC]
    rfl
  have hpi : piFun hG (LBond S) (Qa (G1 Φ.J)) = Qa (G1 Φ.J) :=
    pi_qf hG Φ.U DD (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) - deltaPiD hG DD Φ -
      pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ) hQ Φ.J
  calc pairForm1 (aC S) (dirichletH1 hG Set.univ Φ.U Φ.J x) Φ.J = pairForm1 (aC S) (G1 (Qsa (C x))) Φ.J := by
        rw [e1]
    _ = pairForm1 (aC S) (Qsa (C x)) (G1 Φ.J) := g1D_symm hG DD Φ _ _
    _ = pairLB S N (C x) (Qa (G1 Φ.J)) := QseqStar_spec S _ _ _ _ _
    _ = pairLB S N x (C (Qa (G1 Φ.J))) := qg1qInv_symm hG DD Φ _ _
    _ = pairLB S N x (Inv₁ (Qa (G1 Φ.J))) := by
        rw [hC]
        exact congrArg (fun z => pairLB S N x (Inv₁ z)) hpi

end WalkFamilies
end CoreLean

end
