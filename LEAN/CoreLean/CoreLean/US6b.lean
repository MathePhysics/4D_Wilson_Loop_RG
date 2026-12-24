module

public import CoreLean.US6a

@[expose] public section

/-! # `lem:unit-second-entry`, US6b: `H`, `Δ^{(2)}` and `G₁` of the unit lattice are those of the statement

The form of the unit lattice (`GammaS`, `unitBil`) is built from the operators of `thm:landau-operators` with the layer
inverses (`dirichletHpi`, `dirichletDelta2`, `dirichletG1`); the statement of `lem:unit-second-entry` and its families
use the compressed inverses (`hpiD`, `delta2D`, `g1D`). On the torus, at a configuration where `Q` maps the compressed
forms to `𝔤^c` and `QG_πQ^* + Σ𝒵` has a two-sided inverse `Inv`, the two definitions of `H = G_πQ^*(QG_πQ^*)^{-1}` agree,
since both inverses of the block form are `Inv∘π` (`cinv_eq_shifted`, `layerInverse_eq_shifted_cinv`); hence the two
definitions of `Δ^{(2)}` (`⟨A, Δ^{(2)}A⟩ = 2⟨H𝖢^{(2)}(A), 𝐉⟩`, `transpose_spec`) and of `G₁` agree.
* `hpiD_eq_dirichletHpi`, `delta2D_eq_dirichlet`, `dirichletG1_eq_g1D`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "E" => LBond S → Mat

/-- **The two definitions of `H = G_πQ^*(QG_πQ^*)^{-1}` agree** where the shifted block form `QG_πQ^* + Σ𝒵` is
invertible and `Q` maps the compressed forms to `𝔤^c`. -/
theorem hpiD_eq_dirichletHpi (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (Φ : Quad S N) (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) logM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    (Inv : E →L[ℂ] E)
    (h1 : (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG DD Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD).comp Inv = ContinuousLinearMap.id ℂ E)
    (h2 : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG DD Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD) = ContinuousLinearMap.id ℂ E) :
    hpiD hG DD Φ = dirichletHpi hG Set.univ Φ.U Φ.J := by
  set X := DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) - deltaPiD hG DD Φ with hX
  have hc := cinv_eq_shifted hG m hD Φ.U DD X hQ Inv h1 h2
  refine LinearMap.ext fun ν => ?_
  have hl := layerInverse_eq_shifted_cinv S hG X m hD Φ.U hQ Inv h2 ν
  show cinv (piF1 hG DD) X (QseqStar S (fun _ => True) logM Φ.U
      (cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ cinv (piF1 hG DD) X ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) ν)) =
    cinv (piF1 hG DD) X (QseqStar S (fun _ => True) logM Φ.U
      (retainedLayerInverseL hG Set.univ Φ.U (cinv (piF1 hG DD) X) ν))
  rw [hc, hl]
  rfl

/-- **The two definitions of `Δ^{(2)}` agree** where those of `H` do. -/
theorem delta2D_eq_dirichlet (Φ : Quad S N) (hH : hpiD hG DD Φ = dirichletHpi hG Set.univ Φ.U Φ.J) :
    delta2D hG DD Φ = dirichletDelta2 hG Set.univ Φ.U Φ.J := by
  have hf : ((pairForm1 (aC S)).flip Φ.J) ∘ₗ ((2 : ℂ) • hpiD hG DD Φ) =
      (2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Set.univ Φ.U Φ.J) := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [dirichletHpiTransposeCurrent, transpose_spec, pairForm1_symm, hH]
    rfl
  show symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
      ((C2 S (fun _ => True) logM Φ.U).compr₂ (((pairForm1 (aC S)).flip Φ.J) ∘ₗ ((2 : ℂ) • hpiD hG DD Φ))) =
    symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
      ((C2 S (fun _ => True) logM Φ.U).compr₂
        ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Set.univ Φ.U Φ.J)))
  rw [hf]

/-- **The two definitions of `G₁` agree** where those of `Δ^{(2)}` do. -/
theorem dirichletG1_eq_g1D (Φ : Quad S N) (h : delta2D hG DD Φ = dirichletDelta2 hG Set.univ Φ.U Φ.J) :
    dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG DD Φ := by
  show cinv (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) -
      (deltaPiD hG DD Φ + pcalTD hG DD Φ ∘ₗ dirichletDelta2 hG Set.univ Φ.U Φ.J ∘ₗ pcalD hG DD Φ)) =
    cinv (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) - deltaPiD hG DD Φ -
      pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ)
  rw [h, sub_sub]

end WalkFamilies
end CoreLean

end
