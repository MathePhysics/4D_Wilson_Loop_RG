module

public import CoreLean.US6b
public import CoreLean.SecondOperatorWalksIII
public import CoreLean.RetainedSecondOperators

@[expose] public section

/-! # `lem:remainder-local`(i), RL3-1: the operators of the walk layer are those of `thm:critical`

The proof of `lem:remainder-local`(i): "the families of Proposition `prop:parameter-field`(i) are expansions of `H`,
`H₀`, and `G̃` there, and at `s = (1, …, 1)` the operators with parameters are these operators". The walk layer forms
`H₀` and `G̃` with the compressed inverses `(QFQ^*)^{-1} = cinv π (QFQ^*)` (`gtD`, `GsD∘Q^*∘Inv`), `thm:critical` with
the retained layer solves (`dirichletH0`, `retainedSecondProjectedGreen`). On the torus, where `Q` maps the compressed
forms to `𝔤^c` and the shifted block forms `QFQ^* + Σ𝒵` are invertible, both are `Inv∘π` (`cinv_eq_shifted`,
`layerInverse_eq_shifted_cinv`), so the operators agree; `H` is `hpiD_eq_dirichletHpi`.
* `gcD_eq_dirichletGc`, `gtD_eq_secondGreen`, `dirichletH0_eq_inv`. -/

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

/-- **`G_c` of the walk layer is `G_c` of `thm:critical`** where the two `Δ^{(2)}` agree. -/
theorem gcD_eq_dirichletGc (Φ : Quad S N) (h : delta2D hG DD Φ = dirichletDelta2 hG Set.univ Φ.U Φ.J) :
    gcD hG DD Φ = dirichletGc hG Set.univ Φ.U Φ.J := by
  show cinv (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) - delta2D hG DD Φ) =
    cinv (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) - dirichletDelta2 hG Set.univ Φ.U Φ.J)
  rw [h]

/-- **`G̃` of the walk layer is `G̃` of `thm:critical`**: where `Q` maps the compressed forms to `𝔤^c`, the shifted block
form `QG_cQ^* + Σ𝒵` has a two-sided inverse, and the two `Δ^{(2)}` agree. -/
theorem gtD_eq_secondGreen (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (Φ : Quad S N) (h : delta2D hG DD Φ = dirichletDelta2 hG Set.univ Φ.U Φ.J)
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) logM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    (Inv : E →L[ℂ] E)
    (h1 : (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD).comp Inv = ContinuousLinearMap.id ℂ E)
    (h2 : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) + zsum hG m hD) = ContinuousLinearMap.id ℂ E) :
    gtD hG DD Φ = retainedSecondProjectedGreen hG Set.univ Φ.U Φ.J := by
  set X := DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) - delta2D hG DD Φ with hX
  have hc := cinv_eq_shifted hG m hD Φ.U DD X hQ Inv h1 h2
  have hl := layerInverse_eq_shifted_cinv S hG X m hD Φ.U hQ Inv h2
  have hGc := gcD_eq_dirichletGc hG Φ h
  refine LinearMap.ext fun w => ?_
  show gcD hG DD Φ w - gcD hG DD Φ (QseqStar S (fun _ => True) logM Φ.U
      (cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ
        QseqStar S (fun _ => True) logM Φ.U) (Qseq S (fun _ => True) logM Φ.U (gcD hG DD Φ w)))) =
    dirichletGc hG Set.univ Φ.U Φ.J w - dirichletGc hG Set.univ Φ.U Φ.J (QseqStar S (fun _ => True) logM Φ.U
      (retainedLayerInverseL hG Set.univ Φ.U (dirichletGc hG Set.univ Φ.U Φ.J)
        (Qseq S (fun _ => True) logM Φ.U (dirichletGc hG Set.univ Φ.U Φ.J w))))
  have hc' : cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) logM Φ.U ∘ₗ gcD hG DD Φ ∘ₗ
      QseqStar S (fun _ => True) logM Φ.U) = (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S) := hc
  have hl' : ∀ ν, retainedLayerInverseL hG Set.univ Φ.U (gcD hG DD Φ) ν = Inv (projD hG S ν) := hl
  rw [hc', ← hGc, hl']
  rfl

/-- **`H₀` of the walk layer is `H₀` of `thm:critical`**: `dirichletH0 ν = G Q^* Inv(πν)` where `Q` maps the compressed
forms to `𝔤^c` and `Inv` is a left inverse of `QGQ^* + Σ𝒵`. -/
theorem dirichletH0_eq_inv (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) logM U (piF1 hG DD x) c ∈ G.lieC)
    (Inv : E →L[ℂ] E)
    (h2 : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ
      GsD S hG (fun _ => True) logM U 1 DD (aC_ne S) ∘ₗ QseqStar S (fun _ => True) logM U) + zsum hG m hD) =
      ContinuousLinearMap.id ℂ E) (ν : E) :
    dirichletH0 hG Set.univ U ν = GsD S hG (fun _ => True) logM U 1 DD (aC_ne S)
      (QseqStar S (fun _ => True) logM U (Inv (projD hG S ν))) := by
  have hl := layerInverse_eq_shifted_cinv S hG (DeltaAD S hG (fun _ => True) logM U 1 DD (aC_ne S)) m hD U hQ Inv h2 ν
  show GsD S hG (fun _ => True) logM U 1 DD (aC_ne S) (QseqStar S (fun _ => True) logM U
      (retainedLayerInverseL hG Set.univ U (GsD S hG (fun _ => True) logM U 1 DD (aC_ne S)) ν)) = _
  rw [show GsD S hG (fun _ => True) logM U 1 DD (aC_ne S) =
    cinv (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM U 1 DD (aC_ne S)) from rfl, hl]

end WalkFamilies
end CoreLean
