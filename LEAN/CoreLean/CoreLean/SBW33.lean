module

public import CoreLean.SBW32
public import CoreLean.SBW7

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `G'_□` along the moves

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "at the admissible pairs they
are defined, holomorphic, and covariant, the local operators by Lemma `cube-small-field`(iii)". The fine inverse
`G'_□ = Δ'_𝖺(𝐔)^{-1}` of the local sequence on its Dirichlet domain is the compressed inverse `cinv(Π_D, Δ'_𝖺)`; the
operator `Δ'_𝖺` is analytic along a family of configurations whose links are analytic and whose transports act
analytically (`scalar_delta_analyticAt_of_Ad`, which needs `p ↦ Ad_{W(p)(y,x)}Z` only, in place of the transports
themselves), and the transports of the local sequence act analytically along the moves at a quadruple with the cone
conditions near `□` (`Ad_Wf_analyticAt`, `cubeT_pts_good`). With the compressed kernel invertible at the base point,
`cinv_analyticAt` gives the analyticity of `G'_□` (`cubeGp'_analyticAt`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Δ'_𝖺` is analytic** where the links are analytic and the transports act analytically. -/
theorem scalar_delta_analyticAt_of_Ad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : SeqDom)
    (U : E → Config N (SequenceAverages.N0 S))
    (W : E → Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → GLN) (p₀ : E)
    (hU : ∀ μ x, AnalyticAt ℂ (fun p => ((U p μ x : GLN) : Mat)) p₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      AnalyticAt ℂ (fun p => Ad (W p y x) Z) p₀)
    (f : Site (SequenceAverages.N0 S) → Mat) :
    AnalyticAt ℂ (fun p => DeltaS S.toDomSeq (U p) (W p) f) p₀ := by
  apply SFBounds.pi_analyticAt
  intro x
  have he (p : E) : DeltaS S.toDomSeq (U p) (W p) f x =
      Lap 1 (U p) f x + Ncon S.toDomSeq (W p) f x := by
    rw [DeltaS_eq, Pi.add_apply, ← LapL_apply S (U p)]
    rfl
  simp only [he]
  apply AnalyticAt.add
  · have hfw (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) :
        AnalyticAt ℂ (fun p => Dfw 1 (U p) μ f z) p₀ := by
      simp only [Dfw, _root_.inv_one, one_smul]
      exact (SFBounds.Ad_analyticAt (hU μ z) analyticAt_const).sub analyticAt_const
    unfold Lap
    refine Finset.analyticAt_fun_sum _ fun μ _ => ?_
    have hlink (p : E) : (U p).val ⟨x, μ, false⟩ = (U p μ (x - unit _ μ))⁻¹ := rfl
    simp only [Dbw, hlink, _root_.inv_one, one_smul]
    exact (SFBounds.Ad_analyticAt (inv_analyticAt (hU μ (x - unit _ μ))) (hfw μ _)).sub (hfw μ x)
  · let y := bc S.toDomSeq x
    have hy : y ∈ detB S.toDomSeq := bc_mem_detB S x
    have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y := mem_blk_bc S x
    have hw (p : E) := avgW_blk S.toDomSeq (W p) hy f
    have ha : AnalyticAt ℂ (fun p => avgW S.toDomSeq (W p) y f) p₀ := by
      simp only [hw]
      exact AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun z hz => hW y hy z hz (f z))
    change AnalyticAt ℂ (fun p => _ • Ad (W p y x)⁻¹ (avgW S.toDomSeq (W p) y f)) p₀
    exact (Ad_inv_apply_analyticAt (W := fun p => W p y x) (hW y hy x hx) ha).fun_const_smul

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

include hme heM in
/-- **`G'_□` is analytic along the moves** at a quadruple with the cone conditions near `□` and the compressed kernel
of the local `Δ'_𝖺` invertible. -/
theorem cubeGp'_analyticAt {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hQG : ConeHyp q (Quad.move U v).U)
    (hK : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    (f : Site (SequenceAverages.N0 S) → Mat) :
    AnalyticAt ℂ (fun v' => Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v').U
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) f) v := by
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  have hT := scalar_delta_analyticAt_of_Ad (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (fun v' => (Quad.move U v').U) (fun v' => Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
    v (move_val_analyticAt U v)
    (fun y hy x hx Z => Ad_Wf_analyticAt (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hn hy hx (hPts (toBP _ y hy)) Z)
  exact cinv_analyticAt (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) hT hK f

end WalkFamilies
end CoreLean

end
