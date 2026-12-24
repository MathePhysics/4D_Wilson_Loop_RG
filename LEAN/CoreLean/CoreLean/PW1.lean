module

public import CoreLean.ProjectionWalksStatementT

@[expose] public section

/-! # `lem:projection-walks`: the projection as a product

BALABAN_CORE.tex, proof of `lem:projection-walks` (l. 10075–10079). On the torus the projection `P = PsD` is
`G'Q'^*CQ'G'` on the site functions, with the projected propagator `G' = Gp(𝖺 = 1)` and `C = blockSiteInverse`
(`PsD_eq_T`: `PsD = Xop(π_𝐁, G', Q', Q'^*)` and `RpL ∘ extBL = 1`). At a configuration in `G^c` whose transports of the
blocks lie in `G^c` and with `Δ'` invertible, `G' = πG_a = G_aπ` (`Gp_S_eq`), so that
`P = (G_aπ)Q'^*CQ'(G_aπ)` (`PsD_eq_good`), with the operator `G_a = a₀²Δ'^{-1}` (`Gaop`) of the scalar walk expansion.
* `PsD_eq_T`, `PsD_eq_good`, `Qu_eq_Qw`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`P = G'Q'^*CQ'G'`** on the site functions, for the sequence on the torus. -/
theorem PsD_eq_T (U : Config N (SequenceAverages.N0 S)) :
    PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD =
      Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD * Qsd S U * blockSiteInverse hG S DD U * Qd S U *
        Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD := by
  refine LinearMap.ext fun v => ?_
  change Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (blockInvD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 DD (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
          (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD v)))) =
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S (extBL S (blockInvD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 DD (RpL S (extBL S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
          (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD v))))))))
  rw [RpL_extBL, RpL_extBL]

/-- **`P = (G_aπ)Q'^*CQ'(G_aπ)`** at a configuration in `G^c` whose block transports lie in `G^c`, with `Δ'`
invertible. -/
theorem PsD_eq_good (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U)) :
    PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD =
      Gaop U * piF0 hG Set.univ * Qsd S U * blockSiteInverse hG S DD U * Qd S U *
        (Gaop U * piF0 hG Set.univ) := by
  obtain ⟨h1, h2⟩ := Gp_S_eq hG U hUc hWS hΔ
  rw [PsD_eq_T, h1, h2]

omit [NeZero N] in
/-- `𝔔_u` and `𝔔_w` are the same family of local domains. -/
lemma Qu_eq_Qw {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (G : GaugeGroup N) (c : ℝ) :
    Qu (hM := hM) (hR := hR) (N := N) G c = Qw (hM := hM) (hR := hR) (N := N) G c := rfl

end WalkFamilies
end CoreLean

end
