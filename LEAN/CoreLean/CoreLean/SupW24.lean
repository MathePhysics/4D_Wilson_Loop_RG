module

public import CoreLean.SupW23
public import CoreLean.WalkAS9

@[expose] public section

/-! # `lem:sup-walks` at one sequence: the terms `𝒟G'_ω` with the averages

BALABAN_CORE.tex, l. 9913–9917. At one sequence, given the inputs of `family_sup_D` (the bound of the field norms of the
walk terms, the frames and the holomorphy at the admissible quadruples, the cone conditions) and the doubling of the
transports and the cone conditions at the points of `𝐁` near the cubes of the walks, the terms `Lq·fac𝒟G'_ω·Rq` form a
family with the constant `2^{lQ+rQ}·2B_s` and the numbers `2^{lQ+rQ}B_s(C_w/M_w)^{|ω|}` (`supD_fam`: `family_sup_D` and
`family_Q_all`); with `B_s = 24C_nB_sf` this is the family of the statement (`supD_cast`), and the walk sums at the
configurations of `thm:walks`, mapped by `fac·Lq𝒟` and applied to `Rq f`, are its expansion (`supD_exp`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The terms `Lq·fac𝒟G'_ω·Rq` form a family** with the constant and the numbers multiplied by `2^{lQ+rQ}`. -/
theorem supD_fam (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 5 * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (RW : ℕ) (β cw : ℝ) (𝒟 : Option (Bool × Fin 4)) (lQ rQ : Bool) {F t r Bw Bs Cw δsf α : ℝ} {N' : ℕ}
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N')
    (hF0 : 0 ≤ F) (hF : F ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ Cw / (S.L : ℝ) ^ S.mM) (hr : δsf / 2 ≤ r)
    (hδ0 : 0 ≤ δsf / 2) (hBs : 6 * S.L * Real.exp (5 * (δsf / 2)) * Bw ≤ Bs)
    (hCw : 0 ≤ Cw) (hcond : 2 * (N' : ℝ) * Cw ≤ (S.L : ℝ) ^ S.mM)
    (hBnd : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) (scalarWalk hD RW Fact.out q l hq hc).X Φ →
      ∀ (f : Fine → Mat) (y : Bp S), y.1 ∈ enl q 4 →
        retainedBlockNorm Φ.U β (.field 1) (fun _ => WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) q l f) y ≤
          (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ l.length *
            ∑ y' ∈ ptsB hM hR (WalksG.lastCube q l),
              Real.exp (-(r * (scalarWalk hD RW Fact.out q l hq hc).dist y.1 y'.1)) * nrmB S f y')
    (hFr : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ c' ∈ ω.cubes, c'.2 = 0 → ∃ V : Config N (SequenceAverages.N0 S),
        (∀ ν x, x ∈ tcube S c'.1.1 (cubeC hM hR (q := c'.1)) 5 →
          x + unit _ ν ∈ tcube S c'.1.1 (cubeC hM hR (q := c'.1)) 5 → Φ.U ν x = V ν x) ∧
        RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
        CubeFrame hM hR hme heM hD Φ.U α c'.1)
    (hHolo : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (U : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (scalarWalk hD RW Fact.out q l hq hc).X (Quad.move U v) →
      AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • WalksG.walkTerm
          (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0)
    (hCone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U)
    (hW2all : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ → ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes →
      ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, y ∈ enl z 4 → ∀ (x : Fine) (Z : Mat),
        ‖Ad (Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hQGall : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ → ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes →
      ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl z 4 →
        SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    IsWalkFamily G (if rQ then pointDataKind (N := N) (S := S) else sourceKind)
      (if lQ then pointDataKind (N := N) (S := S) else sourceKind) (Qw (hM := hM) (hR := hR) (N := N) G cw)
      ((2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (2 * Bs)) (supExp 𝒟) (δsf / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalk hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => (2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (Bs * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length))
      (fun j Φ => LinearMap.toContinuousLinearMap ((if lQ then Qd S Φ.U else 1) *
        (supFac S 𝒟 • (diffSel Φ.U 𝒟 * WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2)) * (if rQ then Qsd S Φ.U else 1))) := by
  have h0 := family_sup_D hme heM G hD hM₃ hm he hR₀ hn2 hRM hlog RW β cw 𝒟 hN' hF0 hF ht0 ht hr hδ0 hBs hCw
    hcond hBnd hFr hHolo hCone
  exact family_Q_all (M := fun (j : {w : Cube S hM hR × List (Cube S hM hR) //
      (toDomainsDirichlet S hM hR hD).InD w.1 ∧ List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)})
      (Φ : Quad S N) => supFac S 𝒟 • (diffSel Φ.U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2)) h0 hnn
    (fun j => by rw [scalarWalk_first]) (fun j => by rw [scalarWalk_last])
    (fun j Φ f y hy x hx => supD_hvan hme heM hD hM₃ 𝒟 Φ.U j.1.1 j.1.2 j.2.1 j.2.2 f y hy x hx)
    (fun j Φ g g' h => supD_hread hme heM hD 𝒟 Φ.U j.1.1 j.1.2 j.2.1 j.2.2 g g' h)
    (fun j Φ hΦ => hW2all _ Φ hΦ) (fun j Φ hΦ => hQGall _ Φ hΦ) lQ rQ

end CoreLean.WalkFamilies
