module

public import CoreLean.SupW25

@[expose] public section

/-! # `lem:sup-walks` at one sequence: the terms `G'^T_ω𝒟'` with the averages

BALABAN_CORE.tex, l. 9913–9917. As `supD_fam` for the transposed terms on the reversed walks (`supT_fam`): the family is
`family_sup_T`, its terms vanish outside `□̃⁴` of the first cube of the reversed walk (`supT_hvan`) and read their argument
at the block centres in `□̃⁴` of its last cube (`supT_hread`), and the reversed walks have radius `0` at both ends
(`rev_first_snd`, `rev_last`); `family_Q_all` adds the averages. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The first cube of a reversed walk has radius `0`. -/
lemma rev_first_snd {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {RW : ℕ}
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) :
    (scalarWalkRev hD RW Fact.out q l hq hc).first.2 = 0 := by
  rcases hl : l.reverse with _ | ⟨qn, m⟩
  · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
    subst hl0
    rw [rev_first_nil Fact.out hq hc]
  · rw [rev_first Fact.out hq hc hl]

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The terms `Lq·fac G'^T_ω𝒟'·Rq` form a family** with the constant and the numbers multiplied by `2^{lQ+rQ}`. -/
theorem supT_fam (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (RW : ℕ) (cw : ℝ) (𝒟' : Option (Bool × Fin 4)) (lQ rQ : Bool) {α C₁ C₂ B c J δ Bt Cw : ℝ} {N' : ℕ}
    (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hJ0 : 0 ≤ J)
    (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J)
    (hρε : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ) (hδr : δ ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hθ : B * c ≤ Cw / (S.L : ℝ) ^ S.mM)
    (hPI : B * c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) ≤ Bt * (Cw / (S.L : ℝ) ^ S.mM))
    (hPD : B * c * (J * S.L) ≤ Bt * (Cw / (S.L : ℝ) ^ S.mM)) (hZI : max 0 (scalarValueCoeff S N (dsf0 S)) ≤ Bt)
    (hZD : J * S.L ≤ Bt)
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N')
    (hCw : 0 ≤ Cw) (hcond : 2 * (N' : ℝ) * Cw ≤ (S.L : ℝ) ^ S.mM)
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
      ((2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (2 * Bt)) (supExp 𝒟') δ
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => (2 : ℝ) ^ (lQ.toNat + rQ.toNat) * (Bt * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length))
      (fun j Φ => LinearMap.toContinuousLinearMap ((if lQ then Qd S Φ.U else 1) *
        (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * diffSel Φ.U 𝒟')) *
        (if rQ then Qsd S Φ.U else 1))) := by
  have h0 := family_sup_T hme heM G hD hM₃ hm he hR₀ hn2 RW cw 𝒟' hC₁ hLip hC₂ hSecond hB hCoef hJ0 hJ hρε hsum hδ0
    hδr hθ hPI hPD hZI hZD hN' hCw hcond hFr hHolo hCone
  exact family_Q_all (M := fun (j : {w : Cube S hM hR × List (Cube S hM hR) //
      (toDomainsDirichlet S hM hR hD).InD w.1 ∧ List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)})
      (Φ : Quad S N) => supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 *
        diffSel Φ.U 𝒟')) h0 hnn
    (fun j => rev_first_snd j.1.1 j.1.2 j.2.1 j.2.2) (fun j => by rw [rev_last Fact.out j.2.1 j.2.2])
    (fun j Φ f y hy x hx => supT_hvan hme heM hD hM₃ 𝒟' Φ.U j.1.1 j.1.2 j.2.1 j.2.2 f y hy x hx)
    (fun j Φ g g' h => supT_hread hme heM hD 𝒟' Φ.U j.1.1 j.1.2 j.2.1 j.2.2 g g' h)
    (fun j Φ hΦ => hW2all _ Φ hΦ) (fun j Φ hΦ => hQGall _ Φ hΦ) lQ rQ

end CoreLean.WalkFamilies
