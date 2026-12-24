module

public import CoreLean.WalkAS3
public import CoreLean.WalkAS4
public import CoreLean.WalkW2Local
public import CoreLean.WalkW3

@[expose] public section

/-! # The walks of `G'` form a family (the first statement of `lem:scalar-walk-expansion`, (W1)–(W3))

BALABAN_CORE.tex, l. 9815–9826. At one sequence, from the bound of the block norm of a walk term at an admissible
quadruple (`walk_fieldNorm_bound`, here the hypothesis `hBnd`), the holomorphy of the walk terms (`walk_holo`,
hypothesis `hHolo`), and the cone conditions at admissible quadruples (`cone_of_admissible`, hypothesis `hCone`), the
walk terms `a₀²G'_ω` of the sequences `ω` of adjacent cubes form a family of walk terms from sources to fields with the
constants `(2B_w, 1, δ₀/2)` and the numbers `B_w(C_w/M_w)^{|ω|}`: the support conditions are `walkTerm_reads_last` and
`walkTerm_vanishes_first`, the bound is `fieldKind_bound_glue`, the locality `walkTerm_local_quad`, the covariance
`walk_cov_glue`, and the majorant `scalar_walk_majorant`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The last cube of a sequence of adjacent cubes from a cube of the domain is in the domain. -/
lemma lastCube_inD {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) :
    (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l) :=
  chain_forall (fun a b h => h.2.1) hq hc _ (by rw [CoreLean.WalkLocal.lastCube_eq_getLast]; exact List.getLast_mem _)

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The walks of `G'` form a family of walk terms.** -/
theorem family_i (G : GaugeGroup N) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (RW : ℕ) (β cw : ℝ) {F t r Bw Cw δ0 : ℝ} {N' : ℕ}
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N')
    (hF0 : 0 ≤ F) (hF : F ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ Cw / (S.L : ℝ) ^ S.mM) (hr : δ0 / 2 ≤ r)
    (hCw : 0 ≤ Cw) (hcond : 2 * (N' : ℝ) * Cw ≤ (S.L : ℝ) ^ S.mM)
    (hBnd : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) (scalarWalk hD RW (wideDom_univ S) q l hq hc).X Φ →
      ∀ (f : Fine → Mat) (y : Bp S), y.1 ∈ enl q 4 →
        retainedBlockNorm Φ.U β (.field 1) (fun _ => WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) q l f) y ≤
          (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ l.length *
            ∑ y' ∈ ptsB hM hR (WalksG.lastCube q l),
              Real.exp (-(r * (scalarWalk hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) * nrmB S f y')
    (hHolo : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (U : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (scalarWalk hD RW (wideDom_univ S) q l hq hc).X (Quad.move U v) →
      AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • WalksG.walkTerm
          (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0)
    (hCone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U) :
    IsWalkFamily G sourceKind (fieldKind β) (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * Bw) 1 (δ0 / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => Bw * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2)) := by
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hBw0 : 0 ≤ Bw := hF0.trans hF
  have hθ0 : 0 ≤ Cw / (S.L : ℝ) ^ S.mM := div_nonneg hCw hMpos.le
  refine ⟨fun j => mul_nonneg hBw0 (pow_nonneg hθ0 _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro j Φ _ f
    rw [scalarWalk_last]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
    rw [walkTerm_reads_last hD _ _ j.1.1 j.1.2 f]
  · -- vanishes_first
    intro j Φ _ f y hy
    rw [scalarWalk_first] at hy
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
    exact walkTerm_vanishes_first hD hM₃ Φ.U β _ _ j.1.1 j.2.1 j.1.2 _ f y hy
  · -- bound
    intro j Φ hΦ f y hy
    rw [scalarWalk_first] at hy
    rw [scalarWalk_last]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
    exact fieldKind_bound_glue hM₃ Φ.U β _ f y (WalksG.lastCube j.1.1 j.1.2)
      (lastCube_inD j.1.1 j.1.2 j.2.1 j.2.2) j.1.2.length
      (fun z => (scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2).dist y.1 z.1)
      (fun z => CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _) (hBnd j.1.1 j.1.2 j.2.1 j.2.2 Φ hΦ f y hy) hF0 hF ht0 ht hr
  · -- local_quad
    intro j Φ Φ' h
    have := walkTerm_local_quad hme heM hD hM₃ hm he hR₀ RW j.1.1 j.1.2 j.2.1 j.2.2 Φ Φ' h
    simp only at this
    rw [this]
  · -- holo
    intro j U v W _ _ φ hφ hadm
    exact hHolo j.1.1 j.1.2 j.2.1 j.2.2 U v φ hφ hadm
  · -- covariant
    intro j Φ u _ hΦ hΦu f
    have hIn : ∀ z ∈ j.1.1 :: j.1.2, (toDomainsDirichlet S hM hR hD).InD z :=
      chain_forall (fun a b h => h.2.1) j.2.1 j.2.2
    have hmem : ∀ z ∈ j.1.1 :: j.1.2, (z, 0) ∈ (scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_map_of_mem (f := fun c => (c, 0)) hz
    exact walk_cov_glue hme heM hD Φ.U u hM₃ he hn2 j.1.1 j.1.2 hIn
      (fun z hz => ⟨hCone _ Φ hΦ z (hmem z hz), hCone _ (Φ.gauge u) hΦu z (hmem z hz)⟩) _ f
  · -- majorant
    intro q r s hs
    refine scalar_walk_majorant hD hN' hBw0 hCw hMpos hcond q s fun j hj => ?_
    have h := hs j hj
    rw [scalarWalk_first] at h
    exact congrArg Prod.fst h

end CoreLean.WalkFamilies
