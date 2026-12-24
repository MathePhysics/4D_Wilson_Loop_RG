module

public import CoreLean.SupW7
public import CoreLean.WalkAS5

@[expose] public section

/-! # The family `𝒟G'_ω` in the supremum norms

BALABAN_CORE.tex, l. 9913, 9917. At one sequence, the terms `fac·𝒟G'_ω` (`fac = a₀², a₀, a₀` for `𝒟 = 1, D_μ, D^*_μ`)
of the sequences `ω` of adjacent cubes form a family of walk terms from sources to sources with the constants
`(2B_s, p_𝒟, δ₀/2)` and the numbers `B_s(C_w/M_w)^{|ω|}`, given `6Le^{5δ₀/2}B_w ≤ B_s`: the bound is `supD_bound` (from
the bound of the field norms of the walk term, `hBnd`, and the frame of the first cube, `hFr`), the supports
`supD_vanish`, `supD_reads_last`, the locality `supD_local`, the holomorphy `supD_holo` (from `hHolo`), the covariance
`supD_cov` (from the cone conditions, `hCone`), and the majorant `scalar_walk_majorant`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The terms `fac·𝒟G'_ω` form a family of walk terms from sources to sources.** -/
theorem family_sup_D (G : GaugeGroup N) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 5 * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (RW : ℕ) (β cw : ℝ) (𝒟 : Option (Bool × Fin 4)) {F t r Bw Bs Cw δ0 α : ℝ} {N' : ℕ}
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N')
    (hF0 : 0 ≤ F) (hF : F ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ Cw / (S.L : ℝ) ^ S.mM) (hr : δ0 / 2 ≤ r)
    (hδ0 : 0 ≤ δ0 / 2) (hBs : 6 * S.L * Real.exp (5 * (δ0 / 2)) * Bw ≤ Bs)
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
        (scalarWalk hD RW (wideDom_univ S) q l hq hc).X (Quad.move U v) →
      AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • WalksG.walkTerm
          (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0)
    (hCone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U) :
    IsWalkFamily G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * Bs) (supExp 𝒟) (δ0 / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => Bs * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel Φ.U 𝒟 *
        WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2))) := by
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hBw0 : 0 ≤ Bw := hF0.trans hF
  have hθ0 : 0 ≤ Cw / (S.L : ℝ) ^ S.mM := div_nonneg hCw hMpos.le
  have hBs0 : 0 ≤ Bs := le_trans (mul_nonneg (by positivity) hBw0) hBs
  refine ⟨fun j => mul_nonneg hBs0 (pow_nonneg hθ0 _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro j Φ _ f
    rw [scalarWalk_last]
    exact supD_reads_last hme heM hD Φ.U 𝒟 j.1.1 j.1.2 f
  · -- vanishes_first
    intro j Φ _ f y hy
    rw [scalarWalk_first] at hy
    exact supD_vanish hme heM hD hM₃ Φ.U 𝒟 j.1.1 j.1.2 f hy
  · -- bound
    intro j Φ hΦ f y _
    rw [scalarWalk_last]
    obtain ⟨V, hUV, -, hVT, -⟩ := hFr _ Φ hΦ (j.1.1, 0) (List.mem_map_of_mem (f := fun c => (c, 0))
      List.mem_cons_self) rfl
    have h := supD_bound hme heM hD hM₃ hRM hlog β 𝒟 j.1.1 j.1.2 j.2.1 j.2.2 Φ hF0 hF ht0 ht hr hδ0 hBs
      (hBnd j.1.1 j.1.2 j.2.1 j.2.2 Φ hΦ) ⟨V, hUV, hVT⟩ f y
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, Module.End.mul_apply]
    exact h
  · -- local_quad
    intro j Φ Φ' h
    exact supD_local hme heM hD hM₃ hm he hR₀ RW 𝒟 j.1.1 j.1.2 j.2.1 j.2.2 Φ Φ' h
  · -- holo
    intro j U v W _ _ φ hφ hadm
    exact supD_holo hme heM hD 𝒟 j.1.1 j.1.2 U v φ (hHolo j.1.1 j.1.2 j.2.1 j.2.2 U v φ hφ hadm)
  · -- covariant
    intro j Φ u _ hΦ hΦu f
    have hIn : ∀ z ∈ j.1.1 :: j.1.2, (toDomainsDirichlet S hM hR hD).InD z :=
      chain_forall (fun a b h => h.2.1) j.2.1 j.2.2
    have hmem : ∀ z ∈ j.1.1 :: j.1.2, (z, 0) ∈ (scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_map_of_mem (f := fun c => (c, 0)) hz
    exact supD_cov hme heM hD Φ.U u hM₃ he hn2 j.1.1 j.1.2 hIn
      (fun z hz => ⟨hCone _ Φ hΦ z (hmem z hz), hCone _ (Φ.gauge u) hΦu z (hmem z hz)⟩) 𝒟 f
  · -- majorant
    intro q r s hs
    refine scalar_walk_majorant hD hN' hBs0 hCw hMpos hcond q s fun j hj => ?_
    have h := hs j hj
    rw [scalarWalk_first] at h
    exact congrArg Prod.fst h

end CoreLean.WalkFamilies
