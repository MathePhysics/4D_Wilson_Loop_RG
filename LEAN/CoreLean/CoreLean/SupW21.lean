module

public import CoreLean.SupW20
public import CoreLean.WalkAS6

@[expose] public section

/-! # The family `G'^T_ω𝒟'` in the supremum norms

BALABAN_CORE.tex, l. 9913, 9917. At one sequence, the terms `fac·G'^T_ω𝒟'` (`fac = a₀², a₀, a₀` for `𝒟' = 1, D_μ, D^*_μ`)
on the reversed walks form a family of walk terms from sources to sources with the constants `(2B_t, p_𝒟', δ)` and the
numbers `B_t(C_w/M_w)^{|ω|}` (`family_sup_T`): the bound is `supT_bound` (with the frames of the cubes of an admissible
walk, `hFr`), the supports `supT_reads_last`, `supT_vanish`, the locality `supT_local`, the holomorphy `supT_holo` (from
`hHolo`, on the reversed walk by `scalarWalkRev_X`), the covariance `supT_cov` (from the cone conditions, `hCone`), and
the majorant `transposed_majorant`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The terms `fac·G'^T_ω𝒟'` form a family of walk terms from sources to sources.** -/
theorem family_sup_T (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (RW : ℕ) (cw : ℝ) (𝒟' : Option (Bool × Fin 4)) {α C₁ C₂ B c J δ Bt Cw : ℝ} {N' : ℕ}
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
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U) :
    IsWalkFamily G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * Bt) (supExp 𝒟') δ
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => Bt * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac S 𝒟' •
        (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * diffSel Φ.U 𝒟'))) := by
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hθ0 : 0 ≤ Cw / (S.L : ℝ) ^ S.mM := div_nonneg hCw hMpos.le
  have hBt0 : 0 ≤ Bt := (mul_nonneg hJ0 (Nat.cast_nonneg _)).trans hZD
  refine ⟨fun j => mul_nonneg hBt0 (pow_nonneg hθ0 _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro j Φ _ f
    exact supT_reads_last hme heM hD hM₃ 𝒟' Φ.U j.1.1 j.1.2 j.2.1 j.2.2 f
  · -- vanishes_first
    intro j Φ _ f y hy
    exact supT_vanish hme heM hD hM₃ 𝒟' Φ.U j.1.1 j.1.2 j.2.1 j.2.2 f y hy
  · -- bound
    intro j Φ hΦ f y hy
    have hFr' : ∀ z ∈ j.1.1 :: j.1.2, ∃ V : Config N (SequenceAverages.N0 S),
        (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
          x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → Φ.U ν x = V ν x) ∧
        RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
        CubeFrame hM hR hme heM hD Φ.U α z := fun z hz =>
      hFr _ Φ hΦ (z, 0) (List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)) rfl
    exact supT_bound hme heM hD hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hB hCoef hJ0 hJ hρε hsum hδ0 hδr hθ hPI hPD
      hZI hZD 𝒟' Φ.U j.1.1 j.1.2 j.2.1 j.2.2 hFr' f y hy
  · -- local_quad
    intro j Φ Φ' h
    exact supT_local hme heM hD hM₃ hm he hR₀ RW 𝒟' j.1.1 j.1.2 j.2.1 j.2.2 Φ Φ' h
  · -- holo
    intro j U v W _ _ φ hφ hadm
    rw [scalarWalkRev_X] at hadm
    exact supT_holo hme heM hD 𝒟' j.1.1 j.1.2 U v φ (hHolo j.1.1 j.1.2 j.2.1 j.2.2 U v φ hφ hadm)
  · -- covariant
    intro j Φ u _ hΦ hΦu f
    have hIn : ∀ z ∈ j.1.1 :: j.1.2, (toDomainsDirichlet S hM hR hD).InD z :=
      chain_forall (fun a b h => h.2.1) j.2.1 j.2.2
    have hmem : ∀ z ∈ j.1.1 :: j.1.2,
        (z, 0) ∈ (scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)
    exact supT_cov hme heM hD Φ.U u hM₃ he hn2 j.1.1 j.1.2 hIn
      (fun z hz => ⟨hCone _ Φ hΦ z (hmem z hz), hCone _ (Φ.gauge u) hΦu z (hmem z hz)⟩) 𝒟' f
  · -- majorant
    intro q r s hs
    exact transposed_majorant hD Fact.out hN' hBt0 hCw hMpos hcond q r s hs

end CoreLean.WalkFamilies
