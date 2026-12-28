module

public import CoreLean.WalkAS5
public import CoreLean.WalkTA7d
public import CoreLean.WalkTA8a

@[expose] public section

/-! # The transposed walks form a family (the second statement of `lem:scalar-walk-expansion`, (W1)–(W3))

BALABAN_CORE.tex, l. 9826. At one sequence, from the frames of the cubes of an admissible walk
(`frames_of_admissible`, hypothesis `hFr`), the holomorphy of the walk terms (`walk_holo`, hypothesis `hHolo`, on the
reversed walk by `scalarWalkRev_X`) and the cone conditions (`cone_of_admissible`, hypothesis `hCone`), the terms
`k ↦ (0, a₀G'^T_ωD^*_{𝐔,μ}k, 0)` on the reversed walks form a family of walk terms from sources to sources in
divergence form with the constants `(2B''_w, 0, δ₀/2)` and the numbers `B''_w(C_w/M_w)^{|ω|}`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The transposed walk terms form a family of walk terms.** -/
theorem family_ii (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
    (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (RW : ℕ) (cw : ℝ) (μ : Fin 4)
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K J c Kt Bw Cw δ0 : ℝ} {N' : ℕ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hJ0 : 0 ≤ J) (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J) (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeff S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    (hρε : 0 < 7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ0 / 2) (hδσ : δ0 / 2 ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2)
    (hθ : B * c ≤ Cw / (S.L : ℝ) ^ S.mM)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * J * S.L) ≤ Bw * (Cw / (S.L : ℝ) ^ S.mM))
    (hZero : J * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
        257 * (J * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) ≤ Bw)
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
    IsWalkFamily G sourceKind (divKind β) (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * Bw) 0 (δ0 / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => Bw * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => (0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (((SequenceAverages.a0 S : ℝ) : ℂ) •
          scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * DbwL S Φ.U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) := by
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hθ0 : 0 ≤ Cw / (S.L : ℝ) ^ S.mM := div_nonneg hCw hMpos.le
  have hBw0 : 0 ≤ Bw := by
    have hE := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    refine le_trans ?_ hZero
    have h1 : 0 ≤ J * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
      mul_nonneg (mul_nonneg hJ0 (by positivity)) hE
    have h2 : 0 ≤ Kt * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
      mul_nonneg (mul_nonneg hKt0 (by positivity)) hE
    have h3 : (0 : ℝ) ≤ 96 * (S.L : ℝ) ^ 2 := by positivity
    nlinarith
  refine ⟨fun j => mul_nonneg hBw0 (pow_nonneg hθ0 _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro j Φ _ f
    exact transposed_reads_last hme heM hD hM₃ Φ.U j.1.1 j.1.2 j.2.1 j.2.2 μ _ f
  · -- vanishes_first
    intro j Φ _ f y hy
    exact transposed_vanishes_first hme heM hD hM₃ β Φ.U j.1.1 j.1.2 j.2.1 j.2.2 μ _ f y hy
  · -- bound
    intro j Φ hΦ f y hy
    have hFr' : ∀ z ∈ j.1.1 :: j.1.2, ∃ V : Config N (SequenceAverages.N0 S),
        (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
          x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → Φ.U ν x = V ν x) ∧
        RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
        CubeFrame hM hR hme heM hD Φ.U α z := fun z hz =>
      hFr _ Φ hΦ (z, 0) (List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)) rfl
    exact transposed_bound hme heM hD hLT hRM3 Φ.U hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hβ₀ hβ₁ hB hCoef hK0 hK
      hJ0 hJ hKt0 hKt hρε hsum hδ0 hδσ hθ hPos hZero j.1.1 j.1.2 j.2.1 j.2.2 μ hFr' f y hy
  · -- local_quad
    intro j Φ Φ' h
    have := transposed_local hme heM hD hM₃ hm he hR₀ RW j.1.1 j.1.2 j.2.1 j.2.2 μ Φ Φ' h
    simp only [smul_mul_assoc, this]
  · -- holo
    intro j U v W _ _ φ hφ hadm
    rw [scalarWalkRev_X] at hadm
    exact transposed_holo hme heM hD j.1.1 j.1.2 μ U v φ (hHolo j.1.1 j.1.2 j.2.1 j.2.2 U v φ hφ hadm)
  · -- covariant
    intro j Φ u _ hΦ hΦu f
    have hIn : ∀ z ∈ j.1.1 :: j.1.2, (toDomainsDirichlet S hM hR hD).InD z :=
      chain_forall (fun a b h => h.2.1) j.2.1 j.2.2
    have hmem : ∀ z ∈ j.1.1 :: j.1.2,
        (z, 0) ∈ (scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)
    exact transposed_cov_glue hme heM hD Φ.U u hM₃ he hn2 j.1.1 j.1.2 hIn
      (fun z hz => ⟨hCone _ Φ hΦ z (hmem z hz), hCone _ (Φ.gauge u) hΦu z (hmem z hz)⟩) β _ μ f
  · -- majorant
    intro q r s hs
    exact transposed_majorant hD Fact.out hN' hBw0 hCw hMpos hcond q r s hs

end CoreLean.WalkFamilies
