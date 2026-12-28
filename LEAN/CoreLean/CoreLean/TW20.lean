module

public import CoreLean.GD14
public import CoreLean.TW11
public import CoreLean.TransposedOutside

@[expose] public section

/-! # `lem:transposed-walks`(iii): the family

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii) (l. 10146–10166). The terms
`(K, f, ψ) ↦ (0, G'^T_ωΔ_𝐔f, 0)` of the reversed walks form a family of walk terms from sources in divergence form to
sources in divergence form with `(2B_w, 0, δ₀/2)` and numbers `B_w(C_w/M_w)^{|ω|}`: (W1) by `transposed_bound_iii`
(the unit of the compressed local kernel of the first cube from its frame by `ckern_local`, the transports from the
admissibility); the term reads `f` next to the support of `h_□` (`cutoff_lap_congr`) and vanishes off the first cube
(`divKind_blk_eq_zero_of_far`); (W2) by the locality, holomorphy, and covariance of `G'^T_ω`
(`scalar_dirichlet_walk_transpose_local_on_cubes`, `walkT_analyticAt`, `walkT_cov_complex`) and of `h_□Δ_𝐔`
(`cutoff_lap_local`, `lap_move_analyticAt`, `lapM_gauge`); (W3) by `transposed_majorant`.
* `family_iii`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The terms `(K, f, ψ) ↦ (0, G'^T_ωΔ_𝐔f, 0)` of the reversed walks form a family of walk terms** between sources
in divergence form (`lem:transposed-walks`(iii)). -/
theorem family_iii (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (RW : ℕ) (cw : ℝ)
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K c Kt Bw Cw δ0 : ℝ} {N' : ℕ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeffId S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    {ρ ε : ℝ} (hεdef : ε = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hρdef : ρ = 7 / 8 * dsf0 S - 3 * ε)
    (hρε : 0 < ρ - ε) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ0 / 2) (hδσ : δ0 / 2 ≤ (ρ - ε) / 2)
    (hθ : B * c ≤ Cw / (S.L : ℝ) ^ S.mM)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2)) ≤
        Bw * (Cw / (S.L : ℝ) ^ S.mM))
    (hZero : (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) +
      ((B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L) ≤ Bw)
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N')
    (hCw : 0 ≤ Cw) (hcond : 2 * (N' : ℝ) * Cw ≤ (S.L : ℝ) ^ S.mM)
    (hFr : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ c' ∈ ω.cubes, c'.2 = 0 → ∃ V : Config N (SequenceAverages.N0 S),
        (∀ ν x, x ∈ tcube S c'.1.1 (cubeC hM hR (q := c'.1)) 5 →
          x + unit _ ν ∈ tcube S c'.1.1 (cubeC hM hR (q := c'.1)) 5 → Φ.U ν x = V ν x) ∧
        RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
        CubeFrame hM hR hme heM hD Φ.U α c'.1)
    (hWadm : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, y ∈ enl z 4 →
        ∀ (x : Fine) (Z : Mat), ‖Ad (Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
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
    IsWalkFamily G (divKind β) (divKind β) (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * (OutC S * Bw)) 0 (δ0 / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => OutC S * Bw * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        (((LinearMap.toContinuousLinearMap (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2)).comp
          (LinearMap.toContinuousLinearMap (LapM Φ.U))).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))).comp
        (ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _)) := by
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hθ0 : 0 ≤ Cw / (S.L : ℝ) ^ S.mM := div_nonneg hCw hMpos.le
  have hBw0 : 0 ≤ Bw := by
    have h1 : 0 ≤ 2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM) := by
      have := three_le_Cpu S.L
      have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      positivity
    have h2 : 0 ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L := by
      have e7 := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
      have e8 := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
      have hm0 := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
      positivity
    linarith
  have hBo0 : 0 ≤ OutC S * Bw := mul_nonneg (OutC_nonneg S) hBw0
  refine ⟨fun j => mul_nonneg hBo0 (pow_nonneg hθ0 _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro j Φ _ s
    rw [rev_last Fact.out j.2.1 j.2.2, iii_apply, iii_apply]
    have h1 : scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 (Lap 1 Φ.U s.2.1) =
        scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2
          (Lap 1 Φ.U ((divKind (N := N) (S := S) β).rest (enl j.1.1 (0 + 4)) s).2.1) := by
      refine walkT_congr_input hme heM hD Φ.U j.1.1 j.1.2 (cutoff_lap_congr hD j.1.1 Φ.U fun x hx p hp => ?_)
      have hp4 : p ∈ enl j.1.1 (0 + 4) := by simpa using nbr_mem_enl4 hD hM₃ j.1.1 hx hp
      show s.2.1 p = if p ∈ enl j.1.1 (0 + 4) then s.2.1 p else 0
      simp [hp4]
    change ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 (Lap 1 Φ.U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S))) =
      ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2
          (Lap 1 Φ.U ((divKind (N := N) (S := S) β).rest (enl j.1.1 (0 + 4)) s).2.1),
        (0 : Form1 N (SequenceAverages.N0 S)))
    rw [h1]
  · -- vanishes_first
    intro j Φ _ s y hy
    rw [iii_apply]
    rcases hl : j.1.2.reverse with _ | ⟨qn, m⟩
    · have hl0 : j.1.2 = [] := List.reverse_eq_nil_iff.1 hl
      have hy' := hy
      change (divKind (N := N) (S := S) β).blk Φ.U ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 (Lap 1 Φ.U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S))) y = 0
      simp only [hl0] at hy' ⊢
      rw [rev_first_nil Fact.out j.2.1 (hl0 ▸ j.2.2)] at hy'
      rw [walkT_nil_eq hM hR hme heM hD]
      have e1 : (hCDir (N := N) S hM hR hD j.1.1 * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD j.1.1))
          (scalarCubeOp hM hR hme heM hD Φ.U j.1.1) * hCDir (N := N) S hM hR hD j.1.1) (Lap 1 Φ.U s.2.1) =
          (1 : ℂ) • (hCDir (N := N) S hM hR hD j.1.1 * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD j.1.1))
          (scalarCubeOp hM hR hme heM hD Φ.U j.1.1) * hCDir (N := N) S hM hR hD j.1.1) (Lap 1 Φ.U s.2.1) :=
        (one_smul _ _).symm
      rw [e1]
      exact divKind_blk_eq_zero_of_far (hD := hD) hM₃ β Φ.U j.1.1 _ _ (by simpa using hy')
    · rw [rev_first Fact.out j.2.1 j.2.2 hl] at hy
      change (divKind (N := N) (S := S) β).blk Φ.U ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 (Lap 1 Φ.U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S))) y = 0
      rw [walkT_cons_eq hM hR hme heM hD Φ.U j.1.1 qn j.1.2 m hl, transposeFactor_eq hme heM hD]
      exact divKind_blk_eq_zero_of_far (hD := hD) hM₃ β Φ.U qn _ _ (by simpa using hy)
  · -- bound
    intro j Φ hΦ s y hy
    have hmem : ∀ z ∈ j.1.1 :: j.1.2,
        (z, 0) ∈ (scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)
    have hFr' : ∀ z ∈ j.1.1 :: j.1.2, ∃ V : Config N (SequenceAverages.N0 S),
        (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
          x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → Φ.U ν x = V ν x) ∧
        RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
        CubeFrame hM hR hme heM hD Φ.U α z := fun z hz =>
      hFr _ Φ hΦ (z, 0) (hmem z hz) rfl
    obtain ⟨Vq, hUVq, hDataq, -, -⟩ := hFr' j.1.1 List.mem_cons_self
    have hK1 : (toDomainsDirichlet S hM hR hD).InD j.1.1 →
        IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD j.1.1)) (scalarCubeOp hM hR hme heM hD Φ.U j.1.1)) := by
      intro hq
      rw [ckern_local hme heM hD Φ.U Vq hm he hR₀ Fact.out j.1.1 hUVq]
      obtain ⟨-, hu, -⟩ := hDataq.cubes j.1.1 hq
      exact hu
    have hW : ∀ z ∈ ptsB hM hR j.1.1, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
        ‖Ad (Wf S Φ.U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S Φ.U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun z hz x _ Z =>
      hWadm _ Φ hΦ j.1.1 (hmem j.1.1 List.mem_cons_self) z.1 z.2
        (ptsB_mem_enl4 (hD := hD) hM₃ j.2.1 hz) x Z
    exact transposed_bound_all hme heM hD hLT hRM3 Φ.U hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hβ₀ hβ₁ hB hCoef
      hK0 hK hKt0 hKt hεdef hρdef hρε hsum hδ0 hδσ hθ hPos hZero j.1.1 j.1.2 j.2.1 j.2.2 hFr' hK1 hW s y hy
  · -- local_quad
    intro j Φ Φ' h
    have hUV : ∀ z ∈ j.1.1 :: j.1.2, ∀ μ x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
        x + unit _ μ ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → Φ.U μ x = Φ'.U μ x := fun z hz μ x h1 h2 =>
      (h.2.1 μ x (tcube5_sub_Xrev j.1.1 j.1.2 j.2.1 j.2.2 hz h1) (tcube5_sub_Xrev j.1.1 j.1.2 j.2.1 j.2.2 hz h2)).1
    have hWl : scalarDirichletWalkT hM hR hme heM hD Φ.U j.1.1 j.1.2 =
        scalarDirichletWalkT hM hR hme heM hD Φ'.U j.1.1 j.1.2 :=
      scalar_dirichlet_walk_transpose_local_on_cubes hM hR hme heM hD Φ.U Φ'.U hM₃ hm he hR₀ Fact.out
        j.1.1 j.1.2 hUV
    refine ContinuousLinearMap.ext fun s => ?_
    rw [iii_apply, iii_apply]
    have key : scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 (Lap 1 Φ.U s.2.1) =
        scalarDirichletWalkTLinear hM hR hme heM hD Φ'.U j.1.1 j.1.2 (Lap 1 Φ'.U s.2.1) := by
      rw [scalar_dirichlet_walkT_linear_apply, hWl, ← scalar_dirichlet_walkT_linear_apply]
      exact walkT_congr_input hme heM hD Φ'.U j.1.1 j.1.2
        (cutoff_lap_local hD hM₃ j.1.1 Φ.U Φ'.U s.2.1 (hUV j.1.1 List.mem_cons_self))
    change ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 (Lap 1 Φ.U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S))) =
      ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD Φ'.U j.1.1 j.1.2 (Lap 1 Φ'.U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S)))
    rw [key]
  · -- holo
    intro j U v W _ _ φ hφ hadm
    rw [scalarWalkRev_X] at hadm
    have h := hHolo j.1.1 j.1.2 j.2.1 j.2.2 U v φ hφ hadm
    let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
    have ha : a0c ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
    have h1 : AnalyticAt ℂ (fun w => eclm (WalksG.walkTerm
        (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) j.1.1 j.1.2)) 0 := by
      refine (h.const_smul (c := (a0c ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun w => ?_)
      ext f : 1
      simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.smul_apply, eclm_apply, smul_smul, a0c, inv_mul_cancel₀ (pow_ne_zero 2 ha), one_smul]
    have h2 := walkT_analyticAt hM hR hme heM hD (fun w => (Quad.move U (v + φ w)).U) 0 j.1.1 j.1.2 h1
    have h3 := lap_move_analyticAt U v φ
    have h4 := prodMid_analyticAt (F₁ := Form1 N (SequenceAverages.N0 S)) (F₂ := Form2 N (SequenceAverages.N0 S))
      (h2.mul h3)
    exact h4.clm_comp analyticAt_const
  · -- covariant
    intro j Φ u _ hΦ hΦu s
    have hIn : ∀ z ∈ j.1.1 :: j.1.2, (toDomainsDirichlet S hM hR hD).InD z :=
      chain_forall (fun a b h => h.2.1) j.2.1 j.2.2
    have hmem : ∀ z ∈ j.1.1 :: j.1.2,
        (z, 0) ∈ (scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)
    have hW := LinearMap.congr_fun (walkT_cov_complex hme heM hD Φ.U u hM₃ he hn2 j.1.1 j.1.2 hIn
      (fun z hz => ⟨hCone _ Φ hΦ z (hmem z hz), hCone _ (Φ.gauge u) hΦu z (hmem z hz)⟩)) (LapM Φ.U s.2.1)
    rw [Module.End.mul_apply, Module.End.mul_apply] at hW
    have hL := lapM_gauge Φ.U u s.2.1
    have hg : (Φ.gauge u).U = Φ.U.gauge u := rfl
    rw [iii_apply, iii_apply]
    change ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD (Φ.gauge u).U j.1.1 j.1.2
          (LapM (Φ.gauge u).U (fun x => Ad (u x) (s.2.1 x))),
        (0 : Form1 N (SequenceAverages.N0 S))) =
      (divKind (N := N) (S := S) β).act u ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 (LapM Φ.U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S)))
    rw [hg, hL]
    have hA : (fun x => Ad (u x) (LapM Φ.U s.2.1 x)) = SFCov.AdL0 S u (LapM Φ.U s.2.1) := rfl
    rw [hA, hW]
    ext <;> simp [divKind, Ad, SFCov.AdL0, AdF0]
  · -- majorant
    intro q r s hs
    exact transposed_majorant hD Fact.out hN' hBo0 hCw hMpos hcond q r s hs

end CoreLean.WalkFamilies
