module

public import CoreLean.WalkTA7d
public import CoreLean.WalkTA8a
public import CoreLean.SupW19
public import CoreLean.SupW20
public import CoreLean.TW10

@[expose] public section

/-! # `lem:transposed-walks`(ii): the terms `k ↦ (0, a₀²G'^T_ωk, 0)` form a family

BALABAN_CORE.tex, proof of `lem:transposed-walks`(ii) (l. 10158–10166): on the reversed walks, from sources to sources
in divergence form, with the exponent `1`. (W1): the bound is `transposed_bound_id`; the output vanishes off the first
cube of the reversed walk, which carries the cutoff of the output factor (`divKind_blk_eq_zero_of_far`); the input is
read on the last cube (`supT_reads_last` with the identity source). (W2): the locality, the holomorphy, and the
covariance of `a₀²G'^T_ω` are those of the sup-walk family with the identity source (`supT_local`, `supT_holo`,
`supT_cov`; `supFac S none = a₀²`, `diffSel U none = 1`), and `T ↦ (0, T, 0)` preserves all three
(`prodMid_analyticAt`). (W3): `transposed_majorant`.
* `walkT_id_eq`, `family_ii_id`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sup-walk operator with the identity source is `a₀²G'^T_ω`. -/
lemma walkT_id_eq {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (l : List (Cube S hM hR)) :
    LinearMap.toContinuousLinearMap (supFac S none • (scalarDirichletWalkTLinear hM hR hme heM hD U q l *
      diffSel U none)) =
    LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
      scalarDirichletWalkTLinear hM hR hme heM hD U q l) := by
  simp only [supFac, if_true, diffSel, mul_one]

open Classical in
/-- **The terms `k ↦ (0, a₀²G'^T_ωk, 0)` of the reversed walks form a family of walk terms** from sources to sources in
divergence form (`lem:transposed-walks`(ii)). -/
theorem family_ii_id (G : GaugeGroup N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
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
    (hρε : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ0 / 2)
    (hδσ : δ0 / 2 ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hθ : B * c ≤ Cw / (S.L : ℝ) ^ S.mM)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) ≤ Bw * (Cw / (S.L : ℝ) ^ S.mM))
    (hZero : max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
        Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
        257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) ≤ Bw)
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
    IsWalkFamily G sourceKind (divKind β) (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * Bw) 1 (δ0 / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => Bw * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => (0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
          scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) := by
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hθ0 : 0 ≤ Cw / (S.L : ℝ) ^ S.mM := div_nonneg hCw hMpos.le
  have hBw0 : 0 ≤ Bw := by
    have e7 := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    have h1 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
        Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_max_left _ _) (by positivity)) (by positivity)) e7
    have h2 : 0 ≤ Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
      mul_nonneg (mul_nonneg hKt0 (by positivity)) e7
    exact (add_nonneg h1 (mul_nonneg (by positivity) (add_nonneg h2 (mul_nonneg (by norm_num) h1)))).trans hZero
  have hT := walkT_id_eq (N := N) hme heM hD
  refine ⟨fun j => mul_nonneg hBw0 (pow_nonneg hθ0 _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro j Φ _ f
    have h := supT_reads_last (RW := RW) hme heM hD hM₃ none Φ.U j.1.1 j.1.2 j.2.1 j.2.2 f
    rw [hT] at h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply]
    rw [h]
  · -- vanishes_first
    intro j Φ _ f y hy
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply]
    rcases hl : j.1.2.reverse with _ | ⟨qn, m⟩
    · have hl0 : j.1.2 = [] := List.reverse_eq_nil_iff.1 hl
      have hy' := hy
      simp only [hl0] at hy' ⊢
      rw [rev_first_nil Fact.out j.2.1 (hl0 ▸ j.2.2)] at hy'
      rw [walkT_nil_eq hM hR hme heM hD]
      exact divKind_blk_eq_zero_of_far (hD := hD) hM₃ β Φ.U j.1.1 _ _ hy'
    · rw [rev_first Fact.out j.2.1 j.2.2 hl] at hy
      rw [walkT_cons_eq hM hR hme heM hD Φ.U j.1.1 qn j.1.2 m hl, smul_smul, transposeFactor_eq hme heM hD]
      exact divKind_blk_eq_zero_of_far (hD := hD) hM₃ β Φ.U qn _ _ hy
  · -- bound
    intro j Φ hΦ f y hy
    have hFr' : ∀ z ∈ j.1.1 :: j.1.2, ∃ V : Config N (SequenceAverages.N0 S),
        (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
          x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → Φ.U ν x = V ν x) ∧
        RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
        CubeFrame hM hR hme heM hD Φ.U α z := fun z hz =>
      hFr _ Φ hΦ (z, 0) (List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)) rfl
    exact transposed_bound_id hM hR hme heM hD hLT hRM3 Φ.U hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hβ₀ hβ₁ hB hCoef
      hK0 hK hKt0 hKt hρε hsum hδ0 hδσ hθ hPos hZero j.1.1 j.1.2 j.2.1 j.2.2 hFr' f y hy
  · -- local_quad
    intro j Φ Φ' h
    have h1 := supT_local hme heM hD hM₃ hm he hR₀ RW none j.1.1 j.1.2 j.2.1 j.2.2 Φ Φ' h
    rw [hT, hT] at h1
    simp only [h1]
  · -- holo
    intro j U v W _ _ φ hφ hadm
    rw [scalarWalkRev_X] at hadm
    have h1 := supT_holo hme heM hD none j.1.1 j.1.2 U v φ (hHolo j.1.1 j.1.2 j.2.1 j.2.2 U v φ hφ hadm)
    simp only [hT] at h1
    exact prodMid_analyticAt h1
  · -- covariant
    intro j Φ u _ hΦ hΦu f
    have hIn : ∀ z ∈ j.1.1 :: j.1.2, (toDomainsDirichlet S hM hR hD).InD z :=
      chain_forall (fun a b h => h.2.1) j.2.1 j.2.2
    have hmem : ∀ z ∈ j.1.1 :: j.1.2,
        (z, 0) ∈ (scalarWalkRev hD RW Fact.out j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz)
    have h1 := supT_cov hme heM hD Φ.U u hM₃ he hn2 j.1.1 j.1.2 hIn
      (fun z hz => ⟨hCone _ Φ hΦ z (hmem z hz), hCone _ (Φ.gauge u) hΦu z (hmem z hz)⟩) none f
    rw [hT, hT] at h1
    have hg : (Φ.gauge u).U = Φ.U.gauge u := rfl
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, hg]
    rw [h1]
    ext <;> simp [divKind, sourceKind, Ad]
  · -- majorant
    intro q r s hs
    exact transposed_majorant hD Fact.out hN' hBw0 hCw hMpos hcond q r s hs

end CoreLean.WalkFamilies
