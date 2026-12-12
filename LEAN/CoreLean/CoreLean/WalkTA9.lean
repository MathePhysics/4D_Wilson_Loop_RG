import CoreLean.WalkTA6d
import CoreLean.WalkTA6f
import CoreLean.WalkTA7c
import CoreLean.WalkW1Bound

/-! # (W1) for the transposed walks of `G'^T`

BALABAN_CORE.tex, l. 9826 ((W1) of the second statement of `lem:scalar-walk-expansion`). The term of the reversed walk
`ω' = (□_n, …, □₀)` at a source `k` is `(0, a₀G'^T_ωD^*_{𝐔,μ}k, 0)` (`transposed_apply`). Its output is the cutoff of
the first cube of `ω'` applied to a function (`transposeFactor_eq`), so its block norm vanishes off `□̃_n⁴`
(`transposed_vanishes_first`); it reads `k` through the cutoff of `□₀`, the last cube of `ω'`, so on `□̃₀⁴` only
(`transposed_reads_last`). At a configuration with frames of the cubes of the walk its block norm is bounded by the
block norms of the transposed walk terms (`transposed_walk_pos`, `transposed_walk_zero`), with the walk distance of `ω'`
bounding the chains through its cubes (`rev_isLow`, `rev_isLow_nil`) and the sum over the points of `□₀` a sum over the
points of `□̃₀⁴` (`sum_ptsB_le_enl`): `transposed_bound`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The walk distance is nonnegative. -/
lemma rwalk_dist_nonneg {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
    (ω : RWalk hD RW) (y y' : Fine) : 0 ≤ ω.dist y y' := by
  apply Real.sInf_nonneg
  rintro d ⟨z, -, hl, rfl⟩
  exact add_nonneg (add_nonneg (S.dF_nonneg _ _) (Finset.sum_nonneg fun l _ => S.dF_nonneg _ _)) (S.dF_nonneg _ _)

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

omit [NeZero N] in
/-- The transposed factor of a cube is the cutoff of the cube applied to a function. -/
lemma transposeFactor_eq {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (r : Cube S hM hR) (w : Fine → Mat) :
    scalarDirichletTransposeFactor hM hR hme heM hD U r w =
      hCDir (N := N) S hM hR hD r ((cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
        (scalarCubeOp hM hR hme heM hD U r) * WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD r) *
          piD (S.ef ⁻¹' ΩD) : Module.End ℂ (Fine → Mat)) w) := rfl

/-- The term `k ↦ (0, cG'^T_ωD^*_{𝐔,μ}k, 0)` at a source. -/
lemma transposed_apply {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (l : List (Cube S hM hR)) (μ : Fin 4) (c : ℂ)
    (f : Fine → Mat) :
    ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (c • scalarDirichletWalkTLinear hM hR hme heM hD U q l * DbwL S U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) f =
      ((0 : Form2 N (SequenceAverages.N0 S)), c • scalarDirichletWalkTLinear hM hR hme heM hD U q l (Dd false U μ f),
        (0 : Form1 N (SequenceAverages.N0 S))) := by
  have hD1 : DbwL S U μ f = Dd false U μ f := funext fun x => DbwL_apply S U μ f x
  simp only [ContinuousLinearMap.prod_apply, zero_apply, LinearMap.coe_toContinuousLinearMap',
    mul_apply_eq_comp, LinearMap.smul_apply, hD1]

/-- **(W1) of the second statement: the output vanishes off the first cube of the reversed walk.** -/
theorem transposed_vanishes_first (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hM₃ : 3 ≤ S.mM) {RW : ℕ} (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (μ : Fin 4) (c : ℂ) (f : Fine → Mat) (y : Bp S)
    (hy : y.1 ∉ enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.1
      ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.2 + 4)) :
    (divKind (N := N) (S := S) β).blk U (((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (c • scalarDirichletWalkTLinear hM hR hme heM hD U q l * DbwL S U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) f) y = 0 := by
  rw [transposed_apply hme heM hD]
  rcases hl : l.reverse with _ | ⟨qn, m⟩
  · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
    subst hl0
    rw [rev_first_nil (wideDom_univ S) hq hc] at hy
    rw [walkT_nil_eq hM hR hme heM hD]
    exact divKind_blk_eq_zero_of_far (hD := hD) hM₃ β U q c _ hy
  · rw [rev_first (wideDom_univ S) hq hc hl] at hy
    rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl, smul_smul, transposeFactor_eq hme heM hD]
    exact divKind_blk_eq_zero_of_far (hD := hD) hM₃ β U qn _ _ hy

open Classical in
/-- **(W1) of the second statement: the input is read on the last cube of the reversed walk.** -/
theorem transposed_reads_last (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hM₃ : 3 ≤ S.mM) {RW : ℕ} (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (μ : Fin 4) (c : ℂ) (f : Fine → Mat) :
    ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (c • scalarDirichletWalkTLinear hM hR hme heM hD U q l * DbwL S U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) f =
      ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (c • scalarDirichletWalkTLinear hM hR hme heM hD U q l * DbwL S U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S))))
        ((sourceKind (N := N) (S := S)).rest (enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.1
          ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.2 + 4)) f) := by
  rw [rev_last (wideDom_univ S) hq hc, transposed_apply hme heM hD, transposed_apply hme heM hD]
  have h := walkT_congr_input hme heM hD U q l (cutoff_Dbw_rest (hD := hD) hM₃ q U μ f)
  exact congrArg (fun t => ((0 : Form2 N (SequenceAverages.N0 S)), c • t, (0 : Form1 N (SequenceAverages.N0 S)))) h

open Classical in
/-- **(W1) of the second statement: the bound** of the block norm of a term of the reversed walk at a configuration
with frames of the cubes of the walk. -/
theorem transposed_bound (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ}
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K J c Kt Bw θ δ : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hJ0 : 0 ≤ J) (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J) (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeff S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    (hρε : 0 < 7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ) (hδσ : δ ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2)
    (hθ : B * c ≤ θ)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * J * S.L) ≤ Bw * θ)
    (hZero : J * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
        257 * (J * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) ≤ Bw)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (μ : Fin 4)
    (hFr : ∀ z ∈ q :: l, ∃ V : Config N (SequenceAverages.N0 S),
      (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
        x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U ν x = V ν x) ∧
      RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
      CubeFrame hM hR hme heM hD U α z)
    (f : Fine → Mat) (y : Bp S)
    (hy : y.1 ∈ enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.1
      ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.2 + 4)) :
    (divKind (N := N) (S := S) β).blk U (((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (((SequenceAverages.a0 S : ℝ) : ℂ) •
          scalarDirichletWalkTLinear hM hR hme heM hD U q l * DbwL S U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) f) y ≤
      Bw * θ ^ l.length * WalkLocal.vectorBlockSpacing S y.1 ^ (0 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S =>
          y'.1 ∈ enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.1
            ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.2 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
  have hwide := wideDom_univ S
  have hΩ : ∀ x : Fine, S.ef x ∈ (Set.univ : Set (Tor (ellT S.L S.mT))) := fun _ => Set.mem_univ _
  have hε : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hds := dsf0_pos S
  have hc0 : 0 ≤ c := by
    obtain ⟨y₀⟩ : Nonempty (Bp S) := ⟨y⟩
    exact (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans (hsum y₀)
  have hy9 : ∀ r : Cube S hM hR, y.1 ∈ enl r (0 + 4) → y.1 ∈ enl r 9 := fun r h => by
    have h4 : dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((0 + 4 : ℕ) : ℝ) + 1) * sM S r.1 := h
    have := sM_pos (S := S) r.1
    show dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S r.1
    push_cast at h4 ⊢; linarith
  -- the sum over the points of the last cube
  have hS2 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
      Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) *
        (sourceKind (N := N) (S := S)).blk U f y' :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le ((sourceKind_isBlockNorm (N := N) (S := S)).nonneg U f z)
  rw [rev_last (wideDom_univ S) hq hc, zpow_zero, mul_one, transposed_apply hme heM hD]
  rcases hl : l.reverse with _ | ⟨qn, m⟩
  · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
    subst hl0
    rw [rev_first_nil (wideDom_univ S) hq hc] at hy
    rw [walkT_nil_eq hM hR hme heM hD]
    obtain ⟨Vq, hUVq, hDataq, hVTq, -⟩ := hFr q List.mem_cons_self
    have hδρ : δ ≤ 7 / 8 * dsf0 S := by linarith
    have hz := transposed_walk_zero hM hR hme heM hD hLT hRM3 U Vq hM₃ hm he hR₀ hwide hΩ hC₁ hLip q hUVq hDataq
      hVTq hβ₀ hβ₁ hJ0 hJ hKt0 hKt hδ0 hδρ false μ f y
      (fun z => (scalarWalkRev hD RW (wideDom_univ S) q [] hq hc).dist y.1 z.1)
      (fun z _ => rev_isLow_nil hwide hM₃ hq hc y z (hy9 q hy))
    refine hz.trans ?_
    have hZ0 : 0 ≤ J * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
        (Kt * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
          257 * (J * (S.L : ℝ) ^ 2 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) := by
      have := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
      positivity
    rw [List.length_nil, pow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left (sum_ptsB_le_enl hM₃ hq U f
      (fun z => δ * (scalarWalkRev hD RW (wideDom_univ S) q [] hq hc).dist y.1 z.1)) hZ0).trans
      (mul_le_mul_of_nonneg_right hZero hS2)
  · rw [rev_first (wideDom_univ S) hq hc hl] at hy
    have hlen : l.length = m.length + 1 := by
      rw [← List.length_reverse, hl]
      rfl
    have hml : ∀ r ∈ qn :: m, r ∈ q :: l := fun r hr =>
      List.mem_cons_of_mem q (List.mem_reverse.1 (by rw [hl]; exact hr))
    have hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r := fun r hr => by
      obtain ⟨_, _, _, _, h⟩ := hFr r (hml r (List.mem_cons_of_mem qn hr))
      exact h
    obtain ⟨Vn, hUVn, hDatan, hVTn, -⟩ := hFr qn (hml qn List.mem_cons_self)
    obtain ⟨Vq, hUVq, hDataq, -, -⟩ := hFr q List.mem_cons_self
    rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl, smul_smul]
    have hp := transposed_walk_pos hM hR hme heM hD hLT hRM3 U Vn Vq hM₃ hm he hR₀ hwide hΩ hC₁ hLip hC₂ hSecond
      q qn m hfr hUVn hDatan hVTn hUVq hDataq hβ₀ hβ₁ hB hCoef hK0 hK hJ0 hJ hρε hsum false μ l.length f y
      (fun z => (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)
      (fun z _ => rev_isLow hwide hM₃ hq hc hl y z (hy9 qn hy))
    refine hp.trans ?_
    have hE := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    have hKp1 : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B) :=
      add_nonneg hB (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hK0 hE) (mul_nonneg (by norm_num) hB)))
    have hcJL : 0 ≤ c * J * S.L := mul_nonneg (mul_nonneg hc0 hJ0) (Nat.cast_nonneg _)
    have hKp0 : 0 ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (c * J * S.L) := mul_nonneg hKp1 hcJL
    have hBc0 : 0 ≤ B * c := mul_nonneg hB hc0
    have hconst : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * J * S.L) ≤ Bw * θ ^ l.length :=
      calc _ = (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
            (c * J * S.L) * (B * c) ^ m.length := by ring
        _ ≤ Bw * θ * θ ^ m.length :=
          mul_le_mul hPos (pow_le_pow_left₀ hBc0 hθ _) (pow_nonneg hBc0 _) (hKp0.trans hPos)
        _ = Bw * θ ^ l.length := by rw [hlen]; ring
    have hS : ∑ z ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S -
        Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)) *
          nrmB S f z ≤
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
      refine le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hδσ (rwalk_dist_nonneg _ _ _)))) (nrmB_nonneg _ _)) ?_
      exact sum_ptsB_le_enl hM₃ hq U f (fun z => δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)
    have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S -
        Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)) *
          nrmB S f z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
    have hL0 : 0 ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * J * S.L) := mul_nonneg (mul_nonneg hKp1 (pow_nonneg hBc0 _)) hcJL
    exact mul_le_mul hconst hS hS1 (hL0.trans hconst)

end CoreLean.WalkFamilies
