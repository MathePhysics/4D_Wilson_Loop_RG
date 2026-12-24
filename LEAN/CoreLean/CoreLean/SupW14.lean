module

public import CoreLean.SupW13

@[expose] public section

/-! # The supremum of a transposed walk term on a block

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`, the terms `G'^T_ω𝒟'`). A transposed walk term of positive length is
the transposed factor of its last cube applied to the chain of the others applied to the input factor; its source is the
sum of its block pieces. The supremum on the block of `y` of the term is at most `B` times the weighted sum of the
suprema of the chain (`transpose_factor_of_frame`, at the rate `ρ ≤ δ_sf`), and these are bounded by the profiles of the
pieces (`transposed_profile`): `transposed_sup_pos`. The input profiles are those of `input_factor_local` for a
difference (`input_D_profile`, with `A = J L a_y`) and of `input_id_of_frame` without one (`input_id_profile`, with
`A = c_vL²a_y²` and the scale comparison squared). The terms of length `0` are the input factors (`input_D_zero`,
`input_id_zero`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- A block piece vanishes on the other blocks. -/
lemma nrmB_blockPiece_ne (f : Fine → Mat) {z z' : Bp S} (hne : z' ≠ z) : nrmB S (blockPiece f z) z' = 0 := by
  refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
  rw [blockPiece_of_not_mem f z fun hxz => hne (Subtype.ext ((RetainedUnit.bc_eq_of_mem_blockC S z' hx).symm.trans
    (RetainedUnit.bc_eq_of_mem_blockC S z hxz))), norm_zero]

omit [NeZero N] in
/-- A block piece is at most the source on its block. -/
lemma nrmB_blockPiece_self (f : Fine → Mat) (z : Bp S) : nrmB S (blockPiece f z) z ≤ nrmB S f z :=
  nrmB_le_of (nrmB_nonneg _ _) fun x _ => norm_blockPiece_le f z x

omit [NeZero N] in
/-- **The weighted sum of the suprema of a block piece is its own term.** -/
lemma sum_blockPiece_le (f : Fine → Mat) (X : Finset (Bp S)) (a : Bp S → ℝ) (z : Bp S) :
    ∑ z' ∈ X, Real.exp (-(a z')) * nrmB S (blockPiece f z) z' ≤ Real.exp (-(a z)) * nrmB S f z := by
  have hz0 : 0 ≤ Real.exp (-(a z)) * nrmB S f z := mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  by_cases hz : z ∈ X
  · rw [Finset.sum_eq_single z (fun z' _ hne => by rw [nrmB_blockPiece_ne f hne, mul_zero])
      (fun h => absurd hz h)]
    exact mul_le_mul_of_nonneg_left (nrmB_blockPiece_self f z) (Real.exp_pos _).le
  · have h0 : ∀ z' ∈ X, Real.exp (-(a z')) * nrmB S (blockPiece f z) z' = 0 := fun z' hz' => by
      have hne : z' ≠ z := fun h => hz (h ▸ hz')
      rw [nrmB_blockPiece_ne f hne, mul_zero]
    rw [Finset.sum_eq_zero h0]
    exact hz0

omit [NeZero N] in
/-- The supremum of a multiple. -/
lemma nrmB_smul_le (c : ℂ) (f : Fine → Mat) (y : Bp S) : nrmB S (c • f) y ≤ ‖c‖ * nrmB S f y :=
  nrmB_le_of (mul_nonneg (norm_nonneg _) (nrmB_nonneg _ _)) fun x hx => by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_le_nrmB f y hx) (norm_nonneg _)

/-- **The supremum norm on a block is the source kind's block norm.** -/
lemma sourceKind_le_nrmB (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (y : Bp S) :
    (sourceKind (N := N) (S := S)).blk U f y ≤ nrmB S f y :=
  supSet_le_of _ _ (nrmB_nonneg _ _) fun x hx =>
    (pi_norm_le_iff_of_nonneg (nrmB_nonneg _ _)).2 fun _ => norm_le_nrmB f y (Finset.mem_coe.1 hx)

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The supremum of a transposed walk term of positive length on a block**, the input a sum of pieces with the
profiles of `transposed_profile`. -/
theorem transposed_sup_pos (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) {ρ ε c : ℝ} (hε : 0 ≤ ε) (hρε : 0 < ρ - ε)
    (hρδ : ρ ≤ dsf0 S) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (q qn : Cube S hM hR) (m : List (Cube S hM hR)) (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r)
    (hfn : CubeFrame hM hR hme heM hD U α qn) (s : Finset (Bp S)) (μz : Bp S → Fine → Mat) (y : Bp S)
    {A : ℝ} (hA : 0 ≤ A) (Φ0 : Bp S → ℝ) (hΦ0 : ∀ z, 0 ≤ Φ0 z)
    (hμ0 : ∀ z p, p ∉ ptsB hM hR q → nrmB S (μz z) p = 0)
    (hμ : ∀ z, ∀ p ∈ ptsB hM hR q,
      nrmB S (μz z) p ≤ A * Real.exp (ε * S.dF y.1 p.1) * Real.exp (-(ρ * S.dF z.1 p.1)) * Φ0 z)
    (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ s, WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (m ++ [q]) y z (Dω z)) :
    nrmB S (scalarDirichletTransposeFactor hM hR hme heM hD U qn
        (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m (∑ z ∈ s, μz z))) y ≤
      B * (B * c) ^ m.length * ∑ z ∈ s, c * A * Φ0 z * Real.exp (-((ρ - ε) / 2 * Dω z)) := by
  rw [applyE_sum (fun r => scalarDirichletTransposeFactor hM hR hme heM hD U r), map_sum]
  refine (nrmB_sum_le _ _ y).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hE := transpose_factor_of_frame hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef qn hfn
  have hprof := transposed_profile hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef hε hρε
    hρδ hsum qn q m hfr (μz z) y z (A := A) (Φ0 := Φ0 z) hA (hΦ0 z) (hμ0 z) (hμ z) (Dω z) (hDω z hz)
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hR0 : 0 ≤ B * ((B * c) ^ m.length * (c * A * Φ0 z * Real.exp (-((ρ - ε) / 2 * Dω z)))) :=
    mul_nonneg hB (mul_nonneg (pow_nonneg (mul_nonneg hB hc0) _)
      (mul_nonneg (mul_nonneg (mul_nonneg hc0 hA) (hΦ0 z)) (Real.exp_pos _).le))
  by_cases hy : y ∈ ptsB hM hR qn
  · refine ((hE _ y).2 hy).trans ?_
    have hmono : ∑ p ∈ ptsB hM hR qn, Real.exp (-(dsf0 S * S.dF y.1 p.1)) *
          nrmB S (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m (μz z)) p ≤
        ∑ p ∈ ptsB hM hR qn, Real.exp (-(ρ * S.dF y.1 p.1)) *
          nrmB S (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m (μz z)) p :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))) (nrmB_nonneg _ _)
    calc _ ≤ B * ((B * c) ^ m.length * (c * A * Φ0 z) * Real.exp (-((ρ - ε) / 2 * Dω z))) :=
          mul_le_mul_of_nonneg_left (hmono.trans hprof) hB
      _ = _ := by ring
  · rw [(hE _ y).1 hy]
    exact hR0.trans_eq (by ring)

/-- **The profile of the input factor with a difference** in the form of `transposed_profile`. -/
theorem input_D_profile (U Vq : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ J : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hJ0 : 0 ≤ J) (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J) (q : Cube S hM hR)
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α) (b : Bool) (κ : Fin 4) (k : Fine → Mat)
    (y z : Bp S) :
    let T := hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q
    (∀ p, p ∉ ptsB hM hR q → nrmB S (T (Dd b U κ (blockPiece k z))) p = 0) ∧
    ∀ p ∈ ptsB hM hR q, nrmB S (T (Dd b U κ (blockPiece k z))) p ≤
      J * S.L * aB S y * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 p.1) *
        Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z := by
  intro T
  have hin := input_factor_local hM hR hme heM hD U Vq hM₃ hm he hR₀ hwide hC₁ hLip q hUVq hDataq b κ z
    (blockPiece k z) (fun x hx => blockPiece_of_not_mem k z hx) (nrmB_nonneg _ _) (norm_blockPiece_le k z)
  refine ⟨fun p hp => (hin p).1 hp, fun p hp => ((hin p).2 hp).trans ?_⟩
  have hsc := (pow_sc_le_dF S y.1 p.1).1
  have hn := nrmB_nonneg (S := S) k z
  rw [show S.dF p.1 z.1 = S.dF z.1 p.1 from S.dF_comm _ _]
  have hX : 0 ≤ Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z := by positivity
  calc Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * (S.L : ℝ) ^ S.toDomSeq.sc p.1 *
        Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z
      = Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * ((S.L : ℝ) ^ S.toDomSeq.sc p.1 *
        (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z)) := by ring
    _ ≤ J * ((S.L : ℝ) ^ S.toDomSeq.sc p.1 * (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z)) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
    _ ≤ J * ((S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1 *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 p.1)) *
        (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc hX) hJ0
    _ = _ := by simp only [aB]; ring

/-- **The profile of the input factor without a difference** in the form of `transposed_profile`, with the scale
comparison squared. -/
theorem input_id_profile (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q : Cube S hM hR) (hq : CubeFrame hM hR hme heM hD U α q) (k : Fine → Mat) (y z : Bp S) :
    let T := hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q
    (∀ p, p ∉ ptsB hM hR q → nrmB S (T (blockPiece k z)) p = 0) ∧
    ∀ p ∈ ptsB hM hR q, nrmB S (T (blockPiece k z)) p ≤
      max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S y ^ 2 *
        Real.exp (2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF y.1 p.1) *
        Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z := by
  intro T
  have hF := input_id_of_frame hme heM U hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond q hq
  refine ⟨fun p hp => (hF (blockPiece k z) p).1 hp, fun p hp => ((hF (blockPiece k z) p).2 hp).trans ?_⟩
  have hsum := sum_blockPiece_le k (ptsB hM hR q) (fun z' => 7 / 8 * dsf0 S * S.dF p.1 z'.1) z
  rw [show S.dF p.1 z.1 = S.dF z.1 p.1 from S.dF_comm _ _] at hsum
  have hcv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  have hsc := (pow_sc_le_dF S y.1 p.1).1
  have hp0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by positivity
  have hsq : (S.L : ℝ) ^ (2 * S.toDomSeq.sc p.1) ≤ (S.L : ℝ) ^ 2 * aB S y ^ 2 *
      Real.exp (2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF y.1 p.1) := by
    rw [pow_mul', show (2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF y.1 p.1) =
      (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 p.1) +
        (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 p.1) by ring, Real.exp_add]
    have := pow_le_pow_left₀ hp0 hsc 2
    calc _ ≤ (S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1 *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 p.1)) ^ 2 := this
      _ = _ := by simp only [aB]; ring
  have hX : 0 ≤ Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z :=
    mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  calc max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc p.1) *
        ∑ z' ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF p.1 z'.1)) * nrmB S (blockPiece k z) z'
      ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc p.1) *
        (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hcv (by positivity))
    _ ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * ((S.L : ℝ) ^ 2 * aB S y ^ 2 *
          Real.exp (2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF y.1 p.1)) *
        (Real.exp (-(7 / 8 * dsf0 S * S.dF z.1 p.1)) * nrmB S k z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hcv) hX
    _ = _ := by ring

end CoreLean.WalkFamilies
