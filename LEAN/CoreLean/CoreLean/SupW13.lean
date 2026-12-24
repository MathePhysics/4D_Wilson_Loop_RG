module

public import CoreLean.SupW12
public import CoreLean.WalkTA6d
public import CoreLean.WalkTA9
public import CoreLean.WalkFirstFrame

@[expose] public section

/-! # The input factors of the transposed walks in the supremum norms

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`: "the same holds for `G'^T_ω𝒟'` with the reversed walk"; "a point of
`𝐁` whose block meets the support of `h_□` lies in `□`"). The block centre of a site within the distance `1` of a site
where `h_□` does not vanish lies in `□̃⁴` (`bc_nbr_mem_enl4`): the site is within `(2/3)M_wa_j + a₀ < M_wa_j` of the
centre of `□`, so its scale is at most `j + 1` and its block centre within `M_wa_j` of it. The input factor
`h_□G'_□h_□` of a transposed walk without a difference has, at a configuration with a frame of `□`, the block bound
`c_va_y²Σ_ze^{-ρd(y,z)}[f]_z`, `ρ = (7/8)δ_sf`, of the frame (`input_id_of_frame`, from
`scalar_dirichlet_factor_local` and `scalar_dirichlet_walk_block_factors`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The block centre of a neighbour of a site of the support of `h_□` lies in `□̃⁴`.** -/
lemma bc_nbr_mem_enl4 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {x p : Fine} (h0 : hWDir S hM hR hD q x ≠ 0)
    (hp : Blocks.dinf p x ≤ 1) : SmallFieldBlocks.bc S.toDomSeq p ∈ enl q 4 := by
  set y' := SmallFieldBlocks.bc S.toDomSeq p with hy'
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have h12 := a0_le_sM (S := S) q.1 hM
  have hxc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hpx : dist (S.ef p) (S.ef x) ≤ SequenceAverages.a0 S := by
    rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT p - emb S.L S.k S.mT x‖ ≤ _
    rw [norm_emb_sub S.Lpos (N0_eq S)]
    have hp' : (Blocks.dinf p x : ℝ) ≤ 1 := by exact_mod_cast hp
    have : (Blocks.dinf p x : ℝ) * eta S.L S.k ≤ 1 * SequenceAverages.a0 S :=
      mul_le_mul_of_nonneg_right hp' (eta_pos S.Lpos).le
    linarith
  have hpc : dist (S.ef p) (cubeC hM hR (q := q)) < sM S q.1 := by
    have := dist_triangle (S.ef p) (S.ef x) (cubeC hM hR (q := q))
    linarith
  have hscp : S.toDomSeq.sc p ≤ (q.1 : ℕ) + 1 :=
    WalkLocal.sc_le_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)
  have hpb := SFBounds.mem_blk_bc S p
  have hscy' : S.toDomSeq.sc y' = S.toDomSeq.sc p :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S p) hpb).symm
  have hd1 := SFBounds.dinf_lt_of_blk S hpb
  have hyp : dist (S.ef y') (S.ef p) < (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S := by
    rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT y' - emb S.L S.k S.mT p‖ < _
    rw [norm_emb_sub S.Lpos (N0_eq S), Blocks.dinf_comm]
    exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)
  have hpow : (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S ≤ sM S q.1 := by
    rw [hscy']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscp) ha0.le).trans (pow_succ_a0_le q.1 hM)
  show dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef y') (S.ef p) (cubeC hM hR (q := q))
  push_cast
  linarith

variable [NeZero N] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **The input factor `h_□G'_□h_□` at a configuration with a frame of `□`** has the block bound of the frame. -/
theorem input_id_of_frame (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q : Cube S hM hR) (hq : CubeFrame hM hR hme heM hD U α q) :
    WalksG.FBound (nrmB S) (fun (y z : Bp S) => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (fun f => (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) f) (ptsB hM hR q)
      (fun y => max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)) := by
  obtain ⟨V, hUV, hframe⟩ := hq
  have hK := (scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV).1
  have h := (scalar_dirichlet_walk_block_factors hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond hframe
    (le_max_left 0 (Cw S N (dsf0 S) α C₁ C₂)) (le_max_right 0 _) q).1
  simp only at hK
  rw [hK]
  exact h

end CoreLean.WalkFamilies
