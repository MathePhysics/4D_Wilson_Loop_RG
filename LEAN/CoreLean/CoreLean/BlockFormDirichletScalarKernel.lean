module

public import CoreLean.SFProjBridge
public import CoreLean.LayerBonds2

@[expose] public section

/-! The support of the scalar projection range at the Dirichlet margin. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom SmallFieldBlocks SequenceAverages SequenceOperators SFBounds

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- A scalar field in the kernel of the sequence average vanishes off
the first layer, where the average is the identity. -/
theorem scalar_avg_kernel_support (S : SeqDom) (inN : Matˣ → Prop) (log : Matˣ → Mat)
    (U : Config N (SequenceAverages.N0 S)) (v : Form0 N (SequenceAverages.N0 S))
    (hv : Qpseq S inN log U v = 0)
    (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∉ S.Ω 1) : v x = 0 := by
  have h0 : S.toDomSeq.sc x = 0 := by
    have h := (S.toDomSeq.mem_iff x 1).not.mp (fun h => hx (S.mem_toDomSeq_Ω.mp h))
    omega
  have hxB : x ∈ detB S.toDomSeq := by
    apply (mem_detB_iff_inLat S x).mpr
    simp only [h0, Blocks.InLat, Blocks.IsMul, pow_zero, Nat.cast_one, one_mul]
    intro i
    refine ⟨((x i).val : ℤ), ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let b := toBP S x hxB
  have hb : b.1.1 = 0 := h0
  have h := Qpseq_scale_zero S inN log U v b hb
  rw [hv] at h
  change (0 : Mat) = v (crd S 0 (S.ef x)) at h
  simpa only [crd_zero_emb] using h.symm

/-- The image of the scalar average kernel under the full scalar
operator is supported in any domain with the manuscript's margin. -/
theorem scalar_avg_kernel_delta_supported (S : SeqDom) (inN : Matˣ → Prop) (log : Matˣ → Mat)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (D : Set (Tor (ellT S.L S.mT)))
    (hD : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ D)
    (v : Form0 N (SequenceAverages.N0 S)) (hv : Qpseq S inN log U v = 0)
    (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∉ D) :
    v x = 0 ∧ DeltaP S inN log U aa v x = 0 := by
  let a := (SequenceAverages.a0 S : ℂ)
  have hsp := SeqDom.sp_pos (k := S.k) S.Lpos 1
  have hsp01 : sp S.L S.k 0 ≤ sp S.L S.k 1 := S.sp_mono (by omega)
  have hNear (z : Site (SequenceAverages.N0 S))
      (hz : dist (S.ef x) (S.ef z) ≤ sp S.L S.k 0) : v z = 0 :=
    scalar_avg_kernel_support S inN log U v hv z
      (fun h => hx (hD _ h _ (hz.trans (by linarith only [hsp, hsp01]))))
  have h0 : v x = 0 := hNear x (by rw [dist_self]; exact (SeqDom.sp_pos S.Lpos 0).le)
  have hFw (μ : Fin 4) : v (x + unit _ μ) = 0 := by
    apply hNear
    rw [ef_add_unit S x μ]
    exact S.dist_bend 0 (S.ef x) μ
  have hBw (μ : Fin 4) : v (x - unit _ μ) = 0 := by
    apply hNear
    rw [dist_comm]
    have h := S.dist_bend 0 (S.ef (x - unit _ μ)) μ
    rwa [← ef_add_unit S (x - unit _ μ) μ, sub_add_cancel] at h
  refine ⟨h0, ?_⟩
  have hQ : constraintOp0 S inN log U aa v = 0 := by
    simp only [constraintOp0, LinearMap.comp_apply, hv, map_zero]
  rw [DeltaP, LinearMap.add_apply, hQ, add_zero]
  change Lap a U v x = 0
  unfold Lap
  refine Finset.sum_eq_zero fun μ _ => ?_
  have h1 : Dfw a U μ v x = 0 := by simp [Dfw, h0, hFw μ, Ad]
  have h2 : Dfw a U μ v (x - unit _ μ) = 0 := by
    simp [Dfw, h0, hBw μ, sub_add_cancel, Ad]
  simp [Dbw, h1, h2, Ad]

end CoreLean.BlockFormDirichlet
