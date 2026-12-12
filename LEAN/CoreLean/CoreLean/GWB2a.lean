import CoreLean.GWB1
import CoreLean.WalkVFacG3
import CoreLean.SBW27

/-! # `lem:g-walks`: `𝒢_□` as the operator `gOp` of the vector factor

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the block bound of `𝒢_□ = D^*h_□G_□h_□` is that of
the step "the factor `V_□`" of `thm:walks` (`g_BB`), whose operator `gOp` uses the unscaled difference `D^*_1` and the
local Green operator of the local sequence `cubeT` on its Dirichlet domain `cubeD`. Here: `D^*_{a₀} = a₀^{-1}D^*_1`
(`Ds1_scale`), `G_□ = GsD` of `cubeT` on `cubeD` at `Ω_D = 𝕋` (`vectorCubeGreen_cubeT`), hence `𝒢_□ = a₀^{-1}gOp`
(`gwG_eq_gOp`); and the hypothesis of `g_BB` that `h_□` and its backward translates vanish on the blocks centred farther
than `¾Ma_j` from the centre of `□` (`hW_far`), for `12L² ≤ M_w`.
* `Ds1_scale`, `vectorCubeGreen_cubeT`, `gwG_eq_gOp`, `hW_far`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **`D^*_a = a^{-1}D^*_1`.** -/
lemma Ds1_scale {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (A : Form1 N n) : Ds1 a U A = a⁻¹ • Ds1 1 U A := by
  funext x
  simp only [Ds1, Dbw, Pi.smul_apply, Finset.smul_sum, inv_one, one_smul]

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

/-- **`G_□` is the Green operator of `cubeT` on `cubeD`** at `Ω_D = 𝕋`. -/
lemma vectorCubeGreen_cubeT {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    vectorCubeGreen hM hR hme heM hD hG U q =
      GsD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne') := by
  have hop : vectorCubeOp hM hR hme heM hD hG U q =
      DeltaAD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (scalarCubeDir (S := S) hM hR hme heM hD q)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne') := by
    unfold vectorCubeOp
    exact dite_eq_left hq
  unfold vectorCubeGreen
  rw [hop, scalarCubeDir_univ hM hR hme heM hD hq]
  rfl

/-- **`𝒢_□ = a₀^{-1}gOp`** at `Ω_D = 𝕋`. -/
lemma gwG_eq_gOp {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S)) :
    gwG hG hM hR hme heM hD U q J =
      ((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ • gOp hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U
        (hWDir S hM hR hD q) J := by
  rw [gOp_apply]
  have hGq := vectorCubeGreen_cubeT hme heM hD hG U hq
  unfold gwG
  rw [LinearMap.comp_apply, mul_apply_eq_comp, mul_apply_eq_comp, hGq, Ds1L_apply, Ds1_scale]
  rfl

include hD in
/-- **`h_□` and its backward translates vanish on the blocks centred farther than `¾Ma_j` from the centre.** -/
lemma hW_far (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (x : Site (SequenceAverages.N0 S))
    (hx : 3 / 4 * sM S q.1 < dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q))) :
    hWDir S hM hR hD q x = 0 ∧ ∀ μ, hWDir S hM hR hD q (x - unit _ μ) = 0 := by
  have hs := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hq' := inD_of_inDdir S hM hR hD hq
  -- `L^{j+1}η ≤ M_w^{-1}L·sM ≤ sM/(12L)`
  have esM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hML' : 12 * (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hML
  have hpow : 24 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k) ≤ sM S q.1 := by
    rw [esM]
    have hLq : 0 ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by positivity
    calc 24 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k) = 24 * S.L * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by
          ring
      _ ≤ 12 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by
          apply mul_le_mul_of_nonneg_right _ hLq; nlinarith
      _ ≤ (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := mul_le_mul_of_nonneg_right hML' hLq
      _ = _ := by ring
  have hηle : eta S.L S.k ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k :=
    le_mul_of_one_le_left heta.le (one_le_pow₀ (by linarith))
  -- if `h_□` does not vanish at `z` with `|z − x|_∞ ≤ 1`, the block centre of `x` lies within `¾Ma_j`
  have key : ∀ z, dist (S.ef z) (S.ef x) ≤ eta S.L S.k → hWDir S hM hR hD q z ≠ 0 →
      dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1 := by
    intro z hzx h0
    have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    have hxc : dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 + eta S.L S.k := by
      have := dist_triangle (S.ef x) (S.ef z) (cubeC hM hR (q := q))
      rw [dist_comm] at hzx
      linarith
    have hsc : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 :=
      WalkLocal.sc_le_of_near hM hR hq' (by linarith)
    have hb := dist_blk_le (SFBounds.mem_blk_bc S x)
    rw [sc_bc] at hb
    have hb' : dist (S.ef x) (S.ef (bc S.toDomSeq x)) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k :=
      hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hsc) heta.le)
    have := dist_triangle (S.ef (bc S.toDomSeq x)) (S.ef x) (cubeC hM hR (q := q))
    rw [dist_comm] at hb'
    linarith
  refine ⟨?_, fun μ => ?_⟩
  · by_contra h0
    exact absurd (key x (by rw [dist_self]; exact heta.le) h0) (not_le.mpr hx)
  · by_contra h0
    refine absurd (key (x - unit _ μ) ?_ h0) (not_le.mpr hx)
    have h := dist_ef_add_unit (S := S) (x - unit _ μ) μ
    rw [sub_add_cancel, dist_comm] at h
    exact h

end WalkFamilies
end CoreLean

end
