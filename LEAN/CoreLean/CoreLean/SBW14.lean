module

public import CoreLean.SBW13
public import CoreLean.SupW11

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the locality of `𝒬_□` and `ℰ_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the terms are formed from
the local operators of `□`, which read the configuration on `□̃⁵`, and from the averages of the given sequence at the
points of `𝐁` in `□̃⁴`, whose blocks lie in `□̃⁵`:
* `ball_enl5`: the sites within `L^{j(y)}` of a point `y` of `𝐁` in `□̃⁴` lie in `□̃⁵` (`L^{j(y)}a₀ ≤ M_wa_j`);
* `Q1op_loc`: `𝒬_□ = Q'^*Eh_□C_□h_□E` reads `□̃⁵` (`Q'^*` at a site reads the transports of the block of its centre,
  where `h_□` vanishes unless the centre lies in `□̃⁴`);
* `Ecomm_loc`: `ℰ_□ = [χ_□X_□, h_□]C_□h_□E` reads `□̃⁵`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD

omit [NeZero N] in
/-- **The sites within `L^{j(y)}` of a point `y` of `𝐁` in `□̃⁴` lie in `□̃⁵`.** -/
lemma ball_enl5 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Fine}
    (hy4 : y ∈ enl q 4) (z : Fine) (hz : Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y) : z ∈ enl q 5 := by
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 := by
    have : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy4
    push_cast at this; linarith
  have hsc : S.toDomSeq.sc y ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hLn : (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S ≤ sM S q.1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hsc) ha0.le).trans (pow_succ_a0_le q.1 hM)
  have hzy : dist (S.ef z) (S.ef y) ≤ sM S q.1 := by
    rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT z - emb S.L S.k S.mT y‖ ≤ _
    rw [norm_emb_sub S.Lpos (N0_eq S)]
    have : (Blocks.dinf z y : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y := by exact_mod_cast hz
    have h1 : (Blocks.dinf z y : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S :=
      mul_le_mul_of_nonneg_right this (eta_pos S.Lpos).le
    linarith
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef z) (S.ef y) (cubeC hM hR (q := q))
  push_cast; linarith

include hme heM in
/-- **`𝒬_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma Q1op_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    Q1op hG hM hR hme heM hD q U = Q1op hG hM hR hme heM hD q U' := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [Q1op_apply, Q1op_apply, localInv_loc hme heM hD hG hq he hRMT hnT U U' hUU]
  set g : Fine → Mat := blockSiteCorner hG S DD (hCDir S hM hR hD q
    (blockDirichletLocalInv hM hR hme heM hD hG U' q (hCDir S hM hR hD q (blockSiteCorner hG S DD f))))
  funext x
  by_cases hx : bc S.toDomSeq x ∈ enl q 4
  · exact Qsd_congr_at hnn g hUU x (fun z hz => ball_enl5 hD hq hx z hz)
  · have hg : g (bc S.toDomSeq x) = 0 := by
      have h0 : hWDir S hM hR hD q (bc S.toDomSeq x) = 0 := by
        by_contra h
        exact hx (mem_enl4_of_hW hM hR hD q h)
      change blockSiteCorner hG S DD _ (bc S.toDomSeq x) = 0
      rw [blockSiteCorner_apply]
      split_ifs
      · change piProj hG (((hWDir S hM hR hD q (bc S.toDomSeq x) : ℝ) : ℂ) • _) = 0
        rw [h0]
        simp [piProj]
      · rfl
    rw [Qsd_val, Qsd_val, hg]
    simp [Ad]

include hme heM in
/-- **`ℰ_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma Ecomm_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    Ecomm hG hM hR hme heM hD q U = Ecomm hG hM hR hme heM hD q U' := by
  unfold Ecomm
  rw [localInv_loc hme heM hD hG hq he hRMT hnT U U' hUU, localOp_loc hme heM hD hG hq he hRMT hnT U U' hUU]

end WalkFamilies
end CoreLean

end
