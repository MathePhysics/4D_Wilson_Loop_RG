module

public import CoreLean.GU2
public import CoreLean.FF2

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒵^u_□` in `□̃⁶` and its locality

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). A source `J` is the sum of its block pieces
(`sum_blockPiece1`), each supported in one block with `‖J_{y'}‖_∞ ≤ ‖J‖_{∞,Δ(y')}`; `gwZU_single` bounds `𝒵^u_□` on each
piece whose block lies in `□̃⁶`, and the other pieces do not meet the support of `h_□` (`src_piece_near`). `𝒵^u_□` reads
its argument on `□̃⁴` (the block bound of `𝒢_□`), and its values vanish on the blocks whose centres lie outside `□̃⁶`
(`Zq_vanish_far`). It reads `𝐔` on the bonds of `□̃⁵` (`Zop_loc`, `Gqa_loc`, `gwG_locT`).
* `blockPiece1_le`, `gwZU_HB_frame`, `gwZU_loc`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

open scoped Classical in
/-- **`‖J_{y'}‖_∞ ≤ ‖J‖_{∞,Δ(y')}`** for the block piece `J_{y'}` of a source. -/
lemma blockPiece1_le (U : Config N (SequenceAverages.N0 S)) (J : Forms) (y' : Bp S) (μ : Fin 4) (x : Fine) :
    ‖blockPiece1 J y' μ x‖ ≤ (sourceKind1 (N := N) (S := S)).blk U J y' := by
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1
  · rw [src1_eq]
    show ‖blockPiece (J μ) y' x‖ ≤ _
    simp only [blockPiece, if_pos hx]
    exact (norm_le_pi_norm (fun i => J i x) μ).trans
      (norm_le_supSet J (X := (blockOf y' : Set Fine)) (Finset.mem_coe.2 hx))
  · show ‖blockPiece (J μ) y' x‖ ≤ _
    rw [blockPiece_of_not_mem _ y' hx, norm_zero]
    exact (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U J y'

open scoped Classical in
/-- **The block bound of `𝒵^u_□` in `□̃⁶`**, `(zUConst, 1, θ/4)`, from sources (`1`-forms) into sources, at a
configuration with the frame data and the block bound `(b_𝒢, 1, κ)` of `𝒢_□`. -/
theorem gwZU_HB_frame (he : 1 ≤ e) (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    {bG κ θ c : ℝ} (hbG : 0 ≤ bG) (hθ : 0 ≤ θ) (hθκ : θ ≤ κ) (hθδ : θ ≤ 7 / 8 * δ) (hc : 0 ≤ c)
    (hGB : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind V (gwG hG hM hR hme heM hD V q) (enl q 4)
      bG 1 κ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c) :
    HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind V (gwZU hme heM hD hG hq V) (enl q 6)
      (zUConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4)) bG c θ) 1 (θ / 2 / 2) := by
  have h46 : ∀ {x : Fine}, x ∈ enl q 4 → x ∈ enl q 6 := fun hx => tcube_mono S q.1 _ (by norm_num : 4 ≤ 6) hx
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · -- `𝒵^u_□` reads the source on `□̃⁴ ⊆ □̃⁶`
    have hr : (sourceKind1 (N := N) (S := S)).rest (enl q 4) f =
        (sourceKind1 (N := N) (S := S)).rest (enl q 4) ((sourceKind1 (N := N) (S := S)).rest (enl q 6) f) := by
      funext μ x
      change (if x ∈ enl q 4 then f μ x else 0) = if x ∈ enl q 4 then (if x ∈ enl q 6 then f μ x else 0) else 0
      by_cases h4 : x ∈ enl q 4
      · rw [if_pos h4, if_pos h4, if_pos (h46 h4)]
      · rw [if_neg h4, if_neg h4]
    have e : gwG hG hM hR hme heM hD V q f =
        gwG hG hM hR hme heM hD V q ((sourceKind1 (N := N) (S := S)).rest (enl q 6) f) := by
      rw [hGB.1 f, hr, ← hGB.1]
    show ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V : Op)) (gwG hG hM hR hme heM hD V q f) =
      ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V : Op))
        (gwG hG hM hR hme heM hD V q ((sourceKind1 (N := N) (S := S)).rest (enl q 6) f))
    rw [e]
  · -- `𝒵^u_□` vanishes on the blocks whose centre lies outside `□̃⁶`
    refine le_antisymm ((sourceKind_le_nrmB V _ y).trans (nrmB_le_of le_rfl fun x hx => ?_)) (supSet_nonneg _ _)
    have hbx : bc S.toDomSeq x ∉ enl q 6 := by rw [bc_of_mem_blk S.toDomSeq y.2 hx]; exact hy
    rw [gwZU_apply hme heM hD hG hq V, Zq_vanish_far hme heM hD he hq V
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (gwG hG hM hR hme heM hD V q f))
      (fun z hz => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ hz) hbx, norm_zero]
  · -- the sum over the block pieces of the source
    refine (sourceKind_le_nrmB V _ y).trans ?_
    have hdec : gwZU hme heM hD hG hq V f = ∑ y' : Bp S, gwZU hme heM hD hG hq V (blockPiece1 f y') := by
      conv_lhs => rw [← sum_blockPiece1 f]
      rw [map_sum]
    rw [hdec]
    refine (nrmB_sum_le _ _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    have hsupp : ∀ μ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → blockPiece1 f y' μ x = 0 :=
      fun μ x hx => blockPiece_of_not_mem (f μ) y' hx
    by_cases h6 : y'.1 ∈ enl q 6
    · rw [if_pos h6]
      exact gwZU_single hme heM hD hM3 hG hq V hU hWS hWT hRM2 hR1 B u hu H hGp hbG hθ hθκ hθδ hc hGB hsum
        (blockPiece1 f y') y' hsupp ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg V f y')
        (fun μ x => blockPiece1_le V f y' μ x) y hy
    · rw [if_neg h6]
      have h0 : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1, hWDir S hM hR hD q x = 0 := by
        intro x hx
        by_contra h
        exact h6 (h46 (src_piece_near hD hq y' hx h).2.1)
      have e0 : gwZU hme heM hD hG hq V (blockPiece1 f y') = 0 := by
        show ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V : Op))
            (gwG hG hM hR hme heM hD V q (blockPiece1 f y')) = 0
        rw [gwG_piece_zero hme heM hD hG V q _ y' hsupp h0, map_zero]
      rw [e0]
      exact nrmB_le_of le_rfl fun x _ => by simp

/-- **`𝒵^u_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwZU_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (he : 2 ≤ e) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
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
    gwZU hme heM hD hG hq U = gwZU hme heM hD hG hq U' := by
  refine LinearMap.ext fun J => ?_
  show Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U (Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U
      (gwG hG hM hR hme heM hD U q J)) =
    Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' (Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U'
      (gwG hG hM hR hme heM hD U' q J))
  rw [Gqa_loc hme heM hD hq he hRMT hnT U U' hUU, gwG_locT hme heM hD hG hq he hRMT hnT U U' hUU]
  exact Zop_loc hme heM hD hq he hnn hRMT hnT U U' hUU _
    fun x hx => Gqaop_supp hM hR hme heM (inD_of_inDdir S hM hR hD hq) U' _ hx

end WalkFamilies
end CoreLean

end
