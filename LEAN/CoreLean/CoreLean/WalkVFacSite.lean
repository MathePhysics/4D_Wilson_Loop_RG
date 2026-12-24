/-
The projection term of the factor `V_□` at a site (BALABAN_CORE.tex, the proof of `thm:walks` for `G`, the step "the
factor `V_□`"), on the fine model: the value of a map with a block bound at a site of an output block, for a source
supported in one block (`val_le_of_BB`), applied to the block bounds of `J ↦ 1_□D(P - P_□)g` and `J ↦ 1_{𝐁∖□}DPg`
(`projV_BB`, `projVout_BB`), with `(DPD^*w)_κ = a₀^{-2}D_κPD^*w` in the spacing `1` (`PPop_apply`, `PTop_apply`).

* `nrmB1_one_blk`, `val_le_of_BB`; `T2_site`, `T2out_site`.
-/
module

public import CoreLean.WalkVFacDecomp
public import CoreLean.WalkVFacP
public import CoreLean.WalkProjInstT

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The block norms of a `1`-form supported in one block. -/
lemma nrmB1_one_blk (T : SeqDom) [NeZero N] {y' : Bp T} {J : Fin 4 → Site (SequenceAverages.N0 T) → Mat}
    (hJs : ∀ μ z, z ∉ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1 → J μ z = 0) {gs : ℝ}
    (hJb : ∀ μ z, ‖J μ z‖ ≤ gs) (w : Bp T → ℝ) (hw : 0 ≤ w y') :
    ∑ y'' : Bp T, w y'' * nrmB1 T J y'' ≤ w y' * (4 * gs) := by
  have h0 : ∀ y'' : Bp T, y'' ≠ y' → nrmB1 T J y'' = 0 := fun y'' hne => by
    refine Finset.sum_eq_zero fun μ _ => le_antisymm (nrmB_le_of le_rfl fun z hz => ?_) (nrmB_nonneg _ _)
    have : J μ z = 0 := hJs μ z fun hz' => hne (Subtype.ext ((bc_of_mem_blk _ y''.2 hz).symm.trans
      (bc_of_mem_blk _ y'.2 hz')))
    rw [this, norm_zero]
  rw [Finset.sum_eq_single y' (fun y'' _ hne => by rw [h0 y'' hne, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  refine mul_le_mul_of_nonneg_left ?_ hw
  calc nrmB1 T J y' = ∑ μ, nrmB T (J μ) y' := rfl
    _ ≤ ∑ _μ : Fin 4, gs := Finset.sum_le_sum fun μ _ => nrmB_le_of
        ((norm_nonneg (J μ y'.1)).trans (hJb μ y'.1)) fun z _ => hJb μ z
    _ = 4 * gs := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **The value at a site of a map with a block bound**, for a source supported in one block. -/
lemma val_le_of_BB (T : SeqDom) [NeZero N] {F : (Fin 4 → Site (SequenceAverages.N0 T) → Mat) →
      (Site (SequenceAverages.N0 T) → Mat)} {Xo : Finset (Bp T)} {b δ : ℝ} {p : ℤ}
    (hF : BB (aB T) (dB T) F (nrmB1 T) (nrmB T) Xo Finset.univ b p δ) (hb : 0 ≤ b) {y : Bp T} (hy : y ∈ Xo)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y.1) y.1) {y' : Bp T}
    {J : Fin 4 → Site (SequenceAverages.N0 T) → Mat}
    (hJs : ∀ μ z, z ∉ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1 → J μ z = 0) {gs : ℝ}
    (hJb : ∀ μ z, ‖J μ z‖ ≤ gs) :
    ‖F J x‖ ≤ b * aB T y ^ p * (Real.exp (-(δ * dB T y y')) * (4 * gs)) := by
  refine (norm_le_nrmB _ y hx).trans (((hF J y).2 hy).trans ?_)
  exact mul_le_mul_of_nonneg_left (nrmB1_one_blk T hJs hJb _ (Real.exp_pos _).le)
    (mul_nonneg hb (zpow_pos (aB_pos T y) _).le)

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **The projection term of `V_□` at a site of `□`**: `‖(D(P - P_□)D^*(h_□v))_κ(x)‖`, `v = G_□h_□J`, from the block
bound of `projV_BB`. -/
theorem T2_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4)
    {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b)
    (hBB : BB (aB S) (dB S)
      (fun J => hmul (blkI S (inF hM hR (q := q)))
        (DdL true U κ (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (gOp hM hR hq hme heM hG U (hW S hM hR q) J)) -
          DdL true U κ (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
            (gOp hM hR hq hme heM hG U (hW S hM hR q) J))))
      (nrmB1 S) (nrmB S) (inF hM hR (q := q)) Finset.univ b p δ)
    {y : Bp S} (hy : y ∈ inF hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) {y' : Bp S}
    {J : Fin 4 → Site (SequenceAverages.N0 S) → Mat}
    (hJs : ∀ μ z, z ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → J μ z = 0) {gs : ℝ}
    (hJb : ∀ μ z, ‖J μ z‖ ≤ gs) :
    ‖((PPop hG U - PTop hM hR hq hme heM hG U)
        (HL (hW S hM hR q) (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J)))) κ x‖ ≤
      ‖((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹‖ ^ 2 * (b * aB S y ^ p * (Real.exp (-(δ * dB S y y')) * (4 * gs))) := by
  have hv := val_le_of_BB S hBB hb hy hx hJs hJb
  have hbl : blkI S (inF hM hR (q := q)) x = 1 := by rw [blkI_of_mem _ hx, if_pos hy]
  rw [LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, PPop_apply, PTop_apply hM hR hq hme heM, ← smul_sub, norm_smul,
    norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_of_eq_of_le ?_ hv
  show _ = ‖((blkI S (inF hM hR (q := q)) x : ℝ) : ℂ) • _‖
  rw [hbl, Complex.ofReal_one, one_smul]
  rfl

include hq in
/-- **The projection term of `V_□` at a site outside `□`**: `‖(DPD^*(h_□v))_κ(x)‖` from the block bound of
`projVout_BB`. -/
theorem T2out_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4)
    {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b)
    (hBB : BB (aB S) (dB S)
      (fun J => hmul (blkI S (outF hM hR (q := q)))
        (DdL true U κ (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (gOp hM hR hq hme heM hG U (hW S hM hR q) J))))
      (nrmB1 S) (nrmB S) (outF hM hR (q := q)) Finset.univ b p δ)
    {y : Bp S} (hy : y ∈ outF hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) {y' : Bp S}
    {J : Fin 4 → Site (SequenceAverages.N0 S) → Mat}
    (hJs : ∀ μ z, z ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → J μ z = 0) {gs : ℝ}
    (hJb : ∀ μ z, ‖J μ z‖ ≤ gs) :
    ‖(PPop hG U (HL (hW S hM hR q) (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J)))) κ x‖ ≤
      ‖((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹‖ ^ 2 * (b * aB S y ^ p * (Real.exp (-(δ * dB S y y')) * (4 * gs))) := by
  have hv := val_le_of_BB S hBB hb hy hx hJs hJb
  have hbl : blkI S (outF hM hR (q := q)) x = 1 := by rw [blkI_of_mem _ hx, if_pos hy]
  rw [PPop_apply, norm_smul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_of_eq_of_le ?_ hv
  show _ = ‖((blkI S (outF hM hR (q := q)) x : ℝ) : ℂ) • _‖
  rw [hbl, Complex.ofReal_one, one_smul]
  rfl

end WalkLocal
end CoreLean

end
