/-
`eq:vector-factor-transposed` of BALABAN_CORE.tex in abstract form at a site (the proof of `thm:walks`, the step "the
transposed factor": "If `y' ∉ □`, then `h_□u = 0`, and the value of `h_□DPD^*u` … If `y' ∈ □`, then
`h_□DPD^*u - DP_□D^*h_□u = h_□D(P - P_□)D^*u - P_{□,1}(h_□)u`"), on the fine model: for `u` with values in `𝔤`, supported
in the block of `y'`, `‖(V_□^Tu)_κ(x)‖ ≤ C_K + max(C_2 + C_3, C_2')` from the bounds of `h_□G_□` applied to the three
sources: `K(h_□)u` (`C_K`), `h_□D(P - P_□)D^*u` and `P_{□,1}(h_□)u` for `y' ∈ □` (`C_2`, `C_3`), and `h_□DPD^*u` for
`y' ∉ □` (`C_2'`), where `h_□u = 0` (`hW_zero_of_out`).

* `HL_zero_of_out`; `VfacT_site`.
-/
module

public import CoreLean.WalkVFacTDecomp
public import CoreLean.WalkVFacAssembly

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- `h_□u = 0` for a form `u` supported in the block of a point outside `□`. -/
lemma HL_zero_of_out (hML : 3 * S.L ≤ S.L ^ S.mM) {y' : Bp S} (hy' : y' ∈ outF hM hR (q := q))
    {u : Fin 4 → Site (SequenceAverages.N0 S) → Mat}
    (hus : ∀ μ z, z ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → u μ z = 0) :
    HL (hW S hM hR q) u = 0 := by
  funext μ z
  show ((hW S hM hR q z : ℝ) : ℂ) • u μ z = 0
  by_cases hz : z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1
  · rw [hW_zero_of_out hM hR hq hML hy' hz, Complex.ofReal_zero, zero_smul]
  · rw [hus μ z hz, smul_zero]

include hq in
/-- **`eq:vector-factor-transposed` at a site**, from the bounds of `h_□G_□` on the three sources. -/
theorem VfacT_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (hML : 3 * S.L ≤ S.L ^ S.mM)
    {u : Fin 4 → Site (SequenceAverages.N0 S) → Mat} (hu : piF1 hG Set.univ u = u) {y' : Bp S}
    (hus : ∀ μ z, z ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → u μ z = 0) (κ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) {CK C2 C3 C2o : ℝ}
    (hK : ‖HL (hW S hM hR q) (GsT hM hR hq hme heM hG U
      (HL (hW S hM hR q) (Asop S hG U u) - Asop S hG U (HL (hW S hM hR q) u))) κ x‖ ≤ CK)
    (h2 : y' ∈ inF hM hR (q := q) → ‖HL (hW S hM hR q) (GsT hM hR hq hme heM hG U
      (HL (hW S hM hR q) ((PPop hG U - PTop hM hR hq hme heM hG U) u))) κ x‖ ≤ C2)
    (h3 : y' ∈ inF hM hR (q := q) → ‖HL (hW S hM hR q) (GsT hM hR hq hme heM hG U
      (HL (hW S hM hR q) (PTop hM hR hq hme heM hG U u) - PTop hM hR hq hme heM hG U (HL (hW S hM hR q) u))) κ x‖ ≤ C3)
    (h2o : y' ∈ outF hM hR (q := q) → ‖HL (hW S hM hR q) (GsT hM hR hq hme heM hG U
      (HL (hW S hM hR q) (PPop hG U u))) κ x‖ ≤ C2o) :
    ‖((HL (hW S hM hR q) * GsT hM hR hq hme heM hG U *
      (-(HL (hW S hM hR q) * Asop S hG U - Asop S hG U * HL (hW S hM hR q)) +
        HL (hW S hM hR q) * (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')) -
        (AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U) * HL (hW S hM hR q)) :
        Module.End ℂ (Form1 N (SequenceAverages.N0 S))) u) κ x‖ ≤ CK + max (C2 + C3) C2o := by
  rw [WfacT_vec hM hR hq hme heM hG U hU hu]
  set h := HL (N := N) (n := SequenceAverages.N0 S) (hW S hM hR q)
  set Gs := GsT hM hR hq hme heM hG U
  set K := h (Asop S hG U u) - Asop S hG U (h u)
  by_cases hy : y' ∈ inF hM hR (q := q)
  · have e : -K + h (PPop hG U u) - PTop hM hR hq hme heM hG U (h u) =
        -K + h ((PPop hG U - PTop hM hR hq hme heM hG U) u) +
          (h (PTop hM hR hq hme heM hG U u) - PTop hM hR hq hme heM hG U (h u)) := by
      rw [LinearMap.sub_apply, map_sub]; abel
    rw [e]
    simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le hK) (h2 hy))) (h3 hy)).trans ?_
    linarith [le_max_left (C2 + C3) C2o]
  · have hyo : y' ∈ outF hM hR (q := q) := by
      simp only [inF, outF, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy ⊢; exact hy
    have hu0 : h u = 0 := HL_zero_of_out hM hR hq hML hyo hus
    rw [hu0, map_zero, sub_zero]
    simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_neg _).trans_le hK) (h2o hyo)).trans ?_
    linarith [le_max_right (C2 + C3) C2o]

end WalkLocal
end CoreLean

end
