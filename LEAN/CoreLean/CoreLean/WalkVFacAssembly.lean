/-
`eq:vector-factor` of BALABAN_CORE.tex in abstract form at a site (the proof of `thm:walks` for `G`, the step "the factor
`V_□`": "If `y ∈ □`, the value `(V_□J)(x)` is the sum of the three parts. If `y ∉ □`, then `h_□` vanishes near `x`, so
that `(W_□v)(x) = (DPD^*h_□v)(x) - h_□(x)(DP_□D^*v)(x) = (DPg)(x)`, the second part alone"), on the fine model: for
`v = G_□h_□J` (with values in `𝔤`), `‖(W_□v)_κ(x)‖ ≤ C_K + max(C_2 + C_3, C_2')` from the bound `C_K` of the local
`K(h_□)v` near the centre (`K_near_eq`; it vanishes far from the centre, `K_far`), the bounds `C_2`, `C_3` of the
projection and commutator terms for the output blocks in `□`, and `C_2'` of `DPD^*(h_□v)` for the output blocks
outside `□`.

* `piF1_univ_piF1`, `hW_zero_of_out`; `Vfac_site`.
-/
module

public import CoreLean.WalkVFacK
public import CoreLean.WalkVFacSite2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `π_𝔤` on the torus fixes the forms in the range of a compression. -/
lemma piF1_univ_piF1 {n : ℕ} [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site n))
    (A : Form1 N n) : piF1 hG Set.univ (piF1 hG ΩD A) = piF1 hG ΩD A := by
  funext μ x
  show (bondsOf Set.univ μ).indicator (fun x => piProj hG ((bondsOf ΩD μ).indicator (fun x => piProj hG (A μ x)) x)) x =
    (bondsOf ΩD μ).indicator (fun x => piProj hG (A μ x)) x
  rw [Set.indicator_of_mem (show x ∈ bondsOf (Set.univ : Set (Site n)) μ from ⟨trivial, trivial⟩)]
  by_cases hx : x ∈ bondsOf ΩD μ
  · rw [Set.indicator_of_mem hx, proj_idem]
  · rw [Set.indicator_of_notMem hx]
    simpa using proj_smul hG 0 (0 : Mat)

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **`h_□` vanishes on the blocks of the points outside `□`** (when `3L ≤ M`). -/
lemma hW_zero_of_out (hML : 3 * S.L ≤ S.L ^ S.mM) {y : Bp S} (hy : y ∈ outF hM hR (q := q))
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) : hW S hM hR q x = 0 := by
  by_contra h0
  have hsM := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h1 := dist_lt_of_hW_ne hM hR h0
  have hsc := sc_le_of_near hM hR hq (x := x) (by linarith)
  have hscy : (S.toDomSeq).sc y.1 = (S.toDomSeq).sc x := by
    rw [← SmallFieldBlocks.sc_bc S.toDomSeq x, bc_of_mem_blk _ y.2 hx]
  have hdb := dist_blk_le hx
  rw [hscy] at hdb
  have hyout : sM S q.1 < dist (S.ef y.1) (cubeC hM hR (q := q)) := by
    have h0' : inC hM hR (q := q) y.1 = 0 := (Finset.mem_filter.1 hy).2
    by_contra hle
    push_neg at hle
    have : inC hM hR (q := q) y.1 = 1 := by unfold inC; rw [if_pos hle]
    rw [this] at h0'; exact one_ne_zero h0'
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc x * eta S.L S.k ≤ sM S q.1 / 3 := by
    have h2 : (S.L : ℝ) ^ (S.toDomSeq).sc x ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 hsc
    have hsMe : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp]; push_cast; ring
    have hML' : 3 * (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hML
    rw [hsMe]
    have h3 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * 3 ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < S.L) (q.1 : ℕ)]
    have := mul_le_mul_of_nonneg_right (h2.trans (by linarith [h3] : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤
      (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) / 3)) heta.le
    linarith
  have := dist_triangle (S.ef y.1) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm] at hdb
  linarith

include hq in
/-- **`eq:vector-factor` at a site**, from the bounds of the three terms. -/
theorem Vfac_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (J : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (κ : Fin 4) {y : Bp S} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) {CK C2 C3 C2o : ℝ}
    (hCK : 0 ≤ CK)
    (hK : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 →
      ‖(HL (hW S hM hR q) (AsT hM hR hq hme heM hG U (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J))) -
        AsT hM hR hq hme heM hG U (HL (hW S hM hR q) (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J)))) κ x‖ ≤ CK)
    (h2 : y ∈ inF hM hR (q := q) → ‖((PPop hG U - PTop hM hR hq hme heM hG U)
        (HL (hW S hM hR q) (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J)))) κ x‖ ≤ C2)
    (h3 : y ∈ inF hM hR (q := q) → ‖(PTop hM hR hq hme heM hG U (HL (hW S hM hR q)
        (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J))) - HL (hW S hM hR q)
        (PTop hM hR hq hme heM hG U (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J)))) κ x‖ ≤ C3)
    (h2o : y ∈ outF hM hR (q := q) → ‖(PPop hG U (HL (hW S hM hR q)
        (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J)))) κ x‖ ≤ C2o) :
    ‖(WalkIdentities.Wfac (Asop S hG U)
        (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
        (AsT hM hR hq hme heM hG U - DeltaT hM hR hq hme heM hG U) (HL (hW S hM hR q))
        (GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J))) κ x‖ ≤ CK + max (C2 + C3) C2o := by
  set v := GsT hM hR hq hme heM hG U (HL (hW S hM hR q) J) with hvd
  have hv : piF1 hG Set.univ v = v := piF1_univ_piF1 hG _ _ |>.trans rfl
  rw [Wfac_vec hM hR hq hme heM hG U hU hv]
  have hML3 : 3 * S.L ≤ S.L ^ S.mM := by
    have : 3 * S.L ≤ 12 * S.L ^ 2 := by nlinarith [S.Lpos]
    omega
  -- the commutator term
  have hKb : ‖(HL (hW S hM hR q) (Asop S hG U v) - Asop S hG U (HL (hW S hM hR q) v)) κ x‖ ≤ CK := by
    by_cases hxn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1
    · rw [K_near_eq hM hR hq hme heM hG hM2 hRMS hRMT hn U v κ hxn]; exact hK hxn
    · push_neg at hxn
      rw [K_far hM hR hq hG hML hRMS hn U v κ hxn, norm_zero]; exact hCK
  simp only [Pi.add_apply]
  by_cases hy : y ∈ inF hM hR (q := q)
  · refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add hKb (h2 hy))) (h3 hy)).trans ?_
    linarith [le_max_left (C2 + C3) C2o]
  · have hyo : y ∈ outF hM hR (q := q) := by
      simp only [inF, outF, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy ⊢; exact hy
    have hx0 := hW_zero_of_out hM hR hq hML3 hyo hx
    have e : ((PPop hG U - PTop hM hR hq hme heM hG U) (HL (hW S hM hR q) v)) κ x +
        (PTop hM hR hq hme heM hG U (HL (hW S hM hR q) v) - HL (hW S hM hR q) (PTop hM hR hq hme heM hG U v)) κ x =
        PPop hG U (HL (hW S hM hR q) v) κ x := by
      rw [LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
      show _ - _ + (_ - ((hW S hM hR q x : ℝ) : ℂ) • PTop hM hR hq hme heM hG U v κ x) = _
      rw [hx0, Complex.ofReal_zero, zero_smul]
      abel
    rw [add_assoc, e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hKb (h2o hyo)).trans ?_
    linarith [le_max_right (C2 + C3) C2o]

end WalkLocal
end CoreLean

end
