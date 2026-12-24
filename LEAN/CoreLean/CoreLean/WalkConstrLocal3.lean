/-
The constraint operators of the given and of a local sequence coincide near the cube (BALABAN_CORE.tex, `eq:first-remainder`:
"near the cube … the local sequence has the layers, the averages, and the Dirichlet domain of the given one"), on the fine
model: the two sequences have the same lattices and averages (`Q_at` of the local sequence is that of the given one), so
that `⟨B, Q^*𝖺QC⟩` differs only through the layer bonds `c`; at a bond `(x, μ)` near the centre only the bonds `c` whose box
contains `(x, μ)` contribute (`Qat_congrB`), and they have the scale at most `j(x) + 1 ≤ j + 2` (`Xc_scale`), hence lie within
`3Ma_j` of the centre, where the layers of the two sequences coincide (`sc_near_eq`).

* `mem_Om_local`, `QB_local_iff`; `QBUc_local`; `constraintOp_local`;
* `constraintOp_zero_of_boxes` (`Q^*𝖺Qw = 0` at a bond if `w` vanishes on the boxes through it).
-/
module

public import CoreLean.WalkConstrLocal2
public import CoreLean.WalkVecConstr
public import CoreLean.WalkProjIIIT5

@[expose] public section

open Finset Set
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

include hq in
/-- **Near the centre the layers of the two sequences coincide.** -/
lemma mem_Om_local {z : Site (SequenceAverages.N0 S)} (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1)
    (n : ℕ) : S.ef z ∈ (TT).Ω n ↔ S.ef z ∈ S.Ω n := by
  calc S.ef z ∈ (TT).Ω n ↔ z ∈ (TT).toDomSeq.Ω n := ((TT).mem_toDomSeq_Ω).symm
    _ ↔ n ≤ (TT).toDomSeq.sc z := (TT).toDomSeq.mem_iff z n
    _ ↔ n ≤ (S.toDomSeq).sc z := by rw [sc_near_eq hM hR hq hme heM hz]
    _ ↔ z ∈ (S.toDomSeq).Ω n := ((S.toDomSeq).mem_iff z n).symm
    _ ↔ S.ef z ∈ S.Ω n := S.mem_toDomSeq_Ω

open scoped Classical in
include hq in
/-- **A bond of the layers whose box contains a bond near the centre** is a bond of the layers of both sequences or of
neither. -/
lemma QB_local_iff (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1) {j : ℕ}
    {y : Site (SequenceAverages.N0 S)} {μ' : Fin 4} (hxB : x ∈ Xc S j y μ') :
    (j, y, μ') ∈ QB TT ↔ (j, y, μ') ∈ QB S := by
  have hsM := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hxn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
  have hscx : (S.toDomSeq).sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
  -- the points of the bond lie within `3Ma_j` of the centre, once `j ≤ j_□ + 2`
  have hnear : j ≤ (q.1 : ℕ) + 2 → ∀ z, Blocks.dinf x z ≤ 2 * S.L ^ j →
      dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    intro hj z hz
    have e : dist (S.ef z) (S.ef x) = (Blocks.dinf z x : ℝ) * eta S.L S.k := by
      rw [dist_eq_norm]; exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) z x
    have h1 : (Blocks.dinf z x : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
      rw [Blocks.dinf_comm]
      have : (Blocks.dinf x z : ℝ) ≤ 2 * (S.L : ℝ) ^ j := by exact_mod_cast hz
      exact this.trans (by gcongr)
    have h2 : 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * eta S.L S.k ≤ 2 * sM S q.1 := by
      have e2 : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
        simp only [sM, sp]; push_cast; ring
      rw [e2, show (q.1 : ℕ) + 2 = 2 + (q.1 : ℕ) by ring, pow_add]
      have : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1 hM2
      have := mul_le_mul_of_nonneg_right this (le_of_lt (pow_pos (by linarith : (0 : ℝ) < S.L) (q.1 : ℕ)))
      nlinarith
    have := dist_triangle (S.ef z) (S.ef x) (cubeC hM hR (q := q))
    rw [e] at this
    nlinarith
  have hlayer : j ≤ (q.1 : ℕ) + 2 → ((j, y, μ') ∈ QB TT ↔ (j, y, μ') ∈ QB S) := by
    intro hj
    have hy := hnear hj y (dinf_Xc S hxB).1
    have hyn := hnear hj (ynext S j y μ') (dinf_Xc S hxB).2
    have hb : S.bend j (S.ef y) μ' = S.ef (ynext S j y μ') := by rw [ef_ynext]; rfl
    have hbT : (TT).bend j ((TT).ef y) μ' = S.ef (ynext S j y μ') := hb
    unfold QB
    refine Iff.trans Finset.mem_filter (Iff.trans ?_ Finset.mem_filter.symm)
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    show (TT).IsLayerBond j ((TT).ef y) μ' ↔ S.IsLayerBond j (S.ef y) μ'
    unfold IsLayerBond
    rw [hbT, hb]
    show (S.ef y ∈ S.TL j ∧ (S.ef y ∈ (TT).Ω j ∨ S.ef (ynext S j y μ') ∈ (TT).Ω j) ∧
        S.ef y ∉ (TT).Ω (j + 1) ∧ S.ef (ynext S j y μ') ∉ (TT).Ω (j + 1)) ↔ _
    rw [mem_Om_local hM hR hq hme heM hy, mem_Om_local hM hR hq hme heM hyn,
      mem_Om_local hM hR hq hme heM hy, mem_Om_local hM hR hq hme heM hyn]
  constructor
  · intro hT
    have hj := Xc_scale (TT) hRMT hT hxB
    rw [sc_near_eq hM hR hq hme heM hxn] at hj
    exact (hlayer (by omega)).1 hT
  · intro hS
    have hj := Xc_scale S hRMS hS hxB
    exact (hlayer (by omega)).2 hS

open scoped Classical in
include hq in
/-- **The pairings of the constraint operators with a form on one bond near the centre agree.** -/
lemma QBUc_local [NeZero N] (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (C : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1) (μ : Fin 4) (Z : Mat) :
    QBUc TT U (sgl S μ x Z) C = QBUc S U (sgl S μ x Z) C := by
  set g : ℕ × Site (SequenceAverages.N0 S) × Fin 4 → ℂ := fun q => (((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ) *
    inner ℂ (emb (N := N) (Qat S U (Bstar S (sgl S μ x Z)) q)ᴴ) (emb (N := N) (Qat S U C q)) with hg
  -- the terms of the bonds whose box does not contain `(x, μ)` vanish
  have hBs : ∀ q' : ℕ × Site (SequenceAverages.N0 S) × Fin 4, (x, μ) ∉ Bq S q'.1 q'.2.1 q'.2.2 →
      ∀ b ∈ Bq S q'.1 q'.2.1 q'.2.2, Bstar S (sgl S μ x Z) b.2 b.1 = (0 : Fin 4 → Site _ → Mat) b.2 b.1 := by
    intro q' hq' b hb
    have hne : ¬ (b.2 = μ ∧ b.1 = x) := fun h => hq' (by rw [← h.1, ← h.2]; exact hb)
    simp [Bstar, sgl, hne]
  have hgS : ∀ q' ∈ QB S, (x, μ) ∉ Bq S q'.1 q'.2.1 q'.2.2 → g q' = 0 := fun q' hq' hxq => by
    simp only [hg]
    rw [Qat_congrB S hn U _ 0 hq' (hBs q' hxq)]
    simp [Qat, emb_zero_loc]
  have hgT : ∀ q' ∈ QB TT, (x, μ) ∉ Bq S q'.1 q'.2.1 q'.2.2 → g q' = 0 := fun q' hq' hxq => by
    simp only [hg]
    rw [show Qat S U (Bstar S (sgl S μ x Z)) q' = Qat S U 0 q' from
      Qat_congrB (TT) hn U _ 0 hq' (hBs q' hxq)]
    simp [Qat, emb_zero_loc]
  have hT : QBUc TT U (sgl S μ x Z) C = ∑ q' ∈ (QB TT).filter (fun q' => (x, μ) ∈ Bq S q'.1 q'.2.1 q'.2.2), g q' := by
    rw [Finset.sum_filter_of_ne fun q' hq' hne => by_contra fun h => hne (hgT q' hq' h)]
    rfl
  have hS : QBUc S U (sgl S μ x Z) C = ∑ q' ∈ (QB S).filter (fun q' => (x, μ) ∈ Bq S q'.1 q'.2.1 q'.2.2), g q' := by
    rw [Finset.sum_filter_of_ne fun q' hq' hne => by_contra fun h => hne (hgS q' hq' h)]
    rfl
  rw [hT, hS]
  congr 1
  ext ⟨j, y, μ'⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    have hxB : x ∈ Xc S j y μ' := (Finset.mem_filter.1 h2).2.1
    exact Finset.mem_filter.2 ⟨(QB_local_iff hM hR hq hme heM hM2 hRMS hRMT hx hxB).1 h1, h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    have hxB : x ∈ Xc S j y μ' := (Finset.mem_filter.1 h2).2.1
    exact Finset.mem_filter.2 ⟨(QB_local_iff hM hR hq hme heM hM2 hRMS hRMT hx hxB).2 h1, h2⟩

open scoped ComplexOrder in
include hq in
/-- **The constraint operators of the given and of the local sequence coincide at the bonds near the centre.** -/
theorem constraintOp_local [NeZero N] (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRMT : 2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℂ) (C : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1) (μ : Fin 4) :
    SequenceAverages.constraintOp TT (fun _ => True) (fun W => LogM (W : Mat)) U aa C μ x =
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa C μ x := by
  set Y := SequenceAverages.constraintOp TT (fun _ => True) (fun W => LogM (W : Mat)) U aa C μ x -
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa C μ x with hY
  have hT := pair1V_constraintOp_QBUc (TT) U aa (sgl S μ x Y) C
  have hS := pair1V_constraintOp_QBUc S U aa (sgl S μ x Y) C
  rw [QBUc_local hM hR hq hme heM hM2 hRMS hRMT hn U C hx μ Y] at hT
  have e : pair1V S (sgl S μ x Y) (SequenceAverages.constraintOp TT (fun _ => True) (fun W => LogM (W : Mat)) U aa C) =
      pair1V S (sgl S μ x Y) (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa C) :=
    hT.trans hS.symm
  have e' := (pair1V_sgl S μ x Y _).symm.trans (e.trans (pair1V_sgl S μ x Y _))
  rw [inner_emb, inner_emb] at e'
  have h0 : (Yᴴ * Y).trace = 0 := by
    rw [hY, Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    exact e'
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h0)

open scoped Classical ComplexOrder in
/-- **`Q^*𝖺Qw = 0` at a bond if `w` vanishes on every box through the bond.** -/
theorem constraintOp_zero_of_boxes (T : SeqDom) [NeZero N]
    (hn : ∀ l, 4 * SequenceAverages.hS T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS T) T.mT T.k l)
    (U : Config N (SequenceAverages.N0 T)) (aa : ℂ) (w : Fin 4 → Site (SequenceAverages.N0 T) → Mat)
    (x : Site (SequenceAverages.N0 T)) (κ : Fin 4)
    (hw : ∀ q' ∈ QB T, (x, κ) ∈ Bq T q'.1 q'.2.1 q'.2.2 → ∀ b ∈ Bq T q'.1 q'.2.1 q'.2.2, w b.2 b.1 = 0) :
    SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U aa w κ x = 0 := by
  set Y := SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U aa w κ x with hY
  have hP := pair1V_constraintOp_QBUc T U aa (sgl T κ x Y) w
  have hQ : QBUc T U (sgl T κ x Y) w = 0 := by
    refine Finset.sum_eq_zero fun q' hq' => ?_
    by_cases hxq : (x, κ) ∈ Bq T q'.1 q'.2.1 q'.2.2
    · rw [Qat_congrB T hn U w 0 hq' (fun b hb => hw q' hq' hxq b hb)]
      simp [Qat, emb_zero_loc]
    · have hB : ∀ b ∈ Bq T q'.1 q'.2.1 q'.2.2, Bstar T (sgl T κ x Y) b.2 b.1 =
          (0 : Fin 4 → Site (SequenceAverages.N0 T) → Mat) b.2 b.1 := fun b hb => by
        have hne : ¬ (b.2 = κ ∧ b.1 = x) := fun h => hxq (by rw [← h.1, ← h.2]; exact hb)
        simp [Bstar, sgl, hne]
      rw [Qat_congrB T hn U _ 0 hq' hB]
      simp [Qat, emb_zero_loc]
  rw [hQ, mul_zero, pair1V_sgl, inner_emb] at hP
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 hP

end WalkLocal
end CoreLean

end
