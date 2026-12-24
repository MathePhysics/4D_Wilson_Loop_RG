/-
The coincidences of the given and the local averages near a cube of the walks (BALABAN_CORE.tex, the proof of the
statements of `thm:walks` on the block inverse: "at the points of `□̃^1` the averages `Q'` and `Q'_□` coincide, … and
`Q'^*` and `Q'^*_□` coincide on the functions supported in `□`"), on the fine model, pointwise:

* `avgW_local_eq`: `(Q'f)(y) = (Q'_□f)(y)` at the sites within `2Ma_j` of the centre (the scales agree there, `agree`,
  and the transports depend on the sequence only through the scale, `Wf_local_eq`);
* `QpStar_h_local`: `Q'^*(h_□μ) = Q'^*_□(h_□μ)` (where `h_□` does not vanish at the centre of the block of a site, the
  site is within `3Ma_j` of the centre, and both sides vanish elsewhere);
* `chiC`, `chiC_hW`: the indicator `χ_□` of the sites within `2Ma_j` of the centre, and `χ_□h_□ = h_□`.
-/
module

public import CoreLean.WalkLocalValueSq

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- The scales of the two sequences agree at the sites within `3Ma_j` of the centre. -/
lemma sc_near_eq {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    (cubeT hM hR hq hme heM).toDomSeq.sc x = S.toDomSeq.sc x :=
  sc_local_eq (cubeLoc hM hR hme heM (r := 0) hq) fun n =>
    agree hR hme heM (le_refl 0 |>.trans (by norm_num)) (isWalkCube_of_InD hM hR hq) x
      (hx.trans (by push_cast; linarith)) n

include hq in
/-- **The averages coincide near the cube.** -/
lemma avgW_local_eq (U : Config N (SequenceAverages.N0 S)) {y : Site (SequenceAverages.N0 S)}
    (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) (f : Site (SequenceAverages.N0 S) → Mat) :
    avgW S.toDomSeq (Wf S U) y f =
      avgW (cubeT hM hR hq hme heM).toDomSeq (Wf (cubeT hM hR hq hme heM) U) y f := by
  have hs := sM_pos (S := S) q.1
  have hsc := sc_near_eq hM hR hq hme heM (x := y) (by linarith)
  have hW : ∀ x, Wf (cubeT hM hR hq hme heM) U y x = Wf S U y x :=
    Wf_local_eq (cubeLoc hM hR hme heM (r := 0) hq) U hsc
  unfold avgW
  simp only [hW]
  rw [hsc]
  rfl

include hq in
/-- **`Q'^*h_□ = Q'^*_□h_□`.** -/
lemma QpStar_h_local (U : Config N (SequenceAverages.N0 S)) (μ : Site (SequenceAverages.N0 S) → Mat) :
    QpStar S (Wf S U) (hmul (hW S hM hR q) μ) =
      QpStar (cubeT hM hR hq hme heM) (Wf (cubeT hM hR hq hme heM) U) (hmul (hW S hM hR q) μ) := by
  classical
  funext x
  have hs := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hm1 : 1 ≤ S.mM := by
    by_contra h0; push_neg at h0
    have : S.mM = 0 := by omega
    rw [this, pow_zero] at hM; omega
  -- the side of a block of a scale at most `j + 1` is at most `Ma_j`
  have hside : ∀ i : ℕ, i ≤ (q.1 : ℕ) + 1 → (S.L : ℝ) ^ i * eta S.L S.k ≤ sM S q.1 := fun i hi => by
    have h1 : (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hi
    have h2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
    have e : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp]; push_cast; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (h1.trans h2) heta.le
  by_cases hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1
  · have hsc := sc_near_eq hM hR hq hme heM hx
    have hbc : bc (cubeT hM hR hq hme heM).toDomSeq x = bc S.toDomSeq x := by unfold bc; rw [hsc]; rfl
    have hscb : (cubeT hM hR hq hme heM).toDomSeq.sc (bc S.toDomSeq x) = S.toDomSeq.sc (bc S.toDomSeq x) := by
      have h1 := sc_bc (cubeT hM hR hq hme heM).toDomSeq x
      have h2 := sc_bc S.toDomSeq x
      rw [hbc] at h1
      exact h1.trans (hsc.trans h2.symm)
    have hW := Wf_local_eq (cubeLoc hM hR hme heM (r := 0) hq) U hscb x
    unfold QpStar
    rw [hbc]
    change Ad (Wf S U (bc S.toDomSeq x) x)⁻¹ _ = Ad (Wf (cubeT hM hR hq hme heM) U (bc S.toDomSeq x) x)⁻¹ _
    rw [hW]
    exact rfl
  · -- far from the cube both sides vanish
    push_neg at hx
    have hS0 : hW S hM hR q (bc S.toDomSeq x) = 0 := by
      by_contra h0
      have hd := dist_lt_of_hW_ne hM hR (q := q) h0
      have hsc1 : (S.toDomSeq).sc (bc S.toDomSeq x) ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
      have hdx := dist_blk_le (S := S) (mem_blk_bc S x)
      have hsd := hside _ hsc1
      have := dist_triangle (S.ef x) (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q))
      linarith
    have hT0 : hW S hM hR q (bc (cubeT hM hR hq hme heM).toDomSeq x) = 0 := by
      by_contra h0
      have hd := dist_lt_of_hW_ne hM hR (q := q) h0
      have hsc1 := sc_cube_le_succ hM hR hq hme heM (bc (cubeT hM hR hq hme heM).toDomSeq x)
      have hdx := dist_blk_le (S := cubeT hM hR hq hme heM) (mem_blk_bc (cubeT hM hR hq hme heM) x)
      have hsd := hside _ hsc1
      have := dist_triangle (S.ef x) (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) (cubeC hM hR (q := q))
      have hL : ((cubeT hM hR hq hme heM).L : ℝ) = S.L := rfl
      have hk : eta (cubeT hM hR hq hme heM).L (cubeT hM hR hq hme heM).k = eta S.L S.k := rfl
      have hef : (cubeT hM hR hq hme heM).ef (bc (cubeT hM hR hq hme heM).toDomSeq x) =
          S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x) := rfl
      have hefx : (cubeT hM hR hq hme heM).ef x = S.ef x := rfl
      rw [hL, hk, hef, hefx] at hdx
      have h5 : dist (S.ef x) (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) ≤ sM S q.1 := hdx.trans hsd
      have h6 : dist (S.ef x) (cubeC hM hR (q := q)) ≤ dist (S.ef x) (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) +
          dist (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) (cubeC hM hR (q := q)) := dist_triangle _ _ _
      have h7 : dist (S.ef (bc (cubeT hM hR hq hme heM).toDomSeq x)) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 := hd
      linarith
    unfold QpStar hmul
    rw [hS0]
    change Ad _ (((0 : ℝ) : ℂ) • μ (bc S.toDomSeq x)) =
      Ad _ (((hW S hM hR q (bc (cubeT hM hR hq hme heM).toDomSeq x) : ℝ) : ℂ) •
        μ (bc (cubeT hM hR hq hme heM).toDomSeq x))
    rw [hT0]
    simp [Ad]

/-- **The indicator `χ_□`** of the sites within `2Ma_j` of the centre. -/
def chiC (x : Site (SequenceAverages.N0 S)) : ℝ :=
  if dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 then 1 else 0

/-- **`χ_□h_□ = h_□`.** -/
lemma chiC_hW (x : Site (SequenceAverages.N0 S)) :
    chiC hM hR (q := q) x * hW S hM hR q x = hW S hM hR q x := by
  unfold chiC
  split_ifs with h
  · ring
  · by_cases h0 : hW S hM hR q x = 0
    · rw [h0, mul_zero]
    · exfalso
      have hd := dist_lt_of_hW_ne hM hR (q := q) h0
      have hs := sM_pos (S := S) q.1
      push_neg at h
      linarith

end WalkLocal
end CoreLean

end
