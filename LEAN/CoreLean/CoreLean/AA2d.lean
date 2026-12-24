module

public import CoreLean.AA2c

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA2d: the points of the enlarged box

For the box of `□̃^m` at an odd cell width `w`, enlarged by `m'` with `w + m' ≤ L^{m_M+j}`, and `m ≤ R_W + 10`: a point
of it reduces to a site of `□̃^{m+1}` (`projZ_mem_tcube`), which lies within `L^{m_M+j}a₀` of a site of `□̃^m` (the
clamp of its coordinates to the box of `□̃^m`).
* `box_half_size`, `dist_projZ_le`, `coverBox_point`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedGauge WalkLocal WalkBridge PartitionUnity

/-- `(m + 1)L^{m_w+j} + 1 ≤ L^{m_𝕋+k}` for `m ≤ R_W + 10`. -/
lemma box_half_size {L mM mT k mw n j m RW : ℕ} (hL : 1 ≤ L) (hj : j ≤ n) (hnk : n < k) (hm : m ≤ RW + 10)
    (hsz : (20 + 2 * RW) * L * L ^ mw ≤ L ^ mM) (hT : 10 * L ^ mM < L ^ mT) :
    (m + 1) * L ^ (mw + j) + 1 ≤ L ^ (mT + k) := by
  have hLj : L ^ j ≤ L ^ n := Nat.pow_le_pow_right hL hj
  have hLk : L ^ n ≤ L ^ k := Nat.pow_le_pow_right hL hnk.le
  have hL0 : 0 < L ^ n := Nat.pos_of_ne_zero (by positivity)
  have h1 : (m + 1) * L ^ (mw + j) ≤ (20 + 2 * RW) * L ^ mw * L ^ n := by
    rw [pow_add L mw j]
    have : m + 1 ≤ 20 + 2 * RW := by omega
    calc (m + 1) * (L ^ mw * L ^ j) = (m + 1) * L ^ mw * L ^ j := by ring
      _ ≤ (20 + 2 * RW) * L ^ mw * L ^ n := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) hLj
  have h2 : (20 + 2 * RW) * L ^ mw * L ^ n ≤ L ^ mM * L ^ n := by
    calc (20 + 2 * RW) * L ^ mw * L ^ n ≤ (20 + 2 * RW) * L ^ mw * L ^ n * L := Nat.le_mul_of_pos_right _ hL
      _ = ((20 + 2 * RW) * L * L ^ mw) * L ^ n := by ring
      _ ≤ L ^ mM * L ^ n := Nat.mul_le_mul_right _ hsz
  have h4 : L ^ mM * L ^ n < L ^ mT * L ^ k := by
    calc L ^ mM * L ^ n < L ^ mT * L ^ n := Nat.mul_lt_mul_of_pos_right (by omega) hL0
      _ ≤ L ^ mT * L ^ k := Nat.mul_le_mul_left _ hLk
  rw [pow_add L mT k]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (h1.trans h2) h4)

lemma dist_projZ_le (S : SeqDom) (X Y : Fin 4 → ℤ) {d : ℤ} (h : ∀ ν, |X ν - Y ν| ≤ d) :
    dist (S.ef (projZ S X)) (S.ef (projZ S Y)) ≤ (d : ℝ) * eta S.L S.k := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hd : (0 : ℝ) ≤ d := by exact_mod_cast (abs_nonneg _).trans (h 0)
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  rw [Pi.sub_apply, ef_proj, ef_proj, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs _ _).trans ?_
  have e : (X ν : ℝ) * eta S.L S.k - (Y ν : ℝ) * eta S.L S.k = ((X ν - Y ν : ℤ) : ℝ) * eta S.L S.k := by
    push_cast; ring
  rw [e, abs_mul, abs_of_pos heta]
  have : |((X ν - Y ν : ℤ) : ℝ)| ≤ d := by rw [← Int.cast_abs]; exact_mod_cast h ν
  exact mul_le_mul_of_nonneg_right this heta.le

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q : (WalkBridge.toScales S hM hR).Idx}

/-- **A point of the enlarged box of `□̃^m`** reduces to a site of `□̃^{m+1}` within `L^{m_M+j}a₀` of a site of `□̃^m`. -/
theorem coverBox_point {w : ℕ} (hw : Odd w) (m m' : ℕ) (hwm : w + m' ≤ S.L ^ (S.mM + (q.1 : ℕ)))
    (hT : (m + 1 + 1) * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k))
    {x : CoverSite}
    (hx : x ∈ (boxOf w hw.pos (cubeLo hM hR q m) (cubeHi hM hR q m) (cubeLo_le_hi hM hR q m)).fineSites w m') :
    projZ S x ∈ tcube S q.1 (cubeC hM hR (q := q)) (m + 1) ∧
      ∃ y ∈ tcube S q.1 (cubeC hM hR (q := q)) m,
        dist (S.ef (projZ S x)) (S.ef y) ≤ ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℝ) * eta S.L S.k := by
  have hb := boxOf_cube_enlarged hw m m' hwm hx
  have hT' : (m + 1) * S.L ^ (S.mM + (q.1 : ℕ)) + 1 ≤ S.L ^ (S.mT + S.k) := by
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right (S.L ^ (S.mM + (q.1 : ℕ))) (Nat.le_succ (m + 1))) 1).trans hT
  refine ⟨projZ_mem_tcube hT hb, ?_⟩
  let Y : Fin 4 → ℤ := fun ν => max (cubeLo hM hR q m ν) (min (cubeHi hM hR q m ν) (x ν))
  have hY : ∀ ν, cubeLo hM hR q m ν ≤ Y ν ∧ Y ν ≤ cubeHi hM hR q m ν := fun ν =>
    ⟨le_max_left _ _, max_le (cubeLo_le_hi hM hR q m ν) (min_le_left _ _)⟩
  refine ⟨projZ S Y, projZ_mem_tcube hT' hY, dist_projZ_le S x Y fun ν => ?_⟩
  obtain ⟨h1, h2⟩ := hb ν
  simp only [cubeLo, cubeHi] at h1 h2
  simp only [Y, cubeLo, cubeHi]
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor
  · have := min_le_right (cubeCI hM hR q ν + ((m : ℤ) + 1) * ((S.L : ℤ) ^ (S.mM + (q.1 : ℕ)))) (x ν)
    have := max_le_iff.2 ⟨show cubeCI hM hR q ν - ((m : ℤ) + 1) * ((S.L : ℤ) ^ (S.mM + (q.1 : ℕ))) + 1 ≤
      x ν + (S.L : ℤ) ^ (S.mM + (q.1 : ℕ)) by linarith, this.trans (by linarith)⟩
    linarith
  · have h3 := le_max_right (cubeCI hM hR q ν - ((m : ℤ) + 1) * ((S.L : ℤ) ^ (S.mM + (q.1 : ℕ))) + 1)
      (min (cubeCI hM hR q ν + ((m : ℤ) + 1) * ((S.L : ℤ) ^ (S.mM + (q.1 : ℕ)))) (x ν))
    have h4 := le_min (show x ν - (S.L : ℤ) ^ (S.mM + (q.1 : ℕ)) ≤
      cubeCI hM hR q ν + ((m : ℤ) + 1) * ((S.L : ℤ) ^ (S.mM + (q.1 : ℕ))) by linarith)
      (show x ν - (S.L : ℤ) ^ (S.mM + (q.1 : ℕ)) ≤ x ν by
        have : (0 : ℤ) ≤ (S.L : ℤ) ^ (S.mM + (q.1 : ℕ)) := by positivity
        linarith)
    linarith

end WalkFamilies
end CoreLean

end
