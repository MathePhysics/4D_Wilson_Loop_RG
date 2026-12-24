/-
`lem:cube-small-field` of BALABAN_CORE.tex for the local sequence `cubeLoc` of a cube of the partition of unity, on
the fine model, part (ii): the Dirichlet domain `cubeDir` of the local sequence is wide.

* `rho_zero_ge`: the points of the domain of the index `1` of the local sequence lie within `ρ₀ - 5La₀` of the centre;
* `cubeDir_wide`: `WideDom` for the local sequence (for `R₀M₀ = L^e`, `e ≥ 2`).
-/
module

public import CoreLean.WalkHloc
public import CoreLean.SFFineLocal

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)

/-- **The domain of the index `1` of the local sequence lies within `ρ₀ - 5La₀` of the centre** (`e ≥ 2`). -/
lemma rho_zero_ge (he : 2 ≤ e) {z : Tor (ellT S.L S.mT)} (hz : z ∈ (cubeLoc hM hR hme heM (r := r) hq).Ωl 1) :
    dist z (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0 - 5 * S.L * eta S.L S.k := by
  set D := cubeLoc hM hR hme heM (r := r) hq
  have hz' : z ∈ D.tgt 1 := D.Ωl_subset_tgt one_ne_zero hz
  have hj : D.j = (q.1 : ℕ) := rfl
  have hc : D.c = cubeC hM hR (q := q) := rfl
  have hρ : ∀ n, D.ρ n = (5 + r : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico n (q.1 : ℕ), sp S.L S.k i :=
    fun n => rfl
  have hρ1 : D.ρ1 = (4 + r : ℝ) * sM S q.1 := rfl
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsp0 : sp S.L S.k 0 = eta S.L S.k := by simp [sp]
  have hLe : 5 * (S.L : ℝ) ≤ 2 * ((S.L ^ e : ℕ) : ℝ) := by
    have h2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ e := pow_le_pow_right₀ (by linarith) he
    push_cast
    nlinarith
  have hrr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- the domain of the index `1` at the scales `j ≥ 1`: within `ρ₁ = ρ₀ - 2L^e a₀`
  have hstep : 1 ≤ (q.1 : ℕ) → D.ρ 1 = D.ρ 0 - 2 * ((S.L ^ e : ℕ) : ℝ) * eta S.L S.k := by
    intro h1
    rw [hρ, hρ, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < (q.1 : ℕ)), hsp0]
    ring
  rcases Nat.lt_or_ge 1 (q.1 : ℕ) with h1 | h1
  · rw [D.tgt_lt (by rw [hj]; exact h1), Metric.mem_closedBall, hc] at hz'
    rw [hstep h1.le] at hz'
    nlinarith
  · obtain h0 | h0 : (q.1 : ℕ) = 0 ∨ (q.1 : ℕ) = 1 := by omega
    · have e1 : D.tgt 1 = D.tgt (D.j + 1) := by rw [hj, h0]
      rw [e1, D.tgt_succ, hc] at hz'
      have hb := hz'.1
      rw [Metric.mem_closedBall, hρ1] at hb
      have hs0 : sM S (q.1 : ℕ) = ((S.L ^ S.mM : ℕ) : ℝ) * eta S.L S.k := by rw [h0]; simp [sM, sp]
      have hsum0 : ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i = 0 := by rw [h0]; simp
      have hLM : 5 * (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
        have h3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) (by omega)
        have h4 : 9 * (S.L : ℝ) ≤ (S.L : ℝ) ^ 3 := by
          have h9 : (3 : ℝ) * 3 ≤ S.L * S.L := mul_le_mul hL3 hL3 (by norm_num) (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ S.L)]
        push_cast
        nlinarith
      have h5 : 5 * S.L * eta S.L S.k ≤ sM S (q.1 : ℕ) := by
        rw [hs0]; exact mul_le_mul_of_nonneg_right hLM heta.le
      rw [hρ 0, hsum0]
      nlinarith
    · have e1 : D.tgt 1 = D.tgt D.j := by rw [hj, h0]
      rw [e1, D.tgt_eq, hc] at hz'
      have hb := hz'.1
      have e2 : D.ρ D.j = D.ρ 1 := by rw [hj, h0]
      rw [Metric.mem_closedBall, e2, hstep (by omega)] at hb
      nlinarith

/-- **`lem:cube-small-field`(ii), wideness**: the Dirichlet domain `cubeDir` of the local sequence of `□̃ʳ` is wide
for the local sequence, for `R₀M₀ = L^e` with `e ≥ 2`. -/
theorem cubeDir_wide (he : 2 ≤ e) :
    WideDom (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) := by
  intro x y hy hxy
  have hd := rho_zero_ge hM hR hme heM hq he hy
  have heta := eta_pos (k := S.k) S.Lpos
  have hxy' : ‖(cubeLoc hM hR hme heM (r := r) hq).toSeqDom.ef x - (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.ef y‖ ≤
      5 * S.L * eta S.L S.k := by
    rw [norm_emb_sub (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.Lpos (SequenceAverages.N0_eq _)]
    have : (Blocks.dinf x y : ℝ) ≤ 5 * S.L := by exact_mod_cast hxy
    nlinarith
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0
  have := LocalSpec.dist_le_of_close hxy' hd
  exact this.trans_eq (by ring)

end WalkLocal
end CoreLean

end
