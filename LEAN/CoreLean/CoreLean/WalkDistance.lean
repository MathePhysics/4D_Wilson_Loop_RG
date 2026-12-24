/-
The weighted distances of the local sequence of a cube and of the given sequence (BALABAN_CORE.tex, the remark
"The weighted distances" after `def:walk-cubes`): at every point the index of the layer of the local sequence is at
most that of the given one, so its weight is at least the given weight and its weighted distance `d_X ≥ d`.

* `wdist_mono`: for two data with the same spacings and the scales of the second at most those of the first,
  `wdist D ≤ wdist D'`;
* `scale_mono`: domains contained in those of the other data give smaller scales;
* `Ωl_subset`: the domains of the local sequence of `□̃ʳ` (`r ≤ 4`) lie in those of the given sequence;
* `dF_cube_ge`: `d_F` of the local sequence is at least `d_F` of the given one.
-/
module

public import CoreLean.WalkHBounds

@[expose] public section

open Set
open scoped ENNReal

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices PartitionUnity WalkBridge MeasureTheory

section Mono

variable {p : ℝ} [Fact (0 < p)]

lemma scale_mono (D D' : DomainData p) (hk : D'.k = D.k) (hΩ : ∀ j z, z ∈ D'.Ω j → z ∈ D.Ω j) (z : Tor p) :
    D'.scale z ≤ D.scale z := by
  classical
  unfold DomainData.scale
  rw [hk]
  exact Nat.findGreatest_mono_left (fun j hj => hΩ j z hj) _

lemma weight_mono (D D' : DomainData p) (ha : D.a = D'.a) (hs : ∀ z, D'.scale z ≤ D.scale z) (z : Tor p) :
    D.weight z ≤ D'.weight z := by
  unfold DomainData.weight
  rw [ha]
  exact inv_anti₀ (D'.a_pos' _) (D'.a_mono _ _ (hs z))

/-- **The weighted distance is monotone in the weight.** -/
lemma wdist_mono (D D' : DomainData p) (ha : D.a = D'.a) (hs : ∀ z, D'.scale z ≤ D.scale z) (z z' : Tor p) :
    wdist D z z' ≤ wdist D' z z' := by
  unfold wdist
  refine iInf_mono fun P => ?_
  unfold wlen
  refine lintegral_mono fun t => ?_
  unfold wIntegrand
  gcongr
  exact weight_mono D D' ha hs _

end Mono

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)

/-- **The domains of the local sequence of `□̃ʳ` lie in those of the given sequence** (`r ≤ 4`). -/
lemma Ωl_subset (hr : r ≤ 4) (n : ℕ) : (cubeLoc hM hR hme heM (r := r) hq).Ωl n ⊆ S.Ω n := by
  set D := cubeLoc hM hR hme heM (r := r) hq
  have hj : D.j = (q.1 : ℕ) := rfl
  intro z hz
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, S.Ω_zero]; exact Set.mem_univ _
  have hz' := D.Ωl_subset_tgt h0.ne' hz
  rcases lt_trichotomy n D.j with h1 | h1 | h1
  · rw [D.tgt_lt h1, Metric.mem_closedBall] at hz'
    -- `ρ_n ≤ ρ₀ ≤ 10Ma_j`, so `z ∈ Ω_{j-1} ⊂ Ω_n`
    have hρ : D.ρ n ≤ D.ρ 0 := by
      show (5 + r : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico n (q.1 : ℕ), sp S.L S.k i ≤
        (5 + r : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
      have : ∑ i ∈ Finset.Ico n (q.1 : ℕ), sp S.L S.k i ≤ ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le n))
          fun i _ _ => (sp_pos (k := S.k) S.Lpos i).le
      have : (0 : ℝ) ≤ 2 * ((S.L ^ e : ℕ) : ℝ) := by positivity
      nlinarith
    have h0' := rho_zero_add_le hM hR hme heM (r := r) hq
    have heta := eta_pos (k := S.k) S.Lpos
    have hrr : (r : ℝ) ≤ 4 := by exact_mod_cast hr
    have hsM := sM_pos (S := S) q.1
    have hd : dist z (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
      have : D.ρ 0 ≤ (((r + 5 : ℕ) : ℝ) + 1) * sM S q.1 := by linarith
      push_cast at this
      have hc : D.c = cubeC hM hR (q := q) := rfl
      rw [hc] at hz'
      nlinarith
    have hmem := near_mem_prev hR (isWalkCube_of_InD hM hR hq) (by rw [hj] at h1; omega) hd
    exact S.Ω_anti (by rw [hj] at h1; omega) hmem
  · rw [h1, D.tgt_eq] at hz'
    rw [h1]; exact hz'.2
  · rcases Nat.lt_or_ge (D.j + 1) n with h2 | h2
    · rw [D.tgt_gt h2] at hz'; exact hz'.elim
    · have h3 : n = D.j + 1 := by omega
      rw [h3, D.tgt_succ] at hz'
      rw [h3]; exact hz'.2

/-- **`d_F` of the local sequence of `□̃ʳ` is at least `d_F` of the given sequence** (`r ≤ 4`). -/
theorem dF_cube_ge (hr : r ≤ 4) (x x' : Site (SequenceAverages.N0 S)) :
    S.dF x x' ≤ (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.dF x x' := by
  have hs : ∀ z, ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toContSeq).D.scale z ≤ (S.toContSeq).D.scale z :=
    scale_mono _ _ rfl (fun j z hz => by
      have hz' : z ∈ (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.Ω j := by
        rw [← SeqDom.toContSeq_Ω]; exact hz
      show z ∈ (S.toContSeq).Ω j
      rw [SeqDom.toContSeq_Ω]
      exact Ωl_subset hM hR hme heM hq hr j hz')
  have ha : (S.toContSeq).D.a = ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toContSeq).D.a := rfl
  exact ENNReal.toReal_mono (wdist_ne_top _ _ _)
    (wdist_mono (S.toContSeq).D ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toContSeq).D ha hs (S.ef x) (S.ef x'))

end WalkLocal
end CoreLean

end
