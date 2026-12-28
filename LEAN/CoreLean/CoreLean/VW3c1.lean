module

public import CoreLean.SupW2
public import CoreLean.GWK4
public import CoreLean.GT1
public import CoreLean.VWL

@[expose] public section

/-! # `lem:vertex-walks`, terms of one cube: the region where `h_□` does not vanish

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (l. 10183): each term "has its output in the support of
`h_□`, at the distance `⅓M_wa_j` inside `□`, reads its input there and at the neighbouring sites". For a point `y` of
`𝐁 ∩ □̃⁴` at which some site of `Δ̃(y)` has `h_□ ≠ 0`, all of `Δ̃(y)` lies within `s_j = M_wa_j` of the centre
(`tilde_near`: `h_□ ≠ 0` within `⅔s_j`, `Δ̃(y)` has the diameter `2L^{j(y)}a₀ ≤ 2L^{j+1}a₀ ≤ ⅓s_j`); so its sites lie
in `□̃⁰`, their scales are at most `j + 1`, and the points of `𝐁` of their blocks lie in `□̃⁴` (`tilde_region`). Their
spacings are at most `L²a_y` and their weighted distance to `y` at most `4L(1 + L²)` (`tilde_aB`, `tilde_dF`).
* `tilde_near`, `tilde_region`, `tilde_aB`, `tilde_dF`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)

include hD in
/-- **`Δ̃(y)` lies within `s_j` of the centre** when `y ∈ □̃⁴` and `h_□ ≠ 0` at a site of `Δ̃(y)`. -/
lemma tilde_near (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S}
    (hy : y.1 ∈ enl q 4) {x₀ : Fine} (hx₀ : x₀ ∈ blockTilde y) (h0 : hWDir S hM hR hD q x₀ ≠ 0)
    {z : Fine} (hz : z ∈ blockTilde y) : dist (S.ef z) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hx0c := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hzx : Blocks.dinf z x₀ < 2 * S.L ^ ((q.1 : ℕ) + 1) := by
    have h1 : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz
    have h2 : Blocks.dinf x₀ y.1 < S.L ^ S.toDomSeq.sc y.1 := hx₀
    have ht := Blocks.dinf_triangle z y.1 x₀
    rw [Blocks.dinf_comm y.1 x₀] at ht
    have hp : S.L ^ S.toDomSeq.sc y.1 ≤ S.L ^ ((q.1 : ℕ) + 1) := Nat.pow_le_pow_right S.Lpos hscy
    omega
  have hdist : dist (S.ef z) (S.ef x₀) = (Blocks.dinf z x₀ : ℝ) * eta S.L S.k := dist_ef_le_dinf z x₀
  have hzx' : (Blocks.dinf z x₀ : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by exact_mod_cast hzx.le
  have he : eta S.L S.k = SequenceAverages.a0 S := rfl
  have hp := pow_succ_a0_le3 S q.1 hM3
  have hpow : 0 < (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by positivity
  have h9 : (9 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have hzx2 : dist (S.ef z) (S.ef x₀) ≤ 2 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S) := by
    rw [hdist, he]; nlinarith
  have hsmall : 2 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S) ≤ sM S q.1 / 3 := by
    have h1 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * 9 ≤ sM S q.1 :=
      le_trans (by nlinarith [mul_pos hpow ha0]) hp
    linarith
  have := dist_triangle (S.ef z) (S.ef x₀) (cubeC hM hR (q := q))
  linarith

include hD in
/-- **The sites of `Δ̃(y)` in the region**: in `□̃⁰`, of scale at most `j + 1`, with the points of `𝐁` of their blocks in
`□̃⁴`. -/
lemma tilde_region (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S}
    (hy : y.1 ∈ enl q 4) {x₀ : Fine} (hx₀ : x₀ ∈ blockTilde y) (h0 : hWDir S hM hR hD q x₀ ≠ 0)
    {z : Fine} (hz : z ∈ blockTilde y) :
    z ∈ enl q 0 ∧ S.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 ∧ (bcB S z).1 ∈ enl q 4 ∧ S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
  have hs := sM_pos (S := S) q.1
  have hzc := tilde_near hD hM3 hq hy hx₀ h0 hz
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  refine ⟨?_, sc_le_of_near10 hD hq (by linarith), bc_mem_enl4_of_near hD hq hzc,
    sc_le_of_near10 hD hq (by linarith)⟩
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith

/-- **The spacing of a block near `y`**: `a_{y'} ≤ L²a_y` for the block of a site of `Δ̃(y)`, when `4L ≤ RL^M`. -/
lemma tilde_aB (hRM : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {y : Bp S} {z : Fine} (hz : z ∈ blockTilde y) :
    aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM0 : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (0 : ℝ) < 4 * (S.L : ℝ) := by positivity
    linarith
  have hsc : S.toDomSeq.sc (bcB S z).1 = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) (SFBounds.mem_blk_bc S z)).symm
  have h1 := (pow_sc_le_dF S y.1 z).1
  have hzd : (Blocks.dinf y.1 z : ℝ) < 1 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
    rw [one_mul, Blocks.dinf_comm]; exact_mod_cast hz
  have hdF := S.dF_le_near (c := 1) (by linarith) y.1 z hzd
  have hd1 : (Blocks.d1 y.1 z : ℝ) ≤ 4 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
    have := d1_le_four_dinf' y.1 z
    have h2 : Blocks.dinf y.1 z < S.L ^ (S.toDomSeq).sc y.1 := by rw [Blocks.dinf_comm]; exact hz
    exact_mod_cast (show Blocks.d1 y.1 z ≤ 4 * S.L ^ (S.toDomSeq).sc y.1 by omega)
  have hratio : (S.L : ℝ) ^ (S.toDomSeq).sc y.1 / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1) ≤ S.L := by
    rcases Nat.eq_zero_or_pos ((S.toDomSeq).sc y.1) with h | h
    · rw [h]; simp; exact S.Lpos
    · rw [div_le_iff₀ (by positivity), ← pow_succ']
      have : (S.toDomSeq).sc y.1 - 1 + 1 = (S.toDomSeq).sc y.1 := Nat.sub_add_cancel h
      rw [this]
  have hdF4 : S.dF y.1 z ≤ 4 * S.L := by
    refine hdF.trans ?_
    calc (Blocks.d1 y.1 z : ℝ) / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)
        ≤ 4 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1) := by gcongr
      _ = 4 * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1 / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)) := by ring
      _ ≤ 4 * S.L := by gcongr
  have hexp : Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 z) ≤ S.L := by
    have hlog : 0 ≤ Real.log S.L := Real.log_nonneg hL1
    have hle : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 z ≤ Real.log S.L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hRM0]
      exact mul_le_mul_of_nonneg_left (hdF4.trans hRM) hlog
    calc Real.exp _ ≤ Real.exp (Real.log S.L) := Real.exp_le_exp.2 hle
      _ = S.L := Real.exp_log (by linarith)
  unfold aB
  rw [hsc]
  calc (S.L : ℝ) ^ (S.toDomSeq).sc z
      ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 z) := h1
    _ ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * S.L := by gcongr
    _ = (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by ring

/-- **The weighted distance from `y` to the block of a site of `Δ̃(y)`** is at most `4L(1 + L²)`. -/
lemma tilde_dF (hRM : (1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM4 : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {y : Bp S} {z : Fine} (hz : z ∈ blockTilde y) :
    S.dF y.1 (bcB S z).1 ≤ 4 * S.L * (1 + (S.L : ℝ) ^ 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have haB := tilde_aB hRM4 hz
  have hsc : S.toDomSeq.sc (bcB S z).1 = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) (SFBounds.mem_blk_bc S z)).symm
  have hzb : Blocks.dinf z (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc z := by
    refine (dinf_bc_le z).trans ?_
    unfold Blocks.half
    omega
  have hzy : Blocks.dinf y.1 z < S.L ^ (S.toDomSeq).sc y.1 := by rw [Blocks.dinf_comm]; exact hz
  have hd : (Blocks.dinf y.1 (bcB S z).1 : ℝ) < (1 + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
    have ht := Blocks.dinf_triangle y.1 z (bcB S z).1
    have h1 : (Blocks.dinf y.1 (bcB S z).1 : ℝ) ≤ Blocks.dinf y.1 z + Blocks.dinf z (bcB S z).1 := by
      exact_mod_cast ht
    have h2 : (Blocks.dinf y.1 z : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by exact_mod_cast hzy
    have h3 : (Blocks.dinf z (bcB S z).1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc z := by exact_mod_cast hzb
    have h4 : (S.L : ℝ) ^ S.toDomSeq.sc z ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
      have := haB; unfold aB at this; rwa [hsc] at this
    nlinarith
  have hdF := S.dF_le_near (c := 1 + (S.L : ℝ) ^ 2) hRM y.1 (bcB S z).1 hd
  have hd1 : (Blocks.d1 y.1 (bcB S z).1 : ℝ) ≤ 4 * ((1 + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) := by
    have := d1_le_four_dinf' y.1 (bcB S z).1
    have h5 : (Blocks.d1 y.1 (bcB S z).1 : ℝ) ≤ 4 * (Blocks.dinf y.1 (bcB S z).1 : ℝ) := by exact_mod_cast this
    linarith
  have hratio : (S.L : ℝ) ^ (S.toDomSeq).sc y.1 / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1) ≤ S.L := by
    rcases Nat.eq_zero_or_pos ((S.toDomSeq).sc y.1) with h | h
    · rw [h]; simp; exact S.Lpos
    · rw [div_le_iff₀ (by positivity), ← pow_succ']
      have : (S.toDomSeq).sc y.1 - 1 + 1 = (S.toDomSeq).sc y.1 := Nat.sub_add_cancel h
      rw [this]
  refine hdF.trans ?_
  calc (Blocks.d1 y.1 (bcB S z).1 : ℝ) / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)
      ≤ 4 * ((1 + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) /
          (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1) := by gcongr
    _ = 4 * (1 + (S.L : ℝ) ^ 2) *
          ((S.L : ℝ) ^ (S.toDomSeq).sc y.1 / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)) := by ring
    _ ≤ 4 * (1 + (S.L : ℝ) ^ 2) * S.L := by gcongr
    _ = 4 * S.L * (1 + (S.L : ℝ) ^ 2) := by ring

end WalkFamilies
end CoreLean

end
