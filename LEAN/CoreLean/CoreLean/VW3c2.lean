module

public import CoreLean.VW3b1
public import CoreLean.VW3c1

@[expose] public section

/-! # `lem:vertex-walks`, term (a): `𝒞_□u = (0, h_□²u, 0)`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (a) (l. 10184): `[𝒞_□u]_y ≤ (L + 2 + 2C_h)sup N_{y'}(u)`,
`p = 0`. At a configuration `U` which agrees on `□̃⁵` with a frame `V` whose transports along the paths of length at
most `L^{j(y)}` starting in `Δ̃(y)` move no matrix by more than `2` (`frame_walk_data`): if `h_□` vanishes on `Δ̃(y)` the
norm vanishes (`divKind_psi_vanish`); otherwise the balls of radius `3L^{2+j(y)}` about `y` lie in `□̃⁵`
(`near_dist`: their sites are within `⅔s_j + (K + 1)s_j/L²` of the centre), so that the norm is that at `V`
(`divKind_congr`), `[(0, h²u, 0)]_y ≤ (2 + 8C_h)[(0, u, 0)]_y` (`hsq_divKind`), and `divKind_field_le` applies at `V` with
the field norms of `U` (`fieldNorm_congr`), the spacings of `tilde_aB`, and the blocks of `tilde_region`.
* `near_dist`, `C_bound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

include hD in
/-- **The sites at the distance `KL^{j(y)}` from `y`** lie within `⅔s_j + (K + 1)s_j/L²` of the centre when `y ∈ □̃⁴`
and `h_□ ≠ 0` at a site of `Δ̃(y)`. -/
lemma near_dist (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S}
    (hy : y.1 ∈ enl q 4) {x₀ : Fine} (hx₀ : x₀ ∈ blockTilde y) (h0 : hWDir S hM hR hD q x₀ ≠ 0) (K : ℕ)
    {p : Fine} (hp : Blocks.dinf p y.1 ≤ K * S.L ^ S.toDomSeq.sc y.1) :
    dist (S.ef p) (cubeC hM hR (q := q)) ≤ 2 / 3 * sM S q.1 + (K + 1) * sM S q.1 / (S.L : ℝ) ^ 2 := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hx0c := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hpx : Blocks.dinf p x₀ ≤ (K + 1) * S.L ^ ((q.1 : ℕ) + 1) := by
    have h2 : Blocks.dinf x₀ y.1 < S.L ^ S.toDomSeq.sc y.1 := hx₀
    have ht := Blocks.dinf_triangle p y.1 x₀
    rw [Blocks.dinf_comm y.1 x₀] at ht
    have hpw : S.L ^ S.toDomSeq.sc y.1 ≤ S.L ^ ((q.1 : ℕ) + 1) := Nat.pow_le_pow_right S.Lpos hscy
    have : K * S.L ^ S.toDomSeq.sc y.1 ≤ K * S.L ^ ((q.1 : ℕ) + 1) := Nat.mul_le_mul_left K hpw
    nlinarith
  have hdist : dist (S.ef p) (S.ef x₀) = (Blocks.dinf p x₀ : ℝ) * eta S.L S.k := dist_ef_le_dinf p x₀
  have he : eta S.L S.k = SequenceAverages.a0 S := rfl
  have hp3 := pow_succ_a0_le3 S q.1 hM3
  have hL2 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by positivity
  have hpx' : (Blocks.dinf p x₀ : ℝ) ≤ (K + 1) * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by exact_mod_cast hpx
  have hK0 : (0 : ℝ) ≤ K + 1 := by positivity
  have hbound : dist (S.ef p) (S.ef x₀) ≤ (K + 1) * sM S q.1 / (S.L : ℝ) ^ 2 := by
    rw [hdist, he, le_div_iff₀ hL2]
    calc (Blocks.dinf p x₀ : ℝ) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2
        ≤ (K + 1) * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2 := by gcongr
      _ = (K + 1) * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2) := by ring
      _ ≤ (K + 1) * sM S q.1 := by gcongr
  have := dist_triangle (S.ef p) (S.ef x₀) (cubeC hM hR (q := q))
  linarith

include hD in
/-- **The bound of term (a)**: `[(0, h_□²u, 0)]_y ≤ (2 + 8C_h)(L² + 2¹²)M` at `y ∈ □̃⁴`, when `M` bounds the field norms
of `u` at the points of `𝐁 ∩ □̃⁴` within the weighted distance `4L(1 + L²)` of `y`. -/
theorem C_bound (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U V : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = U μ x)
    (hV : ∀ y : Bp S, VectorBlockTransports S V y 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (u : Fine → Mat)
    (y : Bp S) (hy : y.1 ∈ enl q 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (1 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm U β (.field 1) (fun _ => u) y' ≤ M) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
      hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u), (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * ((S.L : ℝ) ^ 2 + 2 ^ 12) * M := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hs := sM_pos (S := S) q.1
  have hCh0 : 0 ≤ 6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM := by
    have := three_le_Cpu S.L
    positivity
  have hRhs : 0 ≤ (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * ((S.L : ℝ) ^ 2 + 2 ^ 12) * M := by
    positivity
  by_cases hnear : ∃ x₀, x₀ ∈ blockTilde y ∧ hWDir S hM hR hD q x₀ ≠ 0
  swap
  · push_neg at hnear
    refine (divKind_psi_vanish U β y _ fun x hx => ?_).trans hRhs
    change ((hWDir S hM hR hD q x : ℝ) : ℂ) • (((hWDir S hM hR hD q x : ℝ) : ℂ) • u x) = 0
    rw [hnear x hx, Complex.ofReal_zero, zero_smul]
  obtain ⟨x₀, hx₀, h0⟩ := hnear
  have hRM4 : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have hRM1 : (1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  -- the sites near `y` lie in `□̃⁵`
  have hin : ∀ (K : ℕ) (p : Fine), K ≤ 3 * S.L ^ 2 → Blocks.dinf p y.1 ≤ K * S.L ^ S.toDomSeq.sc y.1 →
      p ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
    intro K p hK hp
    have hd := near_dist hD hM3 hq hy hx₀ h0 K hp
    have hK' : (K : ℝ) + 1 ≤ 4 * (S.L : ℝ) ^ 2 := by
      have : (K : ℝ) ≤ 3 * (S.L : ℝ) ^ 2 := by exact_mod_cast hK
      nlinarith
    have hfrac : ((K : ℝ) + 1) * sM S q.1 / (S.L : ℝ) ^ 2 ≤ 4 * sM S q.1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hball : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x := fun μ x h1 h2 =>
    (hUV μ x (hin 1 x (by have := Nat.one_le_pow 2 S.L S.Lpos; omega) (by simpa using h1))
      (hin 1 _ (by have := Nat.one_le_pow 2 S.L S.Lpos; omega) (by simpa using h2))).symm
  rw [divKind_congr hLT y hball β]
  refine (hsq_divKind hD hRM3 V q hβ0 hβ1 ((0 : Form2 N (SequenceAverages.N0 S)), u,
    (0 : Form1 N (SequenceAverages.N0 S))) y).trans ?_
  have hC0 : (0 : ℝ) ≤ 2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM) := by positivity
  have key : (divKind (N := N) (S := S) β).blk V ((0 : Form2 N (SequenceAverages.N0 S)), u,
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤ ((S.L : ℝ) ^ 2 + 2 ^ 12) * M := by
    refine divKind_field_le hLT V hβ0 hβ1 u y (hV y) hM0 fun z hz => ⟨?_, tilde_aB hRM4 hz⟩
    obtain ⟨-, hscz, hbc, hscy⟩ := tilde_region hD hM3 hq hy hx₀ h0 hz
    -- the field norm at the block of `z` is that of `U`
    have hzb : Blocks.dinf z (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc z := by
      refine (dinf_bc_le z).trans ?_
      unfold Blocks.half
      omega
    have hsc : S.toDomSeq.sc (bcB S z).1 = S.toDomSeq.sc z :=
      (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) (SFBounds.mem_blk_bc S z)).symm
    have hscz' : S.L ^ S.toDomSeq.sc z ≤ S.L ^ 2 * S.L ^ S.toDomSeq.sc y.1 := by
      have h := tilde_aB hRM4 hz
      unfold aB at h
      rw [hsc] at h
      exact_mod_cast h
    have hball' : ∀ μ x, Blocks.dinf x (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 →
        Blocks.dinf (x + unit _ μ) (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 → U μ x = V μ x := by
      intro μ x h1 h2
      have hzy : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz
      have hbz : Blocks.dinf (bcB S z).1 y.1 ≤ Blocks.dinf (bcB S z).1 z + Blocks.dinf z y.1 :=
        Blocks.dinf_triangle _ z _
      rw [Blocks.dinf_comm (bcB S z).1 z] at hbz
      have hK : ∀ w, Blocks.dinf w (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 →
          Blocks.dinf w y.1 ≤ (3 * S.L ^ 2) * S.L ^ S.toDomSeq.sc y.1 := by
        intro w hw
        have := Blocks.dinf_triangle w (bcB S z).1 y.1
        rw [hsc] at hw
        have hpos : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
        have hL2 : 1 ≤ S.L ^ 2 := Nat.one_le_pow _ _ S.Lpos
        nlinarith
      exact (hUV μ x (hin _ x le_rfl (hK x h1)) (hin _ _ le_rfl (hK _ h2))).symm
    rw [← fieldNorm_congr hLT β (bcB S z) u hball']
    refine hMb (bcB S z) hbc ?_
    exact tilde_dF (by nlinarith) hRM4 hz
  calc _ ≤ (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * (((S.L : ℝ) ^ 2 + 2 ^ 12) * M) :=
        mul_le_mul_of_nonneg_left key hC0
    _ = _ := by ring

end WalkFamilies
end CoreLean

end
