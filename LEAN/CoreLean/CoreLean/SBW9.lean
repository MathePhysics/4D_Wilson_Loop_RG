module

public import CoreLean.SBW8
public import CoreLean.SBW4

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bound of `𝓘_□ = h_□C_□h_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): `𝓘_□` has the block bound
`(B_sf, -4, δ)` in `□`, as a map of data. In the formalisation: `HasBlockBound pointDataKind pointDataKind U (h_□C_□h_□)
□̃⁴ (√N·K·a₀⁴) (-4) θ`, from the bound of `windowed_bound_one` on the cutoff points of `□` (which lie in `□̃⁴`), with
`a_j(y)^{-4} = a₀⁴(a₀L^{j(y)})^{-4}` (`vectorBlockSpacing = a₀L^{j}`).
* `mem_enl4_of_hW`, `hC_hC_reads`, `IL_blockBound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse BlockCalc

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

omit [NeZero N] in
/-- A site where `h_□` does not vanish lies in `□̃⁴`. -/
lemma mem_enl4_of_hW (q : Cube S hM hR) {x : Fine} (h0 : hWDir S hM hR hD q x ≠ 0) : x ∈ enl q 4 := by
  have hs := sM_pos (S := S) q.1
  have hxc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith

/-- `h_□` reads its input on `□̃⁴`. -/
lemma hC_reads (q : Cube S hM hR) (f : Fine → Mat) :
    hCDir (N := N) S hM hR hD q f = hCDir S hM hR hD q (pointDataKind.rest (enl q 4) f) := by
  classical
  funext x
  change ((hWDir S hM hR hD q x : ℝ) : ℂ) • f x = ((hWDir S hM hR hD q x : ℝ) : ℂ) • (if x ∈ enl q 4 then f x else 0)
  by_cases h0 : hWDir S hM hR hD q x = 0
  · simp [h0]
  · rw [if_pos (mem_enl4_of_hW hM hR hD q h0)]

open scoped Classical in
/-- **The block bound of `h_□C_□h_□`** on `□̃⁴`, from the kernel bound of the local block inverse at `□`. -/
theorem IL_blockBound (U : Config N (SequenceAverages.N0 S)) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z)) :
    HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U
      (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q : Op)
      (enl q 4) (Real.sqrt N * K * SequenceAverages.a0 S ^ 4) (-4) θ := by
  classical
  set A : Op := hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q
  have hBB := windowed_bound_one hM hR hme heM hD hG U hK hθ q hq hlocq
  set I := blockDirichletCutoffData hM hR hD q
  have ha0 := SequenceAverages.a0_pos S
  have hI : ∀ z ∈ I, z.1 ∈ enl q 4 := fun z hz =>
    mem_enl4_of_hW hM hR hD q (Finset.mem_filter.mp hz).2.2
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · change hCDir S hM hR hD q (blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q f)) =
      hCDir S hM hR hD q (blockDirichletLocalInv hM hR hme heM hD hG U q
        (hCDir S hM hR hD q (pointDataKind.rest (enl q 4) f)))
    rw [← hC_reads hM hR hD q f]
  · change ‖A f y.1‖ = 0
    have h0 : hWDir S hM hR hD q y.1 = 0 := by
      by_contra h
      exact hy (mem_enl4_of_hW hM hR hD q h)
    change ‖((hWDir S hM hR hD q y.1 : ℝ) : ℂ) •
      blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q f) y.1‖ = 0
    simp [h0]
  · change ‖A f y.1‖ ≤ Real.sqrt N * K * SequenceAverages.a0 S ^ 4 *
      WalkLocal.vectorBlockSpacing S y.1 ^ (-4 : ℤ) *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4), Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖
    have hspace : aB S y ^ (-4 : ℤ) = SequenceAverages.a0 S ^ 4 * WalkLocal.vectorBlockSpacing S y.1 ^ (-4 : ℤ) := by
      unfold aB WalkLocal.vectorBlockSpacing
      rw [mul_zpow, ← mul_assoc, show SequenceAverages.a0 S ^ 4 * SequenceAverages.a0 S ^ (-4 : ℤ) = 1 by
        rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        exact mul_inv_cancel₀ (pow_ne_zero 4 ha0.ne'), one_mul]
    have hsum : ∑ z ∈ I, Real.exp (-(θ * dB S y z)) * nrmD S f z ≤
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
          Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI z hz⟩)
        fun z _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    by_cases hyI : y ∈ I
    · have h1 := (hBB f y).2 hyI
      change nrmD S (A f) y ≤ _ at h1
      calc ‖A f y.1‖ = nrmD S (A f) y := rfl
        _ ≤ Real.sqrt N * K * aB S y ^ (-4 : ℤ) * ∑ z ∈ I, Real.exp (-(θ * dB S y z)) * nrmD S f z := h1
        _ ≤ Real.sqrt N * K * aB S y ^ (-4 : ℤ) * ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
              Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖ :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by rw [hspace]; ring
    · have h0 := (hBB f y).1 hyI
      change nrmD S (A f) y = 0 at h0
      change ‖A f y.1‖ ≤ _
      rw [show ‖A f y.1‖ = nrmD S (A f) y from rfl, h0]
      have hv := WalkLocal.vectorBlockSpacing_pos S y.1
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => ?_)
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

end WalkFamilies
end CoreLean

end
