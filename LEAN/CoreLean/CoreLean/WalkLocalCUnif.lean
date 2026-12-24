/-
The kernels of the local block inverses with constants uniform over the cubes (BALABAN_CORE.tex, the proof of the
statements of `thm:walks` on the block inverse: "`h_□C_□h_□` has the block bound `(B_sf, -4, δ)` in `□`, by
`lem:cube-small-field`(iii) and `thm:propagators`(vii) for the local sequence"): the constants of `local_C_kernel` are
those of the local sequence `T = cubeT`, which has the spacing `L` of the given sequence, and `a₀`, `δ_sf = dsf0`,
`κ_B`, and `c₁` depend on the spacing only; so the constant `K_c` and the rate `θ` are the same for all cubes, written
with the given sequence `S`. This is the hypothesis `hloc` of `block_inverse_parts`.

* `thetaC`, `KcC`; `L_cubeT`, `dsf0_cubeT`, `a0_cubeT`, `c1_cubeT`, `kappaB_cubeT`: the constants of the local
  sequence are those of the given one; `local_C_kernel_unif`.
-/
module

public import CoreLean.WalkLocalC

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The number `((9/32)⁴/(864 + 4N))²` of the scalar estimates. -/
abbrev xiC (N : ℕ) : ℝ := ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2

/-- **The rate of the kernels of the local block inverses**, written with the given sequence. -/
def thetaC (S : SeqDom) (N : ℕ) : ℝ :=
  min (1 / 64 * dsf0 S) (min (1 / 4 * dsf0 S / 2)
    (xiC N * (1 / 4 * dsf0 S) / (6 * (kappaB S N (dsf0 S) + 1) * ((S.toContSeq).c1 (1 / 2) (1 / 8 * dsf0 S) + 1))))

/-- **The constant of the kernels of the local block inverses**, written with the given sequence. -/
def KcC (S : SeqDom) (N : ℕ) : ℝ := ((SequenceAverages.a0 S) ^ 4)⁻¹ * (2 / xiC N)

lemma thetaC_pos (S : SeqDom) (N : ℕ) : 0 < thetaC S N := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hd : 0 < dsf0 S := by unfold dsf0; positivity
  have hk : 0 ≤ kappaB S N (dsf0 S) := by
    unfold kappaB CG2 Summation.ContSeq.c1; positivity
  have hc : 0 ≤ (S.toContSeq).c1 (1 / 2) (1 / 8 * dsf0 S) := by
    unfold Summation.ContSeq.c1; positivity
  unfold thetaC xiC
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma KcC_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ KcC S N := by
  have := SequenceAverages.a0_pos S
  unfold KcC xiC; positivity

section CubeConstants

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-! The constants of the local sequence are those of the given sequence: they depend on the spacing only. -/

include hq in
lemma L_cubeT : (cubeT hM hR hq hme heM).L = S.L := rfl

include hq in
lemma dsf0_cubeT : dsf0 (cubeT hM hR hq hme heM) = dsf0 S := rfl

include hq in
lemma a0_cubeT : SequenceAverages.a0 (cubeT hM hR hq hme heM) = SequenceAverages.a0 S := rfl

include hq in
lemma c1_cubeT (a b : ℝ) : ((cubeT hM hR hq hme heM).toContSeq).c1 a b = (S.toContSeq).c1 a b := by
  unfold Summation.ContSeq.c1; rfl

include hq in
lemma kappaB_cubeT (N : ℕ) (d : ℝ) : kappaB (cubeT hM hR hq hme heM) N d = kappaB S N d := by
  unfold kappaB CG2 Summation.ContSeq.c1; rfl

end CubeConstants

open scoped Classical in
/-- **`local_C_kernel` with constants uniform over the cubes.** -/
theorem local_C_kernel_unif (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
      (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
      SequenceAverages.hS S = h₀ → G.carrier ≤ G.complexified → MCond (cubeT hM hR hq hme heM) N → 2 ≤ e →
      ∀ (U : Config N (SequenceAverages.N0 S)) (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
        (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → (∀ μ x, B μ x ∈ G.lieC) →
      ∀ {α₁ η : ℝ},
        ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          η (cubeD (S := S) hM hR hq hme heM) (dsf0 (cubeT hM hR hq hme heM)) →
        (∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
          U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z) →
        CTd (cubeT hM hR hq hme heM) N (dsf0 (cubeT hM hR hq hme heM)) α₁ η *
            ((cubeT hM hR hq hme heM).toContSeq).c1 (1 / 2) (1 / 32 * dsf0 (cubeT hM hR hq hme heM)) ≤
          ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 →
        α₁ * (cubeT hM hR hq hme heM).L < c →
        ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
          hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
              (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
            KcC S N * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
              (Real.exp (-(thetaC S N * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
                (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z) := by
  obtain ⟨c, hc, hK⟩ := local_C_kernel h₀ hh₀ G hGc hG hN
  refine ⟨c, hc, ?_⟩
  intro S hM hR e m' hme heM q hq hSh hGG hMC he U B u huG hBc α₁ η H hbond hsmallT hαc b b' Z
  have h := hK S hM hR hme heM hq hSh hGG hMC he U B u huG hBc H hbond hsmallT hαc b b' Z
  simp only [L_cubeT, dsf0_cubeT, a0_cubeT, c1_cubeT, kappaB_cubeT] at h
  refine h.trans (le_of_eq ?_)
  unfold KcC thetaC xiC
  ring

end WalkLocal
end CoreLean

end
