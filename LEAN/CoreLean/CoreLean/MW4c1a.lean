module

public import CoreLean.BIW4
public import CoreLean.VW4g4a

@[expose] public section

/-! # The frames of the small configurations, at the cubes of `𝒟`

`FrameProvider` (MW2e10) asks for a frame configuration at every cube `□` and every quadruple small on `□̃⁹`;
`frame_walk_data` gives one at the cubes of `𝒟`, and the only use (`second_entry_last`, at the last cube of a walk,
which lies in `𝒟`) needs no more. `FrameProviderD` asks for the cubes of `𝒟` only; `second_entry_last2` is
`second_entry_last` with it.
* `FrameProviderD`, `second_entry_last2`. -/


open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

variable (G : GaugeGroup N) in
/-- **Frame configurations at the quadruples small on `□̃⁹`, for the cubes `□ ∈ 𝒟`** (`frame_walk_data` gives them;
`FrameProvider` asks for them at every cube, which `frame_walk_data` does not give and its uses do not need). -/
def FrameProviderD {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (ccube : ℝ) : Prop :=
  ∀ (q : Cube S hM hR) (Φ : Quad S N), (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ QSmall G ccube 9 q →
    ∃ V : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → V μ x = Φ.U μ x) ∧ ∀ y : Bp S, VectorBlockTransports S V y 2

/-- **The second entry on the last cube** of a term: `[𝔰_𝐉]_{y''} ≤ C_seγa_{j(y'')}^{-3}` at `y'' ∈ 𝐁 ∩ □̃⁴`, for a quadruple
small on `□̃⁹` (with a frame configuration there) whose second entry has the size `< γ`. -/
lemma second_entry_last2 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} {ccube γ β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ)
    (hFrame : FrameProviderD G hD ccube)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N}
    (hs : Φ ∈ QSmall G ccube 9 q) (hvx : vxSize q β Φ < γ) (y3 : Bp S) (hy3 : y3.1 ∈ enl q 4) :
    (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y3 ≤
      cse S * γ * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) := by
  obtain ⟨V, hVU, hVt⟩ := hFrame q Φ hq hs
  obtain ⟨haB, hin9⟩ := region_near4 hD hM3 hq hy3
  refine second_entry_bound hLT q Φ V hβ0 hβ1 hγ hvx y3 (hVt y3) ?_ haB hin9
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hpow : (S.L : ℝ) ^ S.toDomSeq.sc y3.1 ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
    have h1 : (S.L : ℝ) ^ S.toDomSeq.sc y3.1 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := haB
    have h2 : (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL1 (by omega)
    have h3 : (0 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by positivity
    linarith
  intro μ x hx hx'
  have hx1 : (Blocks.dinf x y3.1 : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) :=
    le_trans (by exact_mod_cast hx) hpow
  have hx2 : (Blocks.dinf (x + unit _ μ) y3.1 : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) :=
    le_trans (by exact_mod_cast hx') hpow
  exact (hVU μ x (enl_succ_of_dinf hM3 hy3 hx1) (enl_succ_of_dinf hM3 hy3 hx2)).symm

end WalkFamilies
end CoreLean

end
