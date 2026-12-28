module

public import CoreLean.MW2c
public import CoreLean.MW2e3

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the data of a term at the bonds near its first cube

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the second entry* and *the bound of a term* (l. 10412, 10435): at a
quadruple of `𝔔_X(□_m, 0)` on the last cube `□_m` of the walk of `𝒯_κ`, `[𝔰_𝐉]_{y''} ≤ C_seγa_{j(y'')}^{-3}` at the points
`y''` of `𝐁 ∩ □̃_m⁴` (`second_entry_bound`, with the frame configuration of the smallness on `□̃_m⁹`); with the (W1) bound
of `𝒯_κ` (exponent `0`) at the block point `c₋` of a bond `c` near the first cube,
`‖(𝒯_κ𝔰_𝐉)(c)‖ ≤ b_κC_seγΣ_{y''}e^{-δd_ω(c₋, y'')}a_{j(y'')}^{-3}`.
* `second_entry_last`, `data_term_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The second entry on the last cube** of a term: `[𝔰_𝐉]_{y''} ≤ C_seγa_{j(y'')}^{-3}` at `y'' ∈ 𝐁 ∩ □̃⁴`, for a quadruple
small on `□̃⁹` (with a frame configuration there) whose second entry has the size `< γ`. -/
lemma second_entry_last {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} {ccube γ β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ)
    (hFrame : ∀ (q : Cube S hM hR) (Φ : Quad S N), Φ ∈ QSmall G ccube 9 q →
      ∃ V : Config N (SequenceAverages.N0 S),
        (∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → V μ x = Φ.U μ x) ∧ ∀ y : Bp S, VectorBlockTransports S V y 2)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N}
    (hs : Φ ∈ QSmall G ccube 9 q) (hvx : vxSize q β Φ < γ) (y3 : Bp S) (hy3 : y3.1 ∈ enl q 4) :
    (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y3 ≤
      cse S * γ * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) := by
  obtain ⟨V, hVU, hVt⟩ := hFrame q Φ hs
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

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open Classical in
/-- **The data of a term at a bond near its first cube**: with the (W1) bound of the family at `c₋` (exponent `0`) and
the bound of the second entry on the last cube. -/
lemma data_term_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (ω : RWalk hD RW) {β γ bT δ : ℝ} (hbT : 0 ≤ bT)
    {Φ : Quad S N}
    (K : (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ]
      (SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hbound : ∀ (y : Bp S), y.1 ∈ enl ω.first.1 (ω.first.2 + 4) →
      (dataKind (N := N) S).blk Φ.U (K (Φ.K, Φ.ψ, Φ.p)) y ≤ bT * vectorBlockSpacing S y.1 ^ (0 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
          Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y')
    (hsec : ∀ y3 : Bp S, y3.1 ∈ enl ω.last.1 (ω.last.2 + 4) →
      (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y3 ≤ cse S * γ * vectorBlockSpacing S y3.1 ^ (-3 : ℤ))
    (c : SequenceIndex.LBond S) (hc : cm c ∈ enl ω.first.1 (ω.first.2 + 4)) :
    ‖K (Φ.K, Φ.ψ, Φ.p) c‖ ≤ bT * cse S * γ *
      ∑ y3 ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
        Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) := by
  have hlc := layerInitialCenter_val S hRM c
  have h1 := le_dataKind_blk (N := N) S Φ.U (K (Φ.K, Φ.ψ, Φ.p)) (rfl : layerInitialCenter c = layerInitialCenter c)
  have h2 := hbound (layerInitialCenter c) (by rw [hlc]; exact hc)
  rw [hlc, zpow_zero, mul_one] at h2
  refine h1.trans (h2.trans ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y3 hy3 => ?_
  have hs := hsec y3 (Finset.mem_filter.1 hy3).2
  have he := (Real.exp_pos (-(δ * ω.dist (cm c) y3.1))).le
  calc bT * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y3)
      ≤ bT * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * (cse S * γ * vectorBlockSpacing S y3.1 ^ (-3 : ℤ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs he) hbT
    _ = _ := by ring

end WalkFamilies
end CoreLean

end
