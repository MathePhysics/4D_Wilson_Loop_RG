module

public import CoreLean.MW2e10

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the supports of a term `Δ^{(2)}_κ`

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10437): `(𝒯_κ𝔰_𝐉)(c)` vanishes unless
`c₋ ∈ □̃_0⁰`, "so that `b` and the bonds of `𝖡_c` lie in `□̃_0¹`; this gives the conditions on the supports in (W1) for
the walk `ω̂(κ)`, whose first and last cube is `□₀`". At a quadruple admissible for `𝔔_X` on `X(ω)`: the maps
`A ↦ B^{(j)}(c)` are `C²` at the bonds with `w(c) ≠ 0`, and the supports of these bonds lie in `□̃_0¹`
(`delta_term_supp`); so `Δ^{(2)}_wA` reads `A` on `□̃_0^{r₀+4}` (`delta_term_reads`) and its block norm vanishes at the
points of `𝐁` outside `□̃_0^{r₀+4}` (`delta_term_vanishes`).
* `delta_term_supp`, `delta_term_reads`, `delta_term_vanishes`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks
  AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {RW : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The bonds of a term near its first cube**: at an admissible quadruple, the maps `A ↦ B^{(j)}(c)` are `C²` at `0`
at the bonds with `w(c) ≠ 0`, and the supports of these bonds lie in `□̃_0¹`. -/
lemma delta_term_supp (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {G : GaugeGroup N} {cC2 KC2 : ℝ} (hC2 : C2Small G S cC2 KC2)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE : cE ≤ cC2)
    (ω : RWalk hD RW) (hfirst : ω.first.2 = 0 ∨ ω.first.2 = RX)
    (w : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ) (Φ : Quad S N)
    (hvan : ∀ c, cm c ∉ enl ω.first.1 0 → w c = 0)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) ω.X Φ) :
    (∀ c, w c ≠ 0 → ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True) logM Φ.U c) 0) ∧
    (∀ c, w c ≠ 0 → ∀ b ∈ layerAverageSupport S c, b.1 ∈ enl ω.first.1 1 ∧ (bcB S b.1).1 ∈ enl ω.first.1 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hΦ0 := ω.adm_cube hadm ω.first_mem
  have hq0 : (toDomainsDirichlet S hM hR hD).InD ω.first.1 := (ω.mem _ ω.first_mem).1
  obtain ⟨α, α₁, hα, hα₁, hαs, U0, B, hUB, hSW⟩ := qxt_first_small hfirst hΦ0
  have hcm : ∀ c, w c ≠ 0 → cm c ∈ enl ω.first.1 0 := fun c hc => by
    by_contra h
    exact hc (hvan c h)
  have hscale : ∀ c, w c ≠ 0 → c.scale ≤ (ω.first.1.1 : ℕ) + 1 := fun c hc =>
    layer_scale_cube hD hM3 hRM2 hq0 c (by norm_num) (hcm c hc)
  refine ⟨fun c hc => ?_, fun c hc b hb => ⟨?_, bcB_supp_enl hD hM3 hq0 c (hcm c hc) (hscale c hc) hb⟩⟩
  · refine (hC2 hα hα₁ (le_trans hαs.le hcE) hSW Φ.U hUB c (hscale c hc) fun x hx => ?_).1
    apply enl_mono ω.first.1 (by norm_num : 1 ≤ 9)
    apply enl_succ_of_dinf hM3 (hcm c hc)
    refine (layer_region_dinf c x hx).trans ?_
    have := hscale c hc
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by norm_num)
  · apply enl_succ_of_dinf hM3 (hcm c hc)
    have h1 : (Blocks.dinf b.1 (cm c) : ℝ) ≤ 2 * (S.L : ℝ) ^ c.scale := by exact_mod_cast support_dinf c hb
    have := hscale c hc
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by norm_num))

/-- **A term reads its input on `□̃_0^{r₀+4}`** at an admissible quadruple. -/
lemma delta_term_reads (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {G : GaugeGroup N} {cC2 KC2 : ℝ} (hC2 : C2Small G S cC2 KC2)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE : cE ≤ cC2)
    (ω : RWalk hD RW) (hfirst : ω.first.2 = 0 ∨ ω.first.2 = RX)
    (w : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ) (Φ : Quad S N)
    (hvan : ∀ c, cm c ∉ enl ω.first.1 0 → w c = 0)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) ω.X Φ)
    (A : Form1 N (SequenceAverages.N0 S)) :
    delta2w Φ.U w A = delta2w Φ.U w ((fieldKind1 (N := N) (S := S) β).rest (enl ω.first.1 (ω.first.2 + 4)) A) := by
  classical
  obtain ⟨h2, hs⟩ := delta_term_supp hD hM3 hRM2 hC2 hcE ω hfirst w Φ hvan hadm
  refine delta2w_congr hn Φ.U w h2 _ _ fun c hc b hb => ?_
  have hb1 := enl_mono ω.first.1 (by omega : 1 ≤ ω.first.2 + 4) (hs c hc b hb).1
  show A b.2 b.1 = if b.1 ∈ enl ω.first.1 (ω.first.2 + 4) then A b.2 b.1 else 0
  rw [if_pos hb1]

/-- **The block norm of a term vanishes off `□̃_0^{r₀+4}`** at an admissible quadruple. -/
lemma delta_term_vanishes (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {G : GaugeGroup N} {cC2 KC2 : ℝ} (hC2 : C2Small G S cC2 KC2)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE : cE ≤ cC2)
    (ω : RWalk hD RW) (hfirst : ω.first.2 = 0 ∨ ω.first.2 = RX)
    (w : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ) (Φ : Quad S N)
    (hvan : ∀ c, cm c ∉ enl ω.first.1 0 → w c = 0)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) ω.X Φ)
    (A : Form1 N (SequenceAverages.N0 S)) (y : Bp S) (hy : y.1 ∉ enl ω.first.1 (ω.first.2 + 4)) :
    (sourceKind1 (N := N) (S := S)).blk Φ.U (delta2w Φ.U w A) y = 0 := by
  obtain ⟨h2, hs⟩ := delta_term_supp hD hM3 hRM2 hC2 hcE ω hfirst w Φ hvan hadm
  have hzero : ∀ x ∈ blockOf y, ∀ i, delta2w Φ.U w A i x = 0 := by
    intro x hx i
    refine delta2w_entry_zero hn Φ.U w h2 A i x fun c hc hxc => hy ?_
    have hbc : (bcB S x).1 = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
    have := (hs c hc (x, i) hxc).2
    rw [hbc] at this
    exact enl_mono ω.first.1 (by omega) this
  refine le_antisymm ?_ ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg _ _ _)
  show sSup {t | ∃ x ∈ blockOf y, t = ‖fun i => (delta2w Φ.U w A) i x‖} ≤ 0
  refine Real.sSup_le ?_ le_rfl
  rintro t ⟨x, hx, rfl⟩
  have : (fun i => (delta2w Φ.U w A) i x) = 0 := funext fun i => hzero x hx i
  rw [this, norm_zero]

end WalkFamilies
end CoreLean

end
