module

public import CoreLean.BlockWalksI
public import CoreLean.BWL2

@[expose] public section

/-! # Hypothesis (b) of `lem:parametrix-walks` for walks with the radii at most `2`

BALABAN_CORE.tex, l. 10341, with the radii `0` and `2` of the walks of `Y` (FINDINGS, 9 Dec 2026): a term whose walk is
not inside `□̃^{32L}` has the entries on a set of bonds with the first ends in `□̃⁰` at most
`e^{-8δM_w}b_ιa_c^pe^{-δd_ω/2}` (`long_dist_ge2`).
* `long_entry_le2`, `long_restr_entry_le2`. -/


open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A long term on `𝐁_□`**: `‖𝒦_ι[c, c']Z‖ ≤ e^{-8δM_w}b_ιa_c^pe^{-δd_ω(c₋, c'₋)/2}‖Z‖`. -/
lemma long_entry_le2 (hRM : S.L ≤ S.R * S.L ^ S.mM) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ} (hδ : 0 ≤ δ) {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (ι : I) (hι : ¬ (ω ι).X ⊆ enl q (32 * S.L))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) {c c' : LBond S} (hc : cm c ∈ enl q 0)
    (hc' : cm c' ∈ enl q 0) (Z : Mat) :
    ‖entry (K ι Φ) c c' Z‖ ≤ Real.exp (-(8 * δ * (S.L : ℝ) ^ S.mM)) * b ι * vectorBlockSpacing S (cm c) ^ p *
      Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
  have h1 := entry_le_of_family hRM hK ι Φ hΦ c c' Z
  have hlong := long_dist_ge2 (hD := hD) hsepR hq (ω ι) (hrad ι) hι hc hc'
  have hexp : Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) ≤
      Real.exp (-(8 * δ * (S.L : ℝ) ^ S.mM)) * Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 := mul_le_mul_of_nonneg_left hlong hδ
    linarith
  have hb : 0 ≤ b ι * vectorBlockSpacing S (cm c) ^ p :=
    mul_nonneg (hK.b_nonneg ι) (zpow_pos (vectorBlockSpacing_pos S _) p).le
  calc ‖entry (K ι Φ) c c' Z‖ ≤ b ι * vectorBlockSpacing S (cm c) ^ p *
        Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := h1
    _ ≤ b ι * vectorBlockSpacing S (cm c) ^ p * (Real.exp (-(8 * δ * (S.L : ℝ) ^ S.mM)) *
        Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c')))) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hb) (norm_nonneg Z)
    _ = _ := by ring

/-- The same for the term restricted to a set `T` of bonds with the first ends in `□̃⁰`. -/
lemma long_restr_entry_le2 (hRM : S.L ≤ S.R * S.L ^ S.mM) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ} (hδ : 0 ≤ δ) {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (T : Set (LBond S))
    (hT : ∀ c ∈ T, cm c ∈ enl q 0) (ι : I) (hι : ¬ (ω ι).X ⊆ enl q (32 * S.L))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) (c c' : LBond S) (Z : Mat) :
    ‖entry ((restrBonds T).comp ((K ι Φ).comp (restrBonds T))) c c' Z‖ ≤
      Real.exp (-(8 * δ * (S.L : ℝ) ^ S.mM)) * b ι * vectorBlockSpacing S (cm c) ^ p *
        Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
  rw [entry_restr]
  have h0 : 0 ≤ Real.exp (-(8 * δ * (S.L : ℝ) ^ S.mM)) * b ι * vectorBlockSpacing S (cm c) ^ p *
      Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
    have := hK.b_nonneg ι
    have := zpow_pos (vectorBlockSpacing_pos S (cm c)) p
    positivity
  split_ifs with hc hc'
  · exact long_entry_le2 hRM hsepR hδ hK hrad hq ι hι Φ hΦ (hT c hc) (hT c' hc') Z
  · rw [norm_zero]; exact h0
  · rw [norm_zero]; exact h0

end WalkFamilies
end CoreLean

end
