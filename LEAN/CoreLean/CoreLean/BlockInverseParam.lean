module

public import CoreLean.BlockInverseAux
public import CoreLean.WalkFamilySum

@[expose] public section

/-! # `lem:block-inverse-walks`(iii): hypothesis (b) of `lem:parametrix-walks` for the terms outside `I_□`

BALABAN_CORE.tex, l. 10341. For `□ ∈ 𝒟`, `S_□` a set of bonds with the first ends in `□̃⁰` and a term whose walk is not
inside `□̃^{32L}`:
* a term of a family with the radii `0` has the entries on `S_□` at most `e^{-11δM_w}b_ιa_c^pe^{-δd_ω/2}`, its distance
  being at least `22M_w` there (`long_dist_ge`; `long_entry_le`, `long_restr_entry_le`);
* a complement term `𝒵_{□'}` with `□̃'⁹ ⊄ □̃^{32L}` has the entries `0` on `S_□` (`zop_off`; `zop_restr_entry`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A long term on `𝐁_□`**: `‖𝒦_ι[c, c']Z‖ ≤ e^{-11δM_w}b_ιa_c^pe^{-δd_ω(c₋, c'₋)/2}‖Z‖`. -/
lemma long_entry_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ} (hδ : 0 ≤ δ) {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 = 0)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (ι : I) (hι : ¬ (ω ι).X ⊆ enl q (32 * S.L))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) {c c' : LBond S} (hc : cm c ∈ enl q 0)
    (hc' : cm c' ∈ enl q 0) (Z : Mat) :
    ‖entry (K ι Φ) c c' Z‖ ≤ Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) * b ι * vectorBlockSpacing S (cm c) ^ p *
      Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
  have h1 := entry_le_of_family hRM hK ι Φ hΦ c c' Z
  have hlong := long_dist_ge (hD := hD) hsepR hq (ω ι) (hrad ι) hι hc hc'
  have hexp : Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) ≤
      Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) * Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 := mul_le_mul_of_nonneg_left hlong hδ
    linarith
  have hb : 0 ≤ b ι * vectorBlockSpacing S (cm c) ^ p :=
    mul_nonneg (hK.b_nonneg ι) (zpow_pos (vectorBlockSpacing_pos S _) p).le
  calc ‖entry (K ι Φ) c c' Z‖ ≤ b ι * vectorBlockSpacing S (cm c) ^ p *
        Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := h1
    _ ≤ b ι * vectorBlockSpacing S (cm c) ^ p * (Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) *
        Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c')))) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hb) (norm_nonneg Z)
    _ = _ := by ring

/-- The same for the term restricted to a set `T` of bonds with the first ends in `□̃⁰`. -/
lemma long_restr_entry_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {p : ℤ} (hδ : 0 ≤ δ) {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 = 0)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (T : Set (LBond S))
    (hT : ∀ c ∈ T, cm c ∈ enl q 0) (ι : I) (hι : ¬ (ω ι).X ⊆ enl q (32 * S.L))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) (c c' : LBond S) (Z : Mat) :
    ‖entry ((restrBonds T).comp ((K ι Φ).comp (restrBonds T))) c c' Z‖ ≤
      Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) * b ι * vectorBlockSpacing S (cm c) ^ p *
        Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
  rw [entry_restr]
  have h0 : 0 ≤ Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) * b ι * vectorBlockSpacing S (cm c) ^ p *
      Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
    have := hK.b_nonneg ι
    have := zpow_pos (vectorBlockSpacing_pos S (cm c)) p
    positivity
  split_ifs with hc hc'
  · exact long_entry_le hRM hsepR hδ hK hrad hq ι hι Φ hΦ (hT c hc) (hT c' hc') Z
  · rw [norm_zero]; exact h0
  · rw [norm_zero]; exact h0

variable (hG : G.LieInput)

/-- **A complement term outside `I_□` has the entries `0` on a set of bonds with the first ends in `□̃⁰`.** -/
lemma zop_restr_entry (m : ℝ) (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q q' : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hq' : (toDomainsDirichlet S hM hR hD).InD q')
    (hout : ¬ enl q' 9 ⊆ enl q (32 * S.L)) (T : Set (LBond S)) (hT : ∀ c ∈ T, cm c ∈ enl q 0) (c c' : LBond S)
    (Z : Mat) : entry ((restrBonds T).comp ((zop hG m hD q').comp (restrBonds T))) c c' Z = 0 := by
  rw [entry_restr]
  split_ifs with hc hc'
  · exact zop_off hG m hsepR hq hq' hout (hT c hc) _
  · rfl
  · rfl

end WalkFamilies
end CoreLean

end
