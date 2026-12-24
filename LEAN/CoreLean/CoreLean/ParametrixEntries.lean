module

public import CoreLean.DataKindBlockNorm

@[expose] public section

/-! # `lem:parametrix-walks`, (P2): from the entries to the block norms of the data

BALABAN_CORE.tex, l. 9872: "the block norm of data at a point is the largest norm at the bonds which begin there, so
that passing from the entries to the block norms costs a factor" — `8` for the bonds of the layers here
(`fiber_card_le`, FINDINGS F564). If the entries of an operator on the data satisfy
`‖𝒦[c, c']Z‖ ≤ b a_{c₋}^p e^{-δd(c₋, c'₋)}‖Z‖` and vanish unless `c'₋ ∈ X'`, then
`[𝒦f]_y ≤ 8b a_y^p Σ_{y' ∈ X'}e^{-δd(y, y')}[f]_{y'}` (`blk_le_of_entries`); if they vanish unless `c₋ ∈ X`, then
`[𝒦f]_y = 0` for `y ∉ X` (`blk_eq_zero_of_entries`); an operator which reads its input on `X` has entries vanishing
unless `c'₋ ∈ X` (`entry_eq_zero_of_reads`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

lemma L_le_RM (hR : 12 * S.L ≤ S.R) : S.L ≤ S.R * S.L ^ S.mM := by
  have h1 : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
  calc S.L ≤ 12 * S.L := by omega
    _ ≤ S.R := hR
    _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_right _ h1

open Classical in
/-- **At most eight bonds of the layers have a given first end**: the scale of such a bond is that of its first end or
the next (`retained_background_start`), and the bond is determined by its scale, its first end, and its direction. -/
lemma fiber_card_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (y : Bp S) :
    (Finset.univ.filter fun c : LBond S => layerInitialCenter c = y).card ≤ 8 := by
  have hinj : Set.InjOn (fun c : LBond S => (decide (c.scale = S.toDomSeq.sc y.1), c.1.2.2))
      ((Finset.univ.filter fun c : LBond S => layerInitialCenter c = y : Finset _) : Set (LBond S)) := by
    intro c hc c' hc' h
    have hc1 : initialFine S c = y.1 := by
      rw [← layerInitialCenter_val S hRM c, (Finset.mem_filter.mp hc).2]
    have hc1' : initialFine S c' = y.1 := by
      rw [← layerInitialCenter_val S hRM c', (Finset.mem_filter.mp hc').2]
    have hs := (RetainedVariational.retained_background_start S hRM c).2
    have hs' := (RetainedVariational.retained_background_start S hRM c').2
    rw [hc1] at hs
    rw [hc1'] at hs'
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    have hscale : c.scale = c'.scale := by
      rcases hs with h1 | h1
      · rw [h1, h.1.mp h1]
      · rcases hs' with h2 | h2
        · exact absurd (h.1.mpr h2) (by omega)
        · omega
    have hpt : c.1.2.1 = c'.1.2.1 := by
      rw [← ef_initialFine S c, ← ef_initialFine S c', hc1, hc1']
    exact Subtype.ext (Prod.ext hscale (Prod.ext hpt h.2))
  calc _ ≤ (Finset.univ : Finset (Bool × Fin 4)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 8 := by simp

open Classical in
/-- The entries of an operator which reads its input on `X` vanish at the bonds `c'` with `c'₋ ∉ X`. -/
lemma entry_eq_zero_of_reads (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (X : Set Fine)
    (hK : ∀ f, K f = K ((dataKind (N := N) S).rest X f)) (c c' : LBond S) (hc' : initialFine S c' ∉ X) (Z : Mat) :
    entry K c c' Z = 0 := by
  unfold entry
  rw [hK]
  have h0 : (dataKind (N := N) S).rest X (Pi.single c' Z) = 0 := by
    funext c''
    simp only [dataKind, Pi.zero_apply]
    split_ifs with h
    · by_cases hc : c'' = c'
      · subst hc
        exact absurd h hc'
      · simp [Pi.single_apply, hc]
    · rfl
  rw [h0, map_zero, Pi.zero_apply]

/-- If the entries vanish at the bonds `c` with `c₋ ∉ X`, the block norms of the output vanish off `X`. -/
lemma blk_eq_zero_of_entries (hRM : S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S))
    (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (X : Set Fine)
    (hout : ∀ c c' Z, initialFine S c ∉ X → entry K c c' Z = 0) (f : LBond S → Mat) (y : Bp S) (hy : y.1 ∉ X) :
    (dataKind (N := N) S).blk U (K f) y = 0 := by
  refine le_antisymm (dataKind_blk_le S U _ y (fun c hc => ?_) le_rfl) (dataKind_blk_nonneg S U _ y)
  have hcX : initialFine S c ∉ X := by
    rw [← layerInitialCenter_val S hRM c, hc]
    exact hy
  rw [apply_eq_sum_entry, Finset.sum_eq_zero fun c' _ => hout c c' _ hcX, norm_zero]

open Classical in
/-- **The block bound of the output from the entries** (factor `8`, `fiber_card_le`). -/
lemma blk_le_of_entries (hRM : S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S))
    (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (X' : Set Fine) (dω : Fine → Fine → ℝ) {b δ : ℝ} {p : ℤ}
    (hb : 0 ≤ b) (hin : ∀ c c' Z, initialFine S c' ∉ X' → entry K c c' Z = 0)
    (hent : ∀ c c' Z, ‖entry K c c' Z‖ ≤ b * vectorBlockSpacing S (initialFine S c) ^ p *
      Real.exp (-(δ * dω (initialFine S c) (initialFine S c'))) * ‖Z‖)
    (f : LBond S → Mat) (y : Bp S) :
    (dataKind (N := N) S).blk U (K f) y ≤ (8 * b) * vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X'),
        Real.exp (-(δ * dω y.1 y'.1)) * (dataKind (N := N) S).blk U f y' := by
  have ha : 0 ≤ vectorBlockSpacing S y.1 ^ p := zpow_nonneg (vectorBlockSpacing_pos S y.1).le p
  obtain ⟨g, hg⟩ : ∃ g : Bp S → ℝ, g = fun y' => if y'.1 ∈ X' then
      b * vectorBlockSpacing S y.1 ^ p * Real.exp (-(δ * dω y.1 y'.1)) * (dataKind (N := N) S).blk U f y' else 0 :=
    ⟨_, rfl⟩
  have hg0 : ∀ y', 0 ≤ g y' := fun y' => by
    rw [hg]
    dsimp only
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hb ha) (Real.exp_pos _).le) (dataKind_blk_nonneg S U f y')
    · exact le_rfl
  have hR0 : 0 ≤ (8 * b) * vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ X'),
        Real.exp (-(δ * dω y.1 y'.1)) * (dataKind (N := N) S).blk U f y' :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) ha)
      (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (dataKind_blk_nonneg S U f y'))
  refine dataKind_blk_le S U _ y (fun c hc => ?_) hR0
  have hcy : initialFine S c = y.1 := by rw [← layerInitialCenter_val S hRM c, hc]
  have hterm : ∀ c', ‖entry K c c' (f c')‖ ≤ g (layerInitialCenter c') := by
    intro c'
    have hc'y : initialFine S c' = (layerInitialCenter c').1 := (layerInitialCenter_val S hRM c').symm
    by_cases hX : initialFine S c' ∈ X'
    · have hX' : (layerInitialCenter c').1 ∈ X' := by rw [← hc'y]; exact hX
      rw [hg]
      simp only [if_pos hX']
      refine (hent c c' (f c')).trans ?_
      rw [hcy, hc'y]
      exact mul_le_mul_of_nonneg_left (le_dataKind_blk S U f rfl)
        (mul_nonneg (mul_nonneg hb ha) (Real.exp_pos _).le)
    · rw [hin c c' _ hX, norm_zero]
      exact hg0 _
  rw [apply_eq_sum_entry]
  calc ‖∑ c', entry K c c' (f c')‖ ≤ ∑ c', ‖entry K c c' (f c')‖ := norm_sum_le _ _
    _ ≤ ∑ c', g (layerInitialCenter c') := Finset.sum_le_sum fun c' _ => hterm c'
    _ = ∑ y', ((Finset.univ.filter fun c' : LBond S => layerInitialCenter c' = y').card : ℝ) * g y' := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := layerInitialCenter) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_congr rfl fun c' hc' => by rw [(Finset.mem_filter.mp hc').2], Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ ∑ y', 8 * g y' := Finset.sum_le_sum fun y' _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card_le hRM y') (hg0 y')
    _ = _ := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [hg]
        dsimp only
        split_ifs <;> ring

end WalkFamilies
end CoreLean

end
