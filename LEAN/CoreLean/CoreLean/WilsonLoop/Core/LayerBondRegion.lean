module

public import CoreLean.LocalUnitsCubeGeom
public import CoreLean.P3B13a
public import CoreLean.WilsonLoop.Core.CutSourceRegion
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.StepArgMove

/-!
# The sites near a bond of a layer

At the sites within twice the length of a bond of a layer the spacing of the sequence is at least `L⁻¹` times the
length of the bond, and their weighted distance from the bond is bounded.  The sites of the two blocks of the bond
lie in every wide domain which contains both ends of the bond.

## Main statements

* `CoreLean.WilsonLoop.LBond.ac_le_mul_spacing`, `CoreLean.WilsonLoop.LBond.dF_initialFine_le`.
* `CoreLean.WilsonLoop.LBond.mem_of_mem_blockN`.

## References

* Core `def:sequence`, `lem:collar-geometry`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.LBond

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge RetainedUnit
  RetainedInteriorStraddling BlockFormDirichlet BlockFormDirichlet.LayerBump WalkLocal SFBounds

variable {T : SeqDom} {c : LBond T} {z : Site (SequenceAverages.N0 T)}

/-- One end of a bond of a layer `j` lies in `Ω_j`, at a distance of at most `a_j` from the first end. -/
theorem exists_end (c : LBond T) : ∃ y ∈ T.Ω c.scale, dist c.val.2.1 y ≤ sp T.L T.k c.scale := by
  rcases c.property.2.2.1 with h | h
  · exact ⟨c.val.2.1, h, by rw [dist_self]; exact (Lattices.sp_pos T.Lpos _).le⟩
  · refine ⟨T.bend c.scale c.val.2.1 c.val.2.2, ?_, T.dist_bend _ _ _⟩
    rw [SFBounds.bend_eq_step]; exact h

/-- **The spacing near a bond of a layer** is at least `L⁻¹` times the length of the bond. -/
theorem ac_le_mul_spacing (hRM : 4 * T.L ≤ T.R * T.L ^ T.mM)
    (hz : dist (T.ef z) c.val.2.1 ≤ 2 * sp T.L T.k c.scale) :
    c.ac ≤ T.L * vectorBlockSpacing T z := by
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hv := vectorBlockSpacing_pos T z
  change sp T.L T.k c.scale ≤ _
  rcases Nat.eq_zero_or_pos c.scale with h0 | h0
  · have h₁ : sp T.L T.k c.scale ≤ vectorBlockSpacing T z :=
      sp_le_vectorBlockSpacing (T := T) (by rw [h0, T.Ω_zero]; trivial)
    exact h₁.trans (le_mul_of_one_le_left hv.le hL)
  · obtain ⟨d, hd⟩ : ∃ d, c.scale = d + 1 := ⟨c.scale - 1, by omega⟩
    have hck : c.scale ≤ T.k := c.property.1
    obtain ⟨y, hy, hcy⟩ := exists_end c
    have hmem : T.ef z ∈ T.Ω d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · rw [hd0, T.Ω_zero]; trivial
      · by_contra hns
        rw [hd] at hy hz hcy
        have h₁ := T.sep d hd0 (by omega) ⟨_, hns⟩ ⟨_, hy⟩
        have h₂ := setDist_le (show T.ef z ∈ (T.Ω d)ᶜ from hns) hy
        have h₃ := dist_triangle (T.ef z) c.val.2.1 y
        have h₄ : sp T.L T.k (d + 1) = T.L * sp T.L T.k d := SeqDom.sp_succ (L := T.L) (k := T.k) d
        have h₅ : 4 * (T.L : ℝ) * sp T.L T.k d ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hRM) (Lattices.sp_pos T.Lpos d).le
        have h₆ := Lattices.sp_pos (k := T.k) T.Lpos (d + 1)
        linarith only [h₁, h₂, h₃, h₄, h₅, h₆, hz, hcy]
    rw [hd, SeqDom.sp_succ (L := T.L) (k := T.k) d]
    exact mul_le_mul_of_nonneg_left (sp_le_vectorBlockSpacing (T := T) hmem) (zero_le_one.trans hL)

/-- **The weighted distance near a bond of a layer** is at most `8L²`. -/
theorem dF_initialFine_le (hRM : 4 * T.L ≤ T.R * T.L ^ T.mM) (hRM₂ : 3 * T.L ^ 2 ≤ T.R * T.L ^ T.mM)
    (hz : dist (T.ef z) c.val.2.1 ≤ 2 * sp T.L T.k c.scale) :
    T.dF (initialFine T c) z ≤ 8 * (T.L : ℝ) ^ 2 := by
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hLp : (0 : ℝ) < T.L := zero_lt_one.trans_le hL
  have ha := a0_pos T
  obtain ⟨p, hp⟩ : ∃ p : Site (SequenceAverages.N0 T), p = initialFine T c := ⟨_, rfl⟩
  have hep : T.ef p = c.val.2.1 := by rw [hp]; exact ef_initialFine T c
  have hac : ∀ j, sp T.L T.k j = (T.L : ℝ) ^ j * a0 T := fun j ↦ rfl
  have h₁ : (Blocks.dinf p z : ℝ) ≤ 2 * (T.L : ℝ) ^ c.scale := by
    have h₂ := WalkFamilies.dist_ef_le_dinf (S := T) p z
    rw [hep, dist_comm] at h₂
    rw [h₂, hac] at hz
    refine le_of_mul_le_mul_right ?_ ha
    exact hz.trans_eq (by ring)
  have h₂ : (T.L : ℝ) ^ c.scale ≤ T.L * (T.L : ℝ) ^ T.toDomSeq.sc p := by
    have h₃ := ac_le_mul_spacing (c := c) (z := p) hRM (by
      rw [hep, dist_self]; exact mul_nonneg zero_le_two (Lattices.sp_pos T.Lpos _).le)
    refine le_of_mul_le_mul_right ?_ ha
    have h₄ : c.ac = (T.L : ℝ) ^ c.scale * a0 T := rfl
    rw [← h₄]
    exact h₃.trans_eq (by unfold vectorBlockSpacing; ring)
  have hpow : (0 : ℝ) < (T.L : ℝ) ^ T.toDomSeq.sc p := by positivity
  rw [← hp]
  refine (T.dF_le_near (c := 3 * (T.L : ℝ)) ?_ p z ?_).trans ?_
  · have h₃ : 3 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
    exact (by ring : 3 * (T.L : ℝ) * T.L = 3 * (T.L : ℝ) ^ 2).trans_le h₃
  · have h₃ : (0 : ℝ) < T.L * (T.L : ℝ) ^ T.toDomSeq.sc p := by positivity
    linarith only [h₁, h₂, h₃]
  · have hd : (Blocks.d1 p z : ℝ) ≤ 4 * (Blocks.dinf p z : ℝ) := by
      exact_mod_cast SeqDom.d1_le_four_dinf (S := T) p z
    have h₃ : (T.L : ℝ) ^ T.toDomSeq.sc p ≤ T.L * (T.L : ℝ) ^ (T.toDomSeq.sc p - 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hL (by omega)
    rw [div_le_iff₀ (by positivity)]
    have h₄ := mul_le_mul_of_nonneg_left h₃ hLp.le
    linarith only [hd, h₁, h₂, h₄]

/-- **The sites of the two blocks of a bond of a layer** lie in a wide domain which contains the ends of the
bond, and within `3/2` times the length of the bond of its first end. -/
theorem mem_of_mem_blockN {Ω : Set (Tor (ellT T.L T.mT))} (hΩ : T.IsWide Ω)
    (hRM : 4 * T.L ≤ T.R * T.L ^ T.mM) (hc : c ∈ retainedLayerBonds T Ω)
    (hz : z ∈ blockN T c.scale (crd T c.scale c.val.2.1) ∨
      z ∈ blockN T c.scale (crd T c.scale c.val.2.1 + unit _ c.val.2.2)) :
    T.ef z ∈ Ω ∧ dist (T.ef z) c.val.2.1 ≤ 2 * sp T.L T.k c.scale := by
  have hck : c.scale ≤ T.k := c.property.1
  have hs := Lattices.sp_pos (k := T.k) T.Lpos c.scale
  have hlev : levelPoint T c.scale (crd T c.scale c.val.2.1) = c.val.2.1 :=
    levelPoint_crd T hck c.property.2.1
  have hlev' : levelPoint T c.scale (crd T c.scale c.val.2.1 + unit _ c.val.2.2) =
      T.bend c.scale c.val.2.1 c.val.2.2 := by
    rw [levelPoint_step T hck, hlev, SFBounds.bend_eq_step]
  have hbend := T.dist_bend c.scale c.val.2.1 c.val.2.2
  -- an end of the bond within half its length
  obtain ⟨y, hyΩ, hzy, hyc, q, hq⟩ : ∃ y ∈ Ω, dist (T.ef z) y ≤ sp T.L T.k c.scale / 2 ∧
      dist y c.val.2.1 ≤ sp T.L T.k c.scale ∧ ∃ q, T.ef q = y := by
    rcases hz with h | h
    · refine ⟨c.val.2.1, hc.1, ?_, by rw [dist_self]; exact hs.le, initialFine T c, ef_initialFine T c⟩
      have h₁ : dist (T.ef z) (levelPoint T c.scale (crd T c.scale c.val.2.1)) ≤ _ := h
      rwa [hlev] at h₁
    · refine ⟨T.bend c.scale c.val.2.1 c.val.2.2, hc.2, ?_, by rw [dist_comm]; exact hbend,
        ynext T c.scale (initialFine T c) c.val.2.2, by
          rw [ef_ynext, ef_initialFine]; simp only [SeqDom.bend, SeqDom.shj]⟩
      have h₁ : dist (T.ef z) (levelPoint T c.scale
        (crd T c.scale c.val.2.1 + unit _ c.val.2.2)) ≤ _ := h
      rwa [hlev'] at h₁
  have htri := dist_triangle (T.ef z) y c.val.2.1
  refine ⟨?_, by linarith only [htri, hzy, hyc, hs]⟩
  rcases Nat.eq_zero_or_pos c.scale with h0 | h0
  · -- a bond of the layer `0`: the site is an end
    have h₁ : (Blocks.dinf z q : ℝ) ≤ 1 / 2 := by
      have h₂ := WalkFamilies.dist_ef_le_dinf (S := T) z q
      rw [hq] at h₂
      rw [h₂, h0] at hzy
      have h₃ : sp T.L T.k 0 = eta T.L T.k := by simp only [Lattices.sp, pow_zero, one_mul]
      rw [h₃] at hzy
      refine le_of_mul_le_mul_right ?_ (eta_pos (k := T.k) T.Lpos)
      exact hzy.trans_eq (by ring)
    have h₂ : Blocks.dinf z q = 0 := by
      have h₃ : Blocks.dinf z q < 1 := by
        have h₄ : (Blocks.dinf z q : ℝ) < 1 := by linarith only [h₁]
        exact_mod_cast h₄
      omega
    rw [GridMaps.eq_of_dinf_eq_zero h₂, hq]; exact hyΩ
  · obtain ⟨y₁, hy₁, hcy₁⟩ := exists_end c
    have h₁ := dist_triangle (T.ef z) c.val.2.1 y₁
    have h₂ : dist (T.ef z) y₁ ≤ 5 / 2 * sp T.L T.k c.scale := by linarith only [h₁, htri, hzy, hyc, hcy₁]
    rcases hΩ with h₃ | h₃
    · rw [h₃]; exact Set.mem_univ _
    obtain ⟨d, hd⟩ : ∃ d, c.scale = d + 1 := ⟨c.scale - 1, by omega⟩
    have hs₁ := Lattices.sp_pos (k := T.k) T.Lpos 1
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · have h₄ : c.scale = 1 := by omega
      rw [h₄] at h₂ hy₁
      exact h₃ _ ⟨y₁, hy₁, by linarith only [h₂, hs₁]⟩
    · rw [hd] at h₂ hy₁
      refine h₃ _ ⟨T.ef z, T.mem_Ω_one_of_dist hd0 (by omega) hy₁ (h₂.trans ?_), by
        rw [dist_self]; positivity⟩
      have h₄ : 4 * (T.L : ℝ) * sp T.L T.k d ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRM) (Lattices.sp_pos T.Lpos d).le
      have h₅ : (0 : ℝ) ≤ T.L * sp T.L T.k d :=
        mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos T.Lpos d).le
      rw [SeqDom.sp_succ (L := T.L) (k := T.k) d]
      linarith only [h₄, h₅]

end CoreLean.WilsonLoop.LBond
