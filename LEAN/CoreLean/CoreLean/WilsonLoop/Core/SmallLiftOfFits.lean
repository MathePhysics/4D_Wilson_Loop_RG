module

public import CoreLean.WilsonLoop.Core.CubesGrid
public import CoreLean.GridDG3
public import CoreLean.LAGridExtend

@[expose] public section

/-!
# The two notions of a small set of cubes

Core (`BALABAN_CORE.tex`), `def:regular-terms`(v), `def:other-terms`(i): "the image, under the projection onto the torus, of a set which lies in a cube of a side
of less than half the period". For a union of cubes the condition on the sites (`FitsHalfTorus`) gives the condition on the closed set (`SmallLift`). The converse
is `DomainSeq.fitsHalfTorus_of_smallLift`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField WalkFamilies GridMaps LatticePaths

/-- **A union of cubes which fits in half the torus has a lift in a cube of a side of less than half the period.** -/
theorem smallLift_of_fitsHalfTorus {S : SeqDom} {i : ℕ} (hi : i ≤ S.k) {W : Finset (scaleGrid S i).Idx}
    (h : FitsHalfTorus ((stepGrid S hi).unionSites W)) : SmallLift S (gset S i W) := by
  obtain ⟨x, d, hd, hW⟩ := h
  have ha : 0 < eta S.L S.k := eta_pos S.Lpos
  have hell : ellT S.L S.mT = (SequenceAverages.N0 S : ℝ) * eta S.L S.k := ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, S.L ^ (S.mM + i) = 2 * p + 1 := S.L_odd.pow
  have hside : gridSide S (S.L ^ S.mM) i = ((2 * p + 1 : ℕ) : ℝ) * eta S.L S.k := by
    rw [GridMaps.gridSide_eq_piSide, WalkFamilies.piSide_eq, hp]
  refine ⟨fun μ ↦ (((x μ).val : ℝ) - 1 / 2) * eta S.L S.k, ((d + 1 : ℕ) : ℝ) * eta S.L S.k, ?_, fun z hz ↦ ?_⟩
  · have h1 : (2 : ℝ) * ((d + 1 : ℕ) : ℝ) < SequenceAverages.N0 S := by exact_mod_cast hd
    rw [hell]
    have h2 := mul_lt_mul_of_pos_right h1 ha
    linarith only [h2]
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 hz
  -- the sites of the cube in the direction `μ`
  have hsite : ∀ (μ : Fin 4) (t : ℤ), |t| ≤ p → ((((c μ).val * S.L ^ (S.mM + i) : ℕ) : ZMod (SequenceAverages.N0 S)) + (t : ZMod _) - x μ).val ≤ d := by
    intro μ t ht
    have h1 := hW (ofs (refSite (N := SequenceAverages.N0 S) S.L S.mM i c) fun ν ↦ if ν = μ then t else 0) (CubeGrid.mem_unionSites.2 (by
      rw [(cubeOf_eq_iff_dinf S hi _ c).2 (by
        refine dinf_ofs_self_le _ fun ν ↦ ?_
        rw [hp, show (2 * p + 1 - 1) / 2 = p by omega]
        by_cases h : ν = μ
        · rw [ite_eq_left h]; exact ht
        · rw [ite_eq_right h, abs_zero]; exact Int.natCast_nonneg _)]
      exact hc)) μ
    have h2 : ofs (refSite (N := SequenceAverages.N0 S) S.L S.mM i c) (fun ν ↦ if ν = μ then t else 0) μ =
        (((c μ).val * S.L ^ (S.mM + i) : ℕ) : ZMod (SequenceAverages.N0 S)) + (t : ZMod _) := by
      show _ + (((if μ = μ then t else 0 : ℤ)) : ZMod (SequenceAverages.N0 S)) = _
      rw [ite_eq_left rfl]; rfl
    rw [Pi.sub_apply, h2] at h1
    exact h1
  have hμ : ∀ μ : Fin 4, ∃ w : ℝ, ((w : ℝ) : AddCircle (ellT S.L S.mT)) = z μ ∧ ((((x μ).val : ℝ) - 1 / 2) * eta S.L S.k ≤ w ∧
      w ≤ (((x μ).val : ℝ) - 1 / 2) * eta S.L S.k + ((d + 1 : ℕ) : ℝ) * eta S.L S.k) := by
    intro μ
    obtain ⟨u, hu⟩ : ∃ u, u = ((((c μ).val * S.L ^ (S.mM + i) : ℕ) : ZMod (SequenceAverages.N0 S)) + ((-(p : ℤ) : ℤ) : ZMod _) - x μ).val := ⟨_, rfl⟩
    -- the sites of the cube are `u, …, u + 2p`
    have hstep : ∀ t : ℕ, t ≤ 2 * p → u + t ≤ d := by
      intro t
      induction t with
      | zero => intro _; rw [hu]; exact hsite μ _ (by rw [abs_neg, Nat.abs_cast])
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hsite μ (-(p : ℤ) + ((t + 1 : ℕ) : ℤ)) (abs_le.2 ⟨by omega, by omega⟩)
        have h3 : ((((c μ).val * S.L ^ (S.mM + i) : ℕ) : ZMod (SequenceAverages.N0 S)) + ((-(p : ℤ) + ((t + 1 : ℕ) : ℤ) : ℤ) : ZMod _) - x μ) =
            ((u + (t + 1) : ℕ) : ZMod (SequenceAverages.N0 S)) := by
          rw [Nat.cast_add u (t + 1), show ((u : ℕ) : ZMod (SequenceAverages.N0 S)) = _ from (congrArg Nat.cast hu).trans (ZMod.natCast_zmod_val _)]
          push_cast; ring
        rw [h3, ZMod.val_natCast_of_lt (by omega)] at h2
        exact h2
    have h2p := hstep (2 * p) le_rfl
    -- the centre
    have hcen : (((((x μ).val + u + p : ℕ) : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) = gctr S i c μ := by
      have h1 : (((x μ).val + u + p : ℕ) : ZMod (SequenceAverages.N0 S)) = (((c μ).val * S.L ^ (S.mM + i) : ℕ) : ZMod (SequenceAverages.N0 S)) := by
        rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, hu, ZMod.natCast_zmod_val]
        push_cast; ring
      obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (((x μ).val + u + p : ℕ) : ℤ) (((c μ).val * S.L ^ (S.mM + i) : ℕ) : ℤ) (SequenceAverages.N0 S)).1
        (by rw [Int.cast_natCast, Int.cast_natCast]; exact h1)
      show _ = ((gridSide S (S.L ^ S.mM) i * ((c μ).val : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))
      refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-l, ?_⟩)
      have hl' : (((c μ).val * S.L ^ (S.mM + i) : ℕ) : ℝ) - (((x μ).val + u + p : ℕ) : ℝ) = (SequenceAverages.N0 S : ℝ) * l := by exact_mod_cast hl
      rw [hp, Nat.cast_mul] at hl'
      rw [zsmul_eq_mul, hell, hside]
      push_cast at hl' ⊢
      linear_combination eta S.L S.k * hl'
    obtain ⟨w, hw, hwn⟩ := exists_rep_norm (z μ - gctr S i c μ)
    have h1 : |w| ≤ gridSide S (S.L ^ S.mM) i / 2 := by
      rw [← hwn]
      exact (norm_le_pi_norm (z - gctr S i c) μ).trans (mem_cell.1 hzc)
    rw [hside] at h1
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    have h5 : ((u + 2 * p : ℕ) : ℝ) ≤ d := by exact_mod_cast h2p
    have h6 := mul_le_mul_of_nonneg_right h5 ha.le
    have h7 : 0 ≤ (u : ℝ) * eta S.L S.k := mul_nonneg (Nat.cast_nonneg _) ha.le
    refine ⟨((x μ).val + u + p : ℕ) * eta S.L S.k + w, ?_, ?_, ?_⟩
    · rw [AddCircle.coe_add, hcen, hw, add_sub_cancel]
    · push_cast at h3 ⊢; linarith only [h3, h7]
    · push_cast at h4 h6 ⊢; linarith only [h4, h6]
  choose w h1 h2 using hμ
  exact ⟨w, h2, funext h1⟩
end CoreLean.WilsonLoop

end
