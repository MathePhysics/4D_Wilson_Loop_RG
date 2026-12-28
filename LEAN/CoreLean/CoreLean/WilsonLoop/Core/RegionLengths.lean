module

public import CoreLean.WilsonLoop.Core.RegionNums

@[expose] public section

/-!
# The Lengths of a Region

The lengths in the bounds of the numbers `P(X)` of a region (`RegionNums`): the ranges of the walks, of the outer potentials, and of the subtracted terms, for `R_{n+1} ≥ 50` and a rate `c_R ≤ δ_I/256`
(`exists_regionLengths`); the torus is large enough for the levels and for the cubes of the grid (`eight_le_nn`, `gridSide_le_ellT`).
-/

open Set
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

/-- **The lengths of a region** with their conditions. -/
theorem exists_regionLengths {C : CubeSystem} {n RW mw : ℕ} {δI cR Crr : ℝ} (hL : 49 ≤ C.L) (hb : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (hR : 50 ≤ C.R (n + 1)) (hδ : 0 < δI) (hcR : cR ≤ δI / 256)
    (hCrr : Real.exp (δI / 16) ≤ Crr) :
    ∃ (Dd tt m q : ℕ) (rr : ℝ), (∀ T : SeqDom, T.L = C.L → T.mM = mw → rr + diamC T RW ≤ tt) ∧ 1 ≤ tt ∧ tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L) ∧ 2 * (m + 2) ≤ C.R (n + 1) ∧
      Dd + 1 ≤ C.M * C.R (n + 1) * C.L ∧ cR * C.R (n + 1) ≤ δI / 8 * Dd ∧ Real.exp (-(δI / 16 * rr)) ≤ Crr * Real.exp (-(cR * C.R (n + 1))) ∧
      q + 2 ≤ C.M * C.R (n + 1) * C.L ∧ q + 1 ≤ m * (C.M * C.L) ∧ Real.exp (-(δI / 16 * q)) ≤ Crr * Real.exp (-(cR * C.R (n + 1))) := by
  obtain ⟨R, hRd⟩ : ∃ R, R = C.R (n + 1) := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = C.M * C.L := ⟨_, rfl⟩
  have hM : 1 ≤ C.M := Nat.pow_pos C.L_pos
  have hP : 49 * C.M ≤ P := by rw [hPd, Nat.mul_comm 49]; exact Nat.mul_le_mul_left _ hL
  have hMRL : C.M * R * C.L = R * P := by rw [hPd]; ring
  rw [← hRd] at hR ⊢
  rw [hMRL, ← hPd]
  have hP49 : 49 ≤ P := by omega
  -- the decay of a length of at least `R/16 − 1`
  have key : ∀ x : ℝ, (R : ℝ) / 16 - 1 ≤ x → Real.exp (-(δI / 16 * x)) ≤ Crr * Real.exp (-(cR * R)) := fun x hx => by
    have h1 : cR * R ≤ δI / 256 * R := mul_le_mul_of_nonneg_right hcR (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ δI / 16)
    calc Real.exp (-(δI / 16 * x)) ≤ Real.exp (δI / 16 + -(cR * R)) := Real.exp_le_exp.2 (by linarith only [h1, h2])
      _ = Real.exp (δI / 16) * Real.exp (-(cR * R)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hCrr (Real.exp_pos _).le
  have hRP : R * 49 ≤ R * P := Nat.mul_le_mul_left _ hP49
  have e1 : R / 8 * 8 + 7 ≥ R := by omega
  have e2 : (R / 8 + 1) * P = R / 8 * P + P := by ring
  have hq1 : R / 2 - 2 ≤ (R / 2 - 2) * P := Nat.le_mul_of_pos_right _ (by omega)
  have hq2 : (R / 2 - 2) * P + P ≤ R * P := by
    calc (R / 2 - 2) * P + P = (R / 2 - 2 + 1) * P := by ring
      _ ≤ R * P := Nat.mul_le_mul_right _ (by omega)
  refine ⟨R * P - 1, (R / 8 + 1) * P - 1, R / 2 - 2, (R / 2 - 2) * P - 1, (((R / 8 + 1) * P - 1 : ℕ) : ℝ) - 8 * (RW + 10) * (C.L : ℝ) ^ (mw + 1), fun T hT hm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diamC, hT, hm]; linarith only []
  · rw [e2]; omega
  · rw [e2]; omega
  · omega
  · omega
  · have h1 : cR * R ≤ δI / 256 * R := mul_le_mul_of_nonneg_right hcR (Nat.cast_nonneg _)
    have h2 : (R : ℝ) ≤ ((R * P - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : R ≤ R * P - 1)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ δI / 8)
    have h4 : (0 : ℝ) ≤ δI * R := mul_nonneg hδ.le (Nat.cast_nonneg _)
    linarith only [h1, h3, h4]
  · refine key _ ?_
    have h1 : 8 * (RW + 10) * C.L ^ (mw + 1) ≤ 4 * C.M := by
      calc 8 * (RW + 10) * C.L ^ (mw + 1) ≤ 4 * (24 + 2 * RW) * C.L ^ (mw + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * ((24 + 2 * RW) * C.L ^ mw * C.L) := by ring
        _ ≤ 4 * C.M := Nat.mul_le_mul_left _ hb
    have h2 : 8 * (RW + 10) * C.L ^ (mw + 1) + R / 8 ≤ (R / 8 + 1) * P - 1 := by
      have h3 : R / 8 ≤ R / 8 * P := Nat.le_mul_of_pos_right _ (by omega)
      rw [e2]; omega
    have h3 : (8 * (RW + 10) * (C.L : ℝ) ^ (mw + 1) + ((R / 8 : ℕ) : ℝ)) ≤ (((R / 8 + 1) * P - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : (R : ℝ) ≤ ((R / 8 : ℕ) : ℝ) * 8 + 7 := by exact_mod_cast e1
    have h5 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    linarith only [h3, h4, h5]
  · omega
  · omega
  · refine key _ ?_
    have h1 : ((R / 2 - 2 : ℕ) : ℝ) ≤ (((R / 2 - 2) * P - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : R / 2 - 2 ≤ (R / 2 - 2) * P - 1 + 1)
    have h2 : (R : ℝ) ≤ ((R / 2 - 2 : ℕ) : ℝ) * 2 + 5 := by exact_mod_cast (by omega : R ≤ (R / 2 - 2) * 2 + 5)
    have h3 : (50 : ℝ) ≤ R := by exact_mod_cast hR
    linarith only [h1, h2, h3]

variable {S : SeqDom} {n : ℕ}

/-- **The torus has room for the levels.** -/
theorem eight_le_nn (hL : 49 ≤ S.L) (hn : n < S.k) (hmT : 1 ≤ S.mT) : 8 * hS S + 8 ≤ nn (hS S) S.mT S.k n := by
  have h1 : S.L = 2 * hS S + 1 := SequenceAverages.L_eq S
  have h2 : (2 * hS S + 1) ^ 2 ≤ (2 * hS S + 1) ^ (S.mT + (S.k - n)) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have h3 : 49 * (2 * hS S + 1) ≤ (2 * hS S + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  unfold nn
  omega

/-- **The torus has room for the cubes of the grid.** -/
theorem gridSide_le_ellT (hL : 49 ≤ S.L) (hn : n < S.k) (hw : 10 * S.L ^ S.mM < S.L ^ S.mT) : 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL49 : (49 : ℝ) ≤ S.L := by exact_mod_cast hL
  have h1 : sp S.L S.k n * S.L ≤ 1 := by
    have h2 : (S.L : ℝ) ^ (n + 1) ≤ (S.L : ℝ) ^ S.k := pow_le_pow_right₀ (by linarith only [hL49]) hn
    rw [sp, eta, mul_right_comm, ← pow_succ]
    exact (mul_inv_le_iff₀ (by positivity)).2 (by rw [one_mul]; exact h2)
  have h3 : (10 : ℝ) * (S.L : ℝ) ^ S.mM ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast hw.le
  have h4 : 0 ≤ sp S.L S.k n := by unfold sp eta; positivity
  have h5 : sp S.L S.k n * 49 ≤ 1 := (mul_le_mul_of_nonneg_left hL49 h4).trans h1
  have h6 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
  have h7 := mul_le_mul_of_nonneg_left (by linarith only [h5] : sp S.L S.k n ≤ 1 / 49) h6
  rw [gridSide, ellT, Nat.cast_pow]
  linarith only [h3, h6, h7]

end CoreLean.WilsonLoop

end
