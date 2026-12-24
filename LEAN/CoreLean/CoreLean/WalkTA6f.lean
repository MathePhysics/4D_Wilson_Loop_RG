module

public import CoreLean.WalkTA6a
public import CoreLean.WalkTA6e

@[expose] public section

/-! # The supports of the transposed walk terms

BALABAN_CORE.tex, l. 9826. The term `G'^T_ωD^*_{𝐔,μ}k` vanishes outside the support of the cutoff of the first cube of
the reversed walk, which lies well inside `□̃⁴`; so its block norm vanishes at the points outside `□̃⁴`
(`divKind_blk_eq_zero_of_far`). It depends on `k` within the distance `a₀` of the support of the cutoff of the last
cube, which also lies in `□̃⁴` (`cutoff_Dbw_rest`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The block norm of a source in divergence form is nonnegative. -/
lemma divKind_blk_nonnegT (β : ℝ) (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (y : Bp S) : 0 ≤ (divKind (N := N) (S := S) β).blk U s y := by
  have hS : ∀ {ι : Type} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine), 0 ≤ supSet F X := fun F X =>
    Real.sSup_nonneg (by rintro t ⟨x, -, rfl⟩; exact norm_nonneg _)
  have hH : ∀ {ι : Type} (F : ι → Fine → Mat), 0 ≤ localHolder U β F y := fun F =>
    Real.sSup_nonneg (by
      rintro t ⟨k, x, x', γ, -, -, -, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _) (norm_nonneg _))
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ :=
    inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  change 0 ≤ supSet s.2.2 (blockOf y : Set Fine) + (SequenceAverages.a0 S * aB S y)⁻¹ *
    (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
      localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
      supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y)
  have := hS s.2.2 (blockOf y : Set Fine)
  have := hS (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y)
  have := hH (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2)
  have := hS (fun _ : Unit => s.2.1) (blockTilde y)
  have := hH (fun _ : Unit => s.2.1)
  positivity

/-- **The cutoff of a cube vanishes on the cube `Δ̃(y)` of a point outside `□̃⁴`.** -/
lemma cutoff_far (hM3 : 3 ≤ S.mM) (r : Cube S hM hR) {y : Bp S} (hy : y.1 ∉ enl r 4) {x : Fine}
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) : hWDir S hM hR hD r x = 0 := by
  by_contra h0
  have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hd := near_of_close hM hR hqt hM3 (y' := y.1) (x2 := x) (x' := x)
    (by exact_mod_cast hx.le) (by rw [dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD h0) (p := y.1)
    (by rw [dinf_self'' S]; push_cast; positivity)
  apply hy
  show dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S r.1
  have := sM_pos (S := S) r.1
  push_cast
  linarith

/-- **The block norm of `(0, c·h_□v, 0)` vanishes at the points outside `□̃⁴`.** -/
lemma divKind_blk_eq_zero_of_far (hM3 : 3 ≤ S.mM) (β : ℝ) (U : Config N (SequenceAverages.N0 S))
    (r : Cube S hM hR) (c : ℂ) (v : Fine → Mat) {y : Bp S} (hy : y.1 ∉ enl r 4) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
      c • hCDir (N := N) S hM hR hD r v, (0 : Form1 N (SequenceAverages.N0 S))) y = 0 := by
  refine le_antisymm (divKind_psi_vanish U β y _ fun x hx => ?_) (divKind_blk_nonnegT β U _ y)
  change c • ((hWDir S hM hR hD r x : ℂ) • v x) = 0
  rw [cutoff_far hM3 r hy hx, Complex.ofReal_zero, zero_smul, smul_zero]

open Classical in
/-- **The cutoff of a cube times a backward difference reads the source on `□̃⁴` only.** -/
lemma cutoff_Dbw_rest (hM3 : 3 ≤ S.mM) (r : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4)
    (f : Fine → Mat) :
    hCDir (N := N) S hM hR hD r (Dd false U μ f) =
      hCDir (N := N) S hM hR hD r (Dd false U μ ((sourceKind (N := N) (S := S)).rest (enl r 4) f)) := by
  funext x
  change (hWDir S hM hR hD r x : ℂ) • Dd false U μ f x =
    (hWDir S hM hR hD r x : ℂ) • Dd false U μ ((sourceKind (N := N) (S := S)).rest (enl r 4) f) x
  by_cases h0 : hWDir S hM hR hD r x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hh := dir_cutoff_ne_zero hM hR hD h0
  have hin : ∀ p : Fine, Blocks.dinf p x ≤ 1 → p ∈ enl r 4 := by
    intro p hp
    have hpow : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc x := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hd := near_of_close hM hR hqt hM3 (y' := x) (x2 := x) (x' := x)
      (by rw [dinf_self'' S]; push_cast; positivity) (by rw [dinf_self'' S]; omega) hh (p := p)
      (by have : (Blocks.dinf p x : ℝ) ≤ 1 := by exact_mod_cast hp
          linarith)
    show dist (S.ef p) (cubeC hM hR (q := r)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S r.1
    have := sM_pos (S := S) r.1
    push_cast
    linarith
  have hx := hin x (by rw [dinf_self'' S]; omega)
  have hxs := hin (x + sh false μ) (dinf_sh_le false μ x)
  rw [Dd_congr_at false U μ (l' := (sourceKind (N := N) (S := S)).rest (enl r 4) f)
    (show f x = (sourceKind (N := N) (S := S)).rest (enl r 4) f x from (if_pos hx).symm)
    (show f (x + sh false μ) = (sourceKind (N := N) (S := S)).rest (enl r 4) f (x + sh false μ) from
      (if_pos hxs).symm)]

end CoreLean.WalkFamilies
