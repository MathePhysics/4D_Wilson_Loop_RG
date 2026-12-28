module

public import CoreLean.LocalUnitsEnvelopes
public import CoreLean.KindsBlockNorm
public import CoreLean.SupW2
public import CoreLean.GWG2
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The block norms of sources in divergence form

`ObjKind.IsBlockNorm` for `divKind β` (`def:divergence-kinds`(iv)): the block norm
`‖p'‖_{∞,Δ(y)} + a_j^{-1}(‖K'‖_{∞,Δ̃(y)} + [K']_{β;y} + ‖ψ'‖_{∞,Δ̃(y)} + [ψ']_{β;y})` is nonnegative and homogeneous,
and `‖𝔰‖ ≤ CΣ_y[𝔰]_y` with `C = 1 + Σ_y a₀a_y`: every site lies in the block `Δ(y)` of its block point, and
`Δ(y) ⊂ Δ̃(y)` (`dinf_lt_of_blk`). This is the hypothesis on the kind of the inputs in `lem:walk-expansion-product`(i)
for the products of `lem:divergence-walks`.
* `supSet_smul`, `localHolder_smul`, `blockOf_sub_tilde`, `divKind_isBlockNorm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

omit [NeZero N] in
lemma supSet_smul {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine) (c : ℂ) :
    supSet (c • F) X = ‖c‖ * supSet F X := by
  unfold supSet
  exact sSup_scale (fun x => x ∈ X) (fun x => ‖fun i => F i x‖) (fun x => ‖fun i => (c • F) i x‖) ‖c‖
    (norm_nonneg c) fun x => by
      rw [show (fun i => (c • F) i x) = c • fun i => F i x from rfl, norm_smul]

omit [NeZero N] in
lemma localHolder_smul {ι : Type*} (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (F : ι → Fine → Mat)
    (y : WalkLocal.Bp S) (c : ℂ) : localHolder U β (c • F) y = ‖c‖ * localHolder U β F y := by
  unfold localHolder
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg c)]
  congr 1
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩
    refine ⟨_, ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩, ?_⟩
    show _ = _ * ‖Ad (U.hol γ) (c • F j x') - c • F j x‖
    rw [Ad_smul, ← smul_sub, norm_smul]
    ring
  · rintro ⟨_, ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩, rfl⟩
    refine ⟨j, x, x', γ, h1, h2, h3, h4, ?_⟩
    show _ = _ * ‖Ad (U.hol γ) (c • F j x') - c • F j x‖
    rw [Ad_smul, ← smul_sub, norm_smul]
    ring

omit [NeZero N] in
/-- `Δ(y) ⊂ Δ̃(y)`. -/
lemma blockOf_sub_tilde (y : WalkLocal.Bp S) {x : Fine} (hx : x ∈ (blockOf y : Set Fine)) : x ∈ blockTilde y := by
  have h := SFBounds.dinf_lt_of_blk S hx
  show Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
  exact_mod_cast h

/-- **The block norms of sources in divergence form.** -/
theorem divKind_isBlockNorm (β : ℝ) : (divKind (N := N) (S := S) β).IsBlockNorm := by
  have hsp : ∀ y : Bp S, 0 < a0 S * aB S y := fun y => mul_pos (a0_pos S) (aB_pos S y)
  have hnn : ∀ U (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) y, 0 ≤ (divKind (N := N) (S := S) β).blk U s y := fun U s y =>
    add_nonneg (supSet_nonneg' _ _) (mul_nonneg (inv_nonneg.mpr (hsp y).le)
      (add_nonneg (add_nonneg (add_nonneg (supSet_nonneg' _ _) (localHolder_nonneg _ _ _ _)) (supSet_nonneg' _ _))
        (localHolder_nonneg _ _ _ _)))
  refine ⟨hnn, fun U c s y => ?_, fun U => ⟨1 + ∑ y : Bp S, a0 S * aB S y, fun s => ?_⟩⟩
  · show supSet (c • s.2.2) _ + _ * (supSet (c • fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) _ +
        localHolder U β (c • fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (c • fun _ : Unit => s.2.1) _ + localHolder U β (c • fun _ : Unit => s.2.1) y) =
      ‖c‖ * (supSet s.2.2 _ + _ * (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) _ +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (fun _ : Unit => s.2.1) _ + localHolder U β (fun _ : Unit => s.2.1) y))
    rw [supSet_smul, supSet_smul, supSet_smul, localHolder_smul, localHolder_smul]
    ring
  · set M : ℝ := 1 + ∑ y : Bp S, a0 S * aB S y with hM
    have hsum0 : 0 ≤ ∑ y : Bp S, (divKind (N := N) (S := S) β).blk U s y :=
      Finset.sum_nonneg fun y _ => hnn U s y
    have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => (hsp y).le)
    have hMy : ∀ y : Bp S, a0 S * aB S y ≤ M := fun y =>
      (Finset.single_le_sum (fun z _ => (hsp z).le) (Finset.mem_univ y)).trans (le_add_of_nonneg_left zero_le_one)
    have hblk_le : ∀ y, (divKind (N := N) (S := S) β).blk U s y ≤ ∑ y, (divKind (N := N) (S := S) β).blk U s y :=
      fun y => Finset.single_le_sum (fun y _ => hnn U s y) (Finset.mem_univ y)
    -- the three components at a site, through the block of its block point
    have hp : ∀ μ x, ‖s.2.2 μ x‖ ≤ M * ∑ y, (divKind (N := N) (S := S) β).blk U s y := fun μ x => by
      have h1 := (norm_le_pi_norm (fun i => s.2.2 i x) μ).trans (norm_le_supSet s.2.2 (mem_blockOf_bcB (S := S) x))
      have h2 : supSet s.2.2 (blockOf (bcB S x) : Set Fine) ≤ (divKind (N := N) (S := S) β).blk U s (bcB S x) :=
        le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (hsp _).le)
          (add_nonneg (add_nonneg (add_nonneg (supSet_nonneg' _ _) (localHolder_nonneg _ _ _ _))
            (supSet_nonneg' _ _)) (localHolder_nonneg _ _ _ _)))
      calc ‖s.2.2 μ x‖ ≤ 1 * ∑ y, (divKind (N := N) (S := S) β).blk U s y := by
            rw [one_mul]; exact h1.trans (h2.trans (hblk_le _))
        _ ≤ M * ∑ y, (divKind (N := N) (S := S) β).blk U s y := mul_le_mul_of_nonneg_right hM1 hsum0
    have hrest : ∀ y : Bp S, (a0 S * aB S y)⁻¹ * (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y + supSet (fun _ : Unit => s.2.1) (blockTilde y) +
        localHolder U β (fun _ : Unit => s.2.1) y) ≤ (divKind (N := N) (S := S) β).blk U s y := fun y =>
      le_add_of_nonneg_left (supSet_nonneg' _ _)
    have hK : ∀ μ ν x, ‖s.1 μ ν x‖ ≤ M * ∑ y, (divKind (N := N) (S := S) β).blk U s y := fun μ ν x => by
      set y := bcB S x
      have h1 := (norm_le_pi_norm (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2 x) (μ, ν)).trans
        (norm_le_supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockOf_sub_tilde y (mem_blockOf_bcB (S := S) x)))
      have h2 : supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) ≤
          (a0 S * aB S y) * (divKind (N := N) (S := S) β).blk U s y := by
        rw [← inv_mul_le_iff₀ (hsp y)]
        refine le_trans ?_ (hrest y)
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hsp y).le)
        linarith [localHolder_nonneg U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y,
          supSet_nonneg' (fun _ : Unit => s.2.1) (blockTilde y), localHolder_nonneg U β (fun _ : Unit => s.2.1) y]
      exact h1.trans (h2.trans (mul_le_mul (hMy y) (hblk_le y) (hnn U s y) (by linarith)))
    have hψ : ∀ x, ‖s.2.1 x‖ ≤ M * ∑ y, (divKind (N := N) (S := S) β).blk U s y := fun x => by
      set y := bcB S x
      have h1 := (norm_le_pi_norm (fun _ : Unit => s.2.1 x) ()).trans
        (norm_le_supSet (fun _ : Unit => s.2.1) (blockOf_sub_tilde y (mem_blockOf_bcB (S := S) x)))
      have h2 : supSet (fun _ : Unit => s.2.1) (blockTilde y) ≤
          (a0 S * aB S y) * (divKind (N := N) (S := S) β).blk U s y := by
        rw [← inv_mul_le_iff₀ (hsp y)]
        refine le_trans ?_ (hrest y)
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hsp y).le)
        linarith [localHolder_nonneg U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y,
          supSet_nonneg' (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y),
          localHolder_nonneg U β (fun _ : Unit => s.2.1) y]
      exact h1.trans (h2.trans (mul_le_mul (hMy y) (hblk_le y) (hnn U s y) (by linarith)))
    have hR0 : 0 ≤ M * ∑ y, (divKind (N := N) (S := S) β).blk U s y := mul_nonneg (by linarith) hsum0
    refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
    · exact (pi_norm_le_iff_of_nonneg hR0).mpr fun μ => (pi_norm_le_iff_of_nonneg hR0).mpr fun ν =>
        (pi_norm_le_iff_of_nonneg hR0).mpr fun x => hK μ ν x
    · exact (pi_norm_le_iff_of_nonneg hR0).mpr fun x => hψ x
    · exact (pi_norm_le_iff_of_nonneg hR0).mpr fun μ => (pi_norm_le_iff_of_nonneg hR0).mpr fun x => hp μ x

end CoreLean.WalkFamilies

end
