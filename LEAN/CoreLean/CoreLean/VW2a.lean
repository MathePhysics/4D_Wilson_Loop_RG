module

public import CoreLean.KindsBlockNorm0
public import CoreLean.DW2a
public import CoreLean.VW1b

@[expose] public section

/-! # The block norms of fields with their Laplacians

`ObjKind.IsBlockNorm` for `fieldLapKind β` (`def:divergence-kinds`(v)): `N^Δ_y(u) = N_y(u) + a₀a_y‖Δ_𝐔u‖_{∞,Δ(y)}` is
nonnegative and homogeneous (`Δ_𝐔` is linear, `Lap_smul_a`), and dominates the norm of `u` since `N_y` does
(`fieldKind_isBlockNorm`). It is the kind of the outputs of the family of `λ_A = G'RD^*_𝐔A` in `lem:vertex-walks`(i).
* `Lap_smul_a`, `fieldLapKind_isBlockNorm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

lemma Lap_smul_a (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (c : ℂ) (u : Fine → Mat) :
    Lap a U (c • u) = c • Lap a U u := by
  funext x
  rw [Pi.smul_apply, SFBounds.Lap_scale' S a U (c • u) x, SFBounds.Lap_smul_fun, SFBounds.Lap_scale' S a U u x, smul_comm]

/-- **The block norms of fields with their Laplacians.** -/
theorem fieldLapKind_isBlockNorm (β : ℝ) : (fieldLapKind (N := N) (S := S) β).IsBlockNorm := by
  have hF := fieldKind_isBlockNorm (N := N) (S := S) β
  have hsp : ∀ y : Bp S, 0 ≤ SequenceAverages.a0 S * WalkLocal.aB S y := fun y =>
    mul_nonneg (SequenceAverages.a0_pos S).le (by unfold WalkLocal.aB; positivity)
  have hnn : ∀ U (u : Fine → Mat) y, 0 ≤ (fieldLapKind (N := N) (S := S) β).blk U u y := fun U u y =>
    add_nonneg (hF.nonneg U u y) (mul_nonneg (hsp y) (supSet_nonneg' _ _))
  refine ⟨hnn, fun U c u y => ?_, fun U => ?_⟩
  · show (fieldKind (N := N) (S := S) β).blk U (c • u) y +
        SequenceAverages.a0 S * WalkLocal.aB S y *
          supSet (fun _ : Unit => Lap (PairConcrete.aC S) U (c • u)) (blockOf y : Set Fine) =
      ‖c‖ * ((fieldKind (N := N) (S := S) β).blk U u y +
        SequenceAverages.a0 S * WalkLocal.aB S y *
          supSet (fun _ : Unit => Lap (PairConcrete.aC S) U u) (blockOf y : Set Fine))
    rw [hF.smul, Lap_smul_a]
    have e : (fun _ : Unit => c • Lap (PairConcrete.aC S) U u) = c • fun _ : Unit => Lap (PairConcrete.aC S) U u :=
      rfl
    rw [e, supSet_smul]
    ring
  · obtain ⟨C, hC⟩ := hF.dominates U
    refine ⟨max C 0, fun u => (hC u).trans ?_⟩
    have hs0 : 0 ≤ ∑ y, (fieldKind (N := N) (S := S) β).blk U u y := Finset.sum_nonneg fun y _ => hF.nonneg U u y
    calc C * ∑ y, (fieldKind (N := N) (S := S) β).blk U u y
        ≤ max C 0 * ∑ y, (fieldKind (N := N) (S := S) β).blk U u y :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ max C 0 * ∑ y, (fieldLapKind (N := N) (S := S) β).blk U u y := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (le_max_right _ _)
          exact le_add_of_nonneg_right (mul_nonneg (hsp y) (supSet_nonneg' _ _))

end WalkFamilies
end CoreLean

end
