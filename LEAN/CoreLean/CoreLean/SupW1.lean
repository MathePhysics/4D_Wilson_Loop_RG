module

public import CoreLean.WalkProductDist
public import CoreLean.LocalUnitsProof
public import CoreLean.WalkFieldNorm
public import CoreLean.WalkUnitsS

@[expose] public section

/-! # Supremum norms from the field norm `N_y`

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`). The field norm `N_y(u)` bounds `𝔞_y⁻¹|u|` and the physical
differences `|D_{𝐔,μ}u|` on the block of `y` (`blk_field_le`), so the supremum of `u` on the block is at most `𝔞_yN_y(u)`
(`src_le_field`) and that of the lattice difference `D_{𝐔,μ}u = a₀D^{(a₀)}_{𝐔,μ}u` at most `a₀N_y(u)`
(`src_Dfw_le_field`). The walk distance satisfies `d_ω(y, z) ≤ d(y, y') + d_ω(y', z)` (`RWalk.dist_le_dF_add`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The walk distance from `y` is at most the distance to `y'` plus the walk distance from `y'`.** -/
lemma RWalk.dist_le_dF_add {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
    (ω : RWalk hD RW) (y y' z : Fine) : ω.dist y z ≤ S.dF y y' + ω.dist y' z := by
  rw [ω.dist_eq, ω.dist_eq]
  have key : ∀ d ∈ ω.costs y' z, sInf (ω.costs y z) - S.dF y y' ≤ d := by
    rintro d ⟨w, hw, rfl⟩
    have h1 : pathCost (S := S) y z ω.cubes.length w ≤ S.dF y y' + pathCost (S := S) y' z ω.cubes.length w := by
      unfold pathCost
      linarith [S.dF_triangle y y' (w 0)]
    have h2 : sInf (ω.costs y z) ≤ pathCost (S := S) y z ω.cubes.length w := csInf_le (ω.costs_bdd y z) ⟨w, hw, rfl⟩
    linarith
  have := le_csInf (ω.costs_nonempty y' z) key
  linarith

/-- **The supremum on the block of `y` is at most `𝔞_yN_y`.** -/
lemma src_le_field (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fine → Mat) (y : Bp S) :
    supSet (fun _ : Unit => u) (blockOf y : Set Fine) ≤
      vectorBlockSpacing S y.1 * retainedBlockNorm U β (.field 1) (fun _ => u) y := by
  have haB : 0 < SequenceAverages.a0 S * aB S y :=
    mul_pos (SequenceAverages.a0_pos S) (pow_pos (by exact_mod_cast S.Lpos) _)
  have hN := field_nonneg U β (fun _ : Fin 1 => u) y
  have hsp : vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  rw [hsp]
  refine supSet_le_of _ _ (mul_nonneg haB.le hN) fun x hx => ?_
  have hb := blk_field_le U β (fun _ : Fin 1 => u) y (Finset.mem_coe.1 hx)
  have h1 : ‖fun _ : Unit => u x‖ = ‖fun _ : Fin 1 => u x‖ := by simp
  have h2 := norm_nonneg (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 u x)
  have h3 : (SequenceAverages.a0 S * aB S y)⁻¹ * ‖fun _ : Fin 1 => u x‖ ≤
      retainedBlockNorm U β (.field 1) (fun _ => u) y := by linarith
  rw [inv_mul_le_iff₀ haB] at h3
  rw [h1]
  exact h3

/-- **The supremum of a lattice forward difference on the block of `y` is at most `a₀N_y`.** -/
lemma src_Dfw_le_field (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fine → Mat) (y : Bp S) (μ : Fin 4) :
    supSet (fun _ : Unit => DfwM U μ u) (blockOf y : Set Fine) ≤
      SequenceAverages.a0 S * retainedBlockNorm U β (.field 1) (fun _ => u) y := by
  have ha := SequenceAverages.a0_pos S
  have hN := field_nonneg U β (fun _ : Fin 1 => u) y
  refine supSet_le_of _ _ (mul_nonneg ha.le hN) fun x hx => ?_
  have hb := blk_field_le U β (fun _ : Fin 1 => u) y (Finset.mem_coe.1 hx)
  have h1 : ‖fun _ : Unit => DfwM U μ u x‖ = ‖Dfw 1 U μ u x‖ := by simp [DfwM]
  have hsc : Dfw 1 U μ u x = ((SequenceAverages.a0 S : ℝ) : ℂ) • Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u x := by
    rw [Dfw_scale ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u, Pi.smul_apply, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_smul]
  have hcomp : ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u x‖ ≤
      ‖fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ : Fin 1 => u) j.1) x‖ :=
    norm_le_pi_norm (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 u x) (0, μ)
  have h0 : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * ‖fun _ : Fin 1 => u x‖ :=
    mul_nonneg (inv_nonneg.2 (mul_pos ha (pow_pos (by exact_mod_cast S.Lpos) _)).le) (norm_nonneg _)
  rw [h1, hsc, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

end CoreLean.WalkFamilies
