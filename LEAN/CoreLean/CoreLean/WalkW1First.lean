import CoreLean.WalkW1Chain
import CoreLean.WalkFirstLocal

/-! # The first factor reads its input on the blocks of its cube

The cutoff `h_□` vanishes at every site whose block point is not a point of `𝐁` of the cube `□` (`ptsB`): a site
with `h_□ ≠ 0` lies in its own block, so its block point is in `ptsB`. Hence `h_□f = h_□f′` for the restriction `f′`
of `f` to the blocks of the points of `ptsB □`, and `[f′]_z` is `[f]_z` on `ptsB □` and `0` elsewhere. So the block
bound of the first factor sums over the points of `ptsB □` only. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The restriction of a source to the blocks of the points of `𝐁` of a cube.** -/
noncomputable def cubeRestrict (q : Cube) (f : Fine → Mat) : Fine → Mat :=
  fun x => if (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q then f x else 0

include hD in
/-- A site where the cutoff of `q` does not vanish has its block point in `ptsB q`. -/
lemma bc_mem_ptsB_of_cutoff {q : Cube} {x : Fine} (hx : hWDir S hM hR hD q x ≠ 0) :
    (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q := by
  classical
  apply (mem_ptsB hM hR).mpr
  exact Finset.mem_filter.mpr ⟨bc_mem_detB S x, x, rfl, x,
    by rw [dinf_self'' S]; omega, dir_cutoff_ne_zero hM hR hD hx⟩

/-- **`h_□f = h_□f′`.** -/
lemma hCDir_cubeRestrict (q : Cube) (f : Fine → Mat) :
    hCDir (N := N) S hM hR hD q (cubeRestrict hM hR q f) = hCDir (N := N) S hM hR hD q f := by
  classical
  funext x
  show (hWDir S hM hR hD q x : ℂ) • cubeRestrict hM hR q f x = (hWDir S hM hR hD q x : ℂ) • f x
  by_cases hx : hWDir S hM hR hD q x = 0
  · rw [hx]; simp
  · simp only [cubeRestrict, if_pos (bc_mem_ptsB_of_cutoff hM hR hD hx)]

/-- **`[f′]_z ≤ [f]_z` on `ptsB □`, and `[f′]_z = 0` elsewhere.** -/
lemma nrmB_cubeRestrict (q : Cube) (f : Fine → Mat) (z : Bp S) :
    nrmB S (cubeRestrict hM hR q f) z ≤ if z ∈ ptsB hM hR q then nrmB S f z else 0 := by
  classical
  have hbc : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc z.1) z.1,
      (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = z := fun x hx =>
    Subtype.ext (bc_of_mem_blk S.toDomSeq z.2 hx)
  by_cases hz : z ∈ ptsB hM hR q
  · rw [if_pos hz]
    refine nrmB_le_of (nrmB_nonneg _ _) fun x hx => ?_
    simp only [cubeRestrict, hbc x hx, if_pos hz]
    exact norm_le_nrmB f z hx
  · rw [if_neg hz]
    refine nrmB_le_of le_rfl fun x hx => ?_
    simp only [cubeRestrict, hbc x hx, if_neg hz, norm_zero, le_refl]

/-- **The weighted sum of the restriction** runs over `ptsB □`. -/
lemma sum_cubeRestrict (q : Cube) (f : Fine → Mat) (w : Bp S → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ z : Bp S, w z * nrmB S (cubeRestrict hM hR q f) z ≤ ∑ z ∈ ptsB hM hR q, w z * nrmB S f z := by
  classical
  calc ∑ z : Bp S, w z * nrmB S (cubeRestrict hM hR q f) z
      ≤ ∑ z : Bp S, w z * (if z ∈ ptsB hM hR q then nrmB S f z else 0) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (nrmB_cubeRestrict hM hR q f z) (hw z)
    _ = ∑ z ∈ ptsB hM hR q, w z * nrmB S f z := by
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        congr 1
        ext z
        simp

end CoreLean.WalkLocal
