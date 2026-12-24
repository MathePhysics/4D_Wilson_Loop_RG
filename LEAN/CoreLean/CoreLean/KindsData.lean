module

public import CoreLean.KindsNorms
public import CoreLean.DataKindBlockNorm
public import CoreLean.LocalUnitsStar
public import CoreLean.RetainedTripleSetTransposeRows

@[expose] public section

/-!
# `lem:kinds-weighted`: `eq:kinds-norms` for data

BALABAN_CORE.tex, `eq:kinds-norms`, the third comparison: for a function `ν` on the bonds of the layers, regarded as
data with the weight of a bond that of its first end, `‖ν‖_{(-1),ϖ} = ‖ϖν‖_{∞,(-1)}`. In the formalisation the data
kind `dataKind S` has the block norm `sup{|ν(c)| : c with initial point y}`, and the norm of the triple is
`retainedTripleSetLayerNorm Z w ν = sup_c ϖ(y(c))a_c|ν(c)|` over the rows `c` read on `Z`; since the scale of a bond is
that of its initial point or one more (`retained_background_start`), `a_y ≤ a_c`, and `ϖ(y)a_y[ν]_y` is at most the
norm of the triple, for `ν` extended by `0` off the rows.
* `extRows`, `dataBlock_le_layerNorm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- A function on the rows of a set, extended by `0` to the bonds of the layers. -/
def extRows (Z : Set (Tor (ellT S.L S.mT))) (ν : retainedTripleSetRows (S := S) Z → Mat) : LBond S → Mat :=
  fun c => if h : c ∈ retainedTripleSetRows (S := S) Z then ν ⟨c, h⟩ else 0

/-- **`eq:kinds-norms` for data**: `ϖ(y)a_y[ν]_y ≤ ‖ν‖_{(-1),ϖ}` for the extension by `0` of a function on the rows. -/
lemma dataBlock_le_layerNorm (hRM : S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S))
    (Z : Set (Tor (ellT S.L S.mT))) {w : Bp S → ℝ} (hw : ∀ y, 0 < w y)
    (ν : retainedTripleSetRows (S := S) Z → Mat) (y : Bp S) :
    w y * vectorBlockSpacing S y.1 * (dataKind (N := N) S).blk U (extRows Z ν) y ≤
      retainedTripleSetLayerNorm Z w ν := by
  classical
  have hc : 0 < w y * vectorBlockSpacing S y.1 := mul_pos (hw y) (vectorBlockSpacing_pos S _)
  have hL := retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw y).le) ν
  rw [mul_comm, ← le_div_iff₀ hc]
  refine Real.sSup_le ?_ (div_nonneg hL hc.le)
  rintro _ ⟨c, hcy, rfl⟩
  rw [le_div_iff₀ hc]
  by_cases hcZ : c ∈ retainedTripleSetRows (S := S) Z
  · have he : extRows Z ν c = ν ⟨c, hcZ⟩ := by simp only [extRows, hcZ, ↓reduceDIte]
    rw [he]
    -- the spacing of the initial point is at most that of the bond
    have hval := layerInitialCenter_val S hRM c
    have hst := (RetainedVariational.retained_background_start S hRM c).2
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hac : vectorBlockSpacing S y.1 ≤ c.ac := by
      rw [ac_eq c, ← hcy, hval]
      simp only [vectorBlockSpacing]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 ?_) (SequenceAverages.a0_pos S).le
      rcases hst with h | h <;> omega
    have hterm : retainedAverageLayerWeight S w (-1) c * ‖ν ⟨c, hcZ⟩‖ ≤ retainedTripleSetLayerNorm Z w ν :=
      le_csSup ((Set.finite_range fun c' : retainedTripleSetRows (S := S) Z =>
        retainedAverageLayerWeight S w (-1) c'.val * ‖ν c'‖).subset (by
          rintro _ ⟨c', rfl⟩; exact ⟨c', rfl⟩)).bddAbove ⟨⟨c, hcZ⟩, rfl⟩
    have hwt : retainedAverageLayerWeight S w (-1) c = w y * c.ac := by
      simp only [retainedAverageLayerWeight, hcy, neg_neg, Real.rpow_one]
    rw [hwt] at hterm
    calc ‖ν ⟨c, hcZ⟩‖ * (w y * vectorBlockSpacing S y.1)
        ≤ ‖ν ⟨c, hcZ⟩‖ * (w y * c.ac) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hac (hw y).le) (norm_nonneg _)
      _ = w y * c.ac * ‖ν ⟨c, hcZ⟩‖ := by ring
      _ ≤ _ := hterm
  · have he : extRows Z ν c = 0 := by simp only [extRows, hcZ, ↓reduceDIte]
    rw [he, norm_zero, zero_mul]
    exact hL

end WalkFamilies
end CoreLean

end
