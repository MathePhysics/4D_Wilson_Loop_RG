module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiExistsMem
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.SeminormBall
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm

/-!
# The operator-norm balls of `𝔤`: homothety and thin shells

The coordinates of the stages and the outer variables of the steps are cut off in the operator norm
`‖X‖` of `𝔤`, while the volume of `𝔤 = LieSpace hG` is that of its Hilbert–Schmidt inner product.
The operator norm is a seminorm on `𝔤` (`LieSpace.opSeminorm`), so its balls are homothetic: the
volume of `‖X‖ ≤ r` is `r ^ d` times that of `‖X‖ ≤ 1`, `d = dim 𝔤`, the open ball `‖X‖ < r` has
the same volume, and a shell `δ ≤ ‖X‖ ≤ δ + η` has volume bounded by a constant times `η` for
`0 ≤ η ≤ δ`.
Replacing the two balls of the shell separately by balls of the Hilbert–Schmidt norm would lose
this factor `η`.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.opSeminorm hG`: the operator norm `X ↦ ‖X‖` as a seminorm on `𝔤`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.volume_opClosedBall`, `CoreLean.GaugeGroup.LieSpace.volume_opBall`:
  for `r > 0` the volume of `‖X‖ ≤ r` and of `‖X‖ < r` is `r ^ d` times that of `‖X‖ ≤ 1`.
* `CoreLean.GaugeGroup.LieSpace.volumeReal_opClosedBall_sdiff_opBall_le`: the shell
  `δ ≤ ‖X‖ ≤ δ + η` has volume at most `d η (δ + η) ^ (d - 1)` times that of `‖X‖ ≤ 1`.
* `CoreLean.GaugeGroup.LieSpace.volumeReal_pi_exists_mem_opShell_le`: the arrays of coordinates in
  `‖X‖ ≤ R ≥ δ + η` one of which lies in the shell have at most the fraction `#ι d η / δ` of the
  volume of the box.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), the proof of `eq:excess-tests` (in
  `sec:two-run-density-operation`): at a maximising position of a displaced sharp test the volume
  is at most `C (δ'_j) ^ (dim 𝔤 - 1) η` "by homogeneity of the norm ball"; the coordinates are the
  physical variables of `def:matched-terms`(ii).
* Core, `lem:stage-coordinates`, `def:step-operation`: the balls `‖X‖ ≤ a` of the coordinates.
-/

@[expose] public section

open MeasureTheory Module

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {r : ℝ}

/-! ### The operator norm as a seminorm on `𝔤` -/

variable (hG) in
/-- **The operator norm `X ↦ ‖X‖` of `𝔤` as a seminorm** (Core, `lem:norms`): its balls centred at
`0` are `opBall hG r` and `opClosedBall hG r` (`ball_opSeminorm`, `closedBall_opSeminorm`).  It is a
norm (`val` is injective), but not the norm of the inner product space `LieSpace hG`. -/
noncomputable def opSeminorm : Seminorm ℝ (LieSpace hG) :=
  Seminorm.of (fun X ↦ ‖val X‖) (fun X Y ↦ by simpa using norm_add_le (val X) (val Y))
    (fun a X ↦ by rw [map_smul, norm_smul])

@[simp]
theorem opSeminorm_apply (X : LieSpace hG) : opSeminorm hG X = ‖val X‖ :=
  rfl

variable (hG r) in
@[simp]
theorem ball_opSeminorm : (opSeminorm hG).ball 0 r = opBall hG r := by
  ext X
  rw [Seminorm.mem_ball_zero, opSeminorm_apply, mem_opBall]

variable (hG r) in
@[simp]
theorem closedBall_opSeminorm : (opSeminorm hG).closedBall 0 r = opClosedBall hG r := by
  ext X
  simp

/-! ### Homothety of the operator-norm balls -/

variable (hG) in
/-- **The volume of the closed operator-norm ball `‖X‖ ≤ r` of `𝔤` is `r ^ d` times that of the
unit ball**, `d = dim 𝔤`, for `r > 0` (the homogeneity of the norm ball in the proof of Supplement
`eq:excess-tests`). -/
theorem volume_opClosedBall (hr : 0 < r) :
    volume (opClosedBall hG r) =
      ENNReal.ofReal (r ^ finrank ℝ (LieSpace hG)) * volume (opClosedBall hG 1) := by
  simpa using (opSeminorm hG).addHaar_closedBall_zero volume hr

variable (hG) in
/-- **The volume of the open operator-norm ball `‖X‖ < r` of `𝔤` is that of the closed one**,
`r ^ d` times that of the closed unit ball, `d = dim 𝔤`, for `r > 0`. -/
theorem volume_opBall (hr : 0 < r) :
    volume (opBall hG r) =
      ENNReal.ofReal (r ^ finrank ℝ (LieSpace hG)) * volume (opClosedBall hG 1) := by
  have h := (opSeminorm hG).addHaar_ball_zero volume hr
  rw [(opSeminorm hG).addHaar_ball_zero_eq_closedBall_zero volume one_pos] at h
  simpa using h

/-! ### Thin shells -/

/-- **The volume of the shell `δ ≤ ‖X‖ ≤ δ + η` of `𝔤`** is at most `d η (δ + η) ^ (d - 1)` times
the volume of the closed unit ball `‖X‖ ≤ 1`, `d = dim 𝔤`, for `δ > 0` and `η ≥ 0` (Supplement, the
proof of `eq:excess-tests`: "the volume is at most `C (δ'_j) ^ (dim 𝔤 - 1) η` by homogeneity of the
norm ball"). -/
theorem volumeReal_opClosedBall_sdiff_opBall_le (δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) :
    volume.real (opClosedBall hG (δ + η) \ opBall hG δ) ≤
      (finrank ℝ (LieSpace hG) : ℝ) * η * (δ + η) ^ (finrank ℝ (LieSpace hG) - 1) *
        volume.real (opClosedBall hG 1) := by
  simpa using (opSeminorm hG).measureReal_closedBall_sdiff_ball_le volume
    (by simpa using (volume_opClosedBall_lt_top 1).ne) hδ hη

/-- **The shell `δ ≤ ‖X‖ ≤ δ + η` of `𝔤` inside the ball `‖X‖ ≤ R`, `R ≥ δ + η`,** has at most the
fraction `d η / δ` of its volume, `d = dim 𝔤` (Supplement, the proof of `eq:excess-tests`). -/
theorem volumeReal_opClosedBall_sdiff_opBall_le_div (δ η R : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hR : δ + η ≤ R) :
    volume.real (opClosedBall hG (δ + η) \ opBall hG δ) ≤
      (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) * volume.real (opClosedBall hG R) := by
  simpa using (opSeminorm hG).measureReal_closedBall_sdiff_ball_le_div volume
    (by simpa using (volume_opClosedBall_lt_top 1).ne) hδ hη hR

/-- **The coordinates in the box `‖X_i‖ ≤ R` one of which lies in the shell `δ ≤ ‖X‖ ≤ δ + η`,**
`R ≥ δ + η`, have at most the fraction `#ι d η / δ` of the volume of the box, `d = dim 𝔤`
(Supplement, the proof of `eq:excess-tests`: the sum over the positions of the maximum, the other
coordinates integrated over bounded sets).  For an empty index type both sides vanish. -/
theorem volumeReal_pi_exists_mem_opShell_le {ι : Type*} [Fintype ι] (δ η R : ℝ) (hδ : 0 < δ)
    (hη : 0 ≤ η) (hR : δ + η ≤ R) :
    (Measure.pi fun _ : ι ↦ (volume : Measure (LieSpace hG))).real
        {x | (∀ i, x i ∈ opClosedBall hG R) ∧ ∃ i, x i ∈ opClosedBall hG (δ + η) \ opBall hG δ} ≤
      (Fintype.card ι : ℝ) * (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) *
        volume.real (opClosedBall hG R) ^ Fintype.card ι := by
  have hshell := volumeReal_opClosedBall_sdiff_opBall_le_div (hG := hG) δ η R hδ hη hR
  refine (Measure.real_pi_setOf_forall_mem_and_exists_mem_le (volume : Measure (LieSpace hG))
    (volume_opClosedBall_lt_top R).ne
    (measure_ne_top_of_subset Set.sdiff_subset (volume_opClosedBall_lt_top _).ne)).trans ?_
  generalize Fintype.card ι = n at *
  cases n with
  | zero => simp
  | succ n =>
    calc ((n + 1 : ℕ) : ℝ) * volume.real (opClosedBall hG (δ + η) \ opBall hG δ) *
          volume.real (opClosedBall hG R) ^ (n + 1 - 1)
        ≤ (n + 1 : ℕ) * ((finrank ℝ (LieSpace hG) : ℝ) * (η / δ) *
            volume.real (opClosedBall hG R)) * volume.real (opClosedBall hG R) ^ (n + 1 - 1) := by
          gcongr
      _ = _ := by rw [Nat.add_sub_cancel, pow_succ]; ring

end CoreLean.GaugeGroup.LieSpace
