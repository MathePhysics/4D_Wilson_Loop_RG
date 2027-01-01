module

public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceShell

/-!
# The integral over a marked shell in the physical coordinates of a stage

The volume estimate in the proof of Supplement `eq:excess-tests` is made in the physical
coordinates `P = g B` of a stage: at a maximising position the coordinate lies in a shell
`δ ≤ ‖P(b)‖ ≤ δ + η` about the threshold of the sharp test, and the other coordinates lie in a
bounded set `‖P(b)‖ ≤ R`. The variables of integration are the unscaled coordinates `B`, and by
Core `eq:stage-jacobian` the density has the factor `g ^ d` per coordinate, `d = dim 𝔤`, besides the
bounded Jacobian of Supplement `eq:stage-jac`, which gives the constant `K` below. The factor
`g ^ d` cancels the volume `g⁻¹ ^ d` of the unscaled variable, so that the bound does not depend on
the coupling `g`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.volume_pi_exists_mem_scaled_opShell_le`: the volume of the arrays
  `B` with `g ‖B i‖ ≤ R` for all `i` and `δ ≤ g ‖B i‖ ≤ δ + η` for some `i`.
* `CoreLean.GaugeGroup.LieSpace.lintegral_le_of_exists_mem_scaled_opShell`: the integral of a
  density which vanishes off these arrays and is at most `K g ^ d` per coordinate.

## Implementation notes

The shell and the box are those of the operator norm `‖val X‖`, as in the tests of the stages, and
both boundaries are included. Only the volume of the box is compared with that of the ball of the
inner product norm: comparing the two balls of the shell separately would lose the factor `η`.
The density need not be measurable.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:stage-jac`, `eq:excess-tests` and its proof.
* Core (`BALABAN_CORE.tex`), `def:preparatory-tests`(v), `lem:stage-coordinates`,
  `eq:stage-jacobian`.
-/

public section

open MeasureTheory Module

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {ι : Type*} [Fintype ι]

/-- **The volume of a marked shell in unscaled coordinates** (Supplement, the proof of
`eq:excess-tests`): the arrays `B` with `g ‖B i‖ ≤ R` for all `i`, one entry of which lies in the
shell `δ ≤ g ‖B i‖ ≤ δ + η`, have at most the fraction `#ι d η / δ` of the bound
`((R / g) ^ d ω) ^ #ι` of the volume of the box, `d = dim 𝔤` and `ω` the volume of the unit ball
of the inner product space `𝔤`. -/
theorem volume_pi_exists_mem_scaled_opShell_le (δ η R g : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hR : δ + η ≤ R) (hg : 0 < g) :
    (Measure.pi fun _ : ι ↦ (volume : Measure (LieSpace hG)))
        {B | (∀ i, g * ‖val (B i)‖ ≤ R) ∧ ∃ i, δ ≤ g * ‖val (B i)‖ ∧ g * ‖val (B i)‖ ≤ δ + η} ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) *
        ((R / g) ^ finrank ℝ (LieSpace hG) *
          (volume (Metric.ball (0 : LieSpace hG) 1)).toReal) ^ Fintype.card ι) := by
  have hset : {B : ι → LieSpace hG | (∀ i, g * ‖val (B i)‖ ≤ R) ∧
        ∃ i, δ ≤ g * ‖val (B i)‖ ∧ g * ‖val (B i)‖ ≤ δ + η} =
      {B | (∀ i, B i ∈ opClosedBall hG (R / g)) ∧
        ∃ i, B i ∈ opClosedBall hG (δ / g + η / g) \ opBall hG (δ / g)} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_opClosedBall, mem_opBall, not_lt, ← add_div,
      le_div_iff₀' hg, div_le_iff₀' hg, and_comm]
  have hfin : (Measure.pi fun _ : ι ↦ (volume : Measure (LieSpace hG)))
      {B | (∀ i, B i ∈ opClosedBall hG (R / g)) ∧
        ∃ i, B i ∈ opClosedBall hG (δ / g + η / g) \ opBall hG (δ / g)} ≠ ⊤ := by
    refine measure_ne_top_of_subset (s := Set.univ.pi fun _ ↦ opClosedBall hG (R / g))
      (fun B hB i _ ↦ hB.1 i) ?_
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun _ _ ↦ (volume_opClosedBall_lt_top _).ne
  have hRg : 0 < R / g := div_pos (by linarith) hg
  have hbox : volume.real (opClosedBall hG (R / g)) ≤
      (R / g) ^ finrank ℝ (LieSpace hG) * (volume (Metric.ball (0 : LieSpace hG) 1)).toReal := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [volume_opClosedBall hG hRg, ← volume_opBall hG hRg, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact volume_opBall_le _
  rw [hset, ← ofReal_measureReal hfin]
  refine ENNReal.ofReal_le_ofReal ((volumeReal_pi_exists_mem_opShell_le (δ / g) (η / g) (R / g)
    (div_pos hδ hg) (by positivity) (by rw [← add_div]; gcongr)).trans ?_)
  rw [div_div_div_cancel_right₀ hg.ne']
  gcongr

/-- **The integral over a marked shell in the physical coordinates of a stage** (Supplement, the
proof of `eq:excess-tests`, with the factors `g ^ d` of Core `eq:stage-jacobian` and a cap `K` for
the bounded Jacobian of Supplement `eq:stage-jac`): let the density `w` of the unscaled
coordinates `B` vanish unless `g ‖B i‖ ≤ R` for all `i` and `δ ≤ g ‖B i‖ ≤ δ + η` for some `i`, and
let `w` be at most `K g ^ d` per coordinate, `d = dim 𝔤`. Then its integral is at most
`#ι d (η / δ) (K R ^ d ω) ^ #ι`, uniformly in the coupling `g`, `ω` the volume of the unit ball of
the inner product space `𝔤`. The density need not be measurable. -/
theorem lintegral_le_of_exists_mem_scaled_opShell (δ η R g K : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hR : δ + η ≤ R) (hg : 0 < g) (hK : 0 ≤ K) (w : (ι → LieSpace hG) → ℝ≥0∞)
    (hw : ∀ B, w B ≠ 0 → (∀ i, g * ‖val (B i)‖ ≤ R) ∧
      (∃ i, δ ≤ g * ‖val (B i)‖ ∧ g * ‖val (B i)‖ ≤ δ + η) ∧
      w B ≤ ENNReal.ofReal ((K * g ^ finrank ℝ (LieSpace hG)) ^ Fintype.card ι)) :
    ∫⁻ B, w B ∂(Measure.pi fun _ : ι ↦ (volume : Measure (LieSpace hG))) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) *
        (K * R ^ finrank ℝ (LieSpace hG) *
          (volume (Metric.ball (0 : LieSpace hG) 1)).toReal) ^ Fintype.card ι) := by
  set A : Set (ι → LieSpace hG) := {B | (∀ i, g * ‖val (B i)‖ ≤ R) ∧
    ∃ i, δ ≤ g * ‖val (B i)‖ ∧ g * ‖val (B i)‖ ≤ δ + η}
  set c : ℝ := (K * g ^ finrank ℝ (LieSpace hG)) ^ Fintype.card ι
  have hle : w ≤ A.indicator fun _ ↦ ENNReal.ofReal c := fun B ↦ by
    by_cases h : w B = 0
    · simp [h]
    · obtain ⟨hbox, hshell, hcap⟩ := hw B h
      rwa [Set.indicator_of_mem (show B ∈ A from ⟨hbox, hshell⟩)]
  calc ∫⁻ B, w B ∂(Measure.pi fun _ : ι ↦ (volume : Measure (LieSpace hG)))
      ≤ ENNReal.ofReal c * (Measure.pi fun _ : ι ↦ (volume : Measure (LieSpace hG))) A :=
        (lintegral_mono hle).trans (lintegral_indicator_const_le _ _)
    _ ≤ _ := by
        grw [volume_pi_exists_mem_scaled_opShell_le δ η R g hδ hη hR hg]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine (congrArg ENNReal.ofReal ?_).le
        -- the powers of the coupling cancel
        rw [mul_left_comm, ← mul_pow, div_pow]
        congr 2
        field_simp

end CoreLean.GaugeGroup.LieSpace
