module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
public import CoreLean.RetainedDataExtension
public import CoreLean.WilsonLoop.Core.FormDefectCurlBounds
import CoreLean.WilsonLoop.Core.AdmissiblePlaquettes

/-!
# The smallness of the curvature of run B from admissibility

The averages of run B, from `a₋₁` to `a₀`, are formed where the plaquettes of `U^B` are below a
threshold which depends on `L` and `G` only.  The bound `|U^B(∂p) - 1| ≤ α (a₋₁/a_n)²` of a step of
two runs, with `α ≤ 1`, does not give this for small `n`.  The admissibility of the quadruple does:
the plaquettes in `Y` are at most `10 c_□ (a₋₁/a_n)²`, and the number `c_□` is chosen after the
threshold.

## Main definitions

* `averageThreshold`: the threshold of the averages.
* `TwoRunStep.HasSmallPlaquettes`: the plaquettes of `U^B` in `Y` are below the threshold.
* `TwoRunNumbers.HasSmallCubes`: the condition on `c_□` under which each step has this property.

## Main statements

* `TwoRunStep.plaqBoundHS_of_ccube`: the bound of the plaquettes by `c_□`.
* `TwoRunStep.hasSmallPlaquettes_of_hasSmallCubes`, `TwoRunStep.hasSmallPlaquettes_of_α_le`: the
  property from the choice of `c_□`, for every `α ≤ 1`, and for small `α`.

## References

* Supplement `def:two-run-step`(ii), (iv), `lem:moved-average`, `lem:two-run-linearising`.
* Core `def:walk-cubes`(iv), `prop:relative-average`, `prop:regular-averages`(i),
  `prop:parameter-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkBridge WalkLocal WalkFamilies
  BlockHolonomies

variable {N : ℕ} [NeZero N]

/-! ### The threshold of the averages -/

/-- **The threshold of the plaquettes for the averages of one step** with the scale factor `L`: the
least of the thresholds of the moved average (Supplement `lem:moved-average`), of the bound of the
linear average (Core `prop:relative-average`(vi)) and of the values of the average in `G` (Core
`prop:regular-averages`(i)).  It depends on `L` and `G` only. -/
def averageThreshold (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) : ℝ :=
  min (movedAverageRadius G hGc (max 1 ((L - 1) / 2))) <|
  min (exists_norm_Qstep_apply_le N ((L - 1) / 2)).choose
    (RetainedVariational.dataExtension_avgM_mem_on_two_blocks G hGc ((L - 1) / 2)).choose

theorem le_averageThreshold_iff {G : GaugeGroup N} {hGc : IsClosed G.mats} {L : ℕ} {c : ℝ} :
    c ≤ averageThreshold G hGc L ↔
      c ≤ movedAverageRadius G hGc (max 1 ((L - 1) / 2)) ∧
      c ≤ (exists_norm_Qstep_apply_le N ((L - 1) / 2)).choose ∧
      c ≤ (RetainedVariational.dataExtension_avgM_mem_on_two_blocks G hGc
        ((L - 1) / 2)).choose := by
  simp only [averageThreshold, le_min_iff]

theorem averageThreshold_pos (G : GaugeGroup N) (hGc : IsClosed G.mats) (L : ℕ) :
    0 < averageThreshold G hGc L := by
  obtain ⟨_, hc, -⟩ := (exists_norm_Qstep_apply_le N ((L - 1) / 2)).choose_spec
  exact lt_min (movedAverageRadius_pos G hGc _) (lt_min hc
    (RetainedVariational.dataExtension_avgM_mem_on_two_blocks G hGc ((L - 1) / 2)).choose_spec.1)

/-- **The cube constant `c_□` is small for the averages of run B** (Supplement `def:two-run-step`;
Core `prop:parameter-field`): it is at most a number which depends on `L` and `G` only.  The
constant is chosen after this number (`TwoRunStep.exists_twoRunNumbers_isLinearising`). -/
def TwoRunNumbers.HasSmallCubes (ν : TwoRunNumbers) (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    Prop :=
  ν.ccube ∈ Set.Icc 0 (min (1 / (5120 * Real.sqrt N)) (averageThreshold G hGc ν.L / 10))

/-! ### The plaquettes of run B -/

namespace TwoRunStep

variable {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- **The plaquettes of `U^B` in `Y` are below the threshold of the averages** (Supplement
`def:two-run-step`).  It holds for every step whose numbers have a small cube constant, and for
every step with a small bound `α` of the curvature. -/
def HasSmallPlaquettes (T : TwoRunStep hG ν) (hGc : IsClosed G.mats) : Prop :=
  PlaqBoundHS T.quadB.U (T.shift.fine.ef ⁻¹' T.Y) (averageThreshold G hGc ν.L)

/-- **The plaquettes of run B from admissibility** (Supplement `def:two-run-step`(ii)): in `Y`,
`|U^B(∂p) - 1| ≤ 10 c_□ (a₋₁/a_n)²`.  This holds up to the boundary of `Y`. -/
theorem plaqBoundHS_of_ccube (T : TwoRunStep hG ν) (hc₀ : 0 ≤ ν.ccube)
    (hc : ν.ccube ≤ 1 / (5120 * Real.sqrt N)) :
    PlaqBoundHS T.quadB.U (T.shift.fine.ef ⁻¹' T.Y)
      (10 * ν.ccube * (a0 T.shift.fine / T.spacing) ^ 2) := by
  have hn := T.one_le_n
  have hY : IsCellUnion T.shift.fine T.m (T.n + 1) T.Y := by
    have h := T.isCellUnion
    unfold IsCellUnion at h ⊢
    rwa [piSide_fine_succ]
  have hsp : sp T.shift.fine.L T.shift.fine.k (T.n + 1) = T.spacing := SeqDom.sp_shift T.A T.n
  have hM : 20 * T.A.L ^ T.A.mM ≤ T.A.L ^ T.m := by
    refine (Nat.mul_le_mul_right _ ?_).trans T.setting.blockSize
    have := T.twelve_le_L
    nlinarith
  rw [← hsp]
  exact plaqBoundHS_of_admissible (S := T.shift.fine) (Nat.succ_pos _) (Nat.succ_le_succ T.n_le)
    ((T.shift.fine_Ω_succ hn).trans (T.Ω_eq _ le_rfl))
    ((T.shift.fine_Ω_succ (Nat.succ_pos _)).trans T.Ω_succ_eq) T.famB.le_top hM hc₀ hc hY T.admB

/-- **The curvature of run B is small for the averages** (Supplement `def:two-run-step`(ii)), when
the cube constant is small: no condition on the bound `α ≤ 1` is needed. -/
theorem hasSmallPlaquettes_of_hasSmallCubes (T : TwoRunStep hG ν) {hGc : IsClosed G.mats}
    (hν : ν.HasSmallCubes G hGc) : T.HasSmallPlaquettes hGc := by
  obtain ⟨hc₀, hc⟩ := hν
  obtain ⟨hc₁, hc₂⟩ := le_min_iff.1 hc
  have hω : (a0 T.shift.fine / T.spacing) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_pos (a0_pos _) T.spacing_pos).le
      ((div_le_one T.spacing_pos).2 T.a0_fine_le_spacing)
  refine (T.plaqBoundHS_of_ccube hc₀ hc₁).mono subset_rfl ?_
  exact (mul_le_of_le_one_right (by positivity) hω).trans (by linarith)

/-- The curvature of run B is small for the averages when its bound `α` is small (Supplement
`def:two-run-step`(iv)). -/
theorem hasSmallPlaquettes_of_α_le (T : TwoRunStep hG ν) {hGc : IsClosed G.mats}
    (hα : T.α ≤ averageThreshold G hGc ν.L) : T.HasSmallPlaquettes hGc := by
  have hω : (a0 T.shift.fine / T.spacing) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_pos (a0_pos _) T.spacing_pos).le
      ((div_le_one T.spacing_pos).2 T.a0_fine_le_spacing)
  exact T.curvature.mono subset_rfl ((mul_le_of_le_one_right T.α_nonneg hω).trans hα)

end TwoRunStep

end CoreLean.WilsonLoop
