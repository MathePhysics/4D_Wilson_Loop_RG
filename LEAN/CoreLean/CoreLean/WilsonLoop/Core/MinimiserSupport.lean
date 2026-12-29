module

public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.StepSupport

/-!
# `W⁺` in the setting of `thm:minimiser`

In the setting of `thm:minimiser` (`HistoryTests.MinimiserSetting`; Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) the set `W⁺` of a label (`Label.supportPlus`,
`def:density`(i)) is a support of the sequence of the label at the numbers of the theorem, so that
the hypotheses of the theorem hold on it.  The backgrounds of the terms of a density are the
minimisers on `W⁺`, and every statement about them in the setting starts here.

## Main statements

* `HistoryTests.MinimiserSetting.R₂_mul_pow_eM₁_mul_L_le`: `R₂ M₁ a₁ ≤ M a₁` in the setting.
* `HistoryTests.MinimiserSetting.exists_support_toDomainSeq_eq_supportPlus`: `W⁺` is a support of
  the sequence of a label at the numbers of `thm:minimiser`.
* `HistoryTests.MinimiserSetting.minimiserHyp_supportPlus`: the hypotheses of `thm:minimiser` hold
  on `W⁺`.

## References

* Core, `def:density`(i), `def:support`, `thm:minimiser`, `thm:support`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryTests.MinimiserSetting

variable {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- `R₂ M₁ a₁ ≤ M a₁`, in units of `a₀`, in the setting of `thm:minimiser`: the width of the
collar of a support (`def:support`) is at most the side of a cube of `π₁`, as
`R₂ M₁ ≤ M_c ≤ M`. -/
theorem R₂_mul_pow_eM₁_mul_L_le : K.R₂ * C.L ^ K.eM₁ * C.L ≤ C.L ^ (C.eM + 1) := by
  have hM : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := by
    simpa only [MinimiserConstants.M₁_def, hS.L_eq] using hS.R₂_mul_M₁_le
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (hM.trans (Nat.pow_le_pow_right C.L_pos hS.eMc_le_eM))

/-- **`W⁺` is a support of the sequence of a label** (Core, `def:density`(i)) at the numbers of
`thm:minimiser` (`Label.exists_support_toDomainSeq_eq_supportPlus_of_le`). -/
theorem exists_support_toDomainSeq_eq_supportPlus {n : ℕ} (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support K.eM₁ hS.eM₁_le K.R₂, W.sites = ℓ.supportPlus :=
  ℓ.exists_support_toDomainSeq_eq_supportPlus_of_le _
    ((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans (hS.eMc_le_eM.trans (Nat.le_succ _)))
    hS.R₂_mul_pow_eM₁_mul_L_le

/-- **The hypotheses of `thm:minimiser` hold on `W⁺` for the sequence of every label** (Core,
`def:density`(i), `thm:minimiser`, `thm:support`): `W⁺` is a support of the sequence
(`exists_support_toDomainSeq_eq_supportPlus`), on which `minimiserHyp` applies. -/
theorem minimiserHyp_supportPlus {n : ℕ} (ℓ : Label C n) :
    ℓ.toDomainSeq.MinimiserHyp H.cubeTest.hr ℓ.supportPlus H.cubeTest.hG H.cubeTest.a₀v
      H.cubeTest.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact hW ▸ hS.minimiserHyp hS.eMc_le_eM _ W

end HistoryTests.MinimiserSetting

end CoreLean.WilsonLoop
