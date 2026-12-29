module

public import CoreLean.WilsonLoop.Core.ActionFluctuationField
public import CoreLean.WilsonLoop.Core.StepRemainder
public import CoreLean.WilsonLoop.Core.TorusMovedBackground

/-!
# The field of the moves of a step at the numbers of `thm:background-field`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:action-fluctuation`) moves the minimal
configuration `U_{n+1}` of a step to the minimal configuration of the old sequence
`Ω_1 ⊃ ⋯ ⊃ Ω_n` for the data moved on the layer `n` by `e^{iB'}`, with the background field `𝓗` of
`thm:background-field` at the base `U_{n+1}` of the old sequence, and its bounds
`eq:background-bounds`, `eq:background-derivative` with the numbers `B₆` and `δ₂` of that theorem.

`DomainSeq.exists_isStepMoveField` (`Core/ActionFluctuationField.lean`) proves the proposition
from upstream's background field, with numbers `B₆`, `δ` which it chooses.  The statements which
read the rate `δ₂` of `thm:background-field` together with other estimates of the Core
(`lem:deviation-test-action`, `prop:comparison`, `lem:localised-background`) take numbers `Kd` for
which the theorem holds on the torus (`BackgroundFieldNumbers.IsTorusBackgroundField`).  This file
proves the proposition at those numbers: the field of moves has the constant `Kd.B₆` and the rate
`Kd.δ₂`.

## Main statements

* `CoreLean.WilsonLoop.BackgroundFieldNumbers.IsTorusBackgroundField.exists_isStepMoveField`:
  **`prop:action-fluctuation` at the numbers `Kd`**: at numbers `K` at which `thm:minimiser`
  holds there are a radius `a₈ > 0` and a bound `ε₀ > 0` such that in the setting of a step of a
  sequence which fits `K`, with `M ≥ M_c` and `ε₁ ≤ ε₀`, every minimal configuration has a field of
  moves (`DomainSeq.IsStepMoveField`) with the constant `Kd.B₆` and the rate `Kd.δ₂` on the
  polydisc of the radius `a₈`.

## Implementation notes

* **The route.**  The minimal configuration `U` is minimal for the old sequence and the data `V_o`
  with `M^n(U)` on the layer `n` (the remark after `def:step-setting`,
  `DomainSeq.IsStepSetting.isMinimal_truncate_update`), which are regular with the constant
  `(1 + 2B₃) ε₁`.  `IsTorusBackgroundField` at the old sequence, the data `V_o` and the radius
  `ρ = a₈`, with the regularity constant raised to `a₈ / C_d` (as the Core raises `ε₁` to
  `a₈/C_d`), gives the background field on the polydisc of the radius `C_d (a₈/C_d) = a₈`, which
  is a field of moves (`RetainedVariational.IsBackgroundFieldOn.isStepMoveField`).
* **The block size.**  The bound `M ≥ M_c` is that of `Kd`; the setting of the step may carry
  another bound.

## References

* Core, `prop:action-fluctuation`, `def:step-setting` and the remark after it,
  `thm:background-field`(ii)–(iv), `eq:background-bounds`, `eq:background-derivative`,
  `thm:minimiser`(i), (ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Finset (univ)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}

namespace BackgroundFieldNumbers

/-- **`prop:action-fluctuation` at the numbers of `thm:background-field`** (Core,
`prop:action-fluctuation`, with `thm:background-field`(ii)–(iv), `eq:background-bounds` and
`eq:background-derivative`): let `Kd` be numbers for which `thm:background-field` holds on the
torus with the block size `M_c` (`IsTorusBackgroundField`), and `K` numbers at which
`thm:minimiser` holds (`MinimiserConstants.IsMinimalOrbit`).  There are a radius `a₈ > 0` of the
moves and a bound `ε₀ > 0` on `ε₁` with the following property.  For every sequence `D` which fits
`K`, with the block size `M ≥ M_c`, in the setting of a step of the order `n` with the numbers `K`
and `ε₁ ≤ ε₀` (`DomainSeq.IsStepSetting`), every minimal configuration `U` of the new sequence for
the data `V` has a field `𝓗` of the moves of the layer `n` with the properties of
`DomainSeq.IsStepMoveField` on the polydisc `‖B'‖_∞ < a₈`, with the constant `Kd.B₆` and the rate
`Kd.δ₂` of `thm:background-field`(iv).

The proof: `U` is minimal for the old sequence `D.truncate n` and the data `V_o` with `M^n(U)` on
the layer `n` (`DomainSeq.IsStepSetting.isMinimal_truncate_update`), which are regular with the
constant `(1 + 2B₃) ε₁ ≤ a₈/C_d` (`DomainSeq.IsStepSetting.isRegularData_truncate_update`); the
old sequence fits `K` (`DomainSeq.FitsBlock.truncate`), so `thm:minimiser` holds for it, and
`IsTorusBackgroundField` at the radius `a₈` gives the background field on the polydisc of the
radius `C_d max(a₈/C_d, a₈/C_d) = a₈`, a field of moves
(`RetainedVariational.IsBackgroundFieldOn.isStepMoveField`).

The step setting may carry its own bound `M'_c` on the block size; the bound `M ≥ M_c` of `Kd` is
a hypothesis of its own. -/
theorem IsTorusBackgroundField.exists_isStepMoveField {βb : ℝ} {Kd : BackgroundFieldNumbers}
    {Mc : ℕ} (hKd : Kd.IsTorusBackgroundField hG L βb Mc) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ a₈ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R}, K.Fits D → Mc ≤ S.L ^ e →
      ∀ {Mc' n : ℕ} (hn : n ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG K.a₀v K.a₁v K.B₃ Mc' n V ε₁ → ε₁ ≤ ε₀ →
        ∀ {U : GField G S.size}, IsMinimal hr D univ hG K.a₀v V (SupportField.restrict univ U) →
        ∃ 𝓗, D.IsStepMoveField hr hG K.a₀v K.a₁v n hn V U a₈ Kd.B₆ Kd.δ₂ 𝓗 := by
  obtain ⟨aV0, -, B₃', hB₃', hbg⟩ := hKd
  obtain ⟨c, hc, hbg⟩ := hbg hr hK
  have hCd := Kd.one_le_Cd
  have hB₃ := K.one_le_B₃
  -- the radius `a₈ = c` and the bound `ε₀ = min(c/C_d, a^v_0) / (1 + 2B₃)`
  set m := min (c / Kd.Cd) K.a₀v with hm
  have hm0 : 0 < m := lt_min (div_pos hc (by linarith)) K.a₀v_pos
  refine ⟨c, hc, m / (1 + 2 * K.B₃), div_pos hm0 (by linarith),
    fun {S e he R} _ {D} hfit hMc {Mc' n} hn {V ε₁} hset hε₁ {U} hU ↦ ?_⟩
  have hRM := hfit.two_mul_L_le
  have hold := hK.minimalOrbit_univ (hfit.truncate n)
  have hc₂ := hfit.a₀v_le_regAvgSmallConst
  have hε0 := hset.nonneg
  have hε₁a := hset.le_a₁v_of_one_le hB₃
  -- `ε₁ ≤ m`, `2 B₃ ε₁ ≤ m`
  rw [le_div_iff₀ (by linarith)] at hε₁
  have hmax : max K.B₃ 0 = K.B₃ := max_eq_left (by linarith)
  have hα : max K.B₃ 0 * ε₁ ≤ m := by rw [hmax]; nlinarith
  have hεo : max ε₁ (2 * (max K.B₃ 0 * ε₁)) ≤ m := max_le (by nlinarith) (by rw [hmax]; nlinarith)
  have hαa : max K.B₃ 0 * ε₁ ≤ K.a₀v := hα.trans (min_le_right _ _)
  -- `U` is minimal for the old sequence, whose data are regular with `c / C_d`
  have hmin := hset.isMinimal_truncate_update hRM hn hold hε₁a hαa (hαa.trans hc₂) hU
  have hVo := (hset.isRegularData_truncate_update hRM hn hε₁a (hαa.trans hc₂) hU).mono
    (hεo.trans (min_le_left _ _))
  obtain ⟨ha₁, havg, -, ha₀, -, φ, w, hφ⟩ := hbg (D.truncate n) (hfit.truncate n) hMc
    hset.twentySeven_le_R (div_le_self hc.le hCd) hVo hmin hc.le le_rfl
  rw [max_self] at hφ ha₁ havg ha₀
  rw [mul_div_cancel₀ c Kd.Cd_pos.ne'] at hφ
  have hε' : 0 ≤ Kd.Cd' * (c / Kd.Cd) := mul_nonneg Kd.Cd'_pos.le (div_nonneg hc.le Kd.Cd_nonneg)
  exact ⟨_, hφ.isStepMoveField hRM hn hold Kd.B₆_nonneg hε' ha₁ havg
    (mul_nonneg (by linarith) hε') ha₀ (ha₀.trans hc₂)⟩

end BackgroundFieldNumbers

end CoreLean.WilsonLoop
