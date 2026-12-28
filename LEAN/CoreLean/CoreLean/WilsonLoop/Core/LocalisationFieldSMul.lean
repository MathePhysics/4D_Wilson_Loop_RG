module

public import CoreLean.WilsonLoop.Core.LocalisationLocality

/-!
# A field of the localisation expansion times a constant

A real multiple `c • 𝐇` of a field of the localisation expansion (`LocalisationField`, [WL]
`sec:localisation-expansion`) is a field of the localisation expansion on the same polydisc, with
the constant `|c| C_𝐇`, and it is local whenever `𝐇` is (`LocalisationField.IsLocal`).  The change
of units is the use: the field of a chart of the field with parameters is in the units of the step
`n`, `a_n 𝓗_n` (`LocalisationChart.field`), while the moves `e^{ia₀𝓗}` of the fluctuation read the
field `𝓗_n` in the units of the fine lattice, `a_n⁻¹` times it.

## Main definitions

* `LocalisationField.constSMul`: the field `c • 𝐇`.

## Main statements

* `LocalisationField.IsLocal.constSMul`: `c • 𝐇` is local when `𝐇` is.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion`, (b), (c).
-/

@[expose] public section

open Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace LocalisationField

variable {N n m : ℕ} [NeZero n] [NeZero m] {G : GaugeGroup N} {ι : Type*} [Fintype ι]
  (H : LocalisationField G n m ι) (c : ℝ)

/-- **A real multiple of a field of the localisation expansion** ([WL]
`sec:localisation-expansion`): `c • 𝐇` on the polydisc of `𝐇`, with the constant `|c| C_𝐇`.  It
has values in `𝔤^c` at fields with values in `𝔤^c` since `𝔤^c` is closed under real multiples
(`GaugeGroup.ofReal_smul_mem_lieC`). -/
def constSMul : LocalisationField G n m ι where
  toFun s B' := (c : ℂ) • H s B'
  paramRadius := H.paramRadius
  fieldRadius := H.fieldRadius
  normConst := |c| * H.normConst
  one_lt_paramRadius := H.one_lt_paramRadius
  fieldRadius_pos := H.fieldRadius_pos
  normConst_nonneg := mul_nonneg (abs_nonneg c) H.normConst_nonneg
  differentiableOn := H.differentiableOn.const_smul (c : ℂ)
  mem_lieC s B' hs hB hB' μ x := GaugeGroup.ofReal_smul_mem_lieC (H.mem_lieC s B' hs hB hB' μ x) c
  norm_le s B' hs hB := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.norm_le s B' hs hB) (abs_nonneg c)
  toFun_zero_left B' hB := by
    rw [H.toFun_zero_left B' hB, smul_zero]

@[simp]
theorem constSMul_apply (s : ι → ℂ) (B' : Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ) :
    H.constSMul c s B' = (c : ℂ) • H s B' :=
  rfl

@[simp]
theorem paramRadius_constSMul : (H.constSMul c).paramRadius = H.paramRadius :=
  rfl

@[simp]
theorem fieldRadius_constSMul : (H.constSMul c).fieldRadius = H.fieldRadius :=
  rfl

@[simp]
theorem normConst_constSMul : (H.constSMul c).normConst = |c| * H.normConst :=
  rfl

@[simp]
theorem domain_constSMul : (H.constSMul c).domain = H.domain :=
  rfl

variable {H} [DecidableEq ι] in
/-- **A real multiple of a local field is local** ([WL] `sec:localisation-expansion`(b)): it
vanishes where `𝐇` does, and on a component it reads what `𝐇` reads. -/
theorem IsLocal.constSMul {Γ : SimpleGraph ι} {Δ : Fin 4 → Site n → ι} {Δ' : Fin 4 → Site m → ι}
    (hH : H.IsLocal Γ Δ Δ') : (H.constSMul c).IsLocal Γ Δ Δ' where
  vanishesOutside _ _ _ hp hs μ x hx := by
    rw [constSMul_apply, Pi.smul_apply, Pi.smul_apply, hH.vanishesOutside hp hs μ x hx, smul_zero]
  toFun_congr _ _ _ _ _ _ hp hp' hs hs' hY hst hBB μ x hx := by
    rw [constSMul_apply, constSMul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, hH.toFun_congr hp hp' hs hs' hY hst hBB μ x hx]

end LocalisationField

end CoreLean.WilsonLoop

end
