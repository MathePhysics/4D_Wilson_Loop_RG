module

public import CoreLean.WilsonLoop.Core.DensityHistories
public import CoreLean.WilsonLoop.Core.TermFibre
public import CoreLean.WilsonLoop.Core.TermConstruction

/-!
# The reduced integrand of a term
-/


@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}


namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} (f : t.ComponentForm)

variable {f}

variable (f)

end DensityTerm.ComponentForm


namespace CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}

variable {S : DensitySpaces N C}

end CoreTerm


namespace CoreTerm

variable [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G)

/-- **The integrand with the test function divided out** (Core, the proof of `lem:step-term`,
"The integrand as a function of `V_n`": the function under the operation is `χ_n(Ω_n) Φ(V_n)`):
`F/χ_n(Ω_n)`, which is `0` where `χ_n(Ω_n) = 0` (`div_zero`).  On a term of a density it is the
function `Φ = w e^{𝒲(U_n) − E}` (`IsDensityTerm.reducedIntegrand_eq`); on a term whose integrand
carries a further factor `W`, as the terms of the numerator of [WL] `eq:numerator-integral` do, it
is `Φ W` (`reducedIntegrand_mulIntegrand`).  The step of a term reads it
(`CoreTerm.stepTermIntegrand`). -/
def reducedIntegrand (x : t.Field) : ℂ :=
  t.integrand x / t.testFunction c x

/-- The reduced integrand is Borel: the integrand and the test function are. -/
@[fun_prop]
theorem measurable_reducedIntegrand : Measurable (t.reducedIntegrand c) :=
  t.measurable_integrand.div (Complex.measurable_ofReal.comp (t.measurable_testFunction c))

variable {t c}

/-- **Where `χ_n(Ω_n) = 1`, `Φ` is the integrand** (Core, `def:density`, `eq:density`). -/
theorem reducedIntegrand_of_testFunction_eq_one {x : t.Field} (h : t.testFunction c x = 1) :
    t.reducedIntegrand c x = t.integrand x := by
  simp [reducedIntegrand, h]

theorem reducedIntegrand_apply (x : t.Field) :
    t.reducedIntegrand c x = t.integrand x / t.testFunction c x :=
  rfl

variable (t c) in
/-- **The integrand of a term is carried by its history set and by the support of `χ_n(Ω_n)`**
(Core, `def:density`(iv), `eq:density`: the integrand is `χ_n(Ω_n) Φ`, with `Φ = 0` off the
fields whose data have a history): at every field at which the integrand does not vanish, the
field lies in the history set and `χ_n(Ω_n)` does not vanish.  A term of a density has it
(`IsDensityTerm.hasHistorySupport`), and so has every term obtained from one by multiplying its
integrand (`HasHistorySupport.mulIntegrand`). -/
def HasHistorySupport : Prop :=
  ∀ x, t.integrand x ≠ 0 → x ∈ t.history ∧ t.testFunction c x ≠ 0

open scoped ComplexOrder in
/-- **The reduced integrand of a positive term is nonnegative**: the integrand is, and
`χ_n(Ω_n) ≥ 0`. -/
theorem reducedIntegrand_nonneg (h : t.IsPositive) (x : t.Field) :
    0 ≤ t.reducedIntegrand c x := by
  exact div_nonneg (h x) (Complex.zero_le_real.2 (t.testFunction_mem_Icc c x).1)

variable (W : t.Field → ℂ) (hW : Measurable W)

/-- **The reduced integrand of a term with a further factor `W` is the reduced integrand times
`W`** (`testFunction_mulIntegrand`). -/
theorem reducedIntegrand_mulIntegrand (x : t.Field) :
    (t.mulIntegrand W hW).reducedIntegrand c x = t.reducedIntegrand c x * W x := by
  rw [reducedIntegrand_apply]
  exact mul_div_right_comm _ _ _

/-- Multiplying the integrand keeps it carried by the history set and the support of
`χ_n(Ω_n)`. -/
theorem HasHistorySupport.mulIntegrand (h : t.HasHistorySupport c) :
    (t.mulIntegrand W hW).HasHistorySupport c := fun x hx ↦
  h x (left_ne_zero_of_mul (show t.integrand x * W x ≠ 0 from hx))

/-- Multiplying the integrand keeps the histories of the data: it changes neither the history set
nor the data nor the formation. -/
theorem HasHistories.mulIntegrand {c : OperationConstants C G} (h : t.HasHistories c) : (t.mulIntegrand W hW).HasHistories c :=
  h

variable {D : DensityCouplings N C} {S : DensitySpaces N C}

/-- **The integrand of a term of a density is carried by its history set and the support of
`χ_n(Ω_n)`** (Core, `def:density`(iv), `eq:density`: the integrand is `χ_n(Ω_n) e^{𝒲(U_n) − E}` on
the history set and vanishes off it). -/
theorem IsDensityTerm.hasHistorySupport (ht : t.IsDensityTerm c D S) : t.HasHistorySupport c :=
  fun x hx ↦ by
    rw [ht.integrand_eq] at hx
    have h := Set.mem_of_indicator_ne_zero hx
    rw [Set.indicator_of_mem h] at hx
    exact ⟨h, fun h0 ↦ hx (by beta_reduce; rw [h0, coreIntegrand_zero_left])⟩

end CoreTerm


namespace DensityTerm.ComponentForm

variable [NeZero N] {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)
  (D : DensityCouplings N C)

variable {f c D}

variable (f c) in
/-- **The reduced integrand as a function of `V_n`**, at fixed fields `φ` of the components of
`Z_n`: `CoreTerm.reducedIntegrand` at the field of the term with the fields `φ` and the block field
`V` on the Haar bonds (the companion of `fibreExpExponent`, which it is on a term of a density,
`IsDensityTerm.fibreReducedIntegrand_eq`). -/
def fibreReducedIntegrand (φ : f.Fields) (V : GField G (C.cellNum n)) : ℂ :=
  t.reducedIntegrand c (f.fibrePoint φ (GField.restrict t.haarBonds V))

theorem fibreReducedIntegrand_toBlock (x : t.Field) :
    f.fibreReducedIntegrand c (f.split x).2 (t.toBlock x) = t.reducedIntegrand c x := by
  rw [fibreReducedIntegrand, fibrePoint_restrict_toBlock]

variable (f c) in
/-- The reduced integrand is a Borel function of `V_n` at fixed fields of the components. -/
theorem measurable_fibreReducedIntegrand_right (φ : f.Fields) :
    Measurable (f.fibreReducedIntegrand c φ) :=
  (t.measurable_reducedIntegrand c).comp
    ((f.measurable_fibrePoint_right φ).comp (GField.measurable_restrict _))

end DensityTerm.ComponentForm


namespace CoreTerm

open DensityTerm.ComponentForm

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {S : DensitySpaces N C}

end CoreTerm


namespace DensityTerm.ComponentForm

variable {t : CoreTerm C G n} (f : t.ComponentForm)

namespace StateLocal

variable {f}

end StateLocal

end DensityTerm.ComponentForm


namespace Density

end Density

end WilsonLoop

end CoreLean
