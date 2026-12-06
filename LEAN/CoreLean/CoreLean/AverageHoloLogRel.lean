import CoreLean.AverageHolo

/-!
# The exponent of a configuration relative to a reference configuration

Near a configuration `V₀`, every configuration `V` is `e^{iL(V)} V₀` (`AverageHolo.moveC`), with
`L(V) = (1/i) Log(V V₀⁻¹)` the exponent of `V` relative to `V₀` (`logRel`), which depends
continuously on `V` at `V₀` and vanishes there.  A map of the configurations is therefore
continuous at `V₀` as soon as its composite with `p ↦ e^{ip} V₀` is continuous at `p = 0`, which is
how the continuity in the configuration of the averages and of the maps built on them is obtained
from their analyticity along `p ↦ e^{ip} V₀`.

## Main definitions

* `CoreLean.RetainedUnit.logRel`: the exponent `L(V) = (1/i) Log(V V₀⁻¹)`.

## Main statements

* `CoreLean.RetainedUnit.continuousAt_logRel`, `logRel_self`: `L` is continuous at `V₀`, where it
  vanishes.
* `CoreLean.RetainedUnit.moveC_logRel`, `eventually_near_one`: `e^{iL(V)} V₀ = V` for `V` near `V₀`.
-/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open AxialReference AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section ConfigContinuity

variable {n : ℕ}

/-- `V ↦ V(b) V₀(b)⁻¹` is continuous, as a matrix, at every bond `b = (ν, z)`. -/
lemma continuous_relBond (V₀ : Config N n) (ν : Fin 4) (z : Site n) :
    Continuous fun V : Config N n => (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) :=
  Units.continuous_val.comp (Continuous.mul (f := fun V : Config N n => V ν z)
    (g := fun _ => (V₀ ν z)⁻¹) (by fun_prop) continuous_const)

/-- `L(V) = (1/i)Log(V V₀⁻¹)`, the exponent of `V` relative to `V₀`. -/
def logRel (V₀ V : Config N n) : Form1 N n := fun ν z =>
  (1 / Complex.I : ℂ) • LogM (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat)

/-- The exponent of `V₀` relative to itself vanishes. -/
lemma logRel_self (V₀ : Config N n) : logRel V₀ V₀ = 0 := funext fun ν => funext fun z => by
  simp only [logRel, mul_inv_cancel, Units.val_one, AxialReference.LogM_one, smul_zero,
    Pi.zero_apply]

/-- The exponent relative to `V₀` is continuous at `V₀`. -/
lemma continuousAt_logRel (V₀ : Config N n) : ContinuousAt (logRel V₀) V₀ := by
  have h1 : ContinuousOn (LogM (N := N)) {W | ‖W - 1‖ < 1} := analyticOnNhd_LogM.continuousOn
  refine continuousAt_pi.2 fun ν => continuousAt_pi.2 fun z => ?_
  have h2 := continuous_relBond V₀ ν z
  have h3 : ContinuousAt (LogM (N := N)) (((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) := by
    refine h1.continuousAt (IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    · change ‖(((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1
      rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos
  exact (ContinuousAt.comp (g := LogM (N := N))
    (f := fun V : Config N n => (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat))
    (x := V₀) h3 h2.continuousAt).const_smul (1 / Complex.I : ℂ)

/-- `e^{iL(V)}V₀ = V` when every `V V₀⁻¹` lies within `1` of `id`. -/
lemma moveC_logRel {V₀ V : Config N n}
    (hV : ∀ ν z, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1) :
    moveC V₀ (logRel V₀ V) = V := funext fun ν => funext fun z => by
  apply Units.ext
  have hV' : ‖((V ν z : GLN) : Mat) * (((V₀ ν z)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    have := hV ν z; rwa [Units.val_mul] at this
  simp only [moveC, logRel, Units.val_mul, expU_val, smul_smul]
  rw [show Complex.I * (1 / Complex.I) = 1 by field_simp, one_smul, exp_LogM hV', mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Near `V₀`, every `V V₀⁻¹` lies within `1` of `id`, so that `e^{iL(V)}V₀ = V`
(`moveC_logRel`). -/
lemma eventually_near_one [NeZero n] (V₀ : Config N n) :
    ∀ᶠ V in 𝓝 V₀, ∀ ν z, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1 := by
  have : ∀ ν z, ∀ᶠ V in 𝓝 V₀, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1 := fun ν z => by
    have hc : Continuous fun V : Config N n => ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ :=
      ((continuous_relBond V₀ ν z).sub continuous_const).norm
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    change ‖(((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1
    rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos
  exact Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun z => this ν z

end ConfigContinuity

end RetainedUnit
end CoreLean
