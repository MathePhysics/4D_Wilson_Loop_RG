module

public import CoreLean.Hessian
public import CoreLean.RelativeAverageG
public import CoreLean.WilsonLoop.Core.HessianContinuous

/-!
# The holonomies, the curvature, `D^*_U` and the current depend continuously on the configuration

The parallel transport `U(γ) = U(b_1) ⋯ U(b_n)` along a path is a finite product of values of `U`
and of their inverses.  The curvature `F(U)_{μν}(x) = a⁻² π Im U(∂p_{μν}(x))` of a configuration
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:current`(i)) is formed from the plaquette
variables by `Im W = (W - W⁻¹)/(2i)` and the linear projection `π`; the difference
`(D^*_U F)_μ = Σ_{ν ≠ μ} D^*_{U,ν} F_{νμ}` (`def:differences`(ii)) is formed with `Ad` of the
values of `U`.  All of them depend continuously on the configuration, with the product topology on
`Config N n`, on every lattice (`n = 0` included) and at every complex spacing `a`; `D^*_U F`
jointly in `(U, F)`.  So does the current `J(U) = D^*_U F(U)` (`eq:current`), and its variants
with a part of the plaquettes (upstream's `RetainedVariational.supportCurrent`).

The statements are about continuous families `U : X → Config N n`, in the form used by
`fun_prop`, next to those of `Core/HessianContinuous.lean`.

## Main statements

* `CoreLean.continuous_hol_apply`: `U ↦ U(γ)` is continuous.
* `CoreLean.continuous_curv`: `U ↦ F(U)` is continuous.
* `CoreLean.continuous_Ds2`: `(U, F) ↦ D^*_U F` is continuous.
* `CoreLean.continuous_current`: `U ↦ J(U)` is continuous.

## Implementation notes

Upstream's `RetainedUnit.continuous_hol` takes `[NeZero n]`, which its proof does not need;
`continuous_hol_apply` is stated without it.

`CoreLean.WilsonLoop.continuous_current` (`Core/RegularFields.lean`), the continuity of the
current at a bond along the gauge fields, is the composite of `continuous_current` with
`GField.continuous_toConfig`.  Making it a one-line corollary is a pending deduplication: it is
left as it is because `Core/RegularFields.lean` has several hundred downstream modules.

## References

* Core, `def:current`, `eq:current`, `def:differences`(ii), `eq:backward-difference`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N} {X : Type*} [TopologicalSpace X]

/-- **The parallel transport `U(γ) = U(b_1) ⋯ U(b_n)` along a path is continuous in the
configuration.** -/
@[fun_prop]
theorem continuous_hol_apply {U : X → Config N n} (hU : Continuous U) (γ : List (Bond n)) :
    Continuous fun p ↦ (U p).hol γ := by
  unfold Config.hol
  exact continuous_list_prod _ fun b _ ↦ (RetainedUnit.continuous_val b).comp hU

/-- **The curvature depends continuously on the configuration** (Core, `def:current`(i):
`F(U)_{μν}(x) = a⁻² π Im U(∂p_{μν}(x))`). -/
@[fun_prop]
theorem continuous_curv (a : ℂ) (hG : G.LieInput) {U : X → Config N n} (hU : Continuous U) :
    Continuous fun p ↦ curv a hG (U p) := by
  refine continuous_pi fun μ ↦ continuous_pi fun ν ↦ continuous_pi fun x ↦ ?_
  exact ((RelativeAverage.piL hG).continuous.comp
    (continuous_imW (continuous_hol_apply hU (plaqPath μ ν x)))).const_smul ((a ^ 2)⁻¹)

/-- **`D^*_U F` depends continuously on the configuration and the `2`-form** (Core,
`def:differences`(ii): `(D^*_U F)_μ = Σ_{ν ≠ μ} D^*_{U,ν} F_{νμ}`). -/
@[fun_prop]
theorem continuous_Ds2 (a : ℂ) {U : X → Config N n} (hU : Continuous U) {F : X → Form2 N n}
    (hF : Continuous F) : Continuous fun p ↦ Ds2 a (U p) (F p) := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · exact continuous_Dbw_apply a hU ((continuous_apply μ).comp ((continuous_apply ν).comp hF)) ν x
  · exact continuous_const

/-- **The current `J(U) = D^*_U F(U)` depends continuously on the configuration** (Core,
`eq:current`). -/
@[fun_prop]
theorem continuous_current (a : ℂ) (hG : G.LieInput) {U : X → Config N n} (hU : Continuous U) :
    Continuous fun p ↦ current a hG (U p) :=
  continuous_Ds2 a hU (continuous_curv a hG hU)

end CoreLean
