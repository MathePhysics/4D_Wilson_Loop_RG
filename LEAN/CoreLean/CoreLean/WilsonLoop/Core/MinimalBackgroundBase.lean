module

public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.TorusProblemBridge

/-!
# A minimal configuration of the torus is upstream's regular, minimal and critical base

At numbers at which `thm:minimiser` holds on the torus (`MinimalOrbit`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`), a minimal configuration `U` of data `V` regular with a
constant `ε` lies in `𝔘(B₃ε)` (`thm:minimiser`(i), with the orbit (i′):
`MinimalOrbit.mem_regularFields_of_isMinimal`, `Core/MinimalOrbitRegular.lean`), and is critical.
On the torus our problem is upstream's (`Core/TorusProblemBridge.lean`), so the configuration of
`U` is upstream's regular field (`RetainedGauge.RegularField`), minimal field
(`RetainedVariational.MinimalField`) and critical field (`RetainedVariational.CriticalField`), and
`(V, U)` is a base of upstream's background field (`RetainedVariational.IsBackgroundBase`).  These
are read both at the background `U_{n+1}` of a step (`Core/StepDataBridge.lean`) and at the base
of the background field (`Core/BackgroundBaseBridge.lean`).

## Main statements

* `CoreLean.WilsonLoop.MinimalOrbit.regularField_of_isMinimal`,
  `CoreLean.WilsonLoop.MinimalOrbit.criticalField_of_isMinimal`: a minimal configuration of the
  torus is upstream's regular field with the constant `B₃ε` and upstream's critical field.
* `CoreLean.WilsonLoop.MinimalOrbit.isBackgroundBase`: a minimal configuration of the torus makes
  its data upstream's base, with the same numbers `a^v_0`, `B₃`.

## References

* Core `thm:minimiser`(i), (ii), `thm:background-field`, `def:regular-data`, `def:minimal`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}

omit [NeZero N] in
/-- **A minimal configuration of the torus is upstream's regular field with the constant `B₃ε`**
(Core, `thm:minimiser`(i)): for `B₃ ≥ 0` and data regular on the torus with `0 ≤ ε ≤ a^v_1`
(`MinimalOrbit.mem_regularFields_of_isMinimal`, `restrict_univ_mem_regularFields_iff`). -/
theorem MinimalOrbit.regularField_of_isMinimal (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃)
    (hB₃ : 0 ≤ B₃) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hV : IsRegularData hr D Finset.univ V ε) {U : GField G S.size}
    (hU : IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ U)) :
    RetainedGauge.RegularField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) (B₃ * ε) :=
  (restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃ hε) U).1
    (H.mem_regularFields_of_isMinimal hε hεa hV hU)

/-- **A minimal configuration of the torus is upstream's critical field** (Core, `def:minimal`(i),
`thm:minimiser`(ii)): for data regular on the torus with `0 ≤ ε ≤ a^v_1`, the minimal fields are
critical (`MinimalOrbit.isCritical_of_isMinimal`), and a critical field of the torus is upstream's
(`IsCritical.criticalField_cast`). -/
theorem MinimalOrbit.criticalField_of_isMinimal (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃)
    {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hV : IsRegularData hr D Finset.univ V ε) {U : GField G S.size}
    (hU : IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ U)) :
    RetainedVariational.CriticalField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) :=
  (H.isCritical_of_isMinimal hε hεa hV hU).criticalField_cast

/-- **A minimal configuration of the torus makes its data a base** (Core, `thm:minimiser`(i),
`thm:background-field`; upstream's `RetainedVariational.IsBackgroundBase`): at numbers at which
`thm:minimiser` holds on the torus (`MinimalOrbit`), with `0 ≤ a^v_0 ≤ c₂` and `B₃ ≥ 0`, for data
`V` regular on the torus with a constant `0 ≤ ε ≤ a^v_1`, `ε ≤ α_M`, and a minimal configuration
`U` of `V`, the data `V` on the bonds of the layers (`Data.toLayer`) and `U` are a base of
upstream's background field on `D.toSeqDom` with the numbers `a^v_0`, `B₃` and the constant
`ε`.  The data are regular there (`isRegularData_univ_iff_of_le_avgDomainConst`), `U` is
upstream's regular field with the constant `B₃ε` (`MinimalOrbit.regularField_of_isMinimal`),
minimal (`isMinimal_restrict_univ_iff`) and critical (`MinimalOrbit.criticalField_of_isMinimal`). -/
theorem MinimalOrbit.isBackgroundBase (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hεM : ε ≤ avgDomainConst N r S.L) (hV : IsRegularData hr D Finset.univ V ε)
    {U : GField G S.size} (hU : IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ U)) :
    RetainedVariational.IsBackgroundBase D.toSeqDom hG a₀v B₃ ε (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) where
  nonneg := hε
  regularData := (isRegularData_univ_iff_of_le_avgDomainConst hr hRM hεM).1 hV
  mem_carrier := V.toLayer_mem D
  regularField := H.regularField_of_isMinimal hB₃ hε hεa hV hU
  minimalField := (isMinimal_restrict_univ_iff hr hRM hG ha₀ hc₀ U).1 hU
  criticalField := H.criticalField_of_isMinimal hε hεa hV hU

end CoreLean.WilsonLoop
