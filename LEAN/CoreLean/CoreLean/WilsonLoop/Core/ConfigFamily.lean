module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrand

/-!
# Families of operators along a map into the configurations

Supplement `S-sec:symbols`, "Cosets" and "Symbols": near the trivial configuration the functionals
of the levels are coset sums `Σ_{𝒪 ≠ ℤp} log det A(c(x))_𝒪` of the blocks of operators `A(U)` of
a configuration `U`, read along a map `x ↦ c(x)` from the fields to the configurations: the
configuration `e^{ib}` of the bare torus (`bareFamily`, `Core/BareFibreIntegrand.lean`), or the
configuration `U(B)` in the Landau gauge of the top level of the chain
(`Core/LevelFibreIntegrand.lean`).  This file states once, for any map `c`, the passage from such
an operator to the one-loop integrand of its coset sum.

## Main definitions

* `configFamily c A`: the family `x ↦ A(c(x))` of a map `A` of the configurations, as continuous
  linear maps.

## Main statements

* `analyticAt_configFamily`, `isUnit_configFamily_iff`: the family is analytic where its values
  are, and invertible where `A(c(x))` is.
* `eventually_isUnit_comp_planeWaveAverage`: an analytic family of operators invertible at `0`
  stays invertible at the averaged fields `P_q x` for `x` near `0`.
* `hasPlaneWaveFibreSum_sum_log_det_configFamily`: **if `x ↦ A(c(x))` is analytic at `0`, `A(c(0))`
  is invertible and `A(c(P_q x))` commutes with `T_p` for `x` near `0`, then
  `x ↦ Σ_{𝒪 ≠ ℤp} log det A(c(P_q x))_𝒪` has the one-loop integrand of the family as sum over the
  fibres**, with the inverse of `A(c(0))` as block inverse;
  `hasPlaneWaveFibreSum_sum_log_det_configFamily_of_subset`: the same for a coset sum over a set of
  pairs, with the integrand on the characters of these pairs.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-eq:two-brackets`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

section Family

variable {C F V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The family of a map of the configurations along a map `c` into the configurations**:
`x ↦ A(c(x))`, as a continuous linear map.  With `c(b) = e^{ib}` on the bare torus it is
`bareMapFamily`; with the configuration `U(B)` in the Landau gauge of the top level of the chain it
gives the families of the operators of the levels (`ZeroCouplingSetting.levelCovarianceFamily`,
`ZeroCouplingSetting.levelGhostFamily`). -/
def configFamily (c : F → C) (A : C → V →ₗ[ℝ] W) (x : F) : V →L[ℝ] W :=
  LinearMap.toContinuousLinearMap (A (c x))

@[simp]
theorem coe_configFamily (c : F → C) (A : C → V →ₗ[ℝ] W) (x : F) :
    (configFamily c A x : V →ₗ[ℝ] W) = A (c x) :=
  rfl

@[simp]
theorem configFamily_apply (c : F → C) (A : C → V →ₗ[ℝ] W) (x : F) (v : V) :
    configFamily c A x v = A (c x) v :=
  rfl

/-- The family along `c ∘ g` is the family along `c` composed with `g`. -/
theorem configFamily_comp {F' : Type*} (c : F → C) (g : F' → F) (A : C → V →ₗ[ℝ] W) :
    configFamily (c ∘ g) A = configFamily c A ∘ g :=
  rfl

/-- **The family is analytic where its values are** (`analyticAt_toContinuousLinearMap_iff`). -/
theorem analyticAt_configFamily [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F → C}
    {A : C → V →ₗ[ℝ] W} {x₀ : F} (hA : ∀ v, AnalyticAt ℝ (fun x ↦ A (c x) v) x₀) :
    AnalyticAt ℝ (configFamily c A) x₀ :=
  analyticAt_toContinuousLinearMap_iff.2 hA

/-- **The family is invertible where `A(c(x))` is**: `LinearMap.toContinuousLinearMap` is an
algebra equivalence on the operators of a finite-dimensional space. -/
theorem isUnit_configFamily_iff {c : F → C} {A : C → Module.End ℝ V} {x : F} :
    IsUnit (configFamily c A x) ↔ IsUnit (A (c x)) :=
  isUnit_map_iff (Module.End.toContinuousLinearMap V) _

/-- **The inverse of the family is the inverse of the operators**
(`ContinuousLinearMap.coe_ringInverse`). -/
@[simp]
theorem coe_ringInverse_configFamily (c : F → C) (A : C → Module.End ℝ V) (x : F) :
    ((Ring.inverse (configFamily c A x) : V →L[ℝ] V) : V →ₗ[ℝ] V) = Ring.inverse (A (c x)) :=
  ContinuousLinearMap.coe_ringInverse _

end Family

section PlaneWave

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **An analytic family of operators invertible at `0` stays invertible at the averaged fields
`P_q x` for `x` near `0`** (`AnalyticAt.eventually_isUnit_linearMap`,
`tendsto_planeWaveAverage_nhds_zero`). -/
theorem eventually_isUnit_comp_planeWaveAverage {f : (Fin 4 × Site K → E) → Module.End ℝ V}
    (hf : ∀ v, AnalyticAt ℝ (fun x ↦ f x v) 0) (hu : IsUnit (f 0)) (q : Site K) :
    ∀ᶠ x in 𝓝 0, IsUnit (f (planeWaveAverage E q x)) :=
  (tendsto_planeWaveAverage_nhds_zero E q).eventually (AnalyticAt.eventually_isUnit_linearMap hf hu)

/-- **A coset sum of `log det` over a set of pairs of an operator along a map into the
configurations has the one-loop integrand of its family on the characters of these pairs as sum
over the fibres** (Supplement `S-sec:symbols`, "Cosets" and "Symbols", pair by pair): if
`x ↦ A(c(x))` is analytic at `0`, `A(c(0))` is invertible, and `A(c(P_q x))` commutes with `T_p`
for `x` near `0`, then for a set `s` of pairs `𝒪 ≠ ℤp`,
`x ↦ Σ_{𝒪 ∈ s} log det A(c(P_q x))_𝒪` is of class `C²` at `0` and its symbol at `q` is
`K⁻⁴ Σ_χ 𝓜(χ)` over the characters `χ` of the pairs of `s`, `𝓜` the one-loop integrand of
`configFamily c A` with the inverse of `A(c(0))` as block inverse
(`hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset`). -/
theorem hasPlaneWaveFibreSum_sum_log_det_configFamily_of_subset {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {σ : Representation ℂ (Multiplicative (Site K)) W} {e : RealForm V W}
    (hρσ : e.IsComplexification ρ σ) {c : (Fin 4 × Site K → E) → C} {A : C → Module.End ℝ V}
    (hA : ∀ v, AnalyticAt ℝ (fun x ↦ A (c x) v) 0) (hu : IsUnit (A (c 0))) {q : Site K}
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ (planeWave q) (A (c (planeWaveAverage E q x))))
    {s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (hs : s ⊆ (planeWave q).nonzeroBlochPairs) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ j ∈ s, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (c (planeWaveAverage E q x))) j))) q
      ({χ | (planeWave q).blochPair χ ∈ s}.indicator
        (blochFibreIntegrand σ e (Ring.inverse (configFamily c A 0)) (configFamily c A) q)) :=
  hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset hρσ
    (analyticAt_configFamily hA).contDiffAt hk (isUnit_configFamily_iff.2 hu) hs

/-- **A coset sum of `log det` of an operator along a map into the configurations has the one-loop
integrand of its family as sum over the fibres** (Supplement `S-sec:symbols`, "Cosets" and
"Symbols"): `hasPlaneWaveFibreSum_sum_log_det_configFamily_of_subset` on all the pairs
`𝒪 ≠ ℤp`. -/
theorem hasPlaneWaveFibreSum_sum_log_det_configFamily {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {σ : Representation ℂ (Multiplicative (Site K)) W} {e : RealForm V W}
    (hρσ : e.IsComplexification ρ σ) {c : (Fin 4 × Site K → E) → C} {A : C → Module.End ℝ V}
    (hA : ∀ v, AnalyticAt ℝ (fun x ↦ A (c x) v) 0) (hu : IsUnit (A (c 0))) {q : Site K}
    (hk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ (planeWave q) (A (c (planeWaveAverage E q x)))) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ j ∈ (planeWave q).nonzeroBlochPairs, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (c (planeWaveAverage E q x))) j))) q
      (blochFibreIntegrand σ e (Ring.inverse (configFamily c A 0)) (configFamily c A) q) :=
  (hasPlaneWaveFibreSum_sum_log_det_configFamily_of_subset hρσ hA hu hk subset_rfl)
    |>.of_indicator_nonzeroBlochPairs

end PlaneWave

end CoreLean.WilsonLoop
