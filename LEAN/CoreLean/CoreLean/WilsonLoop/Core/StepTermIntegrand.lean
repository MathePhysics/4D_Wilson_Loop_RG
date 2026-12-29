module

public import CoreLean.WilsonLoop.Core.StepFibreFactors
public import CoreLean.WilsonLoop.Core.StepNullSets
public import CoreLean.WilsonLoop.Core.StepTermExchange
public import CoreLean.WilsonLoop.Core.TermStepIdentity

@[expose] public section

/-!
# The term of a region as the operation of the step on the inner integral — `lem:step-term`

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The Gaussian
weight") writes, at a fibre `(W, V^{out}_n)` of the step identity and a region `(Ω_{n+1}, 𝖱, Λ)`,
the factors of the integrand over `A` as
`Φ(V_n) e^{-g_n⁻² 𝐆(Γ_{n+1}, V_n)} 𝒥/𝒥|_{A=0} = e^{𝒲(U_{n+1}) − E} exp(-½⟨A, Γ A⟩ + Θ(A))`
"wherever the other factors and `𝟏_reg` do not vanish. Indeed, there `χ_n(Ω_n) ≠ 0`", splits the
Gaussian weight with `Γ` positive definite on the inner fields, and concludes that the term of the
region is the operation `𝐓_{n+1}` of `def:step-operation` applied to
`χ_{n+1}(Ω_{n+1}) e^{𝒲(U_{n+1}) − E + E₀(Ω_{n+1})} 𝖨`.  This file proves this at every fibre,
from the factors of `Core/StepFibreFactors.lean`, and composes it with the identity of the step for
a term (`Core/TermStepIdentity.lean`).

## Main definitions

* `HistoryTests.StepIdentitySetting.regionInnerTerm`: the term of `(Ω_{n+1}, 𝖱, Λ)` at a fibre as
  `𝐓^{(n+1)}[e^{𝒲(U_{n+1}) − E} 𝖨]` of `eq:step-operation`.

## Main statements

* `HistoryTests.StepIdentitySetting.centralFactorIn_smul_regionChangeIntegral_eq`: the term of a
  region at a fibre is the integral over the outer variable of the inner integral.
* `HistoryTests.StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq`: **the term of a region
  is the operation of the step on the inner integral**, at every fibre `W ∈ 𝒲`.
* `CoreTerm.IsDensityTerm.ae_fibreExpExponent_stepField`: `Φ` of a fibre of a term is
  `e^{𝒲(U_n(A)) − E}` at almost every field of the step where `χ_n(Ω_n) ≠ 0`.
* `CoreTerm.IsDensityTerm.complexIntegral_eq_integral_regionInnerTerm`: **the step of a term of a
  density**, `eq:step-term` with `𝐓_{n+1}` in the form of `def:step-operation` applied to
  `e^{𝒲(U_{n+1}) − E} 𝖨`, the sums inside the integral over the fields of the components.

## Implementation notes

* **The route.**  The term of a region (`regionChangeTerm`) is split into the outer and the inner
  variable with the factors of the integrand over `A` as the function, which are integrable
  (`regionChangeIntegral_eq_setIntegral_outerPreDomain`); at each outer variable where the outer
  factor does not vanish, the inner integral of these factors is that of
  `ζ χ_n e^{𝒲(U_{n+1}) − E} exp(-½⟨A, Γ A⟩ + Θ(A))` (`regionInnerIntegral_congr`), and the latter
  is `𝖨` (`centralFactorIn_smul_regionInnerIntegral_eq`, which needs no integrability).  The
  function `exp(-½⟨A, Γ A⟩ + Θ(A))` is not known to be integrable, or measurable, on the whole
  domain (`Θ` reads the exponent of the term at `U_n(A)`); the route never asks it.
* **The history at `V_n(A)`.**  By the last statement of `def:density`(iv), almost every field at
  which `χ_n(Ω_n) ≠ 0` has a history (`IsDensityTerm.ae_history`), and the change of variables of
  the step maps null sets onto null sets (`StepIdentitySetting.ae_stepField`).  So `Φ` is
  `e^{𝒲(U_n(A)) − E}` at almost every field of the step, which is what the identity at a fibre asks
  (`outerFactor_smul_regionChangeTerm_eq_of_ae`), as in the Core.
* **The form of `𝐓_{n+1}`.**  The term is that of `def:step-operation`, with the Gaussian weight
  `e^{-½ S(A^out)}` and `|det DΨ_{n+1}|`, not the local form of `lem:change-terms`, and `𝖨` is not
  yet written as in `prop:inner-background` (ledger, `ours/different`, debt to the later steps).
* **The exponent of the term** is read at the fibre point `fibrePoint φ 1`: under `StateLocal` the
  exponent at a configuration is the same at every point of the fibre.

## References

* Core, `lem:step-term` and its proof ("The change of variables", "The Gaussian weight"),
  `def:step-operation`, `eq:step-operation`, `def:inner-integral`, `eq:inner-exponent`,
  `lem:gaussian-splitting`, `thm:unit-lattice`(i), `lem:old-tests`(i), (iii),
  `prop:boundary-change`(iii), `def:history`(ii), `def:density`(iv) and the remark after it.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The term of a region at a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk}
  {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}

/-- **At the inner fields which the integrand of a region reads, the fluctuation lies in the domain
and the tests of the step pass** (Core, the proof of `lem:step-term`, "The Gaussian weight" and
"The history"), at a choice `σ`, a field `W ∈ 𝒲` at which `χ_{n+1}(Ω_{n+1}) ≠ 0` and the hypotheses
of `prop:boundary-change` hold at the step of the fibre, and a union `Λ` in the start of the
cascade: where `A'^{out} ∈ 𝒜'_out`, the outer factor and `χ^{(n)}(Λ)` at `A^in + A'^{out}` do not
vanish, the fluctuation `A = A^in + A^{out}` satisfies `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, and if
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) ≠ 0` at `V_n(A)`, then `χ_n(Ω_n) ≠ 0` and the tests of the step
pass there (`labelTest_stepField_change_ne_zero`, `stepTestsPass_stepField_change`, at
`Ψ_{n+1}(A^in + A'^{out}) = A`, `change_innerOuterFluct`). -/
theorem innerOuterFluct_mem_fluctDomain_and_stepTestsPass {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : σ.R = R) {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region R)
    {t' : ℝ≥0∞} {Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG}
    (hAout : Aout ∈ (T.fibreStep σ w Vout).outerPreDomain Λ)
    (h0 : (T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ R) R
      (H.stepRadius O n) Aout ≠ 0)
    {Ain : σ.innerBonds Λ → LieSpace H.cubeTest.hG}
    (hχΛ : fluctPassProduct hk (H.ϑ n) (fluctMagnitude (T.fibreStep σ w Vout).g
      ((T.fibreStep σ w Vout).fluct (σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) ≠ 0) :
    σ.innerOuterFluct H.cubeTest.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout) ∈
        fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) ∧
      (T.zetaTestWeight σ w Vout
          (σ.innerOuterFluct H.cubeTest.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout)) ≠ 0 →
        H.labelTest ℓ ((T.fibreStep σ w Vout).stepField
          (σ.innerOuterFluct H.cubeTest.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout))) ≠ 0 ∧
        H.StepTestsPass ℓ σ ((T.fibreStep σ w Vout).stepField
          (σ.innerOuterFluct H.cubeTest.hG Λ Ain
            ((T.fibreStep σ w Vout).outerField Λ Aout)))) := by
  subst hR
  have hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ ℓ.stepInnerCubes σ \ σ.R :=
    CubeSystem.refine_subset_innerCubes_sdiff hΛ
  -- at the variable `A' = A^in + A'^out`, the weight of the region and `𝟏_dom(Ψ_{n+1}(A'))` do not
  -- vanish
  have hne := ne_of_eq_of_ne ((T.fibreStep σ w Vout).regionChangeIntegrand_innerOuterFluct hΛ Ain
    Aout hϑ t' hX σ.R fun _ ↦ (1 : ℝ)) (smul_ne_zero h0 (smul_ne_zero hχΛ one_ne_zero))
  obtain ⟨-, hrest⟩ := smul_ne_zero_iff.1 hne
  obtain ⟨hrcw, hind⟩ := smul_ne_zero_iff.1 hrest
  have hAdom := Set.mem_of_indicator_ne_zero hind
  have hAin : Ain ∈ boundaryDomain T.g := hS.fluctDomain_subset_boundaryDomain
    (CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero hϑ hχΛ)
  have hmem := (Set.ext_iff.1 ((T.fibreStep σ w Vout).innerOuterEquiv_preimage_preDomain hΛ)
    (Aout, Ain)).2 ⟨hAout, hAin⟩
  have hA' : σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain Aout ∈
      (T.fibreStep σ w Vout).preDomain :=
    (congrArg (· ∈ (T.fibreStep σ w Vout).preDomain)
      (Label.StepChoice.innerOuterEquiv_apply _ (Aout, Ain))).mp hmem
  have hch := (T.fibreStep σ w Vout).change_innerOuterFluct hΛ Ain Aout
  refine ⟨hch ▸ hAdom, fun hz ↦ ?_⟩
  have hz' := (congrArg (T.zetaTestWeight σ w Vout · ≠ 0) hch).mpr hz
  exact ⟨(congrArg (fun A ↦ H.labelTest ℓ ((T.fibreStep σ w Vout).stepField A) ≠ 0) hch).mp
      (T.labelTest_stepField_change_ne_zero hB hw hS hχ hA' hAdom hrcw hz'),
    (congrArg (fun A ↦ H.StepTestsPass ℓ σ ((T.fibreStep σ w Vout).stepField A)) hch).mp
      (T.stepTestsPass_stepField_change hB hw hS hχ hA' hAdom hrcw hz').1⟩

/-- **The integral over the inner variable at an outer variable is the inner integral** (Core, the proof of `lem:step-term`, "The Gaussian weight": "the
integral over `A^in` at a fixed outer variable is therefore the inner integral `𝖨` of `def:inner-integral`"), at a choice `σ`, a field `W ∈ 𝒲` at which
`χ_{n+1}(Ω_{n+1}) ≠ 0` and the hypotheses of `prop:boundary-change` hold at the step of the fibre, an outer variable of `𝒜'_out`, and a union `Λ` in the start
of the cascade with `Γ` positive definite on its inner fields, under `ϑ_n ≤ (π/2) C₁₂ ε_n`, for a function `Φ` which is `e^{𝒲(U_n(A)) − E}` at the fields
`V_n(A)`, `A = A^in + A^out`, of almost every inner variable at which `χ_n(Ω_n)` does not vanish. At an outer variable where the outer factor does not vanish,
the factors at `A` are `ζ χ_n e^{𝒲(U_{n+1}) − E} exp(-½⟨A, Γ A⟩ + Θ(A))` wherever `χ^{(n)}(Λ) ≠ 0` (`fluctFactor_eq_mul_exp`,
`labelTest_stepField_change_ne_zero`), and the integral over `A^in` is the inner integral (`centralFactorIn_smul_regionInnerIntegral_eq`). -/
theorem centralFactorIn_smul_outerFactor_smul_eq {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : σ.R = R) {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region R)
    (hΓ : ((T.fibreStep σ w Vout).innerGaussForm Λ).PosDef) (t' : ℝ≥0∞) {t : CoreTerm C G n}
    {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field)
    (hg : T.g ^ 2 = D.coupling n ^ 2) {Φ : GField G (C.cellNum n) → ℂ}
    {Aout : σ.outerBonds Λ → LieSpace (T.fibreStep σ w Vout).P.hG} (hAout : Aout ∈ (T.fibreStep σ w Vout).outerPreDomain Λ)
    (hΦ : ∀ᵐ Ain : σ.innerBonds Λ → LieSpace (T.fibreStep σ w Vout).P.hG,
      σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout) ∈
          fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) →
        H.labelTest ℓ ((T.fibreStep σ w Vout).stepField
          (σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout))) ≠ 0 →
        Φ ((T.fibreStep σ w Vout).stepField
          (σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout))) =
          Complex.exp (t.exponentAt c D x ((T.fibreStep σ w Vout).oldBackground
            (σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout))))) :
    (T.fibreStep σ w Vout).centralFactorIn Λ •
      ((T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ R) R
          (H.stepRadius O n) Aout •
        (T.fibreStep σ w Vout).regionInnerIntegral Λ (H.ϑ n)
          (fun A ↦ T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) Aout) =
      (T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ R) R
          (H.stepRadius O n) Aout •
        ((T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ 0
            ((T.fibreStep σ w Vout).outerField Λ Aout)) : ℂ) *
          Complex.exp (t.exponentAt c D x (T.fibreStep σ w Vout).background) *
          Complex.exp (-((T.fibreStep σ w Vout).outerForm Λ
            ((T.fibreStep σ w Vout).outerField Λ Aout) : ℂ) / 2) *
          (T.fibreStep σ w Vout).innerIntegral Λ (H.ϑ n)
            ((T.fibreStep σ w Vout).innerExponent t c D x)
            ((T.fibreStep σ w Vout).outerField Λ Aout)) := by
  subst hR
  have h := T.boundaryChangeHolds hB
  have hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ ℓ.stepInnerCubes σ \ σ.R :=
    CubeSystem.refine_subset_innerCubes_sdiff hΛ
  rw [smul_comm]
  rcases eq_or_ne ((T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t'
    (ℓ.stepInnerCubes σ \ σ.R) σ.R (H.stepRadius O n) Aout) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  congr 1
  have hΛ₁ : Λ ⊆ shrink 1 σ.region.1 :=
    (hΛ.trans CubeSystem.cascadeStart_subset_shrink_two).trans (shrink_anti_left (by omega) _)
  refine (congrArg ((T.fibreStep σ w Vout).centralFactorIn Λ • ·)
    (show _ = (T.fibreStep σ w Vout).regionInnerIntegral Λ (H.ϑ n) (fun A ↦
      ((T.zetaTestWeight σ w Vout A : ℂ) *
          Complex.exp (t.exponentAt c D x (T.fibreStep σ w Vout).background)) *
        Complex.exp (-((T.fibreStep σ w Vout).gaussForm A : ℂ) / 2 +
          (T.fibreStep σ w Vout).innerExponent t c D x A)) Aout from
      integral_congr_ae (hΦ.mono fun Ain hΦA ↦ ?cong))).trans ?main
  case main =>
    exact h.centralFactorIn_smul_regionInnerIntegral_eq hS hΛ hΓ le_rfl hϑ _
      (fun Ain Aout ↦ congrArg (fun z : ℝ ↦ (z : ℂ) * _)
        (T.zetaTestWeight_innerOuterFluct hw hΛ₁ Ain Aout)) hAout
  beta_reduce
  rcases eq_or_ne (fluctPassProduct hk (H.ϑ n)
      (fluctMagnitude (T.fibreStep σ w Vout).g ((T.fibreStep σ w Vout).fluct (σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ)) 0 with hχΛ | hχΛ
  · rw [hχΛ, zero_smul, zero_smul]
  refine congrArg _ ?_
  -- at the variable `A' = A^in + A'^out`, the weight of the region and `𝟏_dom(Ψ_{n+1}(A'))` do not
  -- vanish
  have hne := ne_of_eq_of_ne ((T.fibreStep σ w Vout).regionChangeIntegrand_innerOuterFluct hΛ Ain
    Aout hϑ t' hX σ.R fun _ ↦ (1 : ℝ)) (smul_ne_zero h0 (smul_ne_zero hχΛ one_ne_zero))
  obtain ⟨-, hrest⟩ := smul_ne_zero_iff.1 hne
  obtain ⟨hrcw, hind⟩ := smul_ne_zero_iff.1 hrest
  have hAdom := Set.mem_of_indicator_ne_zero hind
  have hAin : Ain ∈ boundaryDomain T.g := hS.fluctDomain_subset_boundaryDomain
    (CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero hϑ hχΛ)
  have hmem := (Set.ext_iff.1 ((T.fibreStep σ w Vout).innerOuterEquiv_preimage_preDomain hΛ)
    (Aout, Ain)).2 ⟨hAout, hAin⟩
  have hA' : σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain Aout ∈
      (T.fibreStep σ w Vout).preDomain :=
    (congrArg (· ∈ (T.fibreStep σ w Vout).preDomain)
      (Label.StepChoice.innerOuterEquiv_apply _ (Aout, Ain))).mp hmem
  have hlab := T.labelTest_stepField_change_ne_zero hB hw hS hχ hA' hAdom hrcw
  have hch := (T.fibreStep σ w Vout).change_innerOuterFluct hΛ Ain Aout
  have hAdom' := (congrArg (· ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) hch).mp hAdom
  refine (T.fluctFactor_eq_mul_exp hw x hAdom' hg fun hz ↦ hΦA hAdom' ?_).trans (mul_assoc ..).symm
  have := hlab ((congrArg (T.zetaTestWeight σ w Vout · ≠ 0) hch).mpr hz)
  exact (congrArg (fun A ↦ H.labelTest ℓ ((T.fibreStep σ w Vout).stepField A) ≠ 0) hch).mp this

/-- **The term of a region at a fibre as the operation of the step on the inner integral** (Core,
the proof of `lem:step-term`, "The Gaussian weight": "the integral over `A^in` at a fixed outer
variable is therefore the inner integral `𝖨` of `def:inner-integral`"), at a choice `σ`, a field
`W ∈ 𝒲` at which `χ_{n+1}(Ω_{n+1}) ≠ 0` and the hypotheses of `prop:boundary-change` hold at the
step of the fibre, and a union `Λ` in the start of the cascade with `Γ` positive definite on its
inner fields, under `ϑ_n ≤ (π/2) C₁₂ ε_n` and with the coupling `g_n` of the density: for a bounded
Borel function `Φ` which is `e^{𝒲(U_n(A)) − E}` at the fields `V_n(A)` at which `χ_n(Ω_n)` does
not vanish (`IsExpExponentAtStepField`), and every threshold `t'` of the region,

`z^{(n)}_in ∫_{𝒜'} 𝟏_Λ χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})
    F(Ψ_{n+1}(A')) |det DΨ_{n+1}(A')| dA'
  = ∫_{𝒜'_out} (outer factor) ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{𝒲(U_{n+1}) − E}
    e^{-½ S(A^out)} 𝖨(A^out) dA'^out`,

with `F` the factors `ζ χ_n e^{-g_n⁻² 𝐆} (𝒥/𝒥|_{A=0}) Φ` on the domain (`fluctFactor`), the outer
factor `regionOuterFactor`, the outer field `A^out = Ψ_{n+1}(A'^out)`, the outer form `S`
(`outerForm`) and the inner integral `𝖨` (`innerIntegral`) of the exponent `Θ` of the term
(`innerExponent`).  The split into the outer and the inner variable
(`regionChangeIntegral_eq_setIntegral_outerPreDomain`); at an outer variable where the outer
factor does not vanish, the factors at `A = A^in + A^out` are
`ζ χ_n e^{𝒲(U_{n+1}) − E} exp(-½⟨A, Γ A⟩ + Θ(A))` wherever `χ^{(n)}(Λ) ≠ 0`
(`fluctFactor_eq_mul_exp`, `labelTest_stepField_change_ne_zero`), and the integral over `A^in` is
the inner integral (`centralFactorIn_smul_regionInnerIntegral_eq`). -/
theorem centralFactorIn_smul_regionChangeIntegral_eq {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : σ.R = R) {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region R)
    (hΓ : ((T.fibreStep σ w Vout).innerGaussForm Λ).PosDef) (t' : ℝ≥0∞) {t : CoreTerm C G n}
    {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field)
    (hg : T.g ^ 2 = D.coupling n ^ 2) {Φ : GField G (C.cellNum n) → ℂ}
    (hint : IntegrableOn (fun A ↦ T.fluctFactor σ.region Φ A w (T.outField σ.region Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)))
    (hΦ : (T.fibreStep σ w Vout).IsExpExponentAtStepField t c D x (H.stepRadius O n) Φ) :
    (T.fibreStep σ w Vout).centralFactorIn Λ •
        (T.fibreStep σ w Vout).regionChangeIntegral (H.ϑ n) t' (ℓ.stepInnerCubes σ \ R) R Λ
          ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
            T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) =
      ∫ Aout in (T.fibreStep σ w Vout).outerPreDomain Λ,
        (T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ R) R
            (H.stepRadius O n) Aout •
          ((T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ 0
              ((T.fibreStep σ w Vout).outerField Λ Aout)) : ℂ) *
            Complex.exp (t.exponentAt c D x (T.fibreStep σ w Vout).background) *
            Complex.exp (-((T.fibreStep σ w Vout).outerForm Λ
              ((T.fibreStep σ w Vout).outerField Λ Aout) : ℂ) / 2) *
            (T.fibreStep σ w Vout).innerIntegral Λ (H.ϑ n)
              ((T.fibreStep σ w Vout).innerExponent t c D x)
              ((T.fibreStep σ w Vout).outerField Λ Aout)) := by
  subst hR
  have h := T.boundaryChangeHolds hB
  have hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ ℓ.stepInnerCubes σ \ σ.R :=
    CubeSystem.refine_subset_innerCubes_sdiff hΛ
  refine (congrArg ((T.fibreStep σ w Vout).centralFactorIn Λ • ·)
    (h.regionChangeIntegral_eq_setIntegral_outerPreDomain hS hΛ le_rfl hϑ t' hX σ.R
      hint)).trans ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun (h.isOpen_outerPreDomain hS Λ).measurableSet fun Aout hAout ↦ ?_
  change (T.fibreStep σ w Vout).centralFactorIn Λ •
      ((T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ σ.R) σ.R
          (H.stepRadius O n) Aout •
        (T.fibreStep σ w Vout).regionInnerIntegral Λ (H.ϑ n)
          (fun A ↦ T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) Aout) = _
  exact T.centralFactorIn_smul_outerFactor_smul_eq hB hw hS hχ hϑ rfl hΛ hΓ t' x hg hAout (Filter.Eventually.of_forall fun Ain hA hlab ↦ hΦ _ hA hlab)

/-! ### The term of a region as the operation of the step on `𝖨` -/

variable (T) in
/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` as the operation of the step on the inner integral** (Core,
the proof of `lem:step-term`, "The Gaussian weight": "the integral over the outer variable ... is
the operation `𝐓_{n+1}` of `def:step-operation` applied to
`χ_{n+1}(Ω_{n+1}) e^{𝒲(U_{n+1}) − E + E₀(Ω_{n+1})} 𝖨`"), at a field `W` and a field `V^{out}_n`:
the operation `𝐓^{(n+1)}` of `eq:step-operation` at the step of the fibre of the choice
`Label.StepChoice.ofCascade Ω R Λ` (`fibreStep`), applied to `e^{𝒲(U_{n+1}) − E} 𝖨`,

`z^{(n)}_out ∫_{𝒜'_out} 𝟏_Λ χ^{(n)}((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})
  ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨(A^out)
  |det DΨ_{n+1}(A'^out)| dA'^out`,

with the factors of the outer variable and `|det DΨ_{n+1}|` in `regionOuterFactor` (which carries
the indicator of `g_n ‖A^out‖_∞ ≤ (π/2) C₁₂ ε_n` as well), the factors
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})` at the outer field (`zetaTestWeight`), the background
`U_{n+1}` of the step (`background_fibreStep`), the outer form `S` (`outerForm`), and the inner
integral `𝖨` (`innerIntegral`) of the exponent `Θ` of the term `t` read at its field `x`
(`innerExponent`), with the threshold `ϑ_n` of the tests and `t'` of the region.  The
factors `f χ_{n+1}(Ω_{n+1}) e^{E₀}` stand outside (`outerFactor_smul_regionChangeTerm_eq`).

The Core forms `𝐓_{n+1}` with the measures of the old term and `𝟏_reg`; here the term is the
integrand of the integrals over `V^{out}_n` and `W ∈ 𝒲` at a fixed fibre of the fields of the
components, and the regularity comes from `W ∈ 𝒲`. -/
def regionInnerTerm (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (x : t.Field)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) : ℂ :=
  (T.fibreStep (.ofCascade Ω R Λ) w Vout).centralFactorOut Λ •
    ∫ Aout in (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ,
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
          (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout •
        ((T.zetaTestWeight (.ofCascade Ω R Λ) w Vout
            ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ 0
              ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) : ℂ) *
          Complex.exp (t.exponentAt c D x (T.fibreStep (.ofCascade Ω R Λ) w Vout).background) *
          Complex.exp (-((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerForm Λ
            ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout) : ℂ) / 2) *
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).innerIntegral Λ (H.ϑ n)
            ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerExponent t c D x)
            ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout))

/-- **The term of a region of the step is the operation of the step on the inner integral**
(Core, `lem:step-term` and its proof, "The change of variables" and "The Gaussian weight"): at a
region `Ω_{n+1}`, a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, a union `Λ` of cubes of `𝗋_{n+1}`, a
field `V^{out}_n` and a field `W ∈ 𝒲`, under the hypotheses of `prop:boundary-change` on the
numbers (`BoundaryChangeNumbers`) with `Λ_n ⊆ W(Ω_{n+1})`, `ϑ_n ≤ (π/2) C₁₂ ε_n`, the coupling
`g_n` of the density and `Γ` positive definite on the inner fields of `Λ` at the step of the fibre
when `Λ` lies in the start of the cascade (`InnerFormsPosDef`, `exists_innerFormsPosDef`), for a
bounded Borel function `Φ` which is `e^{𝒲(U_n(A)) − E}` at the fields `V_n(A)` of the step at
which `χ_n(Ω_n)` does not vanish (`IsExpExponentAtStepField`), every threshold `t'` of the region
and every function `f` of the gauge fields of `T^{(n+1)}`,

`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm
  = f χ_{n+1}(Ω_{n+1}) e^{E₀} · 𝐓^{(n+1)}[e^{𝒲(U_{n+1}) − E} 𝖨]`,

the right side `regionInnerTerm`.  Where `χ_{n+1}(Ω_{n+1})` vanishes both sides vanish; where the
plaquette tests of `Ω^{∼2}_{n+1}` fail at the reference field of the fibre, the factors
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})` and the term vanish
(`zetaTestWeight_eq_zero_of_plaquetteTestProduct_eq_zero`); for a union outside the start of the
cascade `𝟏_Λ ≡ 0`; elsewhere the hypotheses of `prop:boundary-change` hold at the step of the
fibre (`hyp_toBoundaryChangeStep`), `z^{(n)} = z^{(n)}_in z^{(n)}_out`
(`outerFactor_eq_fibreStep`), and `centralFactorIn_smul_regionChangeIntegral_eq`. -/
theorem outerFactor_smul_regionChangeTerm_eq {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    (hΓ : Λ ⊆ C.cascadeStart hk Ω R →
      ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerGaussForm Λ).PosDef)
    {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field)
    (hg : T.g ^ 2 = D.coupling n ^ 2) {Φ : GField G (C.cellNum n) → ℂ}
    (hint : IntegrableOn (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)))
    (hΦ : (T.fibreStep (.ofCascade Ω R Λ) w Vout).IsExpExponentAtStepField t c D x
      (H.stepRadius O n) Φ) (f : GField G (C.cellNum (n + 1)) → ℝ) :
    T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout =
      (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
          (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
              (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
            Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
              ((C.r (n + 1) hk).unionSites Ω)))) •
        T.regionInnerTerm Ω R t' Λ t c D x w Vout := by
  refine (congrArg (· • T.regionChangeTerm Ω R t' Λ Φ w Vout)
    (T.outerFactor_eq_fibreStep (σ := .ofCascade Ω R Λ) hw f Λ)).trans ?_
  by_cases hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = 0
  · simp only [Label.StepChoice.ofCascade_region, hχ, zero_mul, mul_zero, zero_smul]
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0
  · have h₁ : T.regionChangeTerm Ω R t' Λ Φ w Vout = 0 :=
      T.regionChangeTerm_eq_zero_of_forall_fluctFactor_eq_zero t' fun A hA ↦
        T.fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero Ω hw hP hχ Φ hA
    have h₂ : T.regionInnerTerm Ω R t' Λ t c D x w Vout = 0 := by
      refine smul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun Aout ↦ ?_))
      rcases eq_or_ne ((T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
        (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout) 0 with h0 | h0
      · exact smul_eq_zero_of_left h0 _
      have hA := (Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.2
        ⟨zero_mem_fluctDomain (H.stepRadius_nonneg O n),
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).mem_fluctDomain_of_regionOuterFactor_ne_zero h0⟩
      refine smul_eq_zero_of_right _ ?_
      rw [T.zetaTestWeight_eq_zero_of_plaquetteTestProduct_eq_zero (σ := .ofCascade Ω R Λ) hw hP
        hχ hA, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
    rw [h₁, h₂, smul_zero, smul_zero]
  have hS : (T.fibreStep (.ofCascade Ω R Λ) w Vout).Hyp B O :=
    T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn) hw hP
  by_cases hΛ : Λ ⊆ C.cascadeStart hk Ω R
  · have key := T.centralFactorIn_smul_regionChangeIntegral_eq (σ := .ofCascade Ω R Λ) hB hw hS hχ
      hϑ (Label.StepChoice.ofCascade_R_of_subset hR) hΛ (hΓ hΛ) t' x hg hint hΦ
    calc _ = (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
            (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
                (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
              Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
                ((C.r (n + 1) hk).unionSites Ω)))) •
          ((T.fibreStep (.ofCascade Ω R Λ) w Vout).centralFactorOut Λ •
            ((T.fibreStep (.ofCascade Ω R Λ) w Vout).centralFactorIn Λ •
              T.regionChangeTerm Ω R t' Λ Φ w Vout)) := by
          rw [smul_smul, smul_smul]
          congr 1
          simp only [Label.StepChoice.ofCascade_region]
          ring
      _ = _ := congrArg _ (congrArg _ key)
  · have h₁ : T.regionChangeTerm Ω R t' Λ Φ w Vout = 0 :=
      T.regionChangeTerm_eq_zero_of_not_subset t' Φ hΛ
    have h₂ : T.regionInnerTerm Ω R t' Λ t c D x w Vout = 0 :=
      smul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun Aout ↦
        smul_eq_zero_of_left ((T.fibreStep (.ofCascade Ω R Λ) w
          Vout).regionOuterFactor_eq_zero_of_notMem_cascadeRegions
      (CubeSystem.notMem_cascadeRegions_of_not_subset hΛ) _ _ _ _ _) _))
    rw [h₁, h₂, smul_zero, smul_zero]

open Classical in
/-- **The term of a region is the operation of the step on the inner integral, for `Φ` given at almost every field of the step** (Core, the proof of
`lem:step-term`: "for almost every value of the fields of the new label the old data with `V_n` has a history for almost every such inner field"):
`outerFactor_smul_regionChangeTerm_eq` for a bounded Borel function `Φ` which is `e^{𝒲(U_n(A)) − E}` at the fields `V_n(A)` of almost every `A` of the
domain, where `χ_n(Ω_n)` does not vanish. The term before the change of variables of the region is an integral over `A`, so that `Φ` may be replaced
there by a function with the property at every `A` (`outerFactor_smul_regionFluctIntegral_eq`, which holds for every function). -/
theorem outerFactor_smul_regionChangeTerm_eq_of_ae {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
        {Ω : ℓ.newRegions hk} (hΛn : T.ContainsBoundaryHull Ω)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    (hΓ : Λ ⊆ C.cascadeStart hk Ω R → ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerGaussForm Λ).PosDef) {t : CoreTerm C G n}
    {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field) (hg : T.g ^ 2 = D.coupling n ^ 2) {Φ : GField G (C.cellNum n) → ℂ}
    (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
    (hΦ : ∀ᵐ A ∂(volume : Measure (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)).restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)),
      H.labelTest ℓ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) ≠ 0 →
        Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = Complex.exp (t.exponentAt c D x
          (ℓ.backgroundField H.cubeTest H.𝔱 (Function.update T.V n (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))))))
    (f : GField G (C.cellNum (n + 1)) → ℝ) :
    T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout =
      (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
          (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
            Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal ((C.r (n + 1) hk).unionSites Ω)))) •
        T.regionInnerTerm Ω R t' Λ t c D x w Vout := by
  -- the function with the property at every field
  set Φ' : GField G (C.cellNum n) → ℂ := fun V ↦ if H.labelTest ℓ V = 0 then Φ V else
    Complex.exp (t.exponentAt c D x (ℓ.backgroundField H.cubeTest H.𝔱 (Function.update T.V n V))) with hΦ'
  have hae : ∀ᵐ A ∂(volume : Measure (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)).restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)),
      Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) =
        Φ' (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) := hΦ.mono fun A hA ↦ by
    by_cases h0 : H.labelTest ℓ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = 0
    · rw [hΦ']
      exact (ite_eq_left h0).symm
    · rw [hΦ']
      exact (hA h0).trans (ite_eq_right h0).symm
  have hint : IntegrableOn (fun A ↦ T.fluctFactor Ω Φ' A w (T.outField Ω Vout)) (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :=
    (T.integrableOn_fluctFactor hΦm hΦb Ω Vout hw).congr (hae.mono fun A hA ↦ by
      simp only [fluctFactor, stepFluctFactor, hA])
  have hfl : T.regionFluctIntegral Ω R t' Λ Φ w Vout = T.regionFluctIntegral Ω R t' Λ Φ' w Vout :=
    integral_congr_ae (hae.mono fun A hA ↦ by simp only [fluctIntegrand, stepFluctIntegrand, stepFluctFactor, hA])
  rw [← T.outerFactor_smul_regionFluctIntegral_eq hB hN Ω hΛn hR ht' Λ Φ f Vout hw, hfl,
    T.outerFactor_smul_regionFluctIntegral_eq hB hN Ω hΛn hR ht' Λ Φ' f Vout hw]
  refine T.outerFactor_smul_regionChangeTerm_eq hB hN hΛn hR t' Λ hw hϑ hΓ x hg hint (fun A _ hlab ↦ ?_) f
  exact ite_eq_right hlab

/-- **The term of a region is linear in `Φ`**: if `Φ` is a multiple of another function at the fields of the step, the term is the same multiple. -/
theorem regionChangeTerm_eq_smul {Ω : ℓ.newRegions hk} (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Φ Φ₁ : GField G (C.cellNum n) → ℂ} {a : ℝ} (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (h : ∀ A, Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) =
      a • Φ₁ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) :
    T.regionChangeTerm Ω R t' Λ Φ w Vout = a • T.regionChangeTerm Ω R t' Λ Φ₁ w Vout := by
  have h1 : ∀ A, (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) A =
      a • (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator (fun A ↦ T.fluctFactor Ω Φ₁ A w (T.outField Ω Vout)) A := fun A ↦ by
    by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, fluctFactor, fluctFactor, stepFluctFactor, stepFluctFactor, h A, smul_comm]
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, smul_zero]
  unfold regionChangeTerm BoundaryChangeStep.regionChangeIntegral
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun A' ↦ ?_)) (integral_smul a _)
  unfold BoundaryChangeStep.regionChangeIntegrand
  refine (congrArg (fun z : ℂ ↦ _ • _ • z) (h1 _)).trans ?_
  exact (congrArg (fun z : ℂ ↦ _ • z) (smul_comm _ a _)).trans (smul_comm _ a _)

end HistoryTests.StepIdentitySetting

/-! ### `Φ` of a term at the fields of the step -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {Sp : DensitySpaces N C} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k}

/-- **The densities of the components read the outer field at the fields of the step** (Core, the proof of `lem:step-term`): the field `V_n(A)` is
`V^{out}_n` within half a cube of `𝗋_n` of `Z_n`. -/
theorem totalWeight_stepField {f : t.ComponentForm} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (φ : f.Fields) (Ω : t.label.newRegions hk) (Vout : t.label.stepOutBonds Ω → G.carrier)
    {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω Vout)
    (A : t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG) :
    f.totalWeight φ (GField.glue t.haarBonds (GField.restrict t.haarBonds
      (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A w
        ((T.componentFibre hT f φ).outField Ω Vout))) (f.rest φ)) = f.totalWeight φ ((T.componentFibre hT f φ).outField Ω Vout) := by
  have hext := (T.componentFibre hT f φ).stepField_fibreStep_mem_extensions (.ofCascade Ω ∅ ∅) w Vout A
  rw [(T.componentFibre hT f φ).stepField_fibreStep (σ := .ofCascade Ω ∅ ∅) hw A] at hext
  refine (congrArg (f.totalWeight φ) (GField.glue_restrict_of_mem_extensions hext)).trans (f.totalWeight_congr φ fun b hb ↦ ?_)
  exact c.historyTests.stepField_apply_of_notMem fun h ↦ t.label.notMem_bondsNear_Z_of_mem_stepBonds Ω.2 h hb

/-- **`Φ` of a fibre is `e^{𝒲(U_n(A)) − E}` at a field of the step whose field of the old term lies in the history set** and at which `χ_n(Ω_n) ≠ 0` (Core, the
proof of `lem:step-term`, "The Gaussian weight"), for a term of a density whose background is that of its label (`HasAxialBackground`) and whose state off the
Haar block reads the fields of the components (`StateLocal`). The field `V_n(A)` is `rest φ` off the Haar bonds (`stepField_fibreStep_mem_extensions`), so that
the data of the term there are those of the step (`StateLocal.data_fibrePoint_restrict`), the background is `U_n(A)`
(`IsDensityTerm.exponent_eq_exponentAt_oldBackground`), and the fluctuation fields and pending variables are those of the fibre
(`StateLocal.exponentAt_fibrePoint`). The weight of the term
(`CoreTerm.weight`) is `1`: the densities of the measures `τ_X` are those of the component form
(`ComponentForm.weight`), which are constant in the fluctuation (`totalWeight_stepField`). -/
theorem IsDensityTerm.fibreTermExp_stepField (ht : t.IsDensityTerm c D Sp)
    (hax : t.HasAxialBackground c c.historyTests.𝔱)
    (hw1 : t.weight = 1) {f : t.ComponentForm}
    (hf : f.StateLocal) (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies) (φ : f.Fields)
    (Ω : t.label.newRegions hk) (Vout : t.label.stepOutBonds Ω → G.carrier) {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω Vout) (A : t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG)
    (hA : t.testFunction c (f.fibrePoint φ (GField.restrict t.haarBonds (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites
        (f.fibreData φ) T.g A w ((T.componentFibre hT f φ).outField Ω Vout)))) ≠ 0 →
      f.fibrePoint φ (GField.restrict t.haarBonds (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites
        (f.fibreData φ) T.g A w ((T.componentFibre hT f φ).outField Ω Vout))) ∈ t.history)
    (hlab : c.historyTests.labelTest t.label (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A w
      ((T.componentFibre hT f φ).outField Ω Vout)) ≠ 0) :
    f.fibreTermExp c D φ (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A w
        ((T.componentFibre hT f φ).outField Ω Vout)) =
      Complex.exp (t.exponentAt c D (f.fibrePoint φ 1) (t.label.backgroundField c.historyTests.cubeTest c.historyTests.𝔱
        (Function.update (f.fibreData φ) n (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A
          w ((T.componentFibre hT f φ).outField Ω Vout))))) := by
  -- the step of the fibre, for any choice with the region `Ω`
  set σ : t.label.StepChoice hk := .ofCascade Ω ∅ ∅ with hσ
  have hfield := (T.componentFibre hT f φ).stepField_fibreStep (σ := σ) hw A
  have hext := (T.componentFibre hT f φ).stepField_fibreStep_mem_extensions σ w Vout A
  rw [hfield] at hext
  have hχ : t.testFunction c (f.fibrePoint φ (GField.restrict t.haarBonds
      (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A w
        ((T.componentFibre hT f φ).outField Ω Vout)))) ≠ 0 := by
    rw [CoreTerm.testFunction, toBlock_fibrePoint]
    exact fun h0 ↦ hlab ((congrArg (c.historyTests.labelTest t.label) (GField.glue_restrict_of_mem_extensions hext)).symm.trans h0)
  refine (expExponent_of_mem (hA hχ) hχ).trans ?_
  rw [hw1, Pi.one_apply, NNReal.coe_one, Complex.ofReal_one, one_mul]
  refine congrArg Complex.exp ?_
  have hold := (ht.exponent_eq_exponentAt_oldBackground (S := (T.componentFibre hT f φ).fibreStep σ w Vout) (A := A) hax rfl rfl
    ((hf.data_fibrePoint_restrict φ hext).trans (congrArg _ hfield.symm))).trans (hf.exponentAt_fibrePoint c D φ _ 1 _)
  exact hold.trans (congrArg (fun V ↦ t.exponentAt c D (f.fibrePoint φ 1)
    (t.label.backgroundField c.historyTests.cubeTest c.historyTests.𝔱 (Function.update (f.fibreData φ) n V))) hfield)

/-- **`Φ` of a fibre is `e^{𝒲(U_n(A)) − E}` at almost every field of the step where `χ_n(Ω_n) ≠ 0`** (Core, the proof of `lem:step-term`, "The
Gaussian weight" and "The history"), for a term of a density whose background is that of its label (`HasAxialBackground`) and whose state off the
Haar block reads the fields of the components (`StateLocal`), at the setting of the fibre of `φ` (`StepIdentitySetting.componentFibre`): for almost
every `φ`, `V^{out}_n`, `W ∈ 𝒲`, and `A`. Almost every field at which `χ_n(Ω_n)` does not vanish lies in the history set of the term
(`IsDensityTerm.ae_history`), and the change of variables of the step maps null sets onto null sets (`StepIdentitySetting.ae_stepField`). The field
`V_n(A)` is `rest φ` off the Haar bonds (`stepField_fibreStep_mem_extensions`), so that the data of the term there are those of the step
(`StateLocal.data_fibrePoint_restrict`), the background is `U_n(A)` (`IsDensityTerm.exponent_eq_exponentAt_oldBackground`), and the fluctuation fields
and pending variables are those of the fibre (`StateLocal.exponentAt_fibrePoint`). The weight of the
term (`CoreTerm.weight`) is `1`: the densities of the measures `τ_X` are those of the component form
(`ComponentForm.weight`), which are constant in the fluctuation (`totalWeight_stepField`). -/
theorem IsDensityTerm.ae_fibreExpExponent_stepField (ht : t.IsDensityTerm c D Sp)
    (hax : t.HasAxialBackground c c.historyTests.𝔱) (hw1 : t.weight = 1) {f : t.ComponentForm}
        (hf : f.StateLocal)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies) :
    ∀ᵐ φ ∂f.componentMeasure, ∀ Ω : t.label.newRegions hk, ∀ᵐ Vout : t.label.stepOutBonds Ω → G.carrier ∂(Measure.pi fun _ ↦ haar G),
      ∀ᵐ w ∂(Measure.pi fun _ ↦ haar G).restrict ((T.componentFibre hT f φ).regularSet Ω Vout),
        ∀ᵐ A ∂(volume : Measure (t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG)).restrict
            (fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)),
          f.totalWeight φ ((T.componentFibre hT f φ).outField Ω Vout) ≠ 0 →
          c.historyTests.labelTest t.label (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A w
              ((T.componentFibre hT f φ).outField Ω Vout)) ≠ 0 →
            f.fibreTermExp c D φ (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A w
                ((T.componentFibre hT f φ).outField Ω Vout)) =
              Complex.exp (t.exponentAt c D (f.fibrePoint φ 1) (t.label.backgroundField c.historyTests.cubeTest c.historyTests.𝔱
                (Function.update (f.fibreData φ) n (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites (f.fibreData φ) T.g A
                  w ((T.componentFibre hT f φ).outField Ω Vout))))) := by
  refine (f.ae_ae_fibrePoint ht.ae_history).mono fun φ hφ Ω ↦ ?_
  have hp := (T.componentFibre hT f φ).ae_stepField Ω (p := fun V ↦
    f.totalWeight φ (GField.glue t.haarBonds (GField.restrict t.haarBonds V) (f.rest φ)) ≠ 0 →
    t.weight (f.fibrePoint φ (GField.restrict t.haarBonds V)) ≠ 0 →
    t.testFunction c (f.fibrePoint φ (GField.restrict t.haarBonds V)) ≠ 0 →
    f.fibrePoint φ (GField.restrict t.haarBonds V) ∈ t.history) (hφ.mono fun Vj hVj ↦ by rwa [fibrePoint_restrict_glue, GField.restrict_glue])
  filter_upwards [hp] with Vout hVout
  filter_upwards [hVout, ae_restrict_mem ((T.componentFibre hT f φ).isStepReferenceFamily Ω Vout).measurableSet] with w hwA hw
  filter_upwards [hwA] with A hA h0 hlab
  replace hA := hA ((totalWeight_stepField T hT φ Ω Vout hw A).trans_ne h0)
    (by rw [hw1]; exact one_ne_zero)
  exact ht.fibreTermExp_stepField hax hw1 hf T hT φ Ω Vout hw A hA hlab

/-- **The step of a term of a density: each term of a region is the operation of the step on the
inner integral** (Core, `lem:step-term` and its proof, "The integrand as a function of `V_n`" to
"The Gaussian weight"; `eq:step-term` in the form of `def:step-operation`, before
`prop:inner-background` and `lem:change-terms`): under the hypotheses of the identity of the step
for a term (`HasHistorySupport.complexIntegral_eq_integral_regionChangeSum`), for a term whose
background is that of its label (`HasAxialBackground`), with `ϑ_n ≤ (π/2) C₁₂ ε_n`, the coupling `g_n` of the density
in the setting, and `Γ` positive definite on the inner fields at almost every fibre
(`InnerFormsPosDef`, from `thm:unit-lattice`(i) at backgrounds in `𝔘(α)`:
`exists_innerFormsPosDef`), for every bounded Borel function `F` of the gauge fields of `T^{(n+1)}`,

`∫ F(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = ∫ Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}}
  ∫∫ F χ_{n+1}(Ω_{n+1}) e^{E₀} · 𝐓^{(n+1)}[e^{𝒲(U_{n+1}) − E} 𝖨] dW dV^{out}_n d∏_X τ_X(φ)`,

with the term `regionInnerTerm` of each region at the setting of the fibre of `φ`, the exponent of
the term read at the fibre point `fibrePoint φ 1` (the fluctuation fields and pending variables
of the fibre, `StateLocal`).  The identity of the step for a term and, at every fibre, region and
`W ∈ 𝒲`, `outerFactor_smul_regionChangeTerm_eq_of_ae` with `Φ` of the fibre
(`ae_fibreExpExponent_stepField`).  The sums stay inside the integral over the fields of
the components (ledger #890); the inner integral `𝖨` is not yet written as in
`prop:inner-background`, nor the Gaussian weight and the Jacobian in the local form of
`lem:change-terms`. The weight of the term
(`CoreTerm.weight`) is `1`: the densities of the measures `τ_X` are those of the component form
(`ComponentForm.weight`), which are constant in the fluctuation (`totalWeight_stepField`). -/
theorem IsDensityTerm.complexIntegral_eq_integral_regionInnerTerm
    (ht : t.IsDensityTerm c D Sp) {f : t.ComponentForm} (hf : f.StateLocal)
    (hint : Integrable t.integrand t.measure) (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M)
    (hΦu : f.IsStepGaugeInvariant c hk) (hax : t.HasAxialBackground c c.historyTests.𝔱)
    (hw1 : t.weight = 1) (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.StepDataRegular c T)
    (hΓ : ∀ᵐ φ ∂f.componentMeasure, (T.componentFibre hT f φ).InnerFormsPosDef)
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω, T.ContainsBoundaryHull Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hg : T.g ^ 2 = D.coupling n ^ 2) {t' : ℝ≥0∞} (ht' : t' ≤ c.historyTests.ϑ n)
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    t.complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∫ φ, ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
        ∫ Vout : t.label.stepOutBonds Ω → G.carrier,
          ∫ w in (T.componentFibre hT f φ).regularSet Ω Vout,
            (F (c.historyTests.stepNewField t.label T.hLR Ω w
                ((T.componentFibre hT f φ).outField Ω Vout)) *
              (c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
                  (c.historyTests.stepNewField t.label T.hLR Ω w
                    ((T.componentFibre hT f φ).outField Ω Vout)) *
                Real.exp (stepConstant c.historyTests.cubeTest.hG C.toScales n hk T.g
                  (c.historyTests.ε n).toReal ((C.r (n + 1) hk).unionSites Ω)))) •
              f.totalWeight φ ((T.componentFibre hT f φ).outField Ω Vout) •
                (T.componentFibre hT f φ).regionInnerTerm Ω R t' Λ t c D (f.fibrePoint φ 1) w Vout
          ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) ∂f.componentMeasure := by
  rw [ht.hasHistorySupport.complexIntegral_eq_integral_regionChangeSum hf hint
    (by rw [ht.reducedIntegrand_eq]; exact hΦb) hΦu T hT hreg hB hN hΛ ht' hF hFb,
    ht.fibreReducedIntegrand_eq f]
  refine integral_congr_ae ?_
  filter_upwards [ht.ae_fibreExpExponent_stepField hax hw1 hf T hT, hΓ] with φ hφ hΓφ
  rw [StepIdentitySetting.regionChangeSum]
  refine Finset.sum_congr rfl fun Ω _ ↦ Finset.sum_congr rfl fun R hR ↦ Finset.sum_congr rfl fun Λ _ ↦
    integral_congr_ae ((hφ Ω).mono fun Vout hVout ↦ integral_congr_ae ?_)
  filter_upwards [hVout, ae_restrict_mem ((T.componentFibre hT f φ).isStepReferenceFamily Ω Vout).measurableSet] with w hwA hw
  -- the densities of the components are constant in the fluctuation
  have h1 := (T.componentFibre hT f φ).regionChangeTerm_eq_smul (Φ := f.fibreExpExponent c D φ) (Φ₁ := f.fibreTermExp c D φ) R t' Λ w Vout
    (a := f.totalWeight φ ((T.componentFibre hT f φ).outField Ω Vout)) fun A ↦
      congrArg (· • f.fibreTermExp c D φ _) (totalWeight_stepField T hT φ Ω Vout hw A)
  rw [h1, NNReal.smul_def]
  rcases eq_or_ne (f.totalWeight φ ((T.componentFibre hT f φ).outField Ω Vout)) 0 with h0 | h0
  · rw [h0, NNReal.coe_zero, zero_smul, zero_smul, smul_zero, smul_zero]
  rw [smul_comm _ ((f.totalWeight φ ((T.componentFibre hT f φ).outField Ω Vout) : ℝ≥0) : ℝ),
    smul_comm _ ((f.totalWeight φ ((T.componentFibre hT f φ).outField Ω Vout) : ℝ≥0) : ℝ)]
  exact congrArg _ ((T.componentFibre hT f φ).outerFactor_smul_regionChangeTerm_eq_of_ae hB hN (hΛ Ω) (mem_powerset.1 hR) ht' Λ hw hϑ
    (fun _ ↦ hΓφ (.ofCascade Ω R Λ) Vout w hw Λ) (f.fibrePoint φ 1) hg (ht.measurable_fibreTermExp f φ).stronglyMeasurable
    (hΦb.imp fun _ hM _ ↦ hM _) (hwA.mono fun _ hA ↦ hA h0) F)

end CoreTerm

end WilsonLoop

end CoreLean
