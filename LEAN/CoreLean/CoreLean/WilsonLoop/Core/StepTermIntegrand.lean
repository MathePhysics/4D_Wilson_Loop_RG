module

public import CoreLean.WilsonLoop.Core.StepFibreFactors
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
* `DensityTerm.ComponentForm.IsHistoryComplete`: on almost every fibre, every field at which
  `χ_n(Ω_n)` does not vanish lies in the history set of the term (a named property, the pointwise
  form of the last statement of `def:density`(iv)).

## Main statements

* `HistoryTests.StepIdentitySetting.centralFactorIn_smul_regionChangeIntegral_eq`: the term of a
  region at a fibre is the integral over the outer variable of the inner integral.
* `HistoryTests.StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq`: **the term of a region
  is the operation of the step on the inner integral**, at every fibre `W ∈ 𝒲`.
* `CoreTerm.IsDensityTerm.isExpExponentAtStepField_componentFibre`: `Φ` of a fibre of a term is
  `e^{𝒲(U_n(A)) − E}` at the fields of the step where `χ_n(Ω_n) ≠ 0`.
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
* **The history at `V_n(A)`.**  The Core handles the history almost everywhere: by the last
  statement of `def:density`(iv), almost every field at which `χ_n(Ω_n) ≠ 0` has a history, and
  the remark after `def:density` notes that this is what the next step needs
  (`IsDensityTerm.ae_history`, on the fibres `ae_ae_fibreExpExponent_eq`).  The identity at a
  fibre reads `Φ` at the fields `V_n(A)` pointwise, so it asks the pointwise form of that clause on
  almost every fibre, `IsHistoryComplete` (ledger, `ours/assumed`); a null set of fields carried
  through the change of variables of the step is a debt of our Lean, not a gap of the source.  The
  statements at a fibre take any `Φ` with `IsExpExponentAtStepField`.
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

open scoped ENNReal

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
    (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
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
      (T.integrableOn_fluctFactor hΦm hΦb σ.region Vout hw))).trans ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun (h.isOpen_outerPreDomain hS Λ).measurableSet fun Aout hAout ↦ ?_
  change (T.fibreStep σ w Vout).centralFactorIn Λ •
      ((T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ σ.R) σ.R
          (H.stepRadius O n) Aout •
        (T.fibreStep σ w Vout).regionInnerIntegral Λ (H.ϑ n)
          (fun A ↦ T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) Aout) = _
  rw [smul_comm]
  rcases eq_or_ne ((T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t'
    (ℓ.stepInnerCubes σ \ σ.R) σ.R (H.stepRadius O n) Aout) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  congr 1
  have hΛ₁ : Λ ⊆ shrink 1 σ.region.1 :=
    (hΛ.trans CubeSystem.cascadeStart_subset_shrink_two).trans (shrink_anti_left (by omega) _)
  refine (congrArg ((T.fibreStep σ w Vout).centralFactorIn Λ • ·)
    ((T.fibreStep σ w Vout).regionInnerIntegral_congr (f' := fun A ↦
      ((T.zetaTestWeight σ w Vout A : ℂ) *
          Complex.exp (t.exponentAt c D x (T.fibreStep σ w Vout).background)) *
        Complex.exp (-((T.fibreStep σ w Vout).gaussForm A : ℂ) / 2 +
          (T.fibreStep σ w Vout).innerExponent t c D x A)) fun Ain hχΛ ↦ ?cong)).trans ?main
  case main =>
    exact h.centralFactorIn_smul_regionInnerIntegral_eq hS hΛ hΓ le_rfl hϑ _
      (fun Ain Aout ↦ congrArg (fun z : ℝ ↦ (z : ℂ) * _)
        (T.zetaTestWeight_innerOuterFluct hw hΛ₁ Ain Aout)) hAout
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
  refine (T.fluctFactor_eq_mul_exp hw x hAdom' hg fun hz ↦ hΦ _ hAdom' ?_).trans (mul_assoc ..).symm
  have := hlab ((congrArg (T.zetaTestWeight σ w Vout · ≠ 0) hch).mpr hz)
  exact (congrArg (fun A ↦ H.labelTest ℓ ((T.fibreStep σ w Vout).stepField A) ≠ 0) hch).mp this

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
    {Ω : ℓ.newRegions hk} (hΛn : ℓ.Λ n ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    (hΓ : Λ ⊆ C.cascadeStart hk Ω R →
      ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerGaussForm Λ).PosDef)
    {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field)
    (hg : T.g ^ 2 = D.coupling n ^ 2) {Φ : GField G (C.cellNum n) → ℂ}
    (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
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
      hϑ (Label.StepChoice.ofCascade_R_of_subset hR) hΛ (hΓ hΛ) t' x hg hΦm hΦb hΦ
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
          Vout).regionOuterFactor_eq_zero_of_not_subset hΛ _ _ _ _ _) _))
    rw [h₁, h₂, smul_zero, smul_zero]

end HistoryTests.StepIdentitySetting

/-! ### `Φ` of a term at the fields of the step -/

namespace DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)

/-- **The history set contains every field at which `χ_n(Ω_n)` does not vanish, on almost every
fibre** (Core, the proof of `lem:step-term`: `Φ = e^{𝒲(U_n) − E}` "where `χ_n(Ω_n) ≠ 0` and the data
has a history", and "The Gaussian weight": `Φ(V_n(A)) = e^{𝒲(U_n(A)) − E}` where the other factors
do not vanish, "Indeed, there `χ_n(Ω_n) ≠ 0`"): at almost every value `φ` of the fields of the
components, every field `V_j ∪ rest φ` of the fibre at which `χ_n(Ω_n)` does not vanish lies in the
history set of the term.

A named property (ledger, `ours/assumed`): the pointwise strengthening, on almost every fibre,
of the last statement of `def:density`(iv), "for `τ`-almost every field at which `χ_n(Ω_n) ≠ 0`
the data has a history", which the remark after `def:density` calls what the next step needs.  In
Lean that clause is `IsDensityTerm.ae_history`, read on the fibres as
`IsDensityTerm.ae_ae_fibreExpExponent_eq`: at almost every `V_j`.  Here it is asked at every
`V_j`, because the identity of a region at a fibre reads `Φ` at the fields `V_n(A)` of the step
pointwise (`IsDensityTerm.isExpExponentAtStepField_componentFibre`), and a null set of fields is
not carried through the change of variables of the step.  It is not a theorem about every term:
`IsDensityTerm` fixes the history set only up to a null set, and removing a null set from it
breaks the property.  It holds when the history set contains every field of the fibre at which
`χ_n(Ω_n) ≠ 0` (for the term of `ϱ₀` the history set is every field). -/
def IsHistoryComplete : Prop :=
  ∀ᵐ φ ∂f.componentMeasure, ∀ Vj : t.haarBonds → G.carrier,
    c.historyTests.labelTest t.label (GField.glue t.haarBonds Vj (f.rest φ)) ≠ 0 →
      f.fibrePoint φ Vj ∈ t.history

end DensityTerm.ComponentForm

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {Sp : DensitySpaces N C} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k}

/-- **`Φ` of a fibre is `e^{𝒲(U_n(A)) − E}` at the fields of the step where `χ_n(Ω_n) ≠ 0`**
(Core, the proof of `lem:step-term`, "The Gaussian weight": `Φ(V_n(A)) = e^{𝒲(U_n(A)) − E}`, with
`U_n(A)` the background of the label at the field `eq:step-field`), for a term of a density whose
background is that of its label (`HasAxialBackground`) and whose state off the Haar block reads the
fields of the components (`StateLocal`), at the setting of the fibre of `φ`
(`StepIdentitySetting.componentFibre`), if every field of the fibre at which `χ_n(Ω_n)` does not
vanish lies in the history set of the term.  The field `V_n(A)` is `rest φ` off the Haar bonds
(`stepField_fibreStep_mem_extensions`), so that the data of the term there are those of the step
(`StateLocal.data_fibrePoint_restrict`), the background is `U_n(A)`
(`IsDensityTerm.exponent_eq_exponentAt_oldBackground`), and the fluctuation fields and pending
variables are those of the fibre (`StateLocal.exponentAt_fibrePoint`).

The hypothesis `hhist` on the history set is the pointwise form, on the fibre of `φ`, of the
last statement of `def:density`(iv) (`IsDensityTerm.ae_history`, on the fibres
`IsDensityTerm.ae_ae_fibreExpExponent_eq`), which the Core states for almost every field: the
identity at a fibre reads `Φ` at `V_n(A)` pointwise, and `Φ` is formed with the Borel history set
of the term (`CoreTerm.expExponent`), which `IsDensityTerm` fixes only up to a null set
(`DensityTerm.ComponentForm.IsHistoryComplete`). -/
theorem IsDensityTerm.isExpExponentAtStepField_componentFibre (ht : t.IsDensityTerm c D Sp)
    (hax : t.HasAxialBackground c c.historyTests.𝔱) {f : t.ComponentForm} (hf : f.StateLocal)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies)
    {φ : f.Fields}
    (hhist : ∀ Vj, c.historyTests.labelTest t.label (GField.glue t.haarBonds Vj (f.rest φ)) ≠ 0 →
      f.fibrePoint φ Vj ∈ t.history)
    (σ : t.label.StepChoice hk)
    (w : (t.label.stepCoordinateSets (T.componentFibre hT f φ).hLR σ.region).coarse → G.carrier)
    (Vout : t.label.stepOutBonds σ.region → G.carrier) (a : ℝ) :
    ((T.componentFibre hT f φ).fibreStep σ w Vout).IsExpExponentAtStepField t c D
      (f.fibrePoint φ 1) a (f.fibreExpExponent c D φ) := by
  intro A _ hlab
  have hext : ((T.componentFibre hT f φ).fibreStep σ w Vout).stepField A ∈
      GField.extensions t.haarBonds (f.rest φ) :=
    (T.componentFibre hT f φ).stepField_fibreStep_mem_extensions σ w Vout A
  have hmem := hhist (GField.restrict t.haarBonds
    (((T.componentFibre hT f φ).fibreStep σ w Vout).stepField A))
    (by rwa [GField.glue_restrict_of_mem_extensions hext])
  have hχ : t.testFunction c (f.fibrePoint φ (GField.restrict t.haarBonds
      (((T.componentFibre hT f φ).fibreStep σ w Vout).stepField A))) ≠ 0 := by
    rwa [CoreTerm.testFunction, toBlock_fibrePoint, GField.glue_restrict_of_mem_extensions hext]
  refine (expExponent_of_mem hmem hχ).trans (congrArg Complex.exp ?_)
  exact (ht.exponent_eq_exponentAt_oldBackground
    (S := (T.componentFibre hT f φ).fibreStep σ w Vout) hax rfl rfl
    (hf.data_fibrePoint_restrict φ hext)).trans (hf.exponentAt_fibrePoint c D φ _ 1 _)

/-- **The step of a term of a density: each term of a region is the operation of the step on the
inner integral** (Core, `lem:step-term` and its proof, "The integrand as a function of `V_n`" to
"The Gaussian weight"; `eq:step-term` in the form of `def:step-operation`, before
`prop:inner-background` and `lem:change-terms`): under the hypotheses of the identity of the step
for a term (`IsDensityTerm.complexIntegral_eq_integral_regionChangeSum`), for a term whose
background is that of its label (`HasAxialBackground`) and whose history set is complete on almost
every fibre (`IsHistoryComplete`), with `ϑ_n ≤ (π/2) C₁₂ ε_n`, the coupling `g_n` of the density
in the setting, and `Γ` positive definite on the inner fields at almost every fibre
(`InnerFormsPosDef`, from `thm:unit-lattice`(i) at backgrounds in `𝔘(α)`:
`exists_innerFormsPosDef`), for every bounded Borel function `F` of the gauge fields of `T^{(n+1)}`,

`∫ F(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = ∫ Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}}
  ∫∫ F χ_{n+1}(Ω_{n+1}) e^{E₀} · 𝐓^{(n+1)}[e^{𝒲(U_{n+1}) − E} 𝖨] dW dV^{out}_n d∏_X τ_X(φ)`,

with the term `regionInnerTerm` of each region at the setting of the fibre of `φ`, the exponent of
the term read at the fibre point `fibrePoint φ 1` (the fluctuation fields and pending variables
of the fibre, `StateLocal`).  The identity of the step for a term and, at every fibre, region and
`W ∈ 𝒲`, `outerFactor_smul_regionChangeTerm_eq` with `Φ` of the fibre
(`isExpExponentAtStepField_componentFibre`).  The sums stay inside the integral over the fields of
the components (ledger #890); the inner integral `𝖨` is not yet written as in
`prop:inner-background`, nor the Gaussian weight and the Jacobian in the local form of
`lem:change-terms`. -/
theorem IsDensityTerm.complexIntegral_eq_integral_regionInnerTerm
    (ht : t.IsDensityTerm c D Sp) {f : t.ComponentForm} (hf : f.StateLocal)
    (hint : Integrable t.integrand t.measure) (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M)
    (hΦu : f.IsStepGaugeInvariant c D hk) (hax : t.HasAxialBackground c c.historyTests.𝔱)
    (hhist : f.IsHistoryComplete c)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.DataRegular c (c.historyTests.newDataConstant T.ε))
    (hW : ∀ Ω, (T.W Ω).sites ⊆ t.label.supportPlus)
    (hΓ : ∀ᵐ φ ∂f.componentMeasure, (T.componentFibre hT f φ).InnerFormsPosDef)
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : t.label.newRegions hk, t.label.Λ n ⊆ (T.W Ω).sites)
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
              (T.componentFibre hT f φ).regionInnerTerm Ω R t' Λ t c D (f.fibrePoint φ 1) w Vout
          ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) ∂f.componentMeasure := by
  obtain ⟨M, hM⟩ := hΦb
  rw [ht.complexIntegral_eq_integral_regionChangeSum hf hint ⟨M, hM⟩ hΦu T hT hreg hW hB hN hΛ
    ht' hF hFb]
  refine integral_congr_ae ?_
  filter_upwards [hhist, hΓ] with φ hφ hΓφ
  rw [StepIdentitySetting.regionChangeSum]
  refine Finset.sum_congr rfl fun Ω _ ↦ Finset.sum_congr rfl fun R hR ↦
    Finset.sum_congr rfl fun Λ _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun Vout ↦
      setIntegral_congr_fun ((T.componentFibre hT f φ).isStepReferenceFamily Ω Vout).measurableSet
        fun w hw ↦ ?_)
  exact (T.componentFibre hT f φ).outerFactor_smul_regionChangeTerm_eq hB hN (hΛ Ω)
    (mem_powerset.1 hR) t' Λ hw hϑ (fun _ ↦ hΓφ (.ofCascade Ω R Λ) Vout w hw Λ)
    (f.fibrePoint φ 1) hg
    (ht.measurable_fibreExpExponent_right f φ).stronglyMeasurable ⟨M, fun _ ↦ hM _⟩
    (ht.isExpExponentAtStepField_componentFibre hax hf T hT hφ (.ofCascade Ω R Λ) w Vout _) F

end CoreTerm

end WilsonLoop

end CoreLean
