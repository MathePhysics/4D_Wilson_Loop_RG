module

public import CoreLean.WilsonLoop.Core.StepInnerIntegral
public import CoreLean.WilsonLoop.Core.UnitLattice

@[expose] public section

/-!
# The integral over the inner fluctuation of a step — `lem:step-term`, "The Gaussian weight"

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The Gaussian
weight") writes the integrand of the step at the field `A = A^in + A^out` as a factor of the outer
field times `exp(-½⟨A, Γ A⟩ + Θ(A))`, splits the Gaussian weight by `lem:gaussian-splitting`, with
`Γ` positive definite on the inner fields (`thm:unit-lattice`(i)), and concludes: "with
`z^{(n)} = z^{(n)}_in z^{(n)}_out` the integral over `A^in` at a fixed outer variable is therefore
the inner integral `𝖨` of `def:inner-integral`".  This file proves that conclusion at a step
(`HistoryTests.BoundaryChangeStep`), for every exponent `Θ`, and proves the positivity of `Γ`
which it needs at a step whose background lies in `𝔘(α)` on the torus.

## Main statements

* `HistoryTests.BoundaryChangeStep.centralFactorIn_smul_integral_eq_innerIntegral`: at an outer
  field `A^out`, for a factor `F` of the outer field,
  `z^{(n)}_in ∫ χ^{(n)}(Λ) F e^{-½⟨A, Γ A⟩ + Θ(A)} dA^in
    = F e^{-½⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩} 𝖨(A^out)`.
* `BoundaryChangeConstants.Holds.centralFactorIn_smul_regionInnerIntegral_eq`: **the integral over
  the inner variable of a step is the inner integral**: the same at the outer variable `A'^out` of
  `𝒜'_out`, the integral being `regionInnerIntegral` (which reads `χ^{(n)}(Λ)` at `A'`) and the
  outer field `A^out = Ψ_{n+1}(A'^out)`.
* `BoundaryChangeConstants.Holds.centralFactorIn_smul_regionChangeIntegral_stepR_eq`: its
  composition with `regionChangeIntegral_stepR_eq_setIntegral_outerPreDomain`, the term of a region
  as an integral over `𝒜'_out` of the outer factor times `F e^{-½ S(A^out)} 𝖨(A^out)`.
* `HistoryTests.BoundaryChangeStep.exists_le_unitRealForm`: **`thm:unit-lattice`(i) at a step
  whose background lies in `𝔘(α)` on the torus**, `M α ≤ a₉`:
  `⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` on the functions on every `T ⊆ 𝖻^*(Ω_{n+1})`;
  `exists_posDef_unitRealForm`: so `Γ` is positive definite on the inner fields, the hypothesis
  `hΓ` of the statements above.

## Implementation notes

* **The factor `F` of the outer field.**  The Core moves the factors which read only the outer
  field out of the integral over `A^in` (`ζ(Ω^c_{n+1})`, `χ_n(Ω_n \ Ω^∼_{n+1})` and
  `e^{𝒲(U_{n+1}) - E}`).  Here `F` is a function of the field `A` with
  `F(A^in + A^out) = F(A^out)` for all `A^in`, `A^out` (`A^out` extended by zero); a constant is
  one, and so is a function of the restriction of `A` to the outer bonds.
* **The outer field.**  `𝖨`, the mean `a` and the outer form are functions of the outer *field*
  `A^out` (`def:inner-integral`); at the outer variable `A'^out` of a step they are read at
  `S.outerField Λ A'^out`.
* **Positivity.**  `hΓ : (S.innerGaussForm Λ).PosDef` is an explicit hypothesis.  The proof of
  `lem:step-term` takes it from `thm:unit-lattice`(i) at the background `U_{n+1}` of the step.
  The form `Γ` reads the background on the whole torus: the operator `G₁` of its first term is
  the inverse of an operator of the whole lattice (`PairConcrete.Data.G1`), as the Core notes
  after `def:step-operation` ("its operators are those of the background on the whole torus").
  The proof of (i) uses the background only through `U_{n+1} ∈ 𝔘(B₃ ε₁)` on the torus
  (`DomainSeq.exists_unitLattice_positivity_of_mem_regularFields`), and this is the hypothesis of
  `exists_le_unitRealForm` and `exists_posDef_unitRealForm`, with `M α ≤ a₉`.
* **The background of a step in `𝔘(α)` on the torus is owed.**  The background of a step
  (`stepMinimiser`) is the minimiser on the support `W` of `lem:old-tests`(ii), continued off `W`
  by the datum `V₀`, and the hypotheses of `prop:boundary-change` (`BoundaryChangeStep.Hyp`) make
  the data regular on `W` only.  The Core applies (i), stated "in the setting of
  `def:step-setting`" (data regular on the whole determining set, `U_{n+1}` the minimiser of the
  torus), to data regular on the support `W⁺` only (`prop:history-regular`(i)); it does not say
  why the background lies in `𝔘` off `W`.  Whoever applies the statements here at the step of a
  term carries `U_{n+1} ∈ 𝔘(α)` on the torus as a hypothesis until this is settled.
* **No integrability** is needed for the identity at a fixed outer field: the factor
  `e^{-½ S(A^out)}` and `F` are constants of the integral over `A^in`.

## References

* Core, `lem:step-term` and its proof ("The Gaussian weight"), `lem:gaussian-splitting`,
  `def:inner-integral`, `eq:inner-integral`, `def:step-operation`, `eq:step-operation`,
  `thm:unit-lattice`(i), `def:step-setting`, `prop:history-regular`.
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The inner integral at an outer field -/

namespace HistoryTests.BoundaryChangeStep

variable [NeZero N] {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The integral over the inner fluctuation at an outer field is the inner integral** (Core, the
proof of `lem:step-term`, "The Gaussian weight", with `lem:gaussian-splitting` and
`def:inner-integral`): for `Γ` positive definite on the inner fields, every threshold `t`, every
exponent `Θ`, every function `F` of the field which reads only the outer field
(`F(A^in + A^out) = F(A^out)`) and every outer field `A^out`,

`z^{(n)}_in ∫ χ^{(n)}_t(Λ)(A) F(A) e^{-½⟨A, Γ A⟩ + Θ(A)} dA^in
  = F(A^out) e^{-½⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩} 𝖨(A^out)`,

`A = A^in + A^out`, with `𝖨` the inner integral `eq:inner-integral` (`innerIntegral`) and the
outer form `outerForm`.  At the outer variable `A'^out` of a step the outer field is
`S.outerField Λ A'^out`
(`BoundaryChangeConstants.Holds.centralFactorIn_smul_regionInnerIntegral_eq`). -/
theorem centralFactorIn_smul_integral_eq_innerIntegral (hΓ : (S.innerGaussForm Λ).PosDef)
    (t : ℝ≥0∞) (Θ : (S.unitBonds → LieSpace S.P.hG) → ℂ) {F : (S.unitBonds → LieSpace S.P.hG) → ℂ}
    (hF : ∀ Ain Aout, F (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      F (σ.innerOuterFluct S.P.hG Λ 0 Aout))
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.centralFactorIn Λ • ∫ Ain, fluctPassProduct hk t
        (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
      (F (σ.innerOuterFluct S.P.hG Λ Ain Aout) *
        Complex.exp (-(S.gaussForm (σ.innerOuterFluct S.P.hG Λ Ain Aout) : ℂ) / 2 +
          Θ (σ.innerOuterFluct S.P.hG Λ Ain Aout))) =
      F (σ.innerOuterFluct S.P.hG Λ 0 Aout) * Complex.exp (-(S.outerForm Λ Aout : ℂ) / 2) *
        S.innerIntegral Λ t Θ Aout := by
  have hsplit (Ain : σ.innerBonds Λ → LieSpace S.P.hG) :
      F (σ.innerOuterFluct S.P.hG Λ Ain Aout) *
          Complex.exp (-(S.gaussForm (σ.innerOuterFluct S.P.hG Λ Ain Aout) : ℂ) / 2 +
            Θ (σ.innerOuterFluct S.P.hG Λ Ain Aout)) =
        F (σ.innerOuterFluct S.P.hG Λ 0 Aout) * Complex.exp (-(S.outerForm Λ Aout : ℂ) / 2) *
          Complex.exp (-(S.innerGaussForm Λ (Ain + S.innerMean Λ Aout) : ℂ) / 2 +
            Θ (σ.innerOuterFluct S.P.hG Λ Ain Aout)) := by
    rw [hF, S.gaussForm_innerOuterFluct hΓ, mul_assoc, ← Complex.exp_add]
    exact congrArg (F (σ.innerOuterFluct S.P.hG Λ 0 Aout) * Complex.exp ·) (by push_cast; ring)
  simp_rw [hsplit, ← mul_smul_comm]
  rw [integral_const_mul, innerIntegral, ← mul_smul_comm]

end HistoryTests.BoundaryChangeStep

/-! ### The inner integral at the outer variable of a step -/

namespace BoundaryChangeConstants.Holds

variable [NeZero N] {H : HistoryTests C G} {B : BoundaryChangeConstants} {O : OldTestsConstants}
  {eM₁ R₂ : ℕ} (h : B.Holds O H eM₁ R₂) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {S : H.BoundaryChangeStep eM₁ R₂ σ} (hS : S.Hyp B O)
include h hS

omit [NeZero N] in
/-- **The set `𝒜'_out` of the outer variables is open**: it is the preimage of the open set `𝒜'`
(`prop:boundary-change`(ii)) under the extension by zero. -/
theorem isOpen_outerPreDomain (Λ : Finset (C.r (n + 1) hk).Idx) :
    IsOpen (S.outerPreDomain Λ) :=
  (h.isDiffeomorphOn S hS).isOpen.preimage (LinearMap.continuous_of_finiteDimensional _)

/-- **The integral over the inner variable of a step is the inner integral** (Core, the proof of
`lem:step-term`, "The Gaussian weight": "with `z^{(n)} = z^{(n)}_in z^{(n)}_out` the integral over
`A^in` at a fixed outer variable is therefore the inner integral `𝖨` of `def:inner-integral`"): for
a union `Λ` in the start of the cascade with `Γ` positive definite on its inner fields, a threshold
`t ≤ ϑ_n`, `ϑ_n ≤ (π/2) C₁₂ ε_n`, every exponent `Θ`, every function `F` of the field which reads
only the outer field, and every outer variable `A'^out ∈ 𝒜'_out`,

`z^{(n)}_in ∫ χ^{(n)}_t(Λ)(A^in + A'^out) F(A) e^{-½⟨A, Γ A⟩ + Θ(A)} dA^in
  = F(A^out) e^{-½⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩} 𝖨(A^out)`,

the left side `regionInnerIntegral` of `eq:step-operation`, with the field `A = A^in + A^out` and
the outer field `A^out = Ψ_{n+1}(A'^out)` (`outerField`).  The Core writes `𝖨` and the outer form
at `A^out`; they are read at `S.outerField Λ A'^out` here.  `χ^{(n)}(Λ)` at `A'` is `χ^{(n)}(Λ)`
at `A` (`regionInnerIntegral_eq`). -/
theorem centralFactorIn_smul_regionInnerIntegral_eq {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hΓ : (S.innerGaussForm Λ).PosDef)
    {t : ℝ≥0∞} (ht : t ≤ H.ϑ n) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    (Θ : (S.unitBonds → LieSpace S.P.hG) → ℂ) {F : (S.unitBonds → LieSpace S.P.hG) → ℂ}
    (hF : ∀ Ain Aout, F (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      F (σ.innerOuterFluct S.P.hG Λ 0 Aout))
    {Aout : σ.outerBonds Λ → LieSpace S.P.hG} (hA : Aout ∈ S.outerPreDomain Λ) :
    S.centralFactorIn Λ • S.regionInnerIntegral Λ t
        (fun A ↦ F A * Complex.exp (-(S.gaussForm A : ℂ) / 2 + Θ A)) Aout =
      F (σ.innerOuterFluct S.P.hG Λ 0 (S.outerField Λ Aout)) *
        Complex.exp (-(S.outerForm Λ (S.outerField Λ Aout) : ℂ) / 2) *
        S.innerIntegral Λ t Θ (S.outerField Λ Aout) := by
  rw [h.regionInnerIntegral_eq hS hΛ ht hϑ hA]
  exact S.centralFactorIn_smul_integral_eq_innerIntegral hΓ t Θ hF _

/-- **The term of a region as an integral over the outer variable of the inner integral** (Core,
the proof of `lem:step-term`, "The change of variables" and "The Gaussian weight"): at the set `𝖱`
of the step, for every union `Λ` with `Γ` positive definite on its inner fields, a threshold
`t ≤ ϑ_n`, `ϑ_n ≤ (π/2) C₁₂ ε_n`, any threshold `t'`, a set `X` of cubes containing those of `Λ`,
every exponent `Θ` and every function `F` of the field which reads only the outer field, with
`f = F e^{-½⟨A, Γ A⟩ + Θ}` integrable on the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`,

`z^{(n)}_in ∫_{𝒜'} … 𝟏_{g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n} f … dA'
  = ∫_{𝒜'_out} (outer factor)(A'^out) F(A^out) e^{-½ S(A^out)} 𝖨(A^out) dA'^out`,

with the outer field `A^out = Ψ_{n+1}(A'^out)` and the outer factor `regionOuterFactor`
(`regionChangeIntegral_stepR_eq_setIntegral_outerPreDomain` and
`centralFactorIn_smul_regionInnerIntegral_eq`; for `Λ` outside the start of the cascade both
sides vanish). -/
theorem centralFactorIn_smul_regionChangeIntegral_stepR_eq (Λ : Finset (C.r (n + 1) hk).Idx)
    (hΓ : (S.innerGaussForm Λ).PosDef) {t : ℝ≥0∞} (ht : t ≤ H.ϑ n)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (t' : ℝ≥0∞)
    {X : Finset (C.s (n + 1) hk).Idx}
    (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X)
    (Θ : (S.unitBonds → LieSpace S.P.hG) → ℂ) {F : (S.unitBonds → LieSpace S.P.hG) → ℂ}
    (hF : ∀ Ain Aout, F (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      F (σ.innerOuterFluct S.P.hG Λ 0 Aout))
    (hf : IntegrableOn (fun A ↦ F A * Complex.exp (-(S.gaussForm A : ℂ) / 2 + Θ A))
      (fluctDomain S.P.hG S.g (H.stepRadius O n))) :
    S.centralFactorIn Λ • S.regionChangeIntegral t t' X σ.R Λ
        ((fluctDomain S.P.hG S.g (H.stepRadius O n)).indicator
          fun A ↦ F A * Complex.exp (-(S.gaussForm A : ℂ) / 2 + Θ A)) =
      ∫ Aout in S.outerPreDomain Λ,
        S.regionOuterFactor Λ t t' X σ.R (H.stepRadius O n) Aout •
          (F (σ.innerOuterFluct S.P.hG Λ 0 (S.outerField Λ Aout)) *
            Complex.exp (-(S.outerForm Λ (S.outerField Λ Aout) : ℂ) / 2) *
            S.innerIntegral Λ t Θ (S.outerField Λ Aout)) := by
  rw [h.regionChangeIntegral_stepR_eq_setIntegral_outerPreDomain hS Λ ht hϑ t' hX hf,
    ← integral_smul]
  refine setIntegral_congr_fun (h.isOpen_outerPreDomain hS Λ).measurableSet fun Aout hA ↦ ?_
  by_cases hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R
  · rw [smul_comm, h.centralFactorIn_smul_regionInnerIntegral_eq hS hΛ hΓ ht hϑ Θ hF hA]
  · simp [HistoryTests.BoundaryChangeStep.regionOuterFactor,
      HistoryTests.BoundaryChangeStep.regionChangeWeight,
      CubeSystem.regionIndicator_eq_zero_of_not_subset hΛ]

end BoundaryChangeConstants.Holds

/-! ### The positivity of `Γ` at a step -/

namespace HistoryTests.BoundaryChangeStep

variable [NeZero N]

/-- **`thm:unit-lattice`(i) at a step whose background lies in `𝔘(α)` on the torus** (Core,
`thm:unit-lattice`(i), as the proof of `lem:step-term` applies it: "with the form `Γ` positive
definite on the functions on `𝖡^in`"): for a connected `G` there are numbers `γ₀ > 0` and
`M_c ≥ L`, depending on `L` and `G` only, and for every logarithm radius `r` a number `a₉ > 0`,
depending on `L`, `G` and `r` only, such that at every step `S` of the tests of a cube system with
the scale factor `L`, the radius `r` and the block size `M ≥ M_c`, whose background `U_{n+1}` lies
in `𝔘(α)` on the torus with `0 ≤ α`, `M α ≤ a₉`, the form of the unit lattice at the background
satisfies `⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` for the functions `B̃` with values in `𝔤` on
every set `T ⊆ 𝖻^*(Ω_{n+1})`, in particular on the inner bonds `𝖻^*(Λ)` (`innerGaussForm`).

The Core's smallness is `M ε₁ ≤ a₉`, with `U_{n+1} ∈ 𝔘(B₃ ε₁)`.  The hypothesis
`U_{n+1} ∈ 𝔘(α)` is on the whole torus: `Γ` reads the background everywhere (the operator `G₁` of
its first term is the inverse of an operator of the whole lattice), and the hypotheses of
`prop:boundary-change` (`Hyp`) make the data regular on the support `W` only, the background being
continued off `W` by `V₀`.  That the background of a step lies in `𝔘(α)` on the torus is owed (see
the module docstring).  Not to be confused with `DomainSeq.exists_unitLattice_positivity`, at the
points of a step (`StepPoint`) with data regular on the torus; both are corollaries of
`DomainSeq.exists_unitLattice_positivity_of_mem_regularFields`. -/
theorem exists_le_unitRealForm [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ γ₀ > (0 : ℝ), ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a₉ > (0 : ℝ),
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k}
        {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ),
        C.L = L → H.cubeTest.r = r → Mc ≤ C.M → ∀ {α : ℝ}, 0 ≤ α → (C.M : ℝ) * α ≤ a₉ →
        SupportField.restrict univ S.background ∈
          regularFields (ℓ.step σ S.hLR).toDomainSeq univ S.P.hG α →
        ∀ T ⊆ S.unitBonds, ∀ B : T → LieSpace S.P.hG,
          γ₀ * fluctPairing T (LieSpace S.P.hG) B B ≤ unitRealForm S.P.hG S.unitData T B := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, h⟩ := DomainSeq.exists_unitLattice_positivity_of_mem_regularFields hG L
  refine ⟨γ₀, hγ₀, Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  refine ⟨a₉, ha₉, fun {C H eM₁ R₂ n ℓ hk σ} S hL hr' hMc α hα hMα hU T hT B ↦ ?_⟩
  subst hr'
  have hΩ : (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 2) = ∅ := by
    change (ℓ.step σ S.hLR).Ω (n + 2) = ∅
    rw [Label.step_Ω_of_ne _ _ (by omega), ℓ.Ω_of_lt _ (by omega)]
  have hT' := hT.trans (Label.stepUnitBonds_eq_starBonds_stepCoordinateSets ℓ σ S.hLR).subset
  rw [DomainSeq.starBonds_stepCoordinateSets] at hT'
  have hle := h hL (ℓ.step σ S.hLR).toDomainSeq hk le_rfl hMc hΩ hα hMα S.background hU T
    hT' B
  have hre := (Complex.le_def.1 hle).1
  rw [Complex.ofReal_re] at hre
  rw [unitRealForm_apply, unitData]
  convert hre using 4

/-- **`Γ` is positive definite at a step whose background lies in `𝔘(α)` on the torus** (Core,
`def:unit-form`(iii), from `thm:unit-lattice`(i), as the proof of `lem:step-term` applies it), in
the setting of `exists_le_unitRealForm`: the form of the unit lattice at the background is
positive definite on the functions on every set `T ⊆ 𝖻^*(Ω_{n+1})`; at `T = 𝖻^*(Λ)` this is
`(S.innerGaussForm Λ).PosDef`, the hypothesis `hΓ` of
`BoundaryChangeConstants.Holds.centralFactorIn_smul_regionInnerIntegral_eq`.  That the background of
a step lies in `𝔘(α)` on the torus is owed (see the module docstring). -/
theorem exists_posDef_unitRealForm [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a₉ > (0 : ℝ),
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k}
        {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ),
        C.L = L → H.cubeTest.r = r → Mc ≤ C.M → ∀ {α : ℝ}, 0 ≤ α → (C.M : ℝ) * α ≤ a₉ →
        SupportField.restrict univ S.background ∈
          regularFields (ℓ.step σ S.hLR).toDomainSeq univ S.P.hG α →
        ∀ T ⊆ S.unitBonds, (unitRealForm S.P.hG S.unitData T).PosDef := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, h⟩ := exists_le_unitRealForm hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact ⟨a₉, ha₉, fun S hL hr' hMc α hα hMα hU T hT B hB ↦
    (mul_pos hγ₀ (fluctPairing_self_pos hB)).trans_le (h S hL hr' hMc hα hMα hU T hT B)⟩

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
