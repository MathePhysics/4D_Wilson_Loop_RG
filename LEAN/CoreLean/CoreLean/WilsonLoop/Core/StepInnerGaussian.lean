module

public import CoreLean.WilsonLoop.Core.StepInnerIntegral
public import CoreLean.WilsonLoop.Core.UnitLattice
public import CoreLean.WilsonLoop.Core.UnitLatticeSupport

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
* `HistoryTests.BoundaryChangeStep.IsRegularStep`: the Dirichlet domain and the support of a step are those of `def:step-setting`, and the background
  lies in `𝔘(α)` on the support.
* `HistoryTests.BoundaryChangeStep.exists_le_unitRealForm`: **`thm:unit-lattice`(i) at such a step**, `M α ≤ a₉`:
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
  The operators of the form `Γ` are those of the Dirichlet domain `Ω_D` of the step, and they read the
  background on its support `W` only (`def:step-setting`), so that the regularity on `W` suffices
  (`IsRegularStep`, `exists_le_unitRealForm`, `exists_posDef_unitRealForm`, with `M α ≤ a₉`).
* **No integrability** is needed for the identity at a fixed outer field: the factor
  `e^{-½ S(A^out)}` and `F` are constants of the integral over `A^in`.

## References

* Core, `lem:step-term` and its proof ("The Gaussian weight"), `lem:gaussian-splitting`,
  `def:inner-integral`, `eq:inner-integral`, `def:step-operation`, `eq:step-operation`,
  `thm:unit-lattice`(i), `def:step-setting`, `prop:history-regular`.
-/

@[expose] public section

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
      CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions
        (CubeSystem.notMem_cascadeRegions_of_not_subset hΛ)]

end BoundaryChangeConstants.Holds

/-! ### The positivity of `Γ` at a step -/

namespace HistoryTests.BoundaryChangeStep

variable [NeZero N] {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}

open Lattices SeqDom SequenceAverages RetainedUnit RetainedGauge WalkFamilies in
/-- **A step in the setting of `def:step-setting`, with a background in `𝔘(α)` on its support**: the Dirichlet domain `Ω_D` is wide for the old sequence,
a union of cells of side `Ma₀` or the torus, and contains the points within `3a_{n+1}` of `Ω_{n+1}`; the support `W` contains the neighbourhoods of `Ω_D`
which the walks with the block side `L^{m_w}` and the radius `R_W` read, and `Ω_n` for `n ≥ 1`; the background lies in `𝔘(α)` on `W`; and its average
`V^{(n)}` is the reference field of a real setting of the coordinates with the sets `𝖼(𝒪)`, `𝖻(𝒪)` (`prop:unit-linearising`(iv)). -/
structure IsRegularStep (S : H.BoundaryChangeStep eM₁ R₂ σ) (mw RW : ℕ) (α : ℝ) : Prop where
  isWide : (oldSeq (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n).IsWide S.ΩD
  cells : S.ΩD = Set.univ ∨ ∃ K : Set (Tor (ellT C.L C.mT)),
    K ⊆ Lattices.Lat (ellT C.L C.mT) (((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k 0) ∧
      S.ΩD = ⋃ c ∈ K, Lattices.cell (((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k 0) c
  near : ∀ z, (∃ y ∈ (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.Ω (n + 1), dist z y ≤ 3 * sp C.L C.k (n + 1)) → z ∈ S.ΩD
  support : IsWalkSupport (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n mw RW S.ΩD
    (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size)))
  Ω_subset : 1 ≤ n → (ℓ.step σ S.hLR).toDomainSeq.Ω n ⊆ S.W.sites
  regular : SupportField.restrict S.W.sites S.background ∈ regularFields (ℓ.step σ S.hLR).toDomainSeq S.W.sites S.P.hG α
  exists_setting : ∃ s : CoordSetting G (r0 (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom) (avgHoloRadius H.cubeTest.r C.L))
      (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom) C.mT C.k n,
    s.Vref = averaged (ℓ.step σ S.hLR).toDomainSeq.toSeqDom (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) n ∧
      (∀ c, c ∈ s.cset ↔ c ∈ cO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) ∧
      (∀ b, b ∈ s.bset ↔ b ∈ bO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) ∧ s.IsReal

/-- **`thm:unit-lattice`(i) at a step on a support** (Core, `thm:unit-lattice`(i), as the proof of `lem:step-term` applies it: "with the form `Γ`
positive definite on the functions on `𝖡^in`"): for a connected `G`, an odd `L ≥ 3`, and a logarithm radius `r` there are numbers `γ₀, a₉ > 0`, `M_c`,
`m₁`, `R₁`, depending on `L`, `G`, and `r` only, such that at every step of the tests of a cube system with the scale factor `L`, the radius `r`, and the
block size `M ≥ M_c` in the setting `IsRegularStep` with `0 < α`, `Mα ≤ a₉`, and `(24 + 5R₁)L^{m₁} ≤ L^{m_w}`, the form of the unit lattice satisfies
`⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` for the functions `B̃` with values in `𝔤` on every set `T ⊆ 𝖻^*(Ω_{n+1})`, in particular on the inner bonds
`𝖻^*(Λ)` (`innerGaussForm`). -/
theorem exists_le_unitRealForm [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL3 : 3 ≤ L) (hLo : Odd L) :
    ∃ (Mc m₁ R₁ : ℕ) (γ₀ a₉ : ℝ), 0 < γ₀ ∧ 0 < a₉ ∧
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k}
        {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ),
        C.L = L → H.cubeTest.r = r → Mc ≤ C.M → ∀ {mw RW : ℕ}, (24 + 5 * R₁) * C.L ^ m₁ ≤ C.L ^ mw →
        ∀ {α : ℝ}, 0 < α → (C.M : ℝ) * α ≤ a₉ → S.IsRegularStep mw RW α →
        ∀ T ⊆ S.unitBonds, ∀ B : T → LieSpace S.P.hG,
          γ₀ * fluctPairing T (LieSpace S.P.hG) B B ≤ unitRealForm S.P.hG S.unitForms T B := by
  obtain ⟨Mc, m₁, R₁, γ₀, a₉, hγ₀, ha₉, h⟩ := DomainSeq.exists_le_unitRealForm_formsOn (N := N) hr hG L hL3 hLo
  refine ⟨Mc, m₁, R₁, γ₀, a₉, hγ₀, ha₉, fun {C H eM₁ R₂ n ℓ hk σ} S hL hr' hMc {mw RW} hmw {α} hα hMα hS T hT B ↦ ?_⟩
  subst hr'
  have hΩ : (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 2) = ∅ := by
    change (ℓ.step σ S.hLR).Ω (n + 2) = ∅
    rw [Label.step_Ω_of_ne _ _ (by omega), ℓ.Ω_of_lt _ (by omega)]
  have hT' := hT.trans (Label.stepUnitBonds_eq_starBonds_stepCoordinateSets ℓ σ S.hLR).subset
  rw [DomainSeq.starBonds_stepCoordinateSets] at hT'
  obtain ⟨s, hV, hcs, hbs, hreal⟩ := hS.exists_setting
  exact h hL (ℓ.step σ S.hLR).toDomainSeq hk le_rfl hMc hΩ hS.isWide hS.cells hS.near hmw hS.support hS.Ω_subset hα hS.regular hMα s hV hcs hbs hreal T
    hT' B

/-- **`Γ` is positive definite at a step on a support** (Core, `def:unit-form`(iii), from `thm:unit-lattice`(i), as the proof of `lem:step-term` applies
it), in the setting of `exists_le_unitRealForm`: the form of the unit lattice at the background is positive definite on the functions on every set
`T ⊆ 𝖻^*(Ω_{n+1})`; at `T = 𝖻^*(Λ)` this is `(S.innerGaussForm Λ).PosDef`, the hypothesis `hΓ` of
`BoundaryChangeConstants.Holds.centralFactorIn_smul_regionInnerIntegral_eq`. -/
theorem exists_posDef_unitRealForm [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL3 : 3 ≤ L) (hLo : Odd L) :
    ∃ (Mc m₁ R₁ : ℕ) (a₉ : ℝ), 0 < a₉ ∧
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k}
        {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ),
        C.L = L → H.cubeTest.r = r → Mc ≤ C.M → ∀ {mw RW : ℕ}, (24 + 5 * R₁) * C.L ^ m₁ ≤ C.L ^ mw →
        ∀ {α : ℝ}, 0 < α → (C.M : ℝ) * α ≤ a₉ → S.IsRegularStep mw RW α →
        ∀ T ⊆ S.unitBonds, (unitRealForm S.P.hG S.unitForms T).PosDef := by
  obtain ⟨Mc, m₁, R₁, γ₀, a₉, hγ₀, ha₉, h⟩ := exists_le_unitRealForm (N := N) hr hG L hL3 hLo
  exact ⟨Mc, m₁, R₁, a₉, ha₉, fun S hL hr' hMc _ _ hmw _ hα hMα hS T hT B hB ↦
    (mul_pos hγ₀ (fluctPairing_self_pos hB)).trans_le (h S hL hr' hMc hmw hα hMα hS T hT B)⟩

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
