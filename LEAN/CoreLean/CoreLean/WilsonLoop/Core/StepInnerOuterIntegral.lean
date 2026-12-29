module

public import CoreLean.WilsonLoop.Core.StepOuterFactors
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral

/-!
# The term of a region as an integral over the outer variable — `lem:step-term`

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The change of
variables") writes the variable of the term of a union `Λ = Λ_{n+1}` as `A' = A^in + A'^out`, the
inner variable on `𝖡^in = 𝖻^*(Λ)` and the outer variable on `𝖡^out`, and integrates first over
`A^in`, then over `A'^out` (`def:step-operation`).  This file makes the split measure theory, and
writes the term of a region (`BoundaryChangeStep.regionChangeIntegral`) as an iterated integral,
with a factor which reads only the outer variable and an integral over the inner variable:

`∫_{𝒜'} … dA' = ∫_{𝒜'_out} (outer factor)(A'^out) ∫ χ^{(n)}(Λ)(A') f(A^in + A^out) dA^in dA'^out`.

Two conditions on the inner variable are dropped on the way (ledger #804):

* the condition `g_n ‖A^in(b)‖ < 1/160` of `𝒜'` at the inner bonds: `𝒜'` is the rectangle
  `𝒜'_out × 𝒜` (`innerOuterEquiv_preimage_preDomain`), and the inner factor `𝒜` is dropped where
  `χ^{(n)}(Λ) ≠ 0`, since there `g_n ‖A^in(b)‖ < ϑ_n ≤ (π/2) C₁₂ ε_n < 1/160`;
* the inner half of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of the function: where
  `χ^{(n)}(Λ) ≠ 0`, every inner bond is a bond of the test of a cube of `Λ`
  (`exists_mem_refine_mem_deviationBonds`), so that `g_n ‖A^in(b)‖ < ϑ_n ≤ (π/2) C₁₂ ε_n`
  (`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`).  This is the only use of the upper
  bound `ϑ_n ≤ (π/2) C₁₂ ε_n` of `lem:step-term`, as in the Core's last sentence of "The change of
  variables".

## Main definitions

* `HistoryTests.BoundaryChangeStep.outerField`: the outer field `A^out = Ψ_{n+1}(A'^out)` on
  `𝖡^out` (`def:step-operation`).
* `HistoryTests.BoundaryChangeStep.outerPreDomain`: the set `𝒜'_out` of the outer variables
  `A'^out ∈ 𝒜'`.
* `HistoryTests.BoundaryChangeStep.regionOuterFactor`: the factors which read only the outer
  variable: `|det DΨ_{n+1}|`, the weight `𝟏_Λ χ^{(n)}(X \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})`
  (`regionChangeWeight`) and the indicator of the outer half of the domain of the function.
* `HistoryTests.BoundaryChangeStep.regionInnerIntegral`: the integral over the inner variable of
  `χ^{(n)}(Λ) f`, over all `A^in`.

## Main statements

* `HistoryTests.BoundaryChangeStep.change_innerOuterFluct`:
  `Ψ_{n+1}(A^in + A'^out) = A^in + A^out`.
* `HistoryTests.BoundaryChangeStep.innerOuterEquiv_preimage_preDomain`: `𝒜' = 𝒜'_out × 𝒜`.
* `CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`: the inner variable lies in the domain
  of the function where `χ_t(Λ) ≠ 0`, for `t ≤ (π/2) C₁₂ ε_n`.
* `HistoryTests.BoundaryChangeStep.regionChangeIntegrand_innerOuterFluct`: the integrand at
  `A^in + A'^out` is the outer factor times `χ^{(n)}(Λ) f`.
* `BoundaryChangeConstants.Holds.integrableOn_regionChangeIntegrand`: the integrand is integrable on
  `𝒜'` (from `prop:boundary-change`(ii) and the change of variables).
* `HistoryTests.BoundaryChangeStep.setIntegral_preDomain_eq_setIntegral_outerPreDomain`,
  `BoundaryChangeStep.integrableOn_setIntegral_boundaryDomain`: Fubini's theorem on `𝒜'_out × 𝒜`.
* `HistoryTests.BoundaryChangeStep.regionOuterFactor_nonneg`,
  `BoundaryChangeStep.regionChangeIntegral_nonneg`,
  `BoundaryChangeStep.norm_regionInnerIntegral_le`,
  `BoundaryChangeStep.regionInnerIntegral_nonneg`: the outer factor and the term of a region at a
  nonnegative function are nonnegative, and the integral over the inner variable is monotone in the
  norm.
* `HistoryTests.BoundaryChangeStep.Hyp.setIntegral_regionChangeIntegrand_innerOuterFluct`: the
  integral over the inner variable of the integrand is the outer factor times
  `regionInnerIntegral`.
* `BoundaryChangeConstants.Holds.regionChangeIntegral_eq_setIntegral_outerPreDomain`: **the term
  of a region as an integral over the outer variable of an integral over the inner variable**, for
  a union `Λ` in the start of the cascade and any set `R`, whose integrand is integrable on `𝒜'_out`
  (`Holds.integrableOn_regionOuterFactor_smul_regionInnerIntegral`);
  `Holds.regionChangeIntegral_stepR_eq_setIntegral_outerPreDomain`: the same for every union `Λ`,
  at the set `𝖱` of the step (the Core's form).

## Implementation notes

* `χ^{(n)}(Λ)` is read at `A' = A^in + A'^out`, as in `eq:step-operation` (the characteristic
  functions at `A'`, `prop:boundary-change`(iii)).  The integral `𝖨` of `def:inner-integral` and
  `lem:inner-mean` read it at the field `A = A^in + A^out`, with the outer field
  `A^out = Ψ_{n+1}(A'^out)`; for a union `Λ` in the start of the cascade and
  `t ≤ ϑ_n ≤ (π/2) C₁₂ ε_n` (under `BoundaryChangeConstants.Holds` and `BoundaryChangeStep.Hyp`)
  the two readings agree at every outer variable of `𝒜'_out`
  (`BoundaryChangeConstants.Holds.regionInnerIntegral_eq`, `Core/StepGaussianWeight.lean`).
* The function is `F = 𝟏_{g‖A‖_∞ ≤ r} f`, the form of the term of `(Ω_{n+1}, 𝖱, Λ)`
  (`StepIdentitySetting.regionChangeTerm`), with `f` integrable on the domain.

## References

* Core, `def:step-operation`, the proof of `lem:step-term` ("The change of variables"),
  `prop:boundary-change`, `def:inner-integral`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The inner variable in the domain of the function -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}
  {G : GaugeGroup N} {hG : G.LieInput}
  {Ain : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) →
    LieSpace hG}
  {Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω)
    ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG} {g r : ℝ} {t : ℝ≥0∞}

/-- **Where `χ_t(Λ)` does not vanish the inner variable lies in the domain of the function**
(Core, the proof of `lem:step-term`, "The change of variables": "the bound
`g_n ‖A^in(b)‖ < ϑ_n ≤ (π/2) C₁₂ ε_n` where `χ^{(n)}(Λ_{n+1})` does not vanish puts the inner
variable in the domain of the integral"): every inner bond is a bond of the test of a cube of `Λ`
(`exists_mem_refine_mem_deviationBonds`), so that `g ‖A^in(b)‖ < t ≤ r` there.  The Core's
threshold is `t = ϑ_n` and its radius `r = (π/2) C₁₂ ε_n`. -/
theorem mem_fluctDomain_of_fluctPassProduct_ne_zero (htr : t ≤ ENNReal.ofReal r)
    (h : fluctPassProduct hk t
      (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) ≠ 0) :
    Ain ∈ fluctDomain hG g r := by
  intro u
  obtain ⟨b, hb⟩ := (C.unitBond n hk).surjective u.1
  have hu : C.unitBond n hk b ∈ C.unitStarBondsIn n hk _ _ := hb ▸ u.2
  obtain ⟨h₁, h₂⟩ := Scales.mem_unitStarBondsIn.1 hu
  obtain ⟨c, hc, hbc⟩ := exists_mem_refine_mem_deviationBonds h₁ h₂
  have hlt := ((le_sup hbc).trans_lt (sharpProduct_ne_zero_iff.1 h c hc)).trans_le htr
  rw [fluctMagnitude, Scales.fluctOnBonds_of_mem _ (C.unitStarBondsIn_subset n hk _ _ hu),
    Scales.innerOuterFluct_apply_of_mem_in _ _ hu] at hlt
  obtain rfl : (⟨_, hu⟩ : C.unitStarBondsIn n hk _ _) = u := Subtype.ext hb
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le

end CubeSystem

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ) (Λ : Finset (C.r (n + 1) hk).Idx)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The outer field -/

/-- **The outer field `A^out = Ψ_{n+1}(A'^out)`** of a step (Core, `def:step-operation`), on the
outer bonds `𝖡^out`: `Ψ_{n+1}` at the outer variable extended by zero, read at the outer bonds.
It vanishes nowhere else (`change_extendFluct_outer`). -/
def outerField (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : σ.outerBonds Λ → LieSpace S.P.hG :=
  fun u ↦ S.change (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)
    (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) u)

variable {Λ} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
include hΛ

/-- **`Ψ_{n+1}` maps the outer variables to the outer fields**: `Ψ_{n+1}(A'^out) = A^out`, both
extended by zero, for a union `Λ` in the start of the cascade (`Ψ_{n+1}` is the identity at the
inner bonds). -/
theorem change_extendFluct_outer (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.change (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout) =
      extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) (S.outerField Λ Aout) := by
  funext u
  by_cases hu : u.1 ∈ σ.innerBonds Λ
  · have hout : u.1 ∉ σ.outerBonds Λ :=
      disjoint_left.1 (C.disjoint_unitStarBondsIn_unitStarBondsOut n hk _ _) hu
    rw [change, stepChange_apply_of_mem_innerBonds H S.P σ S.hLR _ _ _ _ hΛ _ hu,
      extendFluct_apply_of_notMem _ _ hout, extendFluct_apply_of_notMem _ _ hout]
  · rw [extendFluct_apply_of_mem _ _ (show u.1 ∈ σ.outerBonds Λ from mem_sdiff.2 ⟨u.2, hu⟩)]
    rfl

variable (Ain : σ.innerBonds Λ → LieSpace S.P.hG) (Aout : σ.outerBonds Λ → LieSpace S.P.hG)

/-- **`Ψ_{n+1}(A^in + A'^out) = A^in + A^out`** (Core, the proof of `lem:step-term`, "The change of
variables": "`A = A^in + A^out` with `A^out = Ψ_{n+1}(A')` on the other bonds"), for a union `Λ`
in the start of the cascade. -/
theorem change_innerOuterFluct :
    S.change (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout) := by
  rw [change, stepChange_innerOuterFluct H S.P σ S.hLR _ _ _ _ _ _ hΛ, ← change,
    S.change_extendFluct_outer hΛ,
    Label.StepChoice.innerOuterFluct, add_comm (extendFluct S.P.hG _ Ain)]

omit hΛ

omit [CompactSpace G.carrier] in
/-- **The fluctuation field at `A^in + A'^out`** is the field of `Scales.innerOuterFluct` on
the bonds of the region, the form in which the factors of a step are split
(`Core/StepOuterFactors.lean`). -/
theorem fluct_innerOuterFluct :
    S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      C.fluctOnBonds n hk _ (C.innerOuterFluct n hk S.P.hG _ _ Ain Aout) :=
  rfl

/-! ### The set `𝒜'` as a rectangle -/

variable (Λ) in
/-- **The set `𝒜'_out` of the outer variables of `𝒜'`**: the `A'^out` on `𝖡^out` whose extension
by zero lies in `𝒜'`.  With `A^in` in `𝒜`, these are the points of `𝒜'`
(`innerOuterEquiv_preimage_preDomain`). -/
def outerPreDomain : Set (σ.outerBonds Λ → LieSpace S.P.hG) :=
  extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) ⁻¹' S.preDomain

include hΛ in
/-- **`𝒜'` is the rectangle `𝒜'_out × 𝒜`** in the variables `(A'^out, A^in)` (Core,
`prop:boundary-change`, the proof of `lem:step-term`), for a union `Λ` in the start of the
cascade: at an inner bond `Ψ_{n+1}(A')` is `A^in`, and the condition `g_n ‖A^in(b)‖ < 1/160` of
`𝒜` implies the condition `g_n ‖A'(b)‖ < 1/64`. -/
theorem innerOuterEquiv_preimage_preDomain :
    σ.innerOuterEquiv S.P.hG Λ ⁻¹' S.preDomain = S.outerPreDomain Λ ×ˢ boundaryDomain S.g := by
  have h64 : ∀ {Ain : σ.innerBonds Λ → LieSpace S.P.hG} {Aout : σ.outerBonds Λ → _},
      (∀ u, S.g * ‖val (σ.innerOuterFluct S.P.hG Λ Ain Aout u)‖ < 1 / 64) ↔
        (∀ u, S.g * ‖val (Ain u)‖ < 1 / 64) ∧ ∀ u, S.g * ‖val (Aout u)‖ < 1 / 64 :=
    σ.forall_innerOuterFluct_mem_iff (s := {x | S.g * ‖val x‖ < 1 / 64})
  ext ⟨Aout, Ain⟩
  rw [Set.mem_preimage, Label.StepChoice.innerOuterEquiv_apply, Set.mem_prod, outerPreDomain,
    Set.mem_preimage, ← Label.StepChoice.innerOuterFluct_zero_left]
  dsimp only
  rw [preDomain, stepPreDomain_eq, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_preimage, ← change, S.change_innerOuterFluct hΛ, S.change_innerOuterFluct hΛ,
    Label.StepChoice.innerOuterFluct_mem_boundaryDomain_iff,
    Label.StepChoice.innerOuterFluct_mem_boundaryDomain_iff]
  simp only [Set.mem_ofPred_eq, h64]
  have h0' : ∀ u, S.g * ‖val ((0 : σ.innerBonds Λ → LieSpace S.P.hG) u)‖ < 1 / 64 := by simp
  exact ⟨fun ⟨⟨_, ho⟩, hi, hf⟩ ↦ ⟨⟨⟨h0', ho⟩, zero_mem_boundaryDomain S.g, hf⟩, hi⟩,
    fun ⟨⟨⟨_, ho⟩, _, hf⟩, hi⟩ ↦ ⟨⟨fun u ↦ (hi u).trans (by norm_num), ho⟩, hi, hf⟩⟩

/-! ### The outer factor and the inner integral -/

variable (Λ) in
/-- **The factor of the term of a region which reads only the outer variable** (Core,
`def:step-operation`, `eq:step-operation`; the proof of `lem:step-term`): at the outer variable
`A'^out`, the Jacobian `|det DΨ_{n+1}(A'^out)|`, the weight
`𝟏_Λ χ^{(n)}(X \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})` read at the outer bonds
(`regionChangeWeight`), and the indicator of the outer half of the domain `g_n ‖A‖_∞ ≤ r` of the
function, at the outer field `A^out`.  `eq:step-operation` does not display this indicator; the
Core carries it tacitly, in the restriction of the domain in "The change of variables" and in the
bound `g_n ‖A^out‖_∞ ≤ (π/2) C₁₂ ε_n` used in "The inner integral".  The Core's set is
`X = Ω^{∼-1}_{n+1} \ 𝖱`, its thresholds `t = ϑ_n`, `t' = ϑ_n/K_m`, and its radius
`r = (π/2) C₁₂ ε_n`. -/
def regionOuterFactor (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (r : ℝ)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : ℝ :=
  |(fderiv ℝ S.change (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)).det| *
    S.regionChangeWeight t t' (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ
      (C.fluctOnBonds n hk _ Aout) *
    (fluctDomain S.P.hG S.g r).indicator 1 (S.outerField Λ Aout)

variable (Λ) in
/-- **The integral over the inner variable** of the term of a region (Core, `def:step-operation`,
the proof of `lem:step-term`): at the outer variable `A'^out`,
`∫ χ^{(n)}_t(Λ)(A^in + A'^out) f(A^in + A^out) dA^in`, over all `A^in` on `𝖡^in`, the function
read at the field `A = A^in + A^out` with the outer field `A^out = Ψ_{n+1}(A'^out)`.  It is the
form of `eq:step-operation`, which reads `χ^{(n)}(Λ)` at `A' = A^in + A'^out`; `def:inner-integral`
and `lem:inner-mean` read it at the field `A = A^in + A^out`.  For a union `Λ` in the start of
the cascade and `t ≤ ϑ_n ≤ (π/2) C₁₂ ε_n` (under `BoundaryChangeConstants.Holds` and
`BoundaryChangeStep.Hyp`) the two readings give the same integral at every outer variable of
`𝒜'_out` (`BoundaryChangeConstants.Holds.regionInnerIntegral_eq`,
`Core/StepGaussianWeight.lean`). -/
def regionInnerIntegral (t : ℝ≥0∞) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : E :=
  ∫ Ain, fluctPassProduct hk t
      (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
    f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))

/-- The factor of the term of a region which reads only the outer variable is nonnegative: a
Jacobian in absolute value, a weight in `[0, 1]` and an indicator. -/
theorem regionOuterFactor_nonneg (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (r : ℝ)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : 0 ≤ S.regionOuterFactor Λ t t' X R r Aout :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (S.regionChangeWeight_mem_Icc ..).1)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- The term of a region at a nonnegative real function is nonnegative: the Jacobian is taken in
absolute value and the weight `regionChangeWeight` lies in `[0, 1]`. -/
theorem regionChangeIntegral_nonneg (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) {F : (S.unitBonds → LieSpace S.P.hG) → ℝ}
    (hF : ∀ A, 0 ≤ F A) : 0 ≤ S.regionChangeIntegral t t' X R Λ F :=
  integral_nonneg fun _ ↦ smul_nonneg (abs_nonneg _)
    (smul_nonneg (S.regionChangeWeight_mem_Icc ..).1 (hF _))

/-- **The norm of the integral over the inner variable is at most the integral of the norm of the
function**, `χ^{(n)}(Λ)` taking its values in `[0, 1]`. -/
theorem norm_regionInnerIntegral_le (t : ℝ≥0∞) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    ‖S.regionInnerIntegral Λ t f Aout‖ ≤ S.regionInnerIntegral Λ t (fun A ↦ ‖f A‖) Aout := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun Ain ↦ ?_))
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (fluctPassProduct_mem_Icc ..).1, smul_eq_mul]

/-- The integral over the inner variable of a nonnegative function is nonnegative. -/
theorem regionInnerIntegral_nonneg (t : ℝ≥0∞) {f : (S.unitBonds → LieSpace S.P.hG) → ℝ}
    (hf : ∀ A, 0 ≤ f A) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    0 ≤ S.regionInnerIntegral Λ t f Aout :=
  integral_nonneg fun _ ↦ smul_nonneg (fluctPassProduct_mem_Icc ..).1 (hf _)

include hΛ in
/-- **The integrand at `A' = A^in + A'^out` is the outer factor times `χ^{(n)}(Λ) f`** (Core,
`def:step-operation` and the remark after it, the proof of `lem:step-term`), for a union `Λ` in
the start of the cascade, a set `X ⊇ Λ` of cubes, a function `F = 𝟏_{g ‖A‖_∞ ≤ r} f` and a
threshold `t ≤ r`: the factors but `χ^{(n)}(Λ)` read the outer variable
(`Core/StepOuterFactors.lean`), and where `χ^{(n)}(Λ) ≠ 0` the inner half of the indicator is one
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`). -/
theorem regionChangeIntegrand_innerOuterFluct {t : ℝ≥0∞} {r : ℝ} (htr : t ≤ ENNReal.ofReal r)
    (t' : ℝ≥0∞) {X : Finset (C.s (n + 1) hk).Idx}
    (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X)
    (R : Finset (C.s (n + 1) hk).Idx) (f : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionChangeIntegrand t t' X R Λ ((fluctDomain S.P.hG S.g r).indicator f)
        (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      S.regionOuterFactor Λ t t' X R r Aout •
        (fluctPassProduct hk t
            (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
            (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
          f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))) := by
  classical
  rw [regionChangeIntegrand, regionChangeWeight, S.change_innerOuterFluct hΛ, change,
    fderiv_stepChange_innerOuterFluct H S.P σ S.hLR _ _ _ _ _ _ hΛ, S.fluct_innerOuterFluct,
    CubeSystem.regionIndicator_innerOuterFluct,
    CubeSystem.fluctPassProduct_innerOuterFluct_eq_mul _ _ _ _ hX,
    show localDeviationProduct hk H.κs (H.ϑ n) S.g
        (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk S.P.hG _ _ Ain Aout))
        S.localisedField S.referenceField S.testCubes = _ from
      σ.localDeviationProduct_innerOuterFluct hΛ Ain Aout ..]
  rcases eq_or_ne (C.regionIndicator hk σ.region R t' Λ
    (fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout))) 0 with hi | hi
  · simp [regionOuterFactor, regionChangeWeight, hi]
  rw [CubeSystem.fluctFailProduct_innerOuterFluct _ _ _ _
    (CubeSystem.subset_cascadeStart_of_regionIndicator_ne_zero hi)]
  rcases eq_or_ne (fluctPassProduct hk t
    (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ)) 0 with hχ | hχ <;>
    rw [S.fluct_innerOuterFluct] at hχ
  · simp [hχ]
  have hin := CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero htr hχ
  rw [Set.indicator_apply, Label.StepChoice.innerOuterFluct_mem_fluctDomain_iff, regionOuterFactor,
    regionChangeWeight, Set.indicator_apply]
  simp only [hin, true_and]
  split_ifs
  · simp only [smul_smul, Pi.one_apply, mul_one]
    congr 1
    ring
  · simp

/-! ### Fubini's theorem on `𝒜'` -/

include hΛ in
/-- **The integral over `𝒜'` as an integral over the outer variable of an integral over the inner
variable** (Core, the proof of `lem:step-term`, "The change of variables"): for a union `Λ` in the
start of the cascade and a function `φ` integrable on `𝒜'`,
`∫_{𝒜'} φ = ∫_{𝒜'_out} ∫_𝒜 φ(A^in + A'^out) dA^in dA'^out`, by the split
`𝖻^*(Ω_{n+1}) = 𝖡^out ⊔ 𝖡^in`, which preserves the volume, the rectangle `𝒜' = 𝒜'_out × 𝒜`, and
Fubini's theorem. -/
theorem setIntegral_preDomain_eq_setIntegral_outerPreDomain
    {φ : (S.unitBonds → LieSpace S.P.hG) → E} (hφ : IntegrableOn φ S.preDomain) :
    ∫ A' in S.preDomain, φ A' =
      ∫ Aout in S.outerPreDomain Λ, ∫ Ain in boundaryDomain S.g,
        φ (σ.innerOuterFluct S.P.hG Λ Ain Aout) := by
  have he := σ.measurePreserving_innerOuterEquiv (hG := S.P.hG) (Λ := Λ)
  have hemb := (σ.innerOuterEquiv S.P.hG Λ).toHomeomorph.measurableEmbedding
  rw [← he.setIntegral_preimage_emb hemb, S.innerOuterEquiv_preimage_preDomain hΛ,
    Measure.volume_eq_prod, setIntegral_prod]
  · simp only [Label.StepChoice.innerOuterEquiv_apply]
  · rw [← Measure.volume_eq_prod, ← S.innerOuterEquiv_preimage_preDomain hΛ]
    exact (he.integrableOn_comp_preimage hemb).2 hφ

include hΛ in
/-- **The integral over the inner variable of a function integrable on `𝒜'` is integrable on
`𝒜'_out`** (Fubini's theorem on the rectangle `𝒜' = 𝒜'_out × 𝒜`), for a union `Λ` in the start of
the cascade: the integrability half of `setIntegral_preDomain_eq_setIntegral_outerPreDomain`. -/
theorem integrableOn_setIntegral_boundaryDomain {φ : (S.unitBonds → LieSpace S.P.hG) → E}
    (hφ : IntegrableOn φ S.preDomain) :
    IntegrableOn (fun Aout ↦ ∫ Ain in boundaryDomain S.g,
      φ (σ.innerOuterFluct S.P.hG Λ Ain Aout)) (S.outerPreDomain Λ) := by
  have he := σ.measurePreserving_innerOuterEquiv (hG := S.P.hG) (Λ := Λ)
  have h := (he.integrableOn_comp_preimage
    (σ.innerOuterEquiv S.P.hG Λ).toHomeomorph.measurableEmbedding).2 hφ
  rw [S.innerOuterEquiv_preimage_preDomain hΛ, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at h
  change Integrable _ _
  simpa only [Function.comp_def, Label.StepChoice.innerOuterEquiv_apply] using h.integral_prod_left

end HistoryTests.BoundaryChangeStep

namespace HistoryTests.BoundaryChangeStep.Hyp

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The integral over the inner variable of the integrand of the term of a region is the outer
factor times the integral over the inner variable** (Core, the proof of `lem:step-term`, "The
change of variables"), at every outer variable, for a union `Λ` in the start of the cascade, a
threshold `t ≤ ϑ_n ≤ (π/2) C₁₂ ε_n` of the tests, a set `X ⊇ Λ` and the function
`F = 𝟏_{g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n} f`: the integrand is the outer factor times `χ^{(n)}(Λ) f`
(`regionChangeIntegrand_innerOuterFluct`), and where `χ^{(n)}(Λ) ≠ 0` the inner variable lies in
`𝒜` (`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`). -/
theorem setIntegral_regionChangeIntegrand_innerOuterFluct (hS : S.Hyp B O)
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    {t : ℝ≥0∞} (ht : t ≤ H.ϑ n)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (t' : ℝ≥0∞)
    {X : Finset (C.s (n + 1) hk).Idx}
    (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X)
    (R : Finset (C.s (n + 1) hk).Idx) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    ∫ Ain in boundaryDomain S.g, S.regionChangeIntegrand t t' X R Λ
        ((fluctDomain S.P.hG S.g (H.stepRadius O n)).indicator f)
        (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      S.regionOuterFactor Λ t t' X R (H.stepRadius O n) Aout •
        S.regionInnerIntegral Λ t f Aout := by
  have htr := ht.trans hϑ
  simp only [S.regionChangeIntegrand_innerOuterFluct hΛ _ Aout htr t' hX R f]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun Ain hAin ↦ ?_, integral_smul,
    HistoryTests.BoundaryChangeStep.regionInnerIntegral]
  have hχ : fluctPassProduct hk t
      (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) = 0 := by
    by_contra hχ
    rw [S.fluct_innerOuterFluct] at hχ
    exact hAin (hS.fluctDomain_subset_boundaryDomain
      (CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero htr hχ))
  rw [hχ, zero_smul, smul_zero]

end HistoryTests.BoundaryChangeStep.Hyp

namespace BoundaryChangeConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
  (h : B.Holds O H eM₁ R₂) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {S : H.BoundaryChangeStep eM₁ R₂ σ} (hS : S.Hyp B O)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
include h hS

/-- **The integrand of the term of a region is integrable on `𝒜'`** (Core, implicit in the proof
of `lem:step-term`, which integrates over the inner variable first), for a function `F`
integrable on `𝒜`: `|det DΨ_{n+1}| F ∘ Ψ_{n+1}` is integrable on `𝒜'` by the change of variables
under the diffeomorphism `Ψ_{n+1}` of `𝒜'` onto `𝒜` (`prop:boundary-change`(ii)), and the other
weight `regionChangeWeight` is a Borel function with values in `[0, 1]`. -/
theorem integrableOn_regionChangeIntegrand (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) {F : (S.unitBonds → LieSpace S.P.hG) → E}
    (hF : IntegrableOn F (boundaryDomain S.g)) :
    IntegrableOn (S.regionChangeIntegrand t t' X R Λ F) S.preDomain := by
  have hd := ((h.isDiffeomorphOn S hS).integrableOn_iff_abs_det_fderiv_smul volume F).1
    hF
  have hm : Measurable S.fluct :=
    (continuous_pi fun b ↦ Scales.continuous_fluctOnBonds_apply b).measurable
  exact (hd.smul_of_mem_Icc
    ((S.measurable_regionChangeWeight t t' X R Λ).comp hm).aestronglyMeasurable
    (ae_of_all _ fun A' ↦ S.regionChangeWeight_mem_Icc t t' X R Λ (S.fluct A'))).congr
    (ae_of_all _ fun A' ↦ smul_comm _ _ _)

/-- **The term of a region as an integral over the outer variable of an integral over the inner
variable** (Core, `def:step-operation`, `eq:step-operation`; the proof of `lem:step-term`, "The
change of variables"): for a union `Λ` in the start of the cascade, a threshold `t ≤ ϑ_n` of the
tests, under the hypothesis `ϑ_n ≤ (π/2) C₁₂ ε_n` of `lem:step-term`, any threshold `t'` of the
region, a set `X ⊇ Λ` of cubes (the Core's `Ω^{∼-1}_{n+1} \ 𝖱`), a set `R` and a function `f`
integrable on the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, the term of `Λ` with the function
`F = 𝟏_{g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n} f` is
`∫_{𝒜'_out} (outer factor)(A'^out) ∫ χ^{(n)}_t(Λ)(A^in + A'^out) f(A^in + A^out) dA^in dA'^out`.

Two conditions on the inner variable are dropped (#804): the condition `g_n ‖A^in‖_∞ < 1/160` of
`𝒜'`, and the inner half of the domain of `f`.  Where `χ^{(n)}_t(Λ) ≠ 0`,
`g_n ‖A^in(b)‖ < t ≤ ϑ_n ≤ (π/2) C₁₂ ε_n < 1/160` at every inner bond
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`); this is the only use of
`ϑ_n ≤ (π/2) C₁₂ ε_n`.  `χ^{(n)}(Λ)` is read at `A' = A^in + A'^out`, as in `eq:step-operation`;
`def:inner-integral` and `lem:inner-mean` read it at the field `A = A^in + A^out`, and under the
hypotheses here the two readings give the same inner integral (`regionInnerIntegral_eq`,
`Core/StepGaussianWeight.lean`).

The unions outside the start of the cascade are covered at the Core's `R = 𝖱` by
`regionChangeIntegral_stepR_eq_setIntegral_outerPreDomain`. -/
theorem regionChangeIntegral_eq_setIntegral_outerPreDomain {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) {t : ℝ≥0∞} (ht : t ≤ H.ϑ n)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (t' : ℝ≥0∞)
    {X : Finset (C.s (n + 1) hk).Idx}
    (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X)
    (R : Finset (C.s (n + 1) hk).Idx) {f : (S.unitBonds → LieSpace S.P.hG) → E}
    (hf : IntegrableOn f (fluctDomain S.P.hG S.g (H.stepRadius O n))) :
    S.regionChangeIntegral t t' X R Λ ((fluctDomain S.P.hG S.g (H.stepRadius O n)).indicator f) =
      ∫ Aout in S.outerPreDomain Λ, S.regionOuterFactor Λ t t' X R (H.stepRadius O n) Aout •
        S.regionInnerIntegral Λ t f Aout := by
  have hF : IntegrableOn ((fluctDomain S.P.hG S.g (H.stepRadius O n)).indicator f)
      (boundaryDomain S.g) :=
    ((integrable_indicator_iff (measurableSet_fluctDomain _ _)).2 hf).integrableOn
  rw [HistoryTests.BoundaryChangeStep.regionChangeIntegral,
    S.setIntegral_preDomain_eq_setIntegral_outerPreDomain hΛ
      (h.integrableOn_regionChangeIntegrand hS t t' X R Λ hF)]
  simp only [hS.setIntegral_regionChangeIntegrand_innerOuterFluct hΛ ht hϑ t' hX R f]

/-- **The integrand over the outer variable of the term of a region is integrable on `𝒜'_out`**
(Core, implicit in the proof of `lem:step-term`, which integrates over the outer variable last),
under the hypotheses of `regionChangeIntegral_eq_setIntegral_outerPreDomain`: the integrand over
`A'` is integrable on `𝒜'` (`integrableOn_regionChangeIntegrand`), its integral over the inner
variable is integrable on `𝒜'_out` (`integrableOn_setIntegral_boundaryDomain`), and it is the
outer factor times the integral over the inner variable
(`Hyp.setIntegral_regionChangeIntegrand_innerOuterFluct`). -/
theorem integrableOn_regionOuterFactor_smul_regionInnerIntegral
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    {t : ℝ≥0∞} (ht : t ≤ H.ϑ n) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    (t' : ℝ≥0∞) {X : Finset (C.s (n + 1) hk).Idx}
    (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X)
    (R : Finset (C.s (n + 1) hk).Idx) {f : (S.unitBonds → LieSpace S.P.hG) → E}
    (hf : IntegrableOn f (fluctDomain S.P.hG S.g (H.stepRadius O n))) :
    IntegrableOn (fun Aout ↦ S.regionOuterFactor Λ t t' X R (H.stepRadius O n) Aout •
      S.regionInnerIntegral Λ t f Aout) (S.outerPreDomain Λ) := by
  have hF : IntegrableOn ((fluctDomain S.P.hG S.g (H.stepRadius O n)).indicator f)
      (boundaryDomain S.g) :=
    ((integrable_indicator_iff (measurableSet_fluctDomain _ _)).2 hf).integrableOn
  simpa only [hS.setIntegral_regionChangeIntegrand_innerOuterFluct hΛ ht hϑ t' hX R f] using
    S.integrableOn_setIntegral_boundaryDomain hΛ
      (h.integrableOn_regionChangeIntegrand hS t t' X R Λ hF)

/-- **The term of a region as an integral over the outer variable of an integral over the inner
variable, for every union `Λ`** (Core, `def:step-operation`, `eq:step-operation`: "a union
`Λ_{n+1}`"; `eq:step-term` sums over all unions): at the set `𝖱` of the step, the identity of
`regionChangeIntegral_eq_setIntegral_outerPreDomain` holds with no condition on `Λ`.  For a union
outside the start of the cascade both sides vanish, by `𝟏_Λ ≡ 0` (#803):
`regionChangeIntegral_eq_zero_of_notMem_cascadeRegions`, and
`CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions` in the outer factor, as such a union
is not a region of the cascade (`CubeSystem.notMem_cascadeRegions_of_not_subset`). -/
theorem regionChangeIntegral_stepR_eq_setIntegral_outerPreDomain
    (Λ : Finset (C.r (n + 1) hk).Idx) {t : ℝ≥0∞} (ht : t ≤ H.ϑ n)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (t' : ℝ≥0∞)
    {X : Finset (C.s (n + 1) hk).Idx}
    (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X)
    {f : (S.unitBonds → LieSpace S.P.hG) → E}
    (hf : IntegrableOn f (fluctDomain S.P.hG S.g (H.stepRadius O n))) :
    S.regionChangeIntegral t t' X σ.R Λ
        ((fluctDomain S.P.hG S.g (H.stepRadius O n)).indicator f) =
      ∫ Aout in S.outerPreDomain Λ,
        S.regionOuterFactor Λ t t' X σ.R (H.stepRadius O n) Aout •
          S.regionInnerIntegral Λ t f Aout := by
  by_cases hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R
  · exact h.regionChangeIntegral_eq_setIntegral_outerPreDomain hS hΛ ht hϑ t' hX _ hf
  have hΛ := CubeSystem.notMem_cascadeRegions_of_not_subset hΛ
  rw [S.regionChangeIntegral_eq_zero_of_notMem_cascadeRegions hΛ, eq_comm]
  refine integral_eq_zero_of_ae (ae_of_all _ fun Aout ↦ ?_)
  simp [HistoryTests.BoundaryChangeStep.regionOuterFactor,
    HistoryTests.BoundaryChangeStep.regionChangeWeight,
    CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions hΛ]

end BoundaryChangeConstants.Holds

end WilsonLoop

end CoreLean
