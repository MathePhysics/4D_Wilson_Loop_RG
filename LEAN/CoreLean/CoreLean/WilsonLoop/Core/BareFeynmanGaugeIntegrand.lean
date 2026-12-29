module

public import CoreLean.WilsonLoop.Core.CosetOperatorTranslation
public import CoreLean.WilsonLoop.Core.BareFamilyCovariance
public import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres
public import CoreLean.WilsonLoop.Core.StencilSymbol

@[expose] public section

/-!
# The integrand of the bare functional through the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Steps 1–3: on each coset `𝒪 ≠ ℤp` of the momentum `p` of
the bare torus `(ℤ/K)^4`, the functional of the level `0` is, near `U = 1`,

`-F_{0,𝒪} = -½ log det(𝐇 + D Dᵀ + Q₀)_𝒪 + ½ log det(1 + S_D 𝒲)_𝒪 + log det Γ̃_𝒪`

(`S-eq:one-determinant`, `blochLevelFunctional_zero_eq_log_det_feynmanGauge`): the Feynman gauge
functional `B_F` of `S-eq:feynman-functional` and the factor `1 + S_D 𝒲` on the `0`-forms.  This
file reads the bare functional `-Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{ib})` (`bareCosetFunctional`) near `b = 0`
through these three operators of the cosets (`bareCosetFunctional_eventuallyEq_feynmanGauge`),
whose families on the bare torus (`bareFamily`) are `bareFeynmanGaugeFamily`,
`bareFeynmanGaugeFactorFamily` and `bareGhostFamily`.  The factor is `1` at `b = 0`
(`cosetFeynmanGaugeFactor_one`), so that the loop of its `log det` lives on the `0`-forms.  The
combination of the one-loop integrands of the three families, `bareFeynmanGaugeIntegrand`, is a
representative of the integrand of the source (Step 2), and it is the sum over the fibres of the
bare functional (`hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`); its sums over the fibres
are those of the integrand `bareFibreIntegrand` with the loop on the `1`-forms
(`sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`).

The rest of Steps 2–3 is split into two **sorried** leaves on a symbol `M` of
`bareFeynmanGaugeIntegrand` on the momenta (`IsTorusSymbolOf`):

* (a) `exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`: a symbol exists, that is, off the
  fibres of `ℤp` the integrand is a function of the momenta, independent of `K` (at `U = 1` the
  blocks are the Fourier multipliers of translation invariant local operators);
* (b) `IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`: a symbol has
  singularities of degree at most `3` at `p' ∈ {0, ±p}` (Step 2: the five terms of `I(ℓ, ξ)`, and
  the bubble of `B_F`).

From them, `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand` follows.

## Main definitions

* `bareFeynmanGaugeFamily hG q`, `bareFeynmanGaugeFactorFamily hG q`: the families of the
  Feynman gauge operator `𝐇 + D Dᵀ + Q₀` of the cosets and of the factor
  `1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D`.
* `bareFeynmanGaugeIntegrand hG q χ`: the one-loop integrand of the bare functional at the fibre
  `χ` through the Feynman gauge determinant.

## Main statements

* `bareCosetFunctional_eventuallyEq_feynmanGauge`: the closed form of the bare functional near
  `b = 0` through the Feynman gauge determinant.
* `hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`: its symbol is `K⁻⁴` times the sum of
  `bareFeynmanGaugeIntegrand` over the fibres off `ℤψ_q`.
* `sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`: the sums of the two integrands agree.
* `exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`,
  `IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`: the two **sorried**
  leaves.
* `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand`: on the tori of large
  side the sums of the integrand are the means of one integrand with singularities of degree at
  most `3`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–3), `S-eq:one-determinant`,
  `S-eq:feynman-functional`, `S-sec:symbols` ("Cosets", "Symbols"), `S-lem:infinite-volume`.
-/

open Filter Finset Function Representation CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

/-! ### The families -/

/-- **The Feynman gauge family of the bare functional at `q`**: `b ↦ 𝐇 + D Dᵀ + Q₀` at `e^{ib}`,
the family of the Feynman gauge operator of the cosets of the plane wave of `q`
(`cosetFeynmanGaugeOperator`). -/
abbrev bareFeynmanGaugeFamily (q : Site K) : (Fin 4 × Site K → LieSpace hG) → L2B →L[ℝ] L2B :=
  bareFamily hG (cosetFeynmanGaugeOperator hG (AddMonoidHom.id _) (planeWave q))

/-- **The factor family of the bare functional at `q`**: `b ↦ 1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D` at `e^{ib}`,
the family of the factor of the Feynman gauge determinant on the `0`-forms
(`cosetFeynmanGaugeFactor`) of the cosets of the plane wave of `q`. -/
abbrev bareFeynmanGaugeFactorFamily (q : Site K) :
    (Fin 4 × Site K → LieSpace hG) → L2S →L[ℝ] L2S :=
  bareFamily hG (cosetFeynmanGaugeFactor hG (AddMonoidHom.id _) (planeWave q))

/-- The factor family of the bare functional is `1` at `b = 0` (`cosetFeynmanGaugeFactor_one`). -/
theorem bareFeynmanGaugeFactorFamily_zero (q : Site K) :
    bareFeynmanGaugeFactorFamily hG q 0 = 1 := by
  rw [bareFeynmanGaugeFactorFamily, bareFamily_zero, cosetFeynmanGaugeFactor_one]
  rfl

/-! ### The closed form near `b = 0` -/

/-- **The bare functional near `b = 0` through the Feynman gauge determinant** (Supplement
`S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant` on each coset `𝒪 ≠ ℤp`):
`-Σ_𝒪 F_{0,𝒪}(e^{ib}) = -½ Σ_𝒪 log det(𝐇 + D Dᵀ + Q₀)(P b)_𝒪 + ½ Σ_𝒪 log det(1 + S_D 𝒲)(P b)_𝒪
+ Σ_𝒪 log det Γ̃(P b)_𝒪`, `P` the average over `T_p`.  Near `b = 0` the ghost, Feynman and
Feynman gauge operators of the cosets stay invertible
(`IsCosetOperator.eventually_isUnit_bareCosetConfig`), and
`blochLevelFunctional_zero_eq_log_det_feynmanGauge` applies on each coset. -/
theorem bareCosetFunctional_eventuallyEq_feynmanGauge (q : Site K) :
    bareCosetFunctional hG q =ᶠ[𝓝 0] (fun x ↦
      (-1 / 2 : ℝ) * ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site K)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareFeynmanGaugeFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2B →ₗ[ℝ] L2B)
            O))) +
      (fun x ↦ (1 / 2 : ℝ) * ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareFeynmanGaugeFactorFamily hG q (planeWaveAverage (LieSpace hG) q x) :
            L2S →ₗ[ℝ] L2S) O))) +
      fun x ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareGhostFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2S →ₗ[ℝ] L2S) O)) := by
  have hF₀ := isCosetOperator_cosetFeynmanGaugeOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  have hΔ₀ := isCosetOperator_cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  have hΓ₀ := isCosetOperator_cosetGhostOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  filter_upwards [hF₀.eventually_isUnit_bareCosetConfig hG q,
    hΔ₀.eventually_isUnit_bareCosetConfig hG q, hΓ₀.eventually_isUnit_bareCosetConfig hG q]
    with x hF hΔ hu
  have hV := fun y (hy : y ∈ (planeWave q).ker) ↦ translate_bareCosetConfig hG q hy x
  rw [bareCosetFunctional, bareLevelFunctional, sumBlochLevelFunctional,
    Finset.sum_congr rfl fun O hO ↦ blochLevelFunctional_zero_eq_log_det_feynmanGauge hG hV hu hΔ
      _ ((planeWave q).mem_nonzeroBlochPairs.1 hO).1 ((LinearMap.isUnit_iff_isUnit_det _).1
        ((hF₀.isKerIntertwining hV).isUnit_blochBlockMap hF O)).ne_zero,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  simp only [Pi.add_apply, bareFamily_planeWaveAverage, LinearMap.coe_toContinuousLinearMap]
  ring

/-! ### The integrand -/

/-- **The one-loop integrand of the bare functional through the Feynman gauge determinant** at the
fibre `χ` (Supplement `S-prop:bare-polarisation`, Step 2):
`-½ 𝓜_{𝐇 + D Dᵀ + Q₀}(χ) + ½ 𝓜_{1 + S_D 𝒲}(χ) + 𝓜_{Γ̃}(χ)`, the combination of the one-loop
integrands (`blochFibreIntegrand`) of the Feynman gauge, factor and ghost families of the bare
functional at the plane wave of `q`, with the inverses of their values at `b = 0` as block
inverses (the inverse of the factor is `1`, `bareFeynmanGaugeFactorFamily_zero`).

The first and third terms are the integrand of the Feynman gauge functional
`B_F = -½ log det(𝐇 + D Dᵀ) + log det(Dᵀ D)` (`S-eq:feynman-functional`), whose polarisation is
`Ψ_F`; the second is a representative of the source's integrand `I(ℓ, ξ)` of
`-F_0 - B_F = ½ log det(1 + S_D 𝒲)` (Step 2), with the loop on the `0`-forms.  The integrand is
read off the symmetric vertex `D²F(0)[B̄, B]` of the polarisation, not symmetrised in `p ↦ -p`:
besides the line of `S_D = (Dᵀ D)⁻²` at `p'`, every second-order term (`S_{D,1} 𝒲₁`, the terms of
`𝒲₂` with `D₁` and `Π_D`, and those with `h_⊥⁻¹`) has one internal line at `p' + p` or at
`p' - p`, according to the order of `B̄` and `B`.  So its singularities sit at `p' ∈ {0, ±p}`. -/
def bareFeynmanGaugeIntegrand (q : Site K) (χ : AddChar (Site K) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • blochFibreIntegrand (complexBondTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanGaugeFamily hG q 0)) (bareFeynmanGaugeFamily hG q) q χ +
    (1 / 2 : ℝ) • blochFibreIntegrand (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanGaugeFactorFamily hG q 0)) (bareFeynmanGaugeFactorFamily hG q) q
      χ +
    blochFibreIntegrand (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareGhostFamily hG q 0)) (bareGhostFamily hG q) q χ

/-- **The bare functional has the integrand through the Feynman gauge determinant as sum over the
fibres** (Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"):
`Π̂_{-F_0}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` for `𝓜 = bareFeynmanGaugeIntegrand hG q`
(`IsCosetOperator.hasPlaneWaveFibreSum_bareFamily` for the three families, with the closed form
`bareCosetFunctional_eventuallyEq_feynmanGauge`). -/
theorem hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge (q : Site K) :
    HasPlaneWaveFibreSum (bareCosetFunctional hG q) q (bareFeynmanGaugeIntegrand hG q) := by
  set φ := AddMonoidHom.id (Site K)
  have hF := isCosetOperator_cosetFeynmanGaugeOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily hG (isComplexification_bondTranslationRep φ hG)
  have hW := isCosetOperator_cosetFeynmanGaugeFactor hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily hG (isComplexification_siteTranslationRep φ hG)
  have hΓ := isCosetOperator_cosetGhostOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily hG (isComplexification_siteTranslationRep φ hG)
  exact (((hF.const_mul (-1 / 2)).add (hW.const_mul (1 / 2))).add hΓ).congr
    (bareCosetFunctional_eventuallyEq_feynmanGauge hG q)

/-- **The sums of the integrand through the Feynman gauge determinant and of the integrand with
the loop on the `1`-forms agree** (Supplement `S-prop:bare-polarisation`, Step 1: the rewriting
of `-F_0` through the Feynman gauge determinant): both are `K⁴` times the symbol of the bare
functional (`hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`,
`hasPlaneWaveFibreSum_bareCosetFunctional`). -/
theorem sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand (q : Site K) :
    ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), bareFeynmanGaugeIntegrand hG q χ =
      ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), bareFibreIntegrand hG q χ := by
  have hK : ((K : ℂ) ^ 4)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne K)))
  exact smul_right_injective _ hK
    ((hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge hG q).planeWaveSymbol_eq.symm.trans
      (hasPlaneWaveFibreSum_bareCosetFunctional hG q).planeWaveSymbol_eq)

/-! ### The symbol of the integrand -/

section Symbol

attribute [local instance] AddAction.prodSnd

/-- **Leaf (a): the integrand through the Feynman gauge determinant has a symbol** (Supplement
`S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"): off the fibres of `ℤp` the
integrand does not see the regularisations `Q₀`, `P₀` of the operators of the cosets, and at
`U = 1` the blocks of the three families and of their first two derivatives at `b = 0` are the
Fourier multipliers of translation invariant local operators, whose symbols are trigonometric
polynomials in the momenta independent of `K`.  The block inverses are those of the symbols of
`𝐇(1) + D D^*` and `Dᵀ D`, invertible for `p' ≢ 0`, and of `h_⊥(1)`, invertible for `p' ≢ ±p`.

**Sorried**: the symbols of the operators of the cosets are not formalised. -/
theorem exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsTorusSymbolOf {-1, 0, 1}
        (fun K q' q ↦ bareFeynmanGaugeIntegrand hG q (planeWave q')) M := by
  -- The planned proof: at `U = 1` the operators of the three families are stencils, whose fibres
  -- at the plane waves are their symbols at the momenta, continuous and periodic; the first and
  -- second derivatives along the plane wave `ψ_q` are `ψ_q`-twisted (`apply_of_mem_isotypic`),
  -- sums of stencils modulated by `ψ_q`, so that the vertices and the bubbles are products of
  -- symbols at `p'` and `p' ± p`.  For families covariant under all the translations the
  -- integrand is a trace of products of fibres at `χ` and `ψ_q + χ`
  -- (`blochFibreIntegrand_apply_eq_trace_blochFibre`).
  have _ := @blochFibreIntegrand_apply_eq_trace_blochFibre.{0, 0, 0, 0, 0}
  -- Its hypotheses for the three families: the translations of the complex forms are those of
  -- the functions on the bonds and on the sites, the families are covariant under all the
  -- translations (`IsTranslationCovariant.bareFamily_translation`), and their inverses at
  -- `b = 0` commute with them.
  have hρσF := fun K : ℕ+ ↦ isComplexification_bondTranslationRep_id hG (K := K)
  have hρσW := fun K : ℕ+ ↦ isComplexification_siteTranslationRep_id hG (K := K)
  have hAF : ∀ (K : ℕ+) (q : Site K) (g : Multiplicative (Site K)), ∀ᶠ b in 𝓝 0,
      (bareFeynmanGaugeFamily hG q
          (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : _ →ₗ[ℝ] _) =
        (bondTranslationRep (.id _) hG).linHom (bondTranslationRep (.id _) hG) g
          (bareFeynmanGaugeFamily hG q b) := fun K q g ↦
    .of_forall ((isTranslationCovariant_cosetFeynmanGaugeOperator hG _ _).bareFamily_translation
      hG g)
  have hAW : ∀ (K : ℕ+) (q : Site K) (g : Multiplicative (Site K)), ∀ᶠ b in 𝓝 0,
      (bareFeynmanGaugeFactorFamily hG q
          (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : _ →ₗ[ℝ] _) =
        (siteTranslationRep (.id _) hG).linHom (siteTranslationRep (.id _) hG) g
          (bareFeynmanGaugeFactorFamily hG q b) :=
    fun K q g ↦ .of_forall
      ((isTranslationCovariant_cosetFeynmanGaugeFactor hG _ _).bareFamily_translation hG g)
  have hAΓ : ∀ (K : ℕ+) (q : Site K) (g : Multiplicative (Site K)), ∀ᶠ b in 𝓝 0,
      (bareGhostFamily hG q
          (translation ℝ (LieSpace hG) (Site K) (Fin 4 × Site K) g b) : _ →ₗ[ℝ] _) =
        (siteTranslationRep (.id _) hG).linHom (siteTranslationRep (.id _) hG) g
          (bareGhostFamily hG q b) := fun K q g ↦
    .of_forall ((isTranslationCovariant_cosetGhostOperator hG _ _).bareFamily_translation hG g)
  have hbF := fun (K : ℕ+) (q : Site K) ↦
    isIntertwiningMap_ringInverse_bareFamily_zero hG
      (IsTranslationCovariant.isIntertwiningMap_apply_one
        (isTranslationCovariant_cosetFeynmanGaugeOperator hG (.id _) (planeWave q)))
  have hbW := fun (K : ℕ+) (q : Site K) ↦
    isIntertwiningMap_ringInverse_bareFamily_zero hG
      (IsTranslationCovariant.isIntertwiningMap_apply_one
        (isTranslationCovariant_cosetFeynmanGaugeFactor hG (.id _) (planeWave q)))
  have hbΓ := fun (K : ℕ+) (q : Site K) ↦
    isIntertwiningMap_ringInverse_bareFamily_zero hG
      (IsTranslationCovariant.isIntertwiningMap_apply_one
        (isTranslationCovariant_cosetGhostOperator hG (.id _) (planeWave q)))
  have _ :=
    @blochFibre_stencilOp_comp_modulationOp_comp_stencilOp_planeWave.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @hasFibreSymbol_stencilOp.{0, 0, 0, 0, 0, 0}
  have _ := @continuous_stencilSymbol.{0, 0, 0, 0, 0}
  have _ := @stencilSymbol_add_of_mem_cubicLattice.{0, 0, 0, 0, 0}
  have _ := @Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic.{0, 0, 0, 0, 0}
  sorry

end Symbol

/-- **Leaf (b): the integrand through the Feynman gauge determinant has singularities of degree at
most `3`** (Supplement `S-prop:bare-polarisation`, Step 2: the five terms of `I(ℓ, ξ)`, bounded
with `𝐇₀ D₀ = 0`, have singularities of degree at most `3` at `ℓ = 0` and `ℓ = -ξ`; and the
integrand of `B_F` (`S-eq:feynman-functional`) is a bubble with the propagators `s(ℓ)⁻¹` and
`s(ℓ + ξ)⁻¹` and bounded vertices, of degree `2`): a symbol of `bareFeynmanGaugeIntegrand` is an
infinite-volume integrand with singularities at `p' ∈ {0, ±p}` of degree at most `3`.  The set is
`{0, ±p}` and not the source's `{0, -p}` because the integrand is read off the symmetric vertex
`D²F(0)[B̄, B]`: every second-order term (`S_{D,1} 𝒲₁`, the terms of `𝒲₂` with `D₁` and `Π_D`, and
those with `h_⊥⁻¹`) has one internal line at `p' + p` or at `p' - p`.

**Sorried**: the bounds of Step 2 are not formalised. -/
theorem IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsTorusSymbolOf {-1, 0, 1}
      (fun K q' q ↦ bareFeynmanGaugeIntegrand hG q (planeWave q')) M) :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 M := by
  sorry

/-- **The sums of the one-loop integrand of the bare functional are the means of one
infinite-volume integrand** (Supplement `S-prop:bare-polarisation`, Steps 1–3, and
`S-sec:symbols`, "Symbols": `𝓜` is "the one-loop integrand of its Bloch form, with internal lines
at the quasi-momenta `p'` and `p' + p`", with singularities of degree at most `3` at `ℓ = 0` and
`ℓ = -ξ`): there is one function `M` of the internal momentum `ℓ` and the external momentum `ξ`,
an infinite-volume integrand with singularities at `ℓ ∈ {0, ±ξ}` of degree at most `3`, such that
on the tori of large side, at every label `q ≠ 0`,
`torusMean (ℤp + 2πℤ⁴) (M · p_q) K = K⁻⁴ Σ_{χ ∉ ℤψ_q} bareFibreIntegrand hG q χ`.

`M` is a symbol of the integrand through the Feynman gauge determinant
(`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`), with the bounds of
`IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`; the sums of that integrand
are those of `bareFibreIntegrand` (`sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`). -/
theorem exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand (G : GaugeGroup N)
    [CompactSpace G.carrier] :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsInfiniteVolumeIntegrand {-1, 0, 1} 3 M ∧
      ∀ᶠ K : ℕ+ in atTop, ∀ q : Site K, q ≠ 0 →
        torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) K =
          ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
            bareFibreIntegrand G.lieInput_of_compactSpace q χ := by
  obtain ⟨M, hM⟩ := exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace
  refine ⟨M, hM.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand,
    hM.eventually_torusMean_eq.mono fun K hK q hq ↦ ?_⟩
  rw [hK q hq, sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand]

end CoreLean.WilsonLoop
