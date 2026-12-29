module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeBounds
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorChannelBounds
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeVertices
public import CoreLean.WilsonLoop.Core.TorusSymbolUnique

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

The rest of Steps 2–3 is split into two leaves on a symbol `M` of `bareFeynmanGaugeIntegrand` on
the momenta (`IsTorusSymbolOf`):

* (a) `exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`: a symbol exists, that is, off the
  fibres of `ℤp` the integrand is a function of the momenta, independent of `K` (at `U = 1` the
  blocks are the Fourier multipliers of translation invariant local operators).  It is the
  explicit `bareFeynmanGaugeIntegrandSymbol`, the trace formula `oneLoopSymbol`
  (`isTorusSymbolOf_blochFibreIntegrand`) of the symbols of the propagators
  (`Core/BareFeynmanGaugeFamilies.lean`) and of the named symbols of the vertices of the three
  families (`bareFeynmanGaugeSymbols`, `bareFeynmanGaugeFactorSymbols`, `bareGhostSymbols`),
  formed by the rules of the vertex families (`IsVertexFamily`) from the bond-local stencil form
  of the level Hessian `𝐇` and the Schur Hessian family (`bareSchurHessianSymbols`);
* (b) `IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`: a symbol has
  singularities of degree at most `3` at `p' ∈ {0, ±p}` (Step 2: the five terms of `I(ℓ, ξ)`, and
  the bubble of `B_F`).  A symbol is unique off its singular points (`IsTorusSymbolOf.eqOn`), so
  this is a statement on the explicit symbol,
  `isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol`: the bubbles of the Feynman gauge
  and ghost families have degree `2` (`Core/BareFeynmanGaugeBounds.lean`), and the integrand of
  the factor has degree `3` (`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`).

From them, `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand` follows.

## Main definitions

* `bareCosetFunctionalOn hG q s`: the bare functional on the cosets of a set `s` of pairs.
* `bareFeynmanGaugeIntegrand hG q χ`: the one-loop integrand of the bare functional at the fibre
  `χ` through the Feynman gauge determinant.
* `bareFeynmanGaugeIntegrandSymbol hG`: its symbol on the momenta.

## Main statements

* `bareCosetFunctional_eventuallyEq_feynmanGauge`: the closed form of the bare functional near
  `b = 0` through the Feynman gauge determinant.
* `hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`: its symbol is `K⁻⁴` times the sum of
  `bareFeynmanGaugeIntegrand` over the fibres off `ℤψ_q`.
* `sum_bareFeynmanGaugeIntegrand_eq_sum_bareFibreIntegrand`: the sums of the two integrands agree.
* `isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol`,
  `exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`: leaf (a), the integrand has the symbol
  `bareFeynmanGaugeIntegrandSymbol`.
* `isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`: the integrand of the factor `1 + S_D 𝒲`
  has singularities of degree at most `3`; `isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_s₁`:
  the bound of its trace formula with any vertex of second order.
* `isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd`,
  `isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexSub`: the trace formula with the channel at
  `p' + p` is singular at `p' ≡ 0, -p` only, and the tadpole of the channel at `p' - p` at
  `p' ≡ 0, p` only, with degree at most `3`.
* `isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol`: the bounds of Step 2 on the
  explicit symbol, from the bubbles of degree `2` of the Feynman gauge and ghost families and the
  bound of the factor.
* `IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`: leaf (b), on any symbol,
  from the explicit one.
* `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand`: on the tori of large
  side the sums of the integrand are the means of one integrand with singularities of degree at
  most `3`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–3), `S-eq:one-determinant`,
  `S-eq:feynman-functional`, `S-sec:symbols` ("Cosets", "Symbols"), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset Function Representation CoreLean.MomentumSymbols
open scoped Topology Real Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

/-! ### The closed form near `b = 0` -/

/-- **The bare functional on a set of pairs** (Supplement `S-prop:bare-polarisation`, on the cosets
of a set `s` of pairs): `-Σ_{𝒪 ∈ s} F_{0,𝒪}(e^{ib})` at the average of `b` over `T_ξ`
(`bareCosetConfig`).  On the pairs `𝒪 ≠ ℤξ` it is `bareCosetFunctional`
(`bareCosetFunctionalOn_nonzeroBlochPairs`); on a set of them its symbol sees only the fibres of
these pairs (`hasPlaneWaveFibreSum_bareCosetFunctionalOn`), such as the fibres above the cosets of a
coarser lattice (`S-prop:one-loop-window`, Step 2).

The definition accepts any set of pairs.  The source defines `F_{0,𝒪}` only on the pairs `𝒪 ≠ ℤξ`;
on the pair `ℤξ` the term is the junk value of `blochLevelFunctional` there, and the theorems about
`bareCosetFunctionalOn` assume `s ⊆ (planeWave q).nonzeroBlochPairs`. -/
def bareCosetFunctionalOn (q : Site K)
    (s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q))))
    (b : Fin 4 × Site K → LieSpace hG) : ℝ :=
  -∑ O ∈ s, blochLevelFunctional (fun _ ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
    (fun _ ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
    (gaugeInvariantHessian hG (bareCosetConfig hG q b))
    (fun _ ↦ covariantDerivative hG 1 (bareCosetConfig hG q b)) (fun _ ↦ LinearMap.id) 0 O

/-- On the pairs `𝒪 ≠ ℤξ` the bare functional on a set of pairs is `bareCosetFunctional`. -/
theorem bareCosetFunctionalOn_nonzeroBlochPairs (q : Site K) :
    bareCosetFunctionalOn hG q (planeWave q).nonzeroBlochPairs = bareCosetFunctional hG q :=
  rfl

/-- The bare functional on no pair is `0`. -/
@[simp]
theorem bareCosetFunctionalOn_empty (q : Site K) : bareCosetFunctionalOn hG q ∅ = 0 := by
  ext b
  simp [bareCosetFunctionalOn]

/-- **The bare functional is additive over disjoint sets of pairs.** -/
theorem bareCosetFunctionalOn_union (q : Site K)
    {s t : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (h : Disjoint s t) :
    bareCosetFunctionalOn hG q (s ∪ t) =
      bareCosetFunctionalOn hG q s + bareCosetFunctionalOn hG q t := by
  ext b
  simp only [bareCosetFunctionalOn, sum_union h, neg_add, Pi.add_apply]

/-- **The bare functional on a set of pairs near `b = 0` through the Feynman gauge determinant**
(Supplement `S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant` on each coset of a set `s`
of pairs `𝒪 ≠ ℤp`): `-Σ_{𝒪 ∈ s} F_{0,𝒪}(e^{ib}) = -½ Σ_𝒪 log det(𝐇 + D Dᵀ + Q₀)(P b)_𝒪
+ ½ Σ_𝒪 log det(1 + S_D 𝒲)(P b)_𝒪 + Σ_𝒪 log det Γ̃(P b)_𝒪`, `P` the average over `T_p`.  Near
`b = 0` the ghost, Feynman and Feynman gauge operators of the cosets stay invertible
(`IsCosetOperator.eventually_isUnit_bareCosetConfig`), and
`blochLevelFunctional_zero_eq_log_det_feynmanGauge` applies on each coset. -/
theorem bareCosetFunctionalOn_eventuallyEq_feynmanGauge (q : Site K)
    {s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (hs : s ⊆ (planeWave q).nonzeroBlochPairs) :
    bareCosetFunctionalOn hG q s =ᶠ[𝓝 0] (fun x ↦
      (-1 / 2 : ℝ) * ∑ O ∈ s, Real.log (LinearMap.det
        (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site K)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareFeynmanGaugeFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2B →ₗ[ℝ] L2B)
            O))) +
      (fun x ↦ (1 / 2 : ℝ) * ∑ O ∈ s, Real.log (LinearMap.det
        (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareFeynmanGaugeFactorFamily hG q (planeWaveAverage (LieSpace hG) q x) :
            L2S →ₗ[ℝ] L2S) O))) +
      fun x ↦ ∑ O ∈ s, Real.log (LinearMap.det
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
  rw [bareCosetFunctionalOn,
    Finset.sum_congr rfl fun O hO ↦ blochLevelFunctional_zero_eq_log_det_feynmanGauge hG hV hu hΔ
      _ ((planeWave q).mem_nonzeroBlochPairs.1 (hs hO)).1 ((LinearMap.isUnit_iff_isUnit_det _).1
        ((hF₀.isKerIntertwining hV).isUnit_blochBlockMap hF O)).ne_zero,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  simp only [Pi.add_apply, bareFamily_planeWaveAverage, LinearMap.coe_toContinuousLinearMap]
  ring

/-- **The bare functional near `b = 0` through the Feynman gauge determinant** (Supplement
`S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant` on each coset `𝒪 ≠ ℤp`):
`bareCosetFunctionalOn_eventuallyEq_feynmanGauge` on all the pairs `𝒪 ≠ ℤp`. -/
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
          (bareGhostFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2S →ₗ[ℝ] L2S) O)) :=
  bareCosetFunctionalOn_eventuallyEq_feynmanGauge hG q subset_rfl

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

/-- **The bare functional on a set of pairs has the integrand through the Feynman gauge determinant
on the characters of these pairs as sum over the fibres** (Supplement `S-prop:bare-polarisation`,
Step 2, and `S-sec:symbols`, "Symbols", pair by pair): for a set `s` of pairs `𝒪 ≠ ℤp`,
`Π̂(q) = K⁻⁴ Σ_χ 𝓜(χ)` over the characters `χ` of the pairs of `s`, for
`𝓜 = bareFeynmanGaugeIntegrand hG q` (`IsCosetOperator.hasPlaneWaveFibreSum_bareFamily_of_subset`
for the three families, with the closed form `bareCosetFunctionalOn_eventuallyEq_feynmanGauge`). -/
theorem hasPlaneWaveFibreSum_bareCosetFunctionalOn (q : Site K)
    {s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (hs : s ⊆ (planeWave q).nonzeroBlochPairs) :
    HasPlaneWaveFibreSum (bareCosetFunctionalOn hG q s) q
      ({χ | (planeWave q).blochPair χ ∈ s}.indicator (bareFeynmanGaugeIntegrand hG q)) := by
  set φ := AddMonoidHom.id (Site K)
  have hF := isCosetOperator_cosetFeynmanGaugeOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily_of_subset hG (isComplexification_bondTranslationRep φ hG) hs
  have hW := isCosetOperator_cosetFeynmanGaugeFactor hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily_of_subset hG (isComplexification_siteTranslationRep φ hG) hs
  have hΓ := isCosetOperator_cosetGhostOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_bareFamily_of_subset hG (isComplexification_siteTranslationRep φ hG) hs
  refine ((((hF.const_mul (-1 / 2)).add (hW.const_mul (1 / 2))).add hΓ).congr
    (bareCosetFunctionalOn_eventuallyEq_feynmanGauge hG q hs)).congr_integrand fun χ _ ↦ ?_
  simp only [← Set.indicator_const_smul', ← Set.indicator_add']
  rfl

/-- **The bare functional has the integrand through the Feynman gauge determinant as sum over the
fibres** (Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"):
`Π̂_{-F_0}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` for `𝓜 = bareFeynmanGaugeIntegrand hG q`
(`hasPlaneWaveFibreSum_bareCosetFunctionalOn` on all the pairs `𝒪 ≠ ℤp`). -/
theorem hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge (q : Site K) :
    HasPlaneWaveFibreSum (bareCosetFunctional hG q) q (bareFeynmanGaugeIntegrand hG q) :=
  (hasPlaneWaveFibreSum_bareCosetFunctionalOn hG q subset_rfl).of_indicator_nonzeroBlochPairs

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

/-- **The symbol of the integrand through the Feynman gauge determinant** (Supplement
`S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"): the combination
`-½ 𝓜_F + ½ 𝓜_W + 𝓜_Γ` of the trace formulas `oneLoopSymbol` of the three families, each with the
symbol of its propagator (`s(p')⁻¹ · 1` for the Feynman gauge and ghost families, `1` for the
factor family) and the named symbols of its vertices (`bareFeynmanGaugeSymbols`,
`bareFeynmanGaugeFactorSymbols`, `bareGhostSymbols`). -/
def bareFeynmanGaugeIntegrandSymbol (p' p : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1)
      (bareFeynmanGaugeSymbols hG).s₁ (bareFeynmanGaugeSymbols hG).s₁'
      (bareFeynmanGaugeSymbols hG).s₂ p' p +
    (1 / 2 : ℝ) • oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
      (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ p' p +
    oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) (bareGhostSymbols hG).s₁
      (bareGhostSymbols hG).s₁' (bareGhostSymbols hG).s₂ p' p

/-! The operators on and between the cells carry their topology of finite-dimensional spaces, in
which the products and traces of the trace formula are continuous. -/

local instance : TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) :=
  moduleTopology ℂ _

local instance : IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩

local instance : TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG)) := moduleTopology ℂ _

local instance : IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩

local instance : TopologicalSpace
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
  moduleTopology ℂ _

local instance : IsModuleTopology ℂ
    ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) := ⟨rfl⟩

local instance : TopologicalSpace
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
  moduleTopology ℂ _

local instance : IsModuleTopology ℂ
    ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) := ⟨rfl⟩

/-- **The one-loop integrand of the Feynman gauge family `𝐇 + D Dᵀ + Q₀` has an explicit symbol**
(Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"): the trace
formula `oneLoopSymbol` with the propagator `s(p')⁻¹ · 1`
(`isTorusSymbolOf_bareFeynmanGaugePropagator`) and the vertices `bareFeynmanGaugeSymbols`
(`isVertexFamily_bareFeynmanGaugeFamily`), by `isTorusSymbolOf_blochFibreIntegrand`.  The family
is covariant under all the translations
(`IsTranslationCovariant.isCovariantNear_bareFamily`), and its inverse at `b = 0` commutes with
them. -/
theorem isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFamily :
    IsTorusSymbolOf {-1, 0, 1} (fun _ q' q ↦ blochFibreIntegrand
      (complexBondTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Fin 4 × Site _ ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanGaugeFamily hG q 0)) (bareFeynmanGaugeFamily hG q) q
      (planeWave q'))
      (oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) (bareFeynmanGaugeSymbols hG).s₁
        (bareFeynmanGaugeSymbols hG).s₁' (bareFeynmanGaugeSymbols hG).s₂) := by
  have hρσ := fun K : ℕ+ ↦ isComplexification_bondTranslationRep_id hG (K := K)
  have hA := fun (K : ℕ+) (q : Site K) ↦ IsTranslationCovariant.isCovariantNear_bareFamily hG
    (isTranslationCovariant_cosetFeynmanGaugeOperator hG (.id _) (planeWave q))
  have hb := fun (K : ℕ+) (q : Site K) ↦ isIntertwiningMap_ringInverse_bareFamily_zero hG
    (IsTranslationCovariant.isIntertwiningMap_apply_one
      (isTranslationCovariant_cosetFeynmanGaugeOperator hG (.id _) (planeWave q)))
  exact isTorusSymbolOf_blochFibreIntegrand _ hρσ (.of_forall hA) (.of_forall hb)
    (isTorusSymbolOf_bareFeynmanGaugePropagator hG)
    (isVertexFamily_bareFeynmanGaugeFamily hG).hasVertexSymbols

/-- **The one-loop integrand of the factor family `1 + S_D 𝒲` has an explicit symbol**
(Supplement `S-prop:bare-polarisation`, Step 2): the trace formula with the propagator `1`
(`isTorusSymbolOf_bareFeynmanGaugeFactorPropagator`) and the vertices
`bareFeynmanGaugeFactorSymbols` (`isVertexFamily_bareFeynmanGaugeFactorFamily`). -/
theorem isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFactorFamily :
    IsTorusSymbolOf {-1, 0, 1} (fun _ q' q ↦ blochFibreIntegrand
      (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site _ ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanGaugeFactorFamily hG q 0)) (bareFeynmanGaugeFactorFamily hG q) q
      (planeWave q'))
      (oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂) := by
  have hρσ := fun K : ℕ+ ↦ isComplexification_siteTranslationRep_id hG (K := K)
  have hA := fun (K : ℕ+) (q : Site K) ↦ IsTranslationCovariant.isCovariantNear_bareFamily hG
    (isTranslationCovariant_cosetFeynmanGaugeFactor hG (.id _) (planeWave q))
  have hb := fun (K : ℕ+) (q : Site K) ↦ isIntertwiningMap_ringInverse_bareFamily_zero hG
    (IsTranslationCovariant.isIntertwiningMap_apply_one
      (isTranslationCovariant_cosetFeynmanGaugeFactor hG (.id _) (planeWave q)))
  exact isTorusSymbolOf_blochFibreIntegrand _ hρσ (.of_forall hA) (.of_forall hb)
    (isTorusSymbolOf_bareFeynmanGaugeFactorPropagator hG)
    (isVertexFamily_bareFeynmanGaugeFactorFamily hG).hasVertexSymbols

/-- **The one-loop integrand of the ghost family `Dᵀ D + P₀` has an explicit symbol** (Supplement
`S-prop:bare-polarisation`, Step 2): the trace formula with the propagator `s(p')⁻¹ · 1`
(`isTorusSymbolOf_bareGhostPropagator`) and the vertices `bareGhostSymbols`
(`isVertexFamily_bareGhostFamily`). -/
theorem isTorusSymbolOf_blochFibreIntegrand_bareGhostFamily :
    IsTorusSymbolOf {-1, 0, 1} (fun _ q' q ↦ blochFibreIntegrand
      (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site _ ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareGhostFamily hG q 0)) (bareGhostFamily hG q) q (planeWave q'))
      (oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) (bareGhostSymbols hG).s₁
        (bareGhostSymbols hG).s₁' (bareGhostSymbols hG).s₂) := by
  have hρσ := fun K : ℕ+ ↦ isComplexification_siteTranslationRep_id hG (K := K)
  have hA := fun (K : ℕ+) (q : Site K) ↦ IsTranslationCovariant.isCovariantNear_bareFamily hG
    (isTranslationCovariant_cosetGhostOperator hG (.id _) (planeWave q))
  have hb := fun (K : ℕ+) (q : Site K) ↦ isIntertwiningMap_ringInverse_bareFamily_zero hG
    (IsTranslationCovariant.isIntertwiningMap_apply_one
      (isTranslationCovariant_cosetGhostOperator hG (.id _) (planeWave q)))
  exact isTorusSymbolOf_blochFibreIntegrand _ hρσ (.of_forall hA) (.of_forall hb)
    (isTorusSymbolOf_bareGhostPropagator hG)
    (isVertexFamily_bareGhostFamily hG).hasVertexSymbols

/-- **The integrand through the Feynman gauge determinant has an explicit symbol** (Supplement
`S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"): off the fibres of `ℤp` the
integrand does not see the regularisations `Q₀`, `P₀` of the operators of the cosets, and at
`U = 1` the blocks of the three families and of their first two derivatives at `b = 0` are the
Fourier multipliers of translation invariant local operators, whose symbols are trigonometric
polynomials in the momenta independent of `K`.  The block inverses are those of the symbols of
`𝐇(1) + D D^*` and `Dᵀ D`, invertible for `p' ≢ 0`, and of `h_⊥(1)`, invertible for `p' ≢ ±p`.

The three integrands have the symbols of the trace formulas `oneLoopSymbol` of their propagators
and vertices (`isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFamily`,
`isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFactorFamily`,
`isTorusSymbolOf_blochFibreIntegrand_bareGhostFamily`), and symbols add and scale
(`IsTorusSymbolAlong.add`,
`IsTorusSymbolAlong.const_smul`).  The symbol is
`bareFeynmanGaugeIntegrandSymbol`. -/
theorem isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol :
    IsTorusSymbolOf {-1, 0, 1} (fun _ q' q ↦ bareFeynmanGaugeIntegrand hG q (planeWave q'))
      (bareFeynmanGaugeIntegrandSymbol hG) :=
  (((isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFamily hG).const_smul
    (-1 / 2 : ℝ)).add ((isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFactorFamily
      hG).const_smul (1 / 2 : ℝ))).add (isTorusSymbolOf_blochFibreIntegrand_bareGhostFamily hG)

/-- **Leaf (a): the integrand through the Feynman gauge determinant has a symbol**, the explicit
one `bareFeynmanGaugeIntegrandSymbol` (`isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol`). -/
theorem exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsTorusSymbolOf {-1, 0, 1}
        (fun _ q' q ↦ bareFeynmanGaugeIntegrand hG q (planeWave q')) M :=
  ⟨_, isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol hG⟩

end Symbol

omit [NeZero N] in
/-- **The bound of the trace formula of the factor family with another vertex of second order**
(Supplement `S-prop:bare-polarisation`, Step 2): on the regular pairs of a set `K ∋ 0, 1` of
singular points in the Brillouin zone, with `p` in a compact set `L`, the trace formula with the
propagator `1`, the vertices of first order of `S_D 𝒲` (`bareFeynmanGaugeFactorSymbols`) and a
vertex of second order `t₂` bounded by `w` is bounded by `|w|` plus the product
`d(p')⁻³ d(p' + p) · d(p' + p)⁻³ d(p')` of the degrees of the vertices of first order
(`isBigO_bareFeynmanGaugeFactorSymbols_s₁`, `isBigO_bareFeynmanGaugeFactorSymbols_s₁'`). -/
theorem isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_s₁ {K : Finset ℤ}
    {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L) (h0 : (0 : ℤ) ∈ K) (h1 : (1 : ℤ) ∈ K)
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      VertexSymbols.CellMap Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG)}
    {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
    (h₂ : ∀ μ ν X, (fun x ↦ LinearMap.toContinuousLinearMap (t₂ x.1 x.2 μ ν X))
      =O[𝓟 (regularPairs K L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)] w) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' t₂ x.1 x.2)
      =O[𝓟 (regularPairs K L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)]
        fun x ↦ ‖w x‖ + ‖momentumMonomial K (Pi.single 0 (-3) + Pi.single 1 1) x *
          momentumMonomial K (Pi.single 1 (-3) + Pi.single 0 1) x‖ := by
  generalize hS : regularPairs K L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π = S at h₂ ⊢
  have hS₁ : S ⊆ regularPairs K L := hS ▸ Set.inter_subset_left
  have hS₂ : S ⊆ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π := hS ▸ Set.inter_subset_right
  have hl : ∀ᶠ x in 𝓟 S, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2) :=
    principal_mono.2 hS₁ (fun _ hx ↦ hx.2)
  have hfst := isBigO_fst_one hS₂
  have hsnd := isBigO_snd_one hL fun _ hx ↦ (hS₁ hx).1
  have hx : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x = x.1 + (0 : ℤ) • x.2 := fun x ↦ by simp
  have hxp : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x + x.2 = x.1 + (1 : ℤ) • x.2 := fun x ↦ by simp
  have h₁ := fun ν (X : LieSpace hG) ↦
    isBigO_bareFeynmanGaugeFactorSymbols_s₁ hl hfst hsnd h0 h1 (q := Prod.fst) hx hxp ν X
  have h₁' := fun μ (X : LieSpace hG) ↦
    isBigO_bareFeynmanGaugeFactorSymbols_s₁' hl hfst hsnd h0 h1 (q := Prod.fst) hx hxp μ X
  generalize bareFeynmanGaugeFactorSymbols hG = W at *
  refine (isBigO_oneLoopSymbol_cells (σ := W.withVertexSymbols W.s₁ W.s₁' t₂)
    (x' := Prod.fst) (x := Prod.snd) (w₀ := fun _ ↦ 1) (w₀' := fun _ ↦ 1)
    (Asymptotics.isBigO_const_const _ one_ne_zero _)
    (Asymptotics.isBigO_const_const _ one_ne_zero _) h₁ h₁' h₂).trans ?_
  simp only [one_mul, mul_one]
  exact Asymptotics.isBigO_refl _ _

omit [NeZero N] in
/-- **The integrand of the factor `1 + S_D 𝒲` has singularities of degree at most `3`**
(Supplement `S-prop:bare-polarisation`, Step 2): the trace formula of the factor family, with the
propagator `1` and the vertices `bareFeynmanGaugeFactorSymbols` (the symbols of `S_D 𝒲`, with
`S_D = (Dᵀ D)⁻²`), is `O(Σ_{k ∈ {0, ±1}} d(p' + kp)⁻³)` on the regular pairs of the Brillouin zone
with `p` in a compact set `L` of momenta `p ≢ 0`.  In the source, `𝒲₀ = 0`, `𝒲₁ = D₀ᵀ 𝐇₁ D₀`, and
`𝒲₂` has the five terms of `I(ℓ, ξ)`, bounded with `|D₀| ≤ a`, `s ≥ (4/π²) a²`, `h₀ = s` on the
coclosed forms, `|𝐇₂| ≤ C`, `|(DᵀD)₁| ≤ C(a + a')` and `|𝐇₁| ≤ C(a + a')` by
`Ca⁻²`, `C(a + a')² a⁻² a'⁻²`, `C(a + a') a⁻³`, `C(a + a')² (a⁻¹ a'⁻³ + a⁻³ a'⁻¹)` and
`C(a + a')² a⁻² a'⁻²`, with `a = d(ℓ)` and `a' = d(ℓ + ξ)`.  The second-order terms with an
internal line at `p' - p` (`bareFeynmanGaugeIntegrandSymbol`) give the third singular point
`p' ≡ p`.

The proof bounds the vertices of `S_D 𝒲` (`isBigO_bareFeynmanGaugeFactorSymbols_s₁`,
`isBigO_bareFeynmanGaugeFactorSymbols_s₁'`, `isBigO_bareFeynmanGaugeFactorSymbols_s₂`) and
assembles them with `isBigO_oneLoopSymbol_cells`: after the identities `𝐇₀ D₀ = 0` and
`D₀ᵀ 𝐇₀ = 0` (`Core/BareSchurHessianSandwich.lean`), every product is a monomial in the distances
`d(p' + kp)`, singular at `p' ≡ 0` and at one of `p' ≡ ∓p`, of degree at most `3` at each.  The
vertices of `𝐇`, `D`, `Dᵀ` and `Dᵀ D` are only used bounded: the source's `|𝐇₁| ≤ C(a + a')` and
`|(DᵀD)₁| ≤ C(a + a')` are not needed for the degree `3`. -/
theorem isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols {L : Set (EuclideanSpace ℝ (Fin 4))}
    (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ x.1 x.2)
      =O[𝓟 (regularPairs {-1, 0, 1} L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)]
        fun x ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  have hlL : 𝓟 (regularPairs {-1, 0, 1} L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π) ≤
      𝓟 (regularPairs {-1, 0, 1} L) := principal_mono.2 Set.inter_subset_left
  refine (isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_s₁ hG hL (by decide) (by decide)
    fun μ ν X ↦ isBigO_bareFeynmanGaugeFactorSymbols_s₂ hL hL₀
      (isBigO_fst_one Set.inter_subset_right) μ ν X hlL).trans ?_
  refine (Asymptotics.isBigO_refl _ _).norm_left.add (Asymptotics.IsBigO.norm_left ?_)
  exact (isBigO_momentumMonomial_mul _ (fun y ↦ y) _ _).trans
    ((isBigO_momentumMonomial_sum_of_adjacent hL hL₀ (Or.inl rfl) (by norm_num [Pi.single_apply])
      (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply])).mono hlL)

omit [NeZero N] in
/-- **The trace formula of the channel at `p' + p` has singularities of degree at most `3` at
`p' ≡ 0, -p` only** (Supplement `S-prop:bare-polarisation`, Step 2: the terms of `I(ℓ, ξ)` with
their internal lines at `ℓ` and `ℓ + ξ`): with the vertices of first order of `S_D 𝒲` and the
channel `bareFeynmanGaugeFactorVertexAdd` as vertex of second order, the trace formula with the
propagator `1` is `O(d(p')⁻³ + d(p' + p)⁻³)` on the regular pairs of `{0, 1}` in the Brillouin
zone with `p` in a compact set `L` of momenta `p ≢ 0`
(`isBigO_bareFeynmanGaugeFactorVertexAdd`). -/
theorem isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd {L : Set (EuclideanSpace ℝ (Fin 4))}
    (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorVertexAdd hG) x.1 x.2)
      =O[𝓟 (regularPairs {0, 1} L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)]
        fun x ↦ ∑ k ∈ ({0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  have hlL : 𝓟 (regularPairs {0, 1} L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π) ≤
      𝓟 (regularPairs {0, 1} L) := principal_mono.2 Set.inter_subset_left
  refine (isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_s₁ hG hL (by decide) (by decide)
    fun μ ν X ↦ isBigO_bareFeynmanGaugeFactorVertexAdd hL hL₀
      (isBigO_fst_one Set.inter_subset_right) μ ν X hlL).trans ?_
  refine (Asymptotics.isBigO_refl _ _).norm_left.add (Asymptotics.IsBigO.norm_left ?_)
  exact (isBigO_momentumMonomial_mul _ (fun y ↦ y) _ _).trans
    ((isBigO_momentumMonomial_sum subset_rfl (Finset.insert_nonempty _ _) hL
      (IsInfiniteVolumeIntegrand.singularPointsSeparated_pair.mono hL₀)
      (by norm_num [Pi.single_apply]) fun _ hk hk' ↦ absurd hk hk').mono hlL)

omit [NeZero N] in
/-- **The tadpole of the channel at `p' - p` has singularities of degree at most `3` at
`p' ≡ 0, p` only** (Supplement `S-prop:bare-polarisation`, Step 2): the trace formula with the
propagator `1`, no vertices of first order and the channel `bareFeynmanGaugeFactorVertexSub` as
vertex of second order is `O(d(p' - p)⁻³ + d(p')⁻³)` on the regular pairs of `{-1, 0}` in the
Brillouin zone with `p` in a compact set `L` of momenta `p ≢ 0`
(`isBigO_bareFeynmanGaugeFactorVertexSub`). -/
theorem isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexSub {L : Set (EuclideanSpace ℝ (Fin 4))}
    (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      oneLoopSymbol (fun _ ↦ 1) 0 0 (bareFeynmanGaugeFactorVertexSub hG) x.1 x.2)
      =O[𝓟 (regularPairs {-1, 0} L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)]
        fun x ↦ ∑ k ∈ ({-1, 0} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  have hlL : 𝓟 (regularPairs {-1, 0} L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π) ≤
      𝓟 (regularPairs {-1, 0} L) := principal_mono.2 Set.inter_subset_left
  have h₀ : ∀ (μ : Fin 4) (X : LieSpace hG),
      (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        LinearMap.toContinuousLinearMap
          (0 : VertexSymbols.CellMap Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG)))
        =O[𝓟 (regularPairs {-1, 0} L ∩
          Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)] fun _ ↦ (0 : ℝ) := fun _ _ ↦ by
    simpa only [map_zero] using Asymptotics.isBigO_zero _ _
  refine (isBigO_oneLoopSymbol_cells (σ := (bareFeynmanGaugeFactorSymbols hG).withVertexSymbols
    0 0 (bareFeynmanGaugeFactorVertexSub hG)) (x' := Prod.fst) (x := Prod.snd)
    (w₀ := fun _ ↦ 1) (w₀' := fun _ ↦ 1) (Asymptotics.isBigO_const_const _ one_ne_zero _)
    (Asymptotics.isBigO_const_const _ one_ne_zero _) h₀ h₀
    fun μ ν X ↦ isBigO_bareFeynmanGaugeFactorVertexSub hL hL₀
      (isBigO_fst_one Set.inter_subset_right) μ ν X hlL).trans ?_
  simp only [one_mul, mul_zero, norm_zero, add_zero]
  exact (Asymptotics.isBigO_refl _ _).norm_left

/-- **The explicit symbol of the integrand through the Feynman gauge determinant has
singularities of degree at most `3`** (Supplement `S-prop:bare-polarisation`, Step 2: the five
terms of `I(ℓ, ξ)`, bounded with `𝐇₀ D₀ = 0`, have singularities of degree at most `3` at `ℓ = 0`
and `ℓ = -ξ`; and the integrand of `B_F` (`S-eq:feynman-functional`) is a bubble with the
propagators `s(ℓ)⁻¹` and `s(ℓ + ξ)⁻¹` and bounded vertices, of degree `2`):
`bareFeynmanGaugeIntegrandSymbol` is an infinite-volume integrand with singularities at
`p' ∈ {0, ±p}` of degree at most `3`.  The set is `{0, ±p}` and not the source's `{0, -p}` because
the integrand is read off the symmetric vertex `D²F(0)[B̄, B]`: every second-order term
(`S_{D,1} 𝒲₁`, the terms of `𝒲₂` with `D₁` and `Π_D`, and those with `h_⊥⁻¹`) has one internal
line at `p' + p` or at `p' - p`.

The bubbles of the Feynman gauge and ghost families have continuous vertices
(`isContinuous_bareFeynmanGaugeSymbols`, `isContinuous_bareGhostSymbols`) and the propagator
`s⁻¹ · 1`, hence singularities of degree `2` (`isBigO_oneLoopSymbol_inv_Del0_smul_one`); the
integrand of the factor has singularities of degree `3`
(`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`), by `isBigO_oneLoopSymbol_cells` from the
bounds of its vertices (`isBigO_bareFeynmanGaugeFactorSymbols_s₁`,
`isBigO_bareFeynmanGaugeFactorSymbols_s₁'`, `isBigO_bareFeynmanGaugeFactorSymbols_s₂`). -/
theorem isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 (bareFeynmanGaugeIntegrandSymbol hG) := by
  refine .of_isBigO (isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol hG).continuousOn
    fun L hL hL₀ ↦ ?_
  have h0 : (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  have h1 : (1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  have hF := isBigO_oneLoopSymbol_inv_Del0_smul_one (isContinuous_bareFeynmanGaugeSymbols hG) h0
    h1 (by norm_num : (2 : ℝ) ≤ 3) hL hL₀
  have hΓ := isBigO_oneLoopSymbol_inv_Del0_smul_one (isContinuous_bareGhostSymbols hG) h0 h1
    (by norm_num : (2 : ℝ) ≤ 3) hL hL₀
  have hW := isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols hG hL hL₀
  exact ((hF.const_smul_left (-1 / 2 : ℝ)).add (hW.const_smul_left (1 / 2 : ℝ))).add hΓ

/-- **Leaf (b): the integrand through the Feynman gauge determinant has singularities of degree at
most `3`** (Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"): a
symbol of `bareFeynmanGaugeIntegrand` is an infinite-volume integrand with singularities at
`p' ∈ {0, ±p}` of degree at most `3`.  A symbol of the integrand is unique off its singular points
(`IsTorusSymbolOf.eqOn`), so it is an infinite-volume integrand together with the explicit symbol
`bareFeynmanGaugeIntegrandSymbol` (`IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff`), whose bounds
are `isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol`. -/
theorem IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsTorusSymbolOf {-1, 0, 1}
      (fun _ q' q ↦ bareFeynmanGaugeIntegrand hG q (planeWave q')) M) :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 M :=
  ((isTorusSymbolOf_bareFeynmanGaugeIntegrandSymbol hG).isInfiniteVolumeIntegrand_iff hM
    subset_rfl subset_rfl).1 (isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol hG)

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
