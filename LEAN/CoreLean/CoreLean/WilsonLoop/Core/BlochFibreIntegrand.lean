module

public import CoreLean.WilsonLoop.Core.PlaneWaveCurves
public import CoreLean.WilsonLoop.Core.TorusCharacters
public import CoreLean.WilsonLoop.Core.TorusSymbol
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Module.Indicator
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.SymmBilinear
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochOneLoop

/-!
# The one-loop integrand of a coset sum of `log det`

Supplement `S-sec:symbols`, "Symbols": "on the coset `𝒪 ≠ ℤp` the second-order coefficient in
`t` of each quantity of this section, restricted to `X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`,
where `𝓜` is the one-loop integrand of its Bloch form, with internal lines at the
quasi-momenta `p'` and `p' + p`. … We put `Π^N(p) := N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`.  The sets
`𝒪 ∪ (-𝒪)` with `𝒪 ≠ ℤp` partition the `p' ∉ ℤp`".

The quantities of that section are, near `U = 1`, combinations of coset sums
`G(B) = Σ_{𝒪 ≠ ℤp} log det A(B)_𝒪` of the blocks of families `A` of operators which commute with
the translations `T_p` on the fields of the cosets.  This file computes the symbol of such a sum
at the plane wave of a label `q` of momentum `p`, on every torus `(ℤ/K)^4`:

* the polarisation of `G` is the sum over the characters `χ ∉ ℤψ_q` of the one-loop forms `Φ_χ`
  of the fibres (`Representation.fibreOneLoopForm`), because both are symmetric
  (`Representation.sum_fibreOneLoopForm_comm`) and agree on the diagonal
  (`Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap_comp_smul`);
* so the symbol `K⁻⁴ W_q^* Π_G W_q` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` for the one-loop integrand
  `𝓜(χ) = W_q^* [Φ_χ] W_q` of the Bloch form (`blochFibreIntegrand`), with internal lines at `p'`
  and `p' + p`;
* a sum over the characters `χ ∉ ℤψ_q` is `K⁴` times the mean over the momenta off `ℤp + 2πℤ⁴`
  (`sum_not_mem_zmultiples_planeWave_eq_torusMean`), so the symbol of a function which near `0` is
  `r G(P_q B)`, `P_q` the average over `T_p` (`planeWaveAverage`), is the mean
  `torusMean (ℤp + 2πℤ⁴) 𝓜 K` of any integrand `𝓜` on the momenta which is `r 𝓜(χ)` at the
  momenta of the characters off `ℤψ_q`.  Combinations of such functions have the combinations of
  the sums, or of the means, as symbols (`planeWaveSymbol_add`, `torusMean_add`).

## Main definitions

* `planeWaveForm Φ q`: the matrix `W_q^* [Φ] W_q` of a bilinear form at the plane waves of `q`.
* `blochFibreIntegrand σ e b A q χ`: the one-loop integrand of the Bloch form of `A` at the
  fibre `χ` and the plane wave of `q`, for a block inverse `b` of `A(0)`.
* `HasPlaneWaveFibreSum F q g`: `F` has the sum `g` over the fibres at the plane wave of `q`.

## Main statements

* `ofReal_polarisation_sum_log_det_blochBlockMap`: `Π_G = Σ_χ Φ_χ` over the characters of the pairs
  of the coset sum `G` (for the pairs `𝒪 ≠ ℤψ₀`, over the `χ ∉ ℤψ₀`), on any space of backgrounds.
* `planeWaveSymbol_sum_log_det_blochBlockMap`: `Π̂_G(q) = K⁻⁴ Σ_χ 𝓜(χ)`, over the same characters.
* `planeWaveForm_bilinearComp_planeWaveAverage`: the form at the plane waves of `q` sees only the
  averages `P_q B`.
* `blochFibreIntegrand_comp_planeWaveAverage`: the integrand of `A ∘ P_q` is that of `A`.
* `HasPlaneWaveFibreSum.add`, `.sum`, `.zero`, `.neg`, `.sub`, `.const_mul`, `.add_const`,
  `.congr`: the sums over the fibres are stable under sums, differences, multiples, constants and
  equality near `0`; `.congr_integrand`: they see the integrand only off `ℤψ_q`;
  `HasPlaneWaveFibreSum.sum_eq`: the sum over the fibres is unique;
  `.of_indicator_nonzeroBlochPairs`: an integrand on the characters of all the pairs `𝒪 ≠ ℤψ_q`
  is the integrand itself.
* `hasPlaneWaveFibreSum_sum_log_det`: **`G ∘ P_q` has the one-loop integrand as sum over the
  fibres**, `hasPlaneWaveFibreSum_sum_log_det_of_isUnit`: the same with the inverse of `A(0)` as
  block inverse; `hasPlaneWaveFibreSum_sum_log_det_of_subset` and
  `hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset` for a coset sum over a set of pairs, with
  the integrand on the characters of these pairs; and
  `planeWaveSymbol_eq_sum_of_eventually_eq_sum_log_det`: the symbol of `r G ∘ P_q` is
  `K⁻⁴ Σ_{χ ∉ ℤψ_q} r 𝓜(χ)`.
* `planeWaveSymbol_eq_torusMean_of_eventually_eq_sum_log_det`: **the symbol of `r G ∘ P_q` is the
  mean over the momenta of the torus of the one-loop integrand**, the identity behind
  `S-lem:infinite-volume` for the bare functional (`S-prop:bare-polarisation`) and the
  functionals of the levels (`S-prop:top-level`, `S-prop:current-terms`).
* `IsTorusSymbolAlong.eventually_torusMean_eq`: for a family of functions on the characters of
  tori with a symbol (`IsTorusSymbolAlong`), eventually `K⁻⁴ Σ_{χ ∉ ℤψ_q} g_K(q, χ)` is the mean of
  the symbol over the momenta of the torus;
  `IsTorusSymbolAlong.eventually_torusMean_eq_of_eventually_sum_eq`: the same for every family
  with the same sums over the fibres.

## Implementation notes

* The integrand is the matrix of the coefficients `bilinearCoeff` of `Φ_χ` itself, not of its
  symmetrisation; only its sum over the fibres `χ ∉ ℤψ_q` is canonical.  Its bubble
  `tr(Q_χ (b DA(0)[B̄_μ] b DA(0)[B_ν])~)` has internal lines at `p'` and `p' + p`, but its vertex
  `tr(Q_χ (b D²A(0)[B̄_μ, B_ν])~)` need not be local: when `A` contains inverses (as the Feynman
  operator of the cosets does, through the projection `Π̃`), `D²A(0)[B̄_μ, B_ν]` contains products
  `A₁[B̄_μ] c A₁[B_ν]` and `A₁[B_ν] c A₁[B̄_μ]`, with internal lines at `p' + p` and at `p' - p`.
  So per fibre the integrand can be singular at `p' ∈ {0, ±p} + 2πℤ⁴`, and for the bare
  functional a hand computation, not checked in Lean, gives singularities of degree `4` (for
  massless propagators) which cancel only in the sum over the fibres, between `χ` and its
  translate by `ψ_q`.  The integrand through the Feynman gauge determinant
  (`bareFeynmanGaugeIntegrand`, after the rewriting of `S-prop:bare-polarisation`, Step 1) is
  another representative of the same sum, whose singularities at `p' ∈ {0, ±p}` have degree at
  most `3` by Step 2 (`IsTorusSymbolOf.isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrand`).
* The block inverse `b` is a datum: any operator which commutes with `T_p` and inverts `A(0)` on
  the blocks `𝒪 ≠ ℤp` will do (`S-sec:symbols`, "Cosets": on the block `ℤp` the operators need
  not be invertible).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-lem:infinite-volume`, `S-prop:bare-polarisation`, `S-prop:top-level`.
-/

@[expose] public section

open Filter Finset Matrix Module Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The polarisation of a coset sum of `log det` -/

section General

variable {H V W X : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℂ (Multiplicative H) W}
  {e : RealForm V W} {ψ₀ : AddChar H ℂ}

/-- **The polarisation of a coset sum of `log det` is the sum of the one-loop forms of the fibres
of its pairs** (Supplement `S-sec:symbols`, "Symbols"): for a family `A` of class `C²` at `0`
which commutes with `T_p = ker ψ₀` near `0`, and an operator `b` commuting with `T_p` which inverts
`A(0)` on the blocks of a set `s` of pairs, `Π_G(x, y) = Σ_χ Φ_χ(x, y)` over the characters `χ` of
the pairs of `s`, for `G = Σ_{𝒪 ∈ s} log det A_𝒪`, `Φ_χ` the one-loop form of `DA(0)` and `D²A(0)`.
Both sides are symmetric (`Representation.sum_fibreOneLoopForm_comm`) and agree on the diagonal
(`Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap_comp_smul`).  For the pairs
`𝒪 ≠ ℤψ₀` the characters are the `χ ∉ ℤψ₀` (`AddChar.filter_blochPair_mem_nonzeroBlochPairs`). -/
theorem ofReal_polarisation_sum_log_det_blochBlockMap (hρσ : e.IsComplexification ρ σ)
    {A : X → V →L[ℝ] V} {b : V →L[ℝ] V} (hA : ContDiffAt ℝ 2 A 0)
    (hAk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ₀ (A x : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ ψ₀ (b : V →ₗ[ℝ] V))
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
    (hb : ∀ j ∈ s, ρ.blochBlockMapL ψ₀ j (b * A 0) = 1) (x y : X) :
    (polarisation (fun z ↦ ∑ j ∈ s,
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A z : V →ₗ[ℝ] V) j))) x y : ℂ) =
      ∑ χ with ψ₀.blochPair χ ∈ s,
        fibreOneLoopForm σ e χ b (fderiv ℝ A 0) (fderiv ℝ (fderiv ℝ A) 0) x y := by
  set G := fun z ↦ ∑ j ∈ s,
    Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A z : V →ₗ[ℝ] V) j))
  have hG : ContDiffAt ℝ 2 G 0 := contDiffAt_sum_log_det_blochBlockMap hA fun j hj ↦
    (hAk.self_of_nhds.ringInverse_blochBlockMapL (hb j hj)).1
  let B : X →L[ℝ] X →L[ℝ] ℂ :=
    ContinuousLinearMap.compL ℝ X ℝ ℂ Complex.ofRealCLM ∘L polarisation G
  have hB (x y : X) : B x y = (polarisation G x y : ℂ) := rfl
  suffices h : B = ∑ χ with ψ₀.blochPair χ ∈ s,
      fibreOneLoopForm σ e χ b (fderiv ℝ A 0) (fderiv ℝ (fderiv ℝ A) 0) by
    rw [← hB, h, _root_.sum_apply, _root_.sum_apply]
  refine ContinuousLinearMap.ext_of_isSymm (fun x y ↦ by rw [hB, hB, polarisation_comm hG])
    (fun x y ↦ ?_) fun x ↦ ?_
  · simp only [_root_.sum_apply]
    exact sum_fibreOneLoopForm_comm hρσ hbk (isKerIntertwining_fderiv hA hAk)
      (hA.isSymmSndFDerivAt (by simp)) s x y
  · rw [hB, polarisation_self_eq_deriv_deriv hG,
      ofReal_deriv_deriv_sum_log_det_blochBlockMap_comp_smul hρσ hA hAk hbk hb x, _root_.sum_apply,
      _root_.sum_apply]

end General

/-! ### The one-loop integrand at a plane wave -/

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **The form of a bilinear map at the plane waves of `q`**: `W_q^* [Φ] W_q`, with the
coefficients `[Φ]` of `Φ` (`bilinearCoeff`) and the plane waves `W_q` (`planeWaveMatrix`).  The
one-loop integrand of the Bloch form is that of the one-loop form
(`blochFibreIntegrand_eq_planeWaveForm`). -/
def planeWaveForm (Φ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ) (q : Site K) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (planeWaveMatrix q)ᴴ * Matrix.of (bilinearCoeff Φ) * planeWaveMatrix q

/-- **The form at the plane waves of `q` is that of its restriction to the averages over `T_p`**
(`planeWaveAverage`), which fix the plane waves of `q` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem planeWaveForm_bilinearComp_planeWaveAverage
    (Φ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ) (q : Site K) :
    planeWaveForm (Φ.bilinearComp (planeWaveAverage E q) (planeWaveAverage E q)) q =
      planeWaveForm Φ q := by
  rw [planeWaveForm, planeWaveForm, planeWaveAverage,
    matrixOf_bilinearCoeff_bilinearComp_fieldMatrixMap,
    conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix
      (translationAverage_mulVec_planeWaveField _ fun _ hs ↦ AddChar.mem_ker.1 hs)]

variable {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative (Site K)) V}
  {σ : Representation ℂ (Multiplicative (Site K)) W} {e : RealForm V W}

variable (σ e) in
/-- **The one-loop integrand of the Bloch form** (Supplement `S-sec:symbols`, "Symbols":
"`𝓜` is the one-loop integrand of its Bloch form, with internal lines at the quasi-momenta `p'`
and `p' + p`") of a family `A` of operators of the fields of the cosets, at the fibre `χ` (the
quasi-momentum `p'`) and the plane wave of `q` (the momentum `p`): `W_q^* [Φ_χ] W_q`, with the
coefficients `[Φ_χ]` (`bilinearCoeff`) of the one-loop form `Φ_χ` of `DA(0)` and `D²A(0)`
(`fibreOneLoopForm`, with the operator `b` in the place of `A(0)⁻¹`).  Its entry `(μ, ν)` is
`(dim E)⁻¹ Σ_a Φ_χ(B̄_{μa}, B_{νa})` for `B_{νa} = e_ν e^{ip·y} T_a`, the `T_a` an orthonormal basis
of `E`:
`tr(Q_χ (b D²A(0)[B̄_μ, B_ν])~) - tr(Q_χ (b DA(0)[B̄_μ] b DA(0)[B_ν])~)`, a vertex and a bubble.
When `A` is covariant under all the translations and `b` commutes with them (as at `U = 1`),
`DA(0)[B_ν]` carries the fibre at `p'` to the fibre at `p' + p` and `DA(0)[B̄_μ]` carries it back,
so that the internal lines of the bubble (the fibres of `b`) are at `p'` and `p' + p`.  The vertex
may have internal lines at `p' ± p` as well, when `D²A(0)` is not local (see the implementation
notes of the module), so that per fibre the integrand need not have the singularities of the
source's `𝓜`.  Summed over `χ ∉ ℤψ_q` it is `K⁴` times the symbol of the coset sum of `log det`
(`planeWaveSymbol_sum_log_det_blochBlockMap`). -/
def blochFibreIntegrand (b : V →L[ℝ] V) (A : (Fin 4 × Site K → E) → V →L[ℝ] V) (q : Site K)
    (χ : AddChar (Site K) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (planeWaveMatrix q)ᴴ *
    Matrix.of (bilinearCoeff (fibreOneLoopForm σ e χ b (fderiv ℝ A 0) (fderiv ℝ (fderiv ℝ A) 0))) *
    planeWaveMatrix q

/-- **The symbol of a coset sum of `log det` is the sum of the one-loop integrands of the fibres
of its pairs** (Supplement `S-sec:symbols`, "Symbols": "`Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`"):
`Π̂_G(q) = K⁻⁴ Σ_χ 𝓜(χ)` over the characters `χ` of the pairs of a set `s`, for
`G = Σ_{𝒪 ∈ s} log det A_𝒪`, under the hypotheses of
`ofReal_polarisation_sum_log_det_blochBlockMap`; for the pairs `𝒪 ≠ ℤp` the sum is over the
`χ ∉ ℤψ_q`. -/
theorem planeWaveSymbol_sum_log_det_blochBlockMap (hρσ : e.IsComplexification ρ σ)
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V} {b : V →L[ℝ] V} (hA : ContDiffAt ℝ 2 A 0) {q : Site K}
    (hAk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ (planeWave q) (A x : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ (planeWave q) (b : V →ₗ[ℝ] V))
    {s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (hb : ∀ j ∈ s, ρ.blochBlockMapL (planeWave q) j (b * A 0) = 1) :
    planeWaveSymbol (fun z ↦ ∑ j ∈ s,
        Real.log (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A z : V →ₗ[ℝ] V) j))) q =
      ((K : ℂ) ^ 4)⁻¹ • ∑ χ with (planeWave q).blochPair χ ∈ s,
        blochFibreIntegrand σ e b A q χ := by
  have hpol : ContinuousLinearMap.compL ℝ _ ℝ ℂ Complex.ofRealCLM ∘L polarisation (fun z ↦
        ∑ j ∈ s,
          Real.log (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A z : V →ₗ[ℝ] V) j))) =
      ∑ χ with (planeWave q).blochPair χ ∈ s,
        fibreOneLoopForm σ e χ b (fderiv ℝ A 0) (fderiv ℝ (fderiv ℝ A) 0) := by
    ext x y
    simpa [_root_.sum_apply] using
      ofReal_polarisation_sum_log_det_blochBlockMap hρσ hA hAk hbk hb x y
  have hof (s : Finset (AddChar (Site K) ℂ))
      (f : AddChar (Site K) ℂ → Fin 4 × Site K → Fin 4 × Site K → ℂ) :
      Matrix.of (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.of (f i) := by
    ext
    simp [Matrix.sum_apply, Finset.sum_apply]
  rw [planeWaveSymbol, polarisationMatrix_eq_matrixOf_bilinearCoeff, hpol, bilinearCoeff_sum, hof,
    Matrix.mul_sum, Matrix.sum_mul]
  rfl

omit [FiniteDimensional ℂ W] in
/-- **The integrand sees only the fields of the cosets**: precomposing the family with the average
`P_q` over `T_p` (`planeWaveAverage`), which fixes the plane waves of `q`, does not change the
integrand at `q`. -/
theorem blochFibreIntegrand_comp_planeWaveAverage {A : (Fin 4 × Site K → E) → V →L[ℝ] V}
    (hA : ContDiffAt ℝ 2 A 0) (b : V →L[ℝ] V) (q : Site K) (χ : AddChar (Site K) ℂ) :
    blochFibreIntegrand σ e b (A ∘ planeWaveAverage E q) q χ = blochFibreIntegrand σ e b A q χ := by
  have hA0 : ContDiffAt ℝ 2 A (planeWaveAverage E q 0) := by rwa [map_zero]
  have h1 : fderiv ℝ (A ∘ planeWaveAverage E q) 0 = fderiv ℝ A 0 ∘L planeWaveAverage E q := by
    rw [fderiv_comp 0 (hA0.differentiableAt (by norm_num))
      (planeWaveAverage E q).differentiableAt, (planeWaveAverage E q).fderiv, map_zero]
  have h2 : fderiv ℝ (fderiv ℝ (A ∘ planeWaveAverage E q)) 0 =
      (fderiv ℝ (fderiv ℝ A) 0).bilinearComp (planeWaveAverage E q) (planeWaveAverage E q) := by
    have hP2 : fderiv ℝ (fderiv ℝ (planeWaveAverage E q)) 0 = 0 :=
      polarisation_continuousLinearMap _
    ext x y
    simp [fderiv_fderiv_comp_apply hA0 (planeWaveAverage E q).contDiff.contDiffAt, hP2]
  rw [blochFibreIntegrand, h1, h2, fibreOneLoopForm_bilinearComp]
  exact planeWaveForm_bilinearComp_planeWaveAverage _ q

/-! ### Functions with a sum over the fibres -/

/-- **`F` has the sum `g` over the fibres at the plane wave of `q`** (Supplement `S-sec:symbols`,
"Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`): `F` is of class `C²` at `0`, and its symbol
at the plane wave of `q` is `Π̂_F(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} g(χ)`.  The class `C²` is part of the
property because the symbol is additive only on such functions: the property is stable under
sums and multiples (`HasPlaneWaveFibreSum.add`, `HasPlaneWaveFibreSum.const_mul`) and under
equality near `0` (`HasPlaneWaveFibreSum.congr`), and a coset sum of `log det` of a family which
commutes with `T_p` on the fields of the cosets has its one-loop integrand as sum over the fibres
(`hasPlaneWaveFibreSum_sum_log_det`). -/
structure HasPlaneWaveFibreSum (F : (Fin 4 × Site K → E) → ℝ) (q : Site K)
    (g : AddChar (Site K) ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  /-- `F` is of class `C²` at `0`. -/
  contDiffAt : ContDiffAt ℝ 2 F 0
  /-- The symbol of `F` at the plane wave of `q` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} g(χ)`. -/
  planeWaveSymbol_eq : planeWaveSymbol F q =
    ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g χ

namespace HasPlaneWaveFibreSum

variable {F F' : (Fin 4 × Site K → E) → ℝ} {q : Site K}
  {g g' : AddChar (Site K) ℂ → Matrix (Fin 4) (Fin 4) ℂ}

/-- A function equal near `0` to one with a sum over the fibres has the same sum. -/
theorem congr (h : HasPlaneWaveFibreSum F q g) (hF : F' =ᶠ[𝓝 0] F) :
    HasPlaneWaveFibreSum F' q g :=
  ⟨h.contDiffAt.congr_of_eventuallyEq hF, by rw [planeWaveSymbol_congr hF, h.planeWaveSymbol_eq]⟩

/-- The sums over the fibres add up (`planeWaveSymbol_add`). -/
theorem add (h : HasPlaneWaveFibreSum F q g) (h' : HasPlaneWaveFibreSum F' q g') :
    HasPlaneWaveFibreSum (F + F') q (g + g') :=
  ⟨h.contDiffAt.add h'.contDiffAt, by
    rw [planeWaveSymbol_add h.contDiffAt h'.contDiffAt, h.planeWaveSymbol_eq,
      h'.planeWaveSymbol_eq, ← smul_add, ← Finset.sum_add_distrib]
    rfl⟩

/-- A multiple of a function with a sum over the fibres has the multiple of the sum
(`planeWaveSymbol_const_mul`). -/
theorem const_mul (h : HasPlaneWaveFibreSum F q g) (r : ℝ) :
    HasPlaneWaveFibreSum (fun x ↦ r * F x) q (r • g) :=
  ⟨contDiffAt_const.mul h.contDiffAt, by
    rw [planeWaveSymbol_const_mul h.contDiffAt, h.planeWaveSymbol_eq, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_comm _ ((K : ℂ) ^ 4)⁻¹, Complex.coe_smul]⟩

/-- The zero function has the zero sum over the fibres. -/
theorem zero (q : Site K) : HasPlaneWaveFibreSum (0 : (Fin 4 × Site K → E) → ℝ) q 0 :=
  ⟨contDiffAt_const, by
    simpa using planeWaveSymbol_sum (∅ : Finset ℕ)
      (F := fun _ ↦ (0 : (Fin 4 × Site K → E) → ℝ)) (by simp) q⟩

/-- The sums over the fibres of a finite sum of functions add up (`planeWaveSymbol_sum`). -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin 4 × Site K → E) → ℝ}
    {g : ι → AddChar (Site K) ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ i ∈ s, HasPlaneWaveFibreSum (F i) q (g i)) :
    HasPlaneWaveFibreSum (∑ i ∈ s, F i) q (∑ i ∈ s, g i) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_fn]
    exact ContDiffAt.sum fun i hi ↦ (h i hi).contDiffAt
  · rw [planeWaveSymbol_sum s (fun i hi ↦ (h i hi).contDiffAt),
      Finset.sum_congr rfl fun i hi ↦ (h i hi).planeWaveSymbol_eq, ← Finset.smul_sum,
      Finset.sum_comm]
    simp only [Finset.sum_apply]

/-- The negative of a function with a sum over the fibres has the negative sum. -/
theorem neg (h : HasPlaneWaveFibreSum F q g) : HasPlaneWaveFibreSum (-F) q (-g) := by
  convert h.const_mul (-1) using 1
  · ext x
    simp
  · ext χ : 1
    simp

/-- The sums over the fibres of a difference subtract. -/
theorem sub (h : HasPlaneWaveFibreSum F q g) (h' : HasPlaneWaveFibreSum F' q g') :
    HasPlaneWaveFibreSum (F - F') q (g - g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Adding a constant does not change the sum over the fibres (`planeWaveSymbol_add_const`). -/
theorem add_const (h : HasPlaneWaveFibreSum F q g) (c : ℝ) :
    HasPlaneWaveFibreSum (fun x ↦ F x + c) q g :=
  ⟨h.contDiffAt.add contDiffAt_const, by rw [planeWaveSymbol_add_const, h.planeWaveSymbol_eq]⟩

/-- The sum over the fibres sees the integrand only off `ℤψ_q`. -/
theorem congr_integrand (h : HasPlaneWaveFibreSum F q g)
    (hg : ∀ χ ∉ AddSubgroup.zmultiples (planeWave q), g χ = g' χ) :
    HasPlaneWaveFibreSum F q g' :=
  ⟨h.contDiffAt, by
    rw [h.planeWaveSymbol_eq, sum_congr rfl fun χ hχ ↦ hg χ (mem_filter.1 hχ).2]⟩

/-- **An integrand on the characters of the pairs `𝒪 ≠ ℤψ_q` is the integrand itself**: off
`ℤψ_q` every character lies in such a pair (`AddChar.blochPair_mem_nonzeroBlochPairs_iff`). -/
theorem of_indicator_nonzeroBlochPairs (h : HasPlaneWaveFibreSum F q
    ({χ | (planeWave q).blochPair χ ∈ (planeWave q).nonzeroBlochPairs}.indicator g)) :
    HasPlaneWaveFibreSum F q g :=
  h.congr_integrand fun _ hχ ↦ Set.indicator_of_mem
    (s := {χ | (planeWave q).blochPair χ ∈ _}) (AddChar.blochPair_mem_nonzeroBlochPairs_iff.2 hχ) _

/-- **The sum over the fibres of a function is unique**: both are `K⁴` times its symbol at `q`. -/
theorem sum_eq (h : HasPlaneWaveFibreSum F q g) (h' : HasPlaneWaveFibreSum F q g') :
    ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g χ =
      ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g' χ :=
  smul_right_injective _ (inv_ne_zero (pow_ne_zero 4 (Nat.cast_ne_zero.2 (NeZero.ne K))))
    (h.planeWaveSymbol_eq.symm.trans h'.planeWaveSymbol_eq)

end HasPlaneWaveFibreSum

/-- **A coset sum of `log det` over a set of pairs has its one-loop integrand on the characters of
these pairs as sum over the fibres** (Supplement `S-sec:symbols`, "Symbols", pair by pair): let `A`
be a family of operators of class `C²` at `0`, which commutes with `T_p` on the fields of the cosets
`P_q B` near `0`, and `b` an operator commuting with `T_p` which inverts `A(0)` on the blocks of a
set `s` of pairs `𝒪 ≠ ℤp`.  Then `G = Σ_{𝒪 ∈ s} log det A(P_q B)_𝒪` is of class `C²` at `0`, and
`Π̂_G(q) = K⁻⁴ Σ_χ 𝓜_A(χ)` over the characters `χ` of the pairs of `s`
(`planeWaveSymbol_sum_log_det_blochBlockMap`, `blochFibreIntegrand_comp_planeWaveAverage`): the
integrand is `𝓜_A` on these characters and `0` elsewhere. -/
theorem hasPlaneWaveFibreSum_sum_log_det_of_subset
    (hρσ : e.IsComplexification ρ σ) {A : (Fin 4 × Site K → E) → V →L[ℝ] V} {b : V →L[ℝ] V}
    (hA : ContDiffAt ℝ 2 A 0) {q : Site K}
    (hAk : ∀ᶠ x in 𝓝 0,
      ρ.IsKerIntertwining ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ (planeWave q) (b : V →ₗ[ℝ] V))
    {s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (hs : s ⊆ (planeWave q).nonzeroBlochPairs)
    (hb : ∀ j ∈ s, ρ.blochBlockMapL (planeWave q) j (b * A 0) = 1) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ j ∈ s, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V)
        j))) q ({χ | (planeWave q).blochPair χ ∈ s}.indicator (blochFibreIntegrand σ e b A q)) := by
  have hAP : ContDiffAt ℝ 2 (A ∘ planeWaveAverage E q) 0 :=
    (by rwa [map_zero] : ContDiffAt ℝ 2 A (planeWaveAverage E q 0)).comp 0
      (planeWaveAverage E q).contDiff.contDiffAt
  have hb' : ∀ j ∈ s,
      ρ.blochBlockMapL (planeWave q) j (b * (A ∘ planeWaveAverage E q) 0) = 1 := by
    simpa only [Function.comp_apply, map_zero] using hb
  refine ⟨contDiffAt_sum_log_det_blochBlockMap hAP fun j hj ↦
    (hAk.self_of_nhds.ringInverse_blochBlockMapL (hb' j hj)).1,
    (planeWaveSymbol_sum_log_det_blochBlockMap hρσ hAP hAk hbk hb').trans ?_⟩
  rw [AddChar.sum_indicator_blochPair_mem _ hs]
  simp_rw [blochFibreIntegrand_comp_planeWaveAverage hA]

/-- **A coset sum of `log det` has its one-loop integrand as sum over the fibres** (Supplement
`S-sec:symbols`, "Symbols"): let `A` be a family of operators of class `C²` at `0`, which commutes
with `T_p` on the fields of the cosets `P_q B` near `0`, and `b` an operator commuting with `T_p`
which inverts `A(0)` on the blocks `𝒪 ≠ ℤp`.  Then `G = Σ_{𝒪 ≠ ℤp} log det A(P_q B)_𝒪` is of class
`C²` at `0`, and `Π̂_G(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_A(χ)` (`hasPlaneWaveFibreSum_sum_log_det_of_subset`
for all the pairs `𝒪 ≠ ℤp`). -/
theorem hasPlaneWaveFibreSum_sum_log_det
    (hρσ : e.IsComplexification ρ σ) {A : (Fin 4 × Site K → E) → V →L[ℝ] V} {b : V →L[ℝ] V}
    (hA : ContDiffAt ℝ 2 A 0) {q : Site K}
    (hAk : ∀ᶠ x in 𝓝 0,
      ρ.IsKerIntertwining ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ (planeWave q) (b : V →ₗ[ℝ] V))
    (hb : ∀ j ∈ (planeWave q).nonzeroBlochPairs, ρ.blochBlockMapL (planeWave q) j (b * A 0) = 1) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ j ∈ (planeWave q).nonzeroBlochPairs, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V)
        j))) q (blochFibreIntegrand σ e b A q) :=
  (hasPlaneWaveFibreSum_sum_log_det_of_subset hρσ hA hAk hbk subset_rfl hb)
    |>.of_indicator_nonzeroBlochPairs

/-- **A coset sum of `log det` over a set of pairs of a family invertible at `0` has its one-loop
integrand on the characters of these pairs as sum over the fibres**, with the inverse of `A(0)` as
block inverse (`hasPlaneWaveFibreSum_sum_log_det_of_subset`): `A(0)` commutes with `T_p` (the
hypothesis at `x = 0`), and so does its inverse. -/
theorem hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset (hρσ : e.IsComplexification ρ σ)
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V} (hA : ContDiffAt ℝ 2 A 0) {q : Site K}
    (hAk : ∀ᶠ x in 𝓝 0,
      ρ.IsKerIntertwining ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V))
    (hu : IsUnit (A 0))
    {s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (hs : s ⊆ (planeWave q).nonzeroBlochPairs) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ j ∈ s, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V)
        j))) q ({χ | (planeWave q).blochPair χ ∈ s}.indicator
          (blochFibreIntegrand σ e (Ring.inverse (A 0)) A q)) := by
  have hk := hAk.self_of_nhds
  rw [map_zero] at hk
  exact hasPlaneWaveFibreSum_sum_log_det_of_subset hρσ hA hAk
    (IsKerIntertwining.ringInverse_continuousLinearMap hk) hs
    fun j _ ↦ by rw [Ring.inverse_mul_cancel _ hu, blochBlockMapL_one]

/-- **A coset sum of `log det` of a family invertible at `0` has its one-loop integrand as sum
over the fibres**, with the inverse of `A(0)` as block inverse
(`hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset` for all the pairs `𝒪 ≠ ℤp`). -/
theorem hasPlaneWaveFibreSum_sum_log_det_of_isUnit (hρσ : e.IsComplexification ρ σ)
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V} (hA : ContDiffAt ℝ 2 A 0) {q : Site K}
    (hAk : ∀ᶠ x in 𝓝 0,
      ρ.IsKerIntertwining ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V))
    (hu : IsUnit (A 0)) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ j ∈ (planeWave q).nonzeroBlochPairs, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V)
        j))) q (blochFibreIntegrand σ e (Ring.inverse (A 0)) A q) :=
  (hasPlaneWaveFibreSum_sum_log_det_of_isUnit_of_subset hρσ hA hAk hu subset_rfl)
    |>.of_indicator_nonzeroBlochPairs

/-- **The symbol of a multiple of a coset sum of `log det` is the sum of the one-loop integrands
over the fibres off `ℤψ_q`** (Supplement `S-sec:symbols`, "Symbols"): under the hypotheses of
`hasPlaneWaveFibreSum_sum_log_det`, for `F = r Σ_{𝒪 ≠ ℤp} log det A(P_q B)_𝒪` near `0`,
`Π̂_F(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} r 𝓜_A(χ)`. -/
theorem planeWaveSymbol_eq_sum_of_eventually_eq_sum_log_det
    (hρσ : e.IsComplexification ρ σ) {A : (Fin 4 × Site K → E) → V →L[ℝ] V} {b : V →L[ℝ] V}
    (hA : ContDiffAt ℝ 2 A 0) {q : Site K}
    (hAk : ∀ᶠ x in 𝓝 0,
      ρ.IsKerIntertwining ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ (planeWave q) (b : V →ₗ[ℝ] V))
    (hb : ∀ j ∈ (planeWave q).nonzeroBlochPairs, ρ.blochBlockMapL (planeWave q) j (b * A 0) = 1)
    {r : ℝ} {F : (Fin 4 × Site K → E) → ℝ}
    (hF : F =ᶠ[𝓝 0] fun x ↦ r * ∑ j ∈ (planeWave q).nonzeroBlochPairs, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V)
        j))) :
    planeWaveSymbol F q = ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
      r • blochFibreIntegrand σ e b A q χ :=
  (((hasPlaneWaveFibreSum_sum_log_det hρσ hA hAk hbk hb).const_mul r).congr hF).planeWaveSymbol_eq

/-- **`K⁻⁴` times a sum over the characters off `ℤψ_q` is the mean over the momenta off
`ℤp + 2πℤ⁴`** (`sum_not_mem_zmultiples_planeWave_eq_torusMean`): for `g` on the characters and
`M` on the momenta with `M(p_{q'}) = g(ψ_{q'})` at every label `q' ∉ ℤq`. -/
theorem inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean (q : Site K)
    (g : AddChar (Site K) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    {M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : ∀ q' ∉ AddSubgroup.zmultiples q, M (torusMomentum q') = g (planeWave q')) :
    ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g χ =
      torusMean (momentumMultiples (torusMomentum q)) M K := by
  have hK : ((K : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne K))
  rw [sum_not_mem_zmultiples_planeWave_eq_torusMean q g M hM, ← Complex.coe_smul, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ hK, one_smul]

/-- **The symbol of a multiple of a coset sum of `log det` is the mean of the one-loop integrand
over the momenta of the torus** (Supplement `S-sec:symbols`, "Symbols", and the identity behind
`S-lem:infinite-volume`): under the hypotheses of
`planeWaveSymbol_eq_sum_of_eventually_eq_sum_log_det`, for every `𝓜` on the momenta with
`𝓜(p_{q'}) = r 𝓜_A(ψ_{q'})` at the labels `q' ∉ ℤq` (`blochFibreIntegrand`),
`Π̂_F(q) = torusMean (ℤp + 2πℤ⁴) 𝓜 K`. -/
theorem planeWaveSymbol_eq_torusMean_of_eventually_eq_sum_log_det
    (hρσ : e.IsComplexification ρ σ) {A : (Fin 4 × Site K → E) → V →L[ℝ] V} {b : V →L[ℝ] V}
    (hA : ContDiffAt ℝ 2 A 0) {q : Site K}
    (hAk : ∀ᶠ x in 𝓝 0,
      ρ.IsKerIntertwining ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ (planeWave q) (b : V →ₗ[ℝ] V))
    (hb : ∀ j ∈ (planeWave q).nonzeroBlochPairs, ρ.blochBlockMapL (planeWave q) j (b * A 0) = 1)
    {r : ℝ} {F : (Fin 4 × Site K → E) → ℝ}
    (hF : F =ᶠ[𝓝 0] fun x ↦ r * ∑ j ∈ (planeWave q).nonzeroBlochPairs, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (planeWaveAverage E q x) : V →ₗ[ℝ] V) j)))
    {M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : ∀ q' ∉ AddSubgroup.zmultiples q,
      M (torusMomentum q') = r • blochFibreIntegrand σ e b A q (planeWave q')) :
    planeWaveSymbol F q = torusMean (momentumMultiples (torusMomentum q)) M K := by
  rw [planeWaveSymbol_eq_sum_of_eventually_eq_sum_log_det hρσ hA hAk hbk hb hF,
    inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean q _ hM]

/-- **The sums over the fibres of a family with a symbol are the means of the symbol**: if `M` is
a symbol of `(q', q) ↦ g_a(q, ψ_{q'})` for a family `g` of functions on the characters of tori
`(ℤ/K_a)^4` along a filter `l` (`IsTorusSymbolAlong`), then eventually along `l`, at every label
`q ≠ 0`, `torusMean (ℤp + 2πℤ⁴) (M · p_q) K_a = K_a⁻⁴ Σ_{χ ∉ ℤψ_q} g_a(q, χ)`
(`inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean`).  For the family of all the tori
(`IsTorusSymbolOf`) this holds on the tori of large side. -/
theorem IsTorusSymbolAlong.eventually_torusMean_eq {α : Type*} {l : Filter α} {K : α → ℕ}
    [∀ a, NeZero (K a)] {S : Finset ℤ}
    {g : ∀ a, Site (K a) → AddChar (Site (K a)) ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsTorusSymbolAlong l K S (fun a q' q ↦ g a q (planeWave q')) M) :
    ∀ᶠ a in l, ∀ q : Site (K a), q ≠ 0 →
      torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) (K a) =
        ((K a : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g a q χ :=
  hM.eventually_apply_torusMomentum.mono fun _ hK q hq ↦
    (inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean q _ (M := (M · _))
      fun q' hq' ↦ hK q q' ⟨hq, hq'⟩).symm

/-- **A representative with a symbol gives the means of every family with the same sums**: if
`M` is a symbol of `(q', q) ↦ g_a(q, ψ_{q'})` along `l` (`IsTorusSymbolAlong`), and eventually
the sums over the fibres `χ ∉ ℤψ_q` of `g_a(q, ·)` and of `f_a(q, ·)` agree at the labels `q ≠ 0`
with the property `R a q`, then eventually, at these labels,
`torusMean (ℤp + 2πℤ⁴) (M · p_q) K_a = K_a⁻⁴ Σ_{χ ∉ ℤψ_q} f_a(q, χ)`
(`IsTorusSymbolAlong.eventually_torusMean_eq`).  Only the sums over the fibres of the one-loop
integrands of the coset sums are canonical (Supplement `S-sec:symbols`, "Symbols"), so the means
are read from a representative `g`, such as the source's, which has a symbol. -/
theorem IsTorusSymbolAlong.eventually_torusMean_eq_of_eventually_sum_eq {α : Type*}
    {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {S : Finset ℤ}
    {f g : ∀ a, Site (K a) → AddChar (Site (K a)) ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsTorusSymbolAlong l K S (fun a q' q ↦ g a q (planeWave q')) M)
    {R : ∀ a, Site (K a) → Prop}
    (hfg : ∀ᶠ a in l, ∀ q : Site (K a), q ≠ 0 → R a q →
      ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g a q χ =
        ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), f a q χ) :
    ∀ᶠ a in l, ∀ q : Site (K a), q ≠ 0 → R a q →
      torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) (K a) =
        ((K a : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), f a q χ := by
  filter_upwards [hM.eventually_torusMean_eq, hfg] with a ha hfga q hq hR
  rw [ha q hq, hfga q hq hR]

end CoreLean.WilsonLoop
