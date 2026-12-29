module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeContDiff
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeVertices
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.OneLoopSymbolContDiff

/-!
# The symbols of the factor of the Feynman gauge determinant are smooth off `2πℤ⁴`

Supplement `S-prop:bare-polarisation`, Steps 2 and 3, and `S-lem:naive-continuum`: the symbols of
the vertices of `D`, `Dᵀ` and `𝐇` are trigonometric polynomials (`VertexSymbols.IsContDiff`,
`Core/BareFeynmanGaugeContDiff.lean`), and the families of the factor `1 + S_D 𝒲` of the Feynman
gauge determinant are built from them by composites, sums and the inverses `(Dᵀ D)⁻¹` and `h_⊥⁻¹`,
whose symbols at `0` are the propagators `s(p')⁻¹`.  These are smooth off the zeros of
`s(p') = Σ_μ |e^{ip'_μ} - 1|²`, the lattice `2πℤ⁴` of the periods.  So all the symbols are smooth
off that lattice (`VertexSymbols.IsContDiffOff`), and the one-loop integrand of the factor is
smooth at the pairs `(p', p)` with `p', p' ± p ∉ 2πℤ⁴`.

## Main statements

* `weaklyContDiffAt_inv_Del0_smul`: the propagator `s(p)⁻¹ c` is smooth off `2πℤ⁴`.
* `isContDiffOff_bareGhostInverseSymbols`, `isContDiffOff_bareOneSubCosetRangeProjSymbols`,
  `isContDiffOff_bareCosetFeynmanInverseSymbols`, `isContDiffOff_bareSchurHessianSymbols`,
  `isContDiffOff_bareFeynmanGaugeFactorSymbols`: the symbols of `(Dᵀ D)⁻¹`, `Π = 1 - Π_D`,
  `h_⊥⁻¹`, `𝐇_S` and `1 + S_D 𝒲` are smooth off `2πℤ⁴`.
* `weaklyContDiffAt_uncurry_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`: the one-loop integrand of
  the factor, with the propagator `1`, is smooth at the pairs `(p', p)` with `p', p' ± p ∉ 2πℤ⁴`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3), `S-lem:naive-continuum`.
-/

@[expose] public section

open CoreLean.MomentumSymbols EuclideanSpace
open scoped ContDiff Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {n : WithTop ℕ∞}

/-- **`s(p) ≠ 0` off the lattice `2πℤ⁴`**, as a complex number (`Del0_ofLp_pos`): the form in
which the propagators `s(p)⁻¹` of the symbols are inverted. -/
theorem ofReal_Del0_ofLp_ne_zero {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∉ cubicLattice (Fin 4) π) : (Del0 p.ofLp : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Del0_ofLp_pos (momentumDist_pos_iff.2 hp)).ne'

/-- **The propagator `s(p)⁻¹ c` is smooth off the lattice `2πℤ⁴`**, where `s(p) > 0`
(`Del0_ofLp_pos`). -/
theorem weaklyContDiffAt_inv_Del0_smul {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (c : V →ₗ[ℂ] W) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∉ cubicLattice (Fin 4) π) :
    WeaklyContDiffAt ℂ n (fun p : EuclideanSpace ℝ (Fin 4) ↦ ((Del0 p.ofLp : ℂ))⁻¹ • c) p := by
  have hs : ContDiff ℝ n fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ) :=
    Complex.contDiff_ofReal.comp (contDiff_Del0.comp (PiLp.contDiff_ofLp (p := 2)))
  exact (hs.contDiffAt.inv (ofReal_Del0_ofLp_ne_zero hp)).weaklyContDiffAt_smul_const c

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The symbols of `(Dᵀ D)⁻¹` are smooth off `2πℤ⁴`**: the inverse of the smooth symbols of
the ghost family (`isContDiff_bareGhostSymbols`), with the propagator `s(p')⁻¹` at `0`. -/
theorem isContDiffOff_bareGhostInverseSymbols :
    (bareGhostInverseSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) := by
  rw [bareGhostInverseSymbols]
  exact ((isContDiff_bareGhostSymbols hG).isContDiffOff _).inverse fun _ ↦
    weaklyContDiffAt_inv_Del0_smul 1

/-- **The symbols of `Π = 1 - D (Dᵀ D)⁻¹ Dᵀ` are smooth off `2πℤ⁴`.** -/
theorem isContDiffOff_bareOneSubCosetRangeProjSymbols :
    (bareOneSubCosetRangeProjSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) := by
  rw [bareOneSubCosetRangeProjSymbols]
  exact (VertexSymbols.isContDiffOff_const fun _ _ ↦ weaklyContDiffAt_const 1).sub
    (((isContDiff_bareCovariantDerivativeSymbols hG).isContDiffOff _).comp
      ((isContDiffOff_bareGhostInverseSymbols hG).comp
        ((isContDiff_bareAdjointCovariantDerivativeSymbols hG).isContDiffOff _)))

/-- **The symbols of `h_⊥⁻¹` are smooth off `2πℤ⁴`**: the inverse of the symbols of the Feynman
operator of the cosets `Π 𝐇 Π + D Dᵀ`, with the propagator `s(p')⁻¹` at `0`. -/
theorem isContDiffOff_bareCosetFeynmanInverseSymbols :
    (bareCosetFeynmanInverseSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) := by
  have hR := isContDiffOff_bareOneSubCosetRangeProjSymbols (n := n) hG
  have hΔ : (bareCosetFeynmanOperatorSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) := by
    rw [bareCosetFeynmanOperatorSymbols]
    exact (((hR.comp (((isContDiff_bareLevelHessianSymbols hG).isContDiffOff _).comp hR)).add
      (((isContDiff_bareCovariantDerivativeSymbols hG).comp
        (isContDiff_bareAdjointCovariantDerivativeSymbols hG)).isContDiffOff _)).withSymbolZero
      fun p _ ↦ weaklyContDiff_Del0_smul_one.weaklyContDiffAt p)
  rw [bareCosetFeynmanInverseSymbols]
  exact hΔ.inverse fun _ ↦ weaklyContDiffAt_inv_Del0_smul 1

/-- **The symbols of the Schur Hessian `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇` are smooth off `2πℤ⁴`.** -/
theorem isContDiffOff_bareSchurHessianSymbols :
    (bareSchurHessianSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) := by
  have hH := (isContDiff_bareLevelHessianSymbols (n := n) hG).isContDiffOff (cubicLattice (Fin 4) π)
  have hR := isContDiffOff_bareOneSubCosetRangeProjSymbols (n := n) hG
  have hI : (bareSchurInternalLineSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) := by
    rw [bareSchurInternalLineSymbols]
    exact hR.comp ((isContDiffOff_bareCosetFeynmanInverseSymbols hG).comp (hR.comp hH))
  rw [bareSchurHessianSymbols]
  exact (hH.sub (hH.comp hI)).withSymbolZero fun _ _ ↦ weaklyContDiffAt_const 0

/-- **The symbols of the factor `1 + S_D 𝒲` are smooth off `2πℤ⁴`** (Supplement
`S-prop:bare-polarisation`, Step 2): those of `(Dᵀ D)⁻¹ (Dᵀ D)⁻¹ Dᵀ 𝐇_S D + 1`. -/
theorem isContDiffOff_bareFeynmanGaugeFactorSymbols :
    (bareFeynmanGaugeFactorSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) := by
  have hΓ := isContDiffOff_bareGhostInverseSymbols (n := n) hG
  rw [bareFeynmanGaugeFactorSymbols]
  exact (hΓ.comp (hΓ.comp (((isContDiff_bareAdjointCovariantDerivativeSymbols hG).isContDiffOff
    _).comp ((isContDiffOff_bareSchurHessianSymbols hG).comp
      ((isContDiff_bareCovariantDerivativeSymbols hG).isContDiffOff _))))).add
    (VertexSymbols.isContDiffOff_const fun _ _ ↦ weaklyContDiffAt_const 1)

/-- **The one-loop integrand of the factor is smooth off its singular points** (Supplement
`S-prop:bare-polarisation`, Steps 2 and 3): with the propagator `1`, the trace formula of the
symbols of `1 + S_D 𝒲` is weakly `C^n` at each `(p', p)` with `p', p' + p, p' - p ∉ 2πℤ⁴`. -/
theorem weaklyContDiffAt_uncurry_oneLoopSymbol_bareFeynmanGaugeFactorSymbols
    {p' p : EuclideanSpace ℝ (Fin 4)} (hp' : p' ∉ cubicLattice (Fin 4) π)
    (hp'p : p' + p ∉ cubicLattice (Fin 4) π) (hp'p' : p' - p ∉ cubicLattice (Fin 4) π) :
    WeaklyContDiffAt ℂ n (Function.uncurry (oneLoopSymbol (fun _ ↦ 1)
      (bareFeynmanGaugeFactorSymbols hG).s₁ (bareFeynmanGaugeFactorSymbols hG).s₁'
      (bareFeynmanGaugeFactorSymbols hG).s₂)) (p', p) :=
  (isContDiffOff_bareFeynmanGaugeFactorSymbols hG).weaklyContDiffAt_uncurry_oneLoopSymbol
    (fun _ _ ↦ weaklyContDiffAt_const 1) hp' hp'p hp'p'

end CoreLean.WilsonLoop
