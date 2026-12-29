module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeContDiff
public import CoreLean.WilsonLoop.Core.HessianDefectBracket
public import CoreLean.WilsonLoop.Core.VertexSymbolsSecondOrder

/-!
# The symbols of `𝐇 D` as a bracket with the current

Supplement `S-prop:bare-polarisation`, Step 2 ("`𝐇 D = 𝒩_U(J)` … `Ĵ₁(ξ) = O(|ξ|²)`"),
`S-eq:hessian-defect`, `S-eq:vertex-symbols`.  At a configuration with values in `G`,
`𝐇(U) D_U = ½ ⁅J(U), ·⁆ ∘ (D_U + 2 ι)` (`levelHessian_comp_covariantDerivative_eq_lieL2`): the
product of the bracket with the current `J(U)`, which vanishes at `U = 1`, and of the map
`D_U + 2 ι`, `ι λ (b) = λ(b_-)`.  Along `U = e^{ib}` the symbols of `𝐇 D` are therefore those of
the Leibniz rules for this product (`VertexSymbols.comp`), with the symbols of the bracket family
`b ↦ ½ ⁅J(e^{ib}), ·⁆` (`bareCurrentBracketSymbols`):

* at `b = 0` the symbol `0`, since `J(1) = 0`;
* at the plane wave `e_ν ψ_p ⊗ X` the bracket with the part of first order `J₁ = 𝐇₀ b` of the
  current, `½ Σ_μ 𝐇₀(p)_{μν} ⁅X, ·⁆` on the component `μ` (`bondBracketSymbol`), and at the
  conjugate plane wave the same at `-p`;
* the symbol `0` of second order, since the part of second order `J₂` of the current
  `J = D_U^* F(U)` vanishes on two fields along one direction `X`: the configurations `e^{i f X}`
  commute, so their plaquettes are `e^{i (d f) X}` and the curvature `F` is odd in `f`, with the
  part of first order `F₁ = (d f) X`; and the part of first order of `D_U^*` brackets with `f X`,
  which commutes with `F₁`.

The scalar symbol `𝐇₀(p)` of the Hessian at `U = 1` vanishes at `p = 0` with its derivative
(`hasFDerivAt_scalarStencilSymbol_hessShift_hessCoeff`), so the bracket family vanishes to the
second order at zero external momentum
(`vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols`),
and so does its composite with the smooth family `D + 2ι`
(`vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols_comp`).  This is the infrared
structure `Ĵ₁(ξ) = O(|ξ|²)` of Step 2.

## Main definitions

* `bondBracketSymbol hG c ν X`: on the functions on the cell of the bonds, the bracket with the
  current `Σ_μ c_{μν} X e_μ`.
* `bareCurrentBracketSymbols hG`: the symbols of the family `b ↦ ½ ⁅J(e^{ib}), ·⁆`.
* `bareCovariantEndSumSymbols hG`: the symbols of the family `b ↦ D_{e^{ib}} + 2 ι`.

## Main statements

* `hasFDerivAt_scalarStencilSymbol_hessShift_hessCoeff`: `𝐇₀(p) = O(|p|²)`, entrywise.
* `vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols`: the symbols of the bracket
  family vanish to the second order at zero external momentum, at every fibre.
* `vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols_comp`: so does its composite with
  the symbols of `D + 2ι`.

That these are the symbols of `𝐇 D` is
`bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols`, in
`Core/HessianDefectVertexFamily.lean`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:hessian-defect`, `S-eq:vertex-symbols`.
* Core `def:current`, `lem:current-expansion`(i).
-/

@[expose] public section

open Filter CoreLean.MomentumSymbols
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The scalar symbol of the Hessian at `U = 1` is of second order -/

/-- **The scalar symbol of the Hessian vanishes at `p = 0`**: `𝐇₀(0) = F'(0) F(0) = 0`, the symbol
`F(p)_{(μ,ν), i} = f_μ(p) δ_{iν} - f_ν(p) δ_{iμ}` of the differential vanishing there. -/
theorem scalarStencilSymbol_hessShift_hessCoeff_zero :
    scalarStencilSymbol hessShift hessCoeff (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by
  rw [scalarStencilSymbol_hessShift_hessCoeff]
  ext μ ν
  simp only [Matrix.mul_apply, scalarStencilSymbol_unitShift_d1Coeff, WithLp.ofLp_zero,
    Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_mul,
    Finset.sum_const_zero, Matrix.zero_apply]

/-- **The scalar symbol of the Hessian is of second order at `p = 0`** (Supplement
`S-prop:bare-polarisation`, Step 2: "`J₁ = 𝐇₀ b` has the symbol `O(|ξ|²)`"): each entry of
`𝐇₀(p) = F'(p) F(p)` is a sum of products of two trigonometric polynomials vanishing at `p = 0`,
so it has the derivative `0` there. -/
theorem hasFDerivAt_scalarStencilSymbol_hessShift_hessCoeff (μ ν : Fin 4) :
    HasFDerivAt (fun p ↦ scalarStencilSymbol hessShift hessCoeff p μ ν)
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) 0 := by
  have hd₁ (b : Fin 4 × Fin 4) : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 4) ↦
      scalarStencilSymbol (unitShift (-1)) ds2Coeff p μ b := by
    simp only [scalarStencilSymbol_apply]
    fun_prop
  have hd₂ (b : Fin 4 × Fin 4) : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 4) ↦
      scalarStencilSymbol (unitShift 1) d1Coeff p b ν := by
    simp only [scalarStencilSymbol_apply]
    fun_prop
  simp only [scalarStencilSymbol_hessShift_hessCoeff, Matrix.mul_apply]
  have h₀ (b : Fin 4 × Fin 4) :
      scalarStencilSymbol (unitShift 1) d1Coeff (0 : EuclideanSpace ℝ (Fin 4)) b ν = 0 := by
    rw [scalarStencilSymbol_unitShift_d1Coeff]
    simp
  have h₀' (b : Fin 4 × Fin 4) :
      scalarStencilSymbol (unitShift (-1)) ds2Coeff (0 : EuclideanSpace ℝ (Fin 4)) μ b = 0 := by
    rw [scalarStencilSymbol_unitShift_ds2Coeff]
    simp
  simpa only [h₀, h₀', zero_smul, add_zero, Finset.sum_const_zero] using
    HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
      ((hd₁ b).differentiableAt (x := 0)).hasFDerivAt.fun_mul (hd₂ b).differentiableAt.hasFDerivAt

/-! ### The bracket with a current along one direction -/

/-- **The bracket with a current along one direction on the cell of the bonds**: for a matrix
`c` of coefficients, the direction `ν` and `X ∈ 𝔤`, the map `Y ↦ (μ ↦ c_{μν} ⁅X, Y_μ⁆)` of the
functions on the cell `Fin 4 × Unit`, the bracket with the current `Σ_μ c_{μν} X e_μ`
(`extendAd`).  With `c = 𝐇₀(p)` it is the symbol of the bracket with the current `𝐇₀ b` of the
plane wave `b = e_ν ψ_p ⊗ X`. -/
def bondBracketSymbol (c : Matrix (Fin 4) (Fin 4) ℂ) (ν : Fin 4) (X : LieSpace hG) :
    Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG) :=
  ∑ μ, c μ ν • (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
    extendAd hG X ∘ₗ LinearMap.proj (μ, ()))

@[simp]
theorem bondBracketSymbol_zero (ν : Fin 4) (X : LieSpace hG) : bondBracketSymbol hG 0 ν X = 0 := by
  simp [bondBracketSymbol]

/-- The bracket with a current along one direction is linear in the matrix of coefficients. -/
theorem bondBracketSymbol_smul (a : ℂ) (c : Matrix (Fin 4) (Fin 4) ℂ) (ν : Fin 4)
    (X : LieSpace hG) : bondBracketSymbol hG (a • c) ν X = a • bondBracketSymbol hG c ν X := by
  simp only [bondBracketSymbol, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- **The bracket with a current whose coefficients have the derivative `0` has the derivative
`0`**: `bondBracketSymbol` is linear in the coefficients. -/
theorem weaklyHasZeroFDerivAt_bondBracketSymbol {c : EuclideanSpace ℝ (Fin 4) →
    Matrix (Fin 4) (Fin 4) ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hc : ∀ μ ν, HasFDerivAt (fun p ↦ c p μ ν) (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) x)
    (ν : Fin 4) (X : LieSpace hG) :
    WeaklyHasZeroFDerivAt ℂ (fun p ↦ bondBracketSymbol hG (c p) ν X) x :=
  WeaklyHasZeroFDerivAt.sum fun μ _ ↦
    (weaklyHasZeroFDerivAt_iff_hasFDerivAt.2 (hc μ ν)).smul_const _

/-! ### The symbols of the bracket with the current and of `D + 2ι` -/

/-- **The symbols of the bracket family `b ↦ ½ ⁅J(e^{ib}), ·⁆`** (Supplement
`S-prop:bare-polarisation`, Step 2; Core `lem:current-expansion`(i)), on the `1`-forms: the
symbol `0` at `b = 0` (`J(1) = 0`); at the plane waves of momentum `p` the bracket with half the
part of first order `J₁ = 𝐇₀ b` of the current, `½ bondBracketSymbol (𝐇₀(p))`, and at the
conjugate plane waves the same at `-p`, independently of the fibre; and the symbol `0` of second
order, the part of second order of the current vanishing on two fields along one direction. -/
@[simps -fullyApplied]
def bareCurrentBracketSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) where
  f₀ := 0
  s₁ _ p ν X := (2 : ℂ)⁻¹ • bondBracketSymbol hG (scalarStencilSymbol hessShift hessCoeff p) ν X
  s₁' _ p μ X := (2 : ℂ)⁻¹ • bondBracketSymbol hG (scalarStencilSymbol hessShift hessCoeff (-p)) μ X
  s₂ := 0

/-- **The symbols of the bracket family vanish to the second order at zero external momentum**,
at every fibre `p'`: the scalar symbol `𝐇₀(±p)` of the Hessian vanishes at `p = 0` with its
derivative (`hasFDerivAt_scalarStencilSymbol_hessShift_hessCoeff`). -/
theorem vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols
    (p' : EuclideanSpace ℝ (Fin 4)) :
    (bareCurrentBracketSymbols hG).VanishesToSecondOrderAtZeroMomentum p' := by
  have hm := hasFDerivAt_scalarStencilSymbol_hessShift_hessCoeff
  have hm' (μ ν : Fin 4) : HasFDerivAt (fun p ↦ scalarStencilSymbol hessShift hessCoeff (-p) μ ν)
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) 0 := by
    have h₀ : HasFDerivAt (fun p ↦ scalarStencilSymbol hessShift hessCoeff p μ ν)
        (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) (-0) := by
      rw [neg_zero]
      exact hm μ ν
    simpa [Function.comp_def] using h₀.comp (0 : EuclideanSpace ℝ (Fin 4)) (hasFDerivAt_id _).neg
  refine ⟨⟨rfl, fun ν X ↦ ?_, fun μ X ↦ ?_, fun _ _ _ ↦ rfl⟩, fun ν X ↦ ?_, fun μ X ↦ ?_,
    fun _ _ _ ↦ weaklyHasZeroFDerivAt_const 0⟩
  · simp [scalarStencilSymbol_hessShift_hessCoeff_zero]
  · simp [scalarStencilSymbol_hessShift_hessCoeff_zero]
  · exact (weaklyHasZeroFDerivAt_bondBracketSymbol hG hm ν X).const_smul _
  · exact (weaklyHasZeroFDerivAt_bondBracketSymbol hG hm' μ X).const_smul _

/-- **The symbols of `b ↦ D_{e^{ib}} + 2 ι`** (`covariantEndSum`), from the `0`-forms to the
`1`-forms: those of the covariant derivative (`bareCovariantDerivativeSymbols`) plus the constant
`2 ι`, whose symbol is `2` times the map `u ↦ (μ ↦ u)` reading a `0`-form at the base point of
each bond. -/
def bareCovariantEndSumSymbols :
    VertexSymbols (LieSpace hG) Unit (G.lieCSubmodule hG) (Fin 4 × Unit) (G.lieCSubmodule hG) :=
  bareCovariantDerivativeSymbols hG + VertexSymbols.const fun _ ↦
    (2 : ℂ) • LinearMap.funLeft ℂ (G.lieCSubmodule hG) (Prod.snd : Fin 4 × Unit → Unit)

/-- **The symbols of `D + 2ι` are smooth.** -/
theorem isContDiff_bareCovariantEndSumSymbols {n : WithTop ℕ∞} :
    (bareCovariantEndSumSymbols hG).IsContDiff n :=
  (isContDiff_bareCovariantDerivativeSymbols hG).add
    (VertexSymbols.isContDiff_const (weaklyContDiff_const _))

/-- **The composite of the bracket family with `D + 2ι` vanishes to the second order at zero
external momentum** at every fibre (`VertexSymbols.VanishesToSecondOrderAtZeroMomentum.comp_right`):
the bracket family vanishes at `b = 0` and to the second order at zero external momentum, at every
fibre (`vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols`), and `D + 2ι` is
smooth. -/
theorem vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols_comp
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareCurrentBracketSymbols hG).comp
      (bareCovariantEndSumSymbols hG)).VanishesToSecondOrderAtZeroMomentum p' :=
  (vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols hG p').comp_right rfl
    (fun ν X ↦ (vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols hG
      p').weaklyHasZeroFDerivAt_s₁ ν X)
    (fun μ X ↦ (vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols hG
      p').weaklyHasZeroFDerivAt_s₁' μ X)
    ((isContDiff_bareCovariantEndSumSymbols hG).isContDiffOff ∅) (Set.notMem_empty p')

end CoreLean.WilsonLoop
