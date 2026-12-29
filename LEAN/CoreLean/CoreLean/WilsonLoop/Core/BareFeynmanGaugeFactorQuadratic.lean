module

public import CoreLean.WilsonLoop.Core.BareSymbolsWard
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.QuadraticInfraredSplittingTaylor

/-!
# The quadratic part of the factor family at zero external momentum is a total derivative

Supplement `S-prop:bare-polarisation`, Step 3: "`θ₁(ℓ, 0)[β, j] = Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)`
for `2π`-periodic `Φ_ν` assembled from `s⁻²`, `s⁻³`, the symbols of `∂`, `∂ᵀ` and their first
derivatives.  Indeed, `θ₁[β, j]` is linear in `β` through one of `D_{U_β}`, `D_{U_β}ᵀ`,
`(D_{U_β}ᵀ D_{U_β})⁻¹`; … the conjugation by `g` and the insertion of `j` … enter through
commutators with the coordinates `x_μ`, and `[x_μ, P]` has the symbol `i ∂_{ℓ_μ} P` … Summing the
contributions (Leibniz) gives the total derivative … `|Φ_ν| ≤ C a⁻³`".

Here `θ₁[b, j] = (Dᵀ D)⁻² Dᵀ ½⁅j, (D + 2ι) ·⁆` is the factor family to first order in the current
`j` (`S-eq:hessian-defect`), and `j = 𝐇₀ B` has the symbol `k(ξ) = O(|ξ|²)` at the plane wave of
momentum `ξ`.  For a matrix `k` and a direction `X₀`, the family

`b ↦ (D_bᵀ D_b)⁻² D_bᵀ ∘ ½ Σ_ρ k_{ρμ} e_ρ ⁅X₀, ·⁆ π_ρ ∘ (D_b + 2ι)`

has the symbols `bareQuadraticVertexSymbols hG k μ X₀`: the composite of `(Dᵀ D)⁻² Dᵀ`
(`bareGhostInverseSqAdjointSymbols`), of the constant family of the bracket and of `D + 2ι`.
They satisfy the Ward identity in the direction `X₀`
(`eventually_hasWardIdentityAt_bareQuadraticVertexSymbols`), the bracket with `X₀` commuting
with itself, so their vertex at the constant field along `X₀` is the derivative in the loop
momentum of their symbol at `b = 0`, which is the scalar

`Φ(k, μ)(ℓ) = s(ℓ)⁻² · ½ Σ_ρ conj(e^{iℓ_ρ} - 1) (e^{iℓ_ρ} + 1) k_{ρμ}`

times `⁅X₀, ·⁆` (`bareQuadraticVertexSymbols_f₀`).  The scalar is `2π`-periodic and
`|Φ(k, μ)(ℓ)| ≤ π⁴ Σ_ρ |k_{ρμ}| |ℓ|⁻³` on the Brillouin zone.  So the tadpole of these vertices
(`bareQuadraticTadpole`) is a sum of total derivatives of periodic potentials of degree `-3`
(`nonempty_quadraticInfraredDivergence_bareQuadraticTadpole`), the form of Step 3.

## Main definitions

* `bareGhostInverseSqAdjointSymbols`: the symbols of `(Dᵀ D)⁻² Dᵀ`.
* `bareQuadraticVertexSymbols hG k μ X₀`: the symbols of the factor family with the current
  replaced by the constant bracket of the matrix `k`.
* `quadraticInfraredScalar k μ`: the scalar potential `Φ(k, μ)`.
* `bareQuadraticTadpole hG k`: the tadpole of the vertices at the constant fields.

## Main statements

* `bareFeynmanGaugeFactorSymbols_eq_comp`: the factor family is `(Dᵀ D)⁻² Dᵀ ∘ 𝐇_S D + 1`.
* `bareQuadraticVertexSymbols_f₀`: the symbol at `b = 0` is `Φ(k, μ) ⁅X₀, ·⁆`.
* `hasLineDerivAt_trace_bareQuadraticVertexSymbols_f₀`: the vertex at the constant field is the
  derivative of the potential, under the trace.
* `bareQuadraticTadpole_smul`: the tadpole is linear in the matrix of the bracket.
* `nonempty_quadraticInfraredDivergence_bareQuadraticTadpole`: the tadpole is a sum of total
  derivatives of periodic potentials of degree `-3`.

## References

* Supplement `S-prop:bare-polarisation`, Step 3; `S-eq:hessian-defect`.
-/

@[expose] public section

open Filter Module CoreLean.MomentumSymbols EuclideanSpace
open scoped Real Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The symbols of `(Dᵀ D)⁻² Dᵀ` -/

/-- **The symbols of `b ↦ (D_bᵀ D_b)⁻² D_bᵀ`** (Supplement `S-prop:bare-polarisation`, Step 3: the
factor `S_D = (Dᵀ D)⁻²` after `Dᵀ`), the part of the factor family on the left of the Hessian:
the composite of two inverses of the ghost family and of the adjoint of the covariant
derivative. -/
def bareGhostInverseSqAdjointSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG) :=
  (bareGhostInverseSymbols hG).comp ((bareGhostInverseSymbols hG).comp
    (bareAdjointCovariantDerivativeSymbols hG))

/-- **The factor family is `(Dᵀ D)⁻² Dᵀ ∘ 𝐇_S D + 1`** (Supplement `S-prop:bare-polarisation`,
Step 2: `1 + S_D 𝒲`, `S_D 𝒲 = (Dᵀ D)⁻² Dᵀ 𝐇_S D`): the symbols of the factor family
(`bareFeynmanGaugeFactorSymbols`), reassociated (`VertexSymbols.comp_assoc`) as the composite of
`bareGhostInverseSqAdjointSymbols` with the symbols of `𝐇_S D`, the part which vanishes to the
second order at zero external momentum. -/
theorem bareFeynmanGaugeFactorSymbols_eq_comp :
    bareFeynmanGaugeFactorSymbols hG = (bareGhostInverseSqAdjointSymbols hG).comp
      ((bareSchurHessianSymbols hG).comp (bareCovariantDerivativeSymbols hG)) + .const 1 := by
  rw [bareFeynmanGaugeFactorSymbols, bareGhostInverseSqAdjointSymbols, VertexSymbols.comp_assoc,
    VertexSymbols.comp_assoc]

/-- The symbols of `(Dᵀ D)⁻² Dᵀ` are smooth off `2πℤ⁴`. -/
theorem isContDiffOff_bareGhostInverseSqAdjointSymbols {n : WithTop ℕ∞} :
    (bareGhostInverseSqAdjointSymbols hG).IsContDiffOff n (cubicLattice (Fin 4) π) :=
  (isContDiffOff_bareGhostInverseSymbols hG).comp ((isContDiffOff_bareGhostInverseSymbols hG).comp
    ((isContDiff_bareAdjointCovariantDerivativeSymbols hG).isContDiffOff _))

/-- **The Ward identity of `(Dᵀ D)⁻² Dᵀ` near zero external momentum**, at a fibre off `2πℤ⁴`
(Supplement `S-prop:bare-polarisation`, Step 3), by the calculus of the identity. -/
theorem eventually_hasWardIdentityAt_bareGhostInverseSqAdjointSymbols (X : LieSpace hG)
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
      (bareGhostInverseSqAdjointSymbols hG).HasWardIdentityAt X (cellAd hG (Fin 4 × Unit) X)
        (cellAd hG Unit X) p' p := by
  filter_upwards [eventually_hasWardIdentityAt_bareGhostInverseSymbols hG X hp] with p h
  exact h.comp (h.comp (hasWardIdentityAt_bareAdjointCovariantDerivativeSymbols hG X p' p))

/-! ### The factor family at a constant bracket -/

/-- The bracket of a matrix along `X` commutes with the bracket with `X` on the bonds. -/
theorem bondBracketSymbol_comp_cellAd (k : Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4)
    (X : LieSpace hG) :
    bondBracketSymbol hG k μ X ∘ₗ cellAd hG (Fin 4 × Unit) X =
      cellAd hG (Fin 4 × Unit) X ∘ₗ bondBracketSymbol hG k μ X := by
  refine LinearMap.ext fun w ↦ funext fun ⟨ρ, ⟨⟩⟩ ↦ ?_
  simp [bondBracketSymbol, Pi.single_apply]

/-- **The symbols of the factor family with the current replaced by a constant bracket**
(Supplement `S-prop:bare-polarisation`, Step 3: `θ₁[b, j]`, the factor family to first order in
the current `j`, at `j` of symbol `k`): those of

`b ↦ (D_bᵀ D_b)⁻² D_bᵀ ∘ ½ Σ_ρ k_{ρμ} e_ρ ⁅X₀, ·⁆ π_ρ ∘ (D_b + 2ι)`,

the composite of `bareGhostInverseSqAdjointSymbols`, of the constant family of the bracket
`½ bondBracketSymbol hG k μ X₀` and of `bareCovariantEndSumSymbols`. -/
def bareQuadraticVertexSymbols (k : Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) (X₀ : LieSpace hG) :
    VertexSymbols (LieSpace hG) Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG) :=
  (bareGhostInverseSqAdjointSymbols hG).comp
    ((VertexSymbols.const fun _ ↦ (2 : ℂ)⁻¹ • bondBracketSymbol hG k μ X₀).comp
      (bareCovariantEndSumSymbols hG))

variable (k : Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) (X₀ : LieSpace hG)

/-- The vertices at the plane waves of the factor family at a constant bracket are linear in the
matrix of the bracket. -/
theorem bareQuadraticVertexSymbols_smul_s₁ (c : ℂ) (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4)
    (X : LieSpace hG) :
    (bareQuadraticVertexSymbols hG (c • k) μ X₀).s₁ p' p ν X =
      c • (bareQuadraticVertexSymbols hG k μ X₀).s₁ p' p ν X := by
  simp only [bareQuadraticVertexSymbols, VertexSymbols.comp_s₁, VertexSymbols.comp_f₀,
    VertexSymbols.const_f₀, VertexSymbols.const_s₁, bondBracketSymbol_smul, Pi.zero_apply,
    LinearMap.zero_comp, zero_add, smul_comm (2 : ℂ)⁻¹ c, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_add]

/-- The vertices at the conjugate plane waves of the factor family at a constant bracket are
linear in the matrix of the bracket. -/
theorem bareQuadraticVertexSymbols_smul_s₁' (c : ℂ) (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) (X : LieSpace hG) :
    (bareQuadraticVertexSymbols hG (c • k) μ X₀).s₁' p' p ν X =
      c • (bareQuadraticVertexSymbols hG k μ X₀).s₁' p' p ν X := by
  simp only [bareQuadraticVertexSymbols, VertexSymbols.comp_s₁', VertexSymbols.comp_f₀,
    VertexSymbols.const_f₀, VertexSymbols.const_s₁', bondBracketSymbol_smul, Pi.zero_apply,
    LinearMap.zero_comp, zero_add, smul_comm (2 : ℂ)⁻¹ c, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_add]

/-- The symbols of the factor family at a constant bracket are smooth off `2πℤ⁴`. -/
theorem isContDiffOff_bareQuadraticVertexSymbols {n : WithTop ℕ∞} :
    (bareQuadraticVertexSymbols hG k μ X₀).IsContDiffOff n (cubicLattice (Fin 4) π) :=
  (isContDiffOff_bareGhostInverseSqAdjointSymbols hG).comp
    ((VertexSymbols.isContDiffOff_const fun _ _ ↦ weaklyContDiffAt_const _).comp
      ((isContDiff_bareCovariantEndSumSymbols hG).isContDiffOff _))

/-- **The Ward identity of the factor family at a constant bracket along `X₀`, in the direction
`X₀`**, near zero external momentum at a fibre off `2πℤ⁴`: the bracket with `X₀` commutes with
itself (`bondBracketSymbol_comp_cellAd`). -/
theorem eventually_hasWardIdentityAt_bareQuadraticVertexSymbols
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
      (bareQuadraticVertexSymbols hG k μ X₀).HasWardIdentityAt X₀ (cellAd hG Unit X₀)
        (cellAd hG Unit X₀) p' p := by
  have hc : ((2 : ℂ)⁻¹ • bondBracketSymbol hG k μ X₀) ∘ₗ cellAd hG (Fin 4 × Unit) X₀ =
      cellAd hG (Fin 4 × Unit) X₀ ∘ₗ ((2 : ℂ)⁻¹ • bondBracketSymbol hG k μ X₀) := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, bondBracketSymbol_comp_cellAd]
  filter_upwards [eventually_hasWardIdentityAt_bareGhostInverseSqAdjointSymbols hG X₀ hp]
    with p h
  exact h.comp ((VertexSymbols.HasWardIdentityAt.const hc hc).comp
    (hasWardIdentityAt_bareCovariantEndSumSymbols hG X₀ p' p))

/-! ### The scalar potential -/

/-- **The scalar potential of Step 3** (Supplement `S-prop:bare-polarisation`, Step 3: "`Φ_ν`
assembled from `s⁻²` … the symbols of `∂`, `∂ᵀ`"):

`Φ(k, μ)(ℓ) = s(ℓ)⁻² · ½ Σ_ρ conj(e^{iℓ_ρ} - 1) (e^{iℓ_ρ} + 1) k_{ρμ}`,

the symbol at `b = 0` of `(Dᵀ D)⁻² Dᵀ ∘ ½ Σ_ρ k_{ρμ} e_ρ π_ρ ∘ (D + 2ι)`. -/
def quadraticInfraredScalar (ℓ : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((Del0 ℓ.ofLp : ℂ)⁻¹ * (Del0 ℓ.ofLp : ℂ)⁻¹) * ((2 : ℂ)⁻¹ * ∑ ρ,
    star (Complex.exp (Complex.I * ℓ ρ) - 1) * (Complex.exp (Complex.I * ℓ ρ) + 1) * k ρ μ)

/-- **The symbol at `b = 0` of the factor family at a constant bracket** is the scalar potential
times the bracket: `Φ(k, μ)(ℓ) ⁅X₀, ·⁆`. -/
theorem bareQuadraticVertexSymbols_f₀ (ℓ : EuclideanSpace ℝ (Fin 4)) :
    (bareQuadraticVertexSymbols hG k μ X₀).f₀ ℓ =
      quadraticInfraredScalar k μ ℓ • cellAd hG Unit X₀ := by
  refine LinearMap.ext fun v ↦ funext fun ⟨⟩ ↦ ?_
  simp only [bareQuadraticVertexSymbols, bareGhostInverseSqAdjointSymbols,
    bareCovariantEndSumSymbols, VertexSymbols.comp_f₀, VertexSymbols.const_f₀,
    VertexSymbols.add_f₀, bareGhostInverseSymbols_f₀, bareAdjointCovariantDerivativeSymbols_f₀,
    bareCovariantDerivativeSymbols_f₀, Pi.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, one_apply_eq_self, Pi.smul_apply, backwardDifferenceSymbol_apply,
    bondBracketSymbol, LinearMap.sum_apply, Finset.sum_apply, LinearMap.single_apply,
    LinearMap.proj_apply, forwardDifferenceSymbol_apply, LinearMap.funLeft_apply, cellAd_apply,
    quadraticInfraredScalar]
  have hin (x : Fin 4) : ∑ y, k y μ • Pi.single (M := fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG)
      (y, ()) (extendAd hG X₀ ((Complex.exp (Complex.I * ℓ y) - 1) • v () + (2 : ℂ) • v ()))
        (x, ()) = (k x μ * (Complex.exp (Complex.I * ℓ x) + 1)) • extendAd hG X₀ (v ()) := by
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp only [Pi.single_eq_same, ← add_smul, map_smul, smul_smul]
    congr 1
    ring
  simp only [hin, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **The scalar potential is `2π`-periodic** in each coordinate (Supplement
`S-prop:bare-polarisation`, Step 3: "`2π`-periodic `Φ_ν`"). -/
theorem quadraticInfraredScalar_add (ℓ : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    quadraticInfraredScalar k μ (ℓ + (2 * π) • EuclideanSpace.single i 1) =
      quadraticInfraredScalar k μ ℓ := by
  have hmem : (2 * π) • EuclideanSpace.single i (1 : ℝ) ∈ cubicLattice (Fin 4) π :=
    mem_cubicLattice.2 fun j ↦ by
      by_cases h : j = i
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [h]⟩
  have hexp (ρ : Fin 4) :
      Complex.exp (Complex.I * ((ℓ + (2 * π) • EuclideanSpace.single i (1 : ℝ)) ρ : ℝ)) =
        Complex.exp (Complex.I * ℓ ρ) := by
    by_cases h : ρ = i
    · simp [h, add_mul, Complex.exp_add, mul_comm Complex.I]
    · simp [h]
  simp only [quadraticInfraredScalar, hexp, Del0_ofLp_add_of_mem_cubicLattice ℓ hmem]

/-- **The scalar potential is singular of degree `3`** on the Brillouin zone (Supplement
`S-prop:bare-polarisation`, Step 3: "`|Φ_ν| ≤ C a⁻³`"): `|Φ(k, μ)(ℓ)| ≤ π⁴ Σ_ρ |k_{ρμ}| |ℓ|⁻³`,
from `s(ℓ) ≥ |ℓ|²/π²` and `|e^{iℓ_ρ} - 1| ≤ |ℓ|`. -/
theorem norm_quadraticInfraredScalar_le {ℓ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : ℓ ∈ EuclideanSpace.cube (Fin 4) π) (h0 : ℓ ≠ 0) :
    ‖quadraticInfraredScalar k μ ℓ‖ ≤ π ^ 4 * (∑ ρ, ‖k ρ μ‖) * (‖ℓ‖ ^ 3)⁻¹ := by
  have hn : 0 < ‖ℓ‖ := norm_pos_iff.2 h0
  have hs : ‖ℓ‖ ^ 2 / π ^ 2 ≤ Del0 ℓ.ofLp :=
    norm_sq_div_pi_sq_le_Del0_ofLp fun i ↦ (hℓ i).trans (by nlinarith [Real.pi_pos])
  have hs0 : 0 < Del0 ℓ.ofLp := lt_of_lt_of_le (by positivity) hs
  have hinv : (Del0 ℓ.ofLp)⁻¹ ≤ π ^ 2 / ‖ℓ‖ ^ 2 := by
    rw [inv_le_comm₀ hs0 (by positivity), inv_div]
    exact hs
  have hsum : ‖∑ ρ, star (Complex.exp (Complex.I * ℓ ρ) - 1) *
      (Complex.exp (Complex.I * ℓ ρ) + 1) * k ρ μ‖ ≤ ∑ ρ, ‖ℓ‖ * 2 * ‖k ρ μ‖ := by
    refine norm_sum_le_of_le _ fun ρ _ ↦ ?_
    rw [norm_mul, norm_mul, norm_star]
    gcongr
    · exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (PiLp.norm_apply_le ℓ ρ)
    · refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_exp_I_mul_ofReal, norm_one]
      norm_num
  calc ‖quadraticInfraredScalar k μ ℓ‖
      = (Del0 ℓ.ofLp)⁻¹ * (Del0 ℓ.ofLp)⁻¹ * (2⁻¹ * ‖∑ ρ, star (Complex.exp (Complex.I * ℓ ρ) - 1) *
          (Complex.exp (Complex.I * ℓ ρ) + 1) * k ρ μ‖) := by
        simp [quadraticInfraredScalar, abs_of_pos hs0]
    _ ≤ π ^ 2 / ‖ℓ‖ ^ 2 * (π ^ 2 / ‖ℓ‖ ^ 2) * (2⁻¹ * ∑ ρ, ‖ℓ‖ * 2 * ‖k ρ μ‖) := by gcongr
    _ = π ^ 4 * (∑ ρ, ‖k ρ μ‖) * (‖ℓ‖ ^ 3)⁻¹ := by
        simp only [mul_assoc, ← Finset.mul_sum]
        field_simp

/-! ### The tadpole of the vertices at the constant fields -/

/-- **The vertex of the factor family at a constant bracket, at the constant field along `X₀`, is
the derivative of the scalar potential in the loop momentum**, under the trace (Supplement
`S-prop:bare-polarisation`, Step 3: "`[x_μ, P]` has the symbol `i ∂_{ℓ_μ} P` … Summing the
contributions (Leibniz) gives the total derivative"): at a fibre off `2πℤ⁴`,

`∂_i (Φ(k, μ) tr(⁅X₀, ·⁆²))(ℓ) = i tr s₁(ℓ, 0)_{i X₀}`,

by the Ward identity of the family (`eventually_hasWardIdentityAt_bareQuadraticVertexSymbols`,
`VertexSymbols.IsContDiffOff.hasLineDerivAt_f₀_comp_single`). -/
theorem hasLineDerivAt_quadraticInfraredScalar_mul_trace {ℓ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : ℓ ∉ cubicLattice (Fin 4) π) (i : Fin 4) :
    HasLineDerivAt ℝ (fun q ↦ quadraticInfraredScalar k μ q *
        LinearMap.trace ℂ (Unit → G.lieCSubmodule hG) (cellAd hG Unit X₀ ∘ₗ cellAd hG Unit X₀))
      (Complex.I * LinearMap.trace ℂ (Unit → G.lieCSubmodule hG)
        ((bareQuadraticVertexSymbols hG k μ X₀).s₁ ℓ 0 i X₀)) ℓ (EuclideanSpace.single i 1) := by
  have h := (isContDiffOff_bareQuadraticVertexSymbols hG k μ X₀
    (n := 0)).hasLineDerivAt_f₀_comp_single hℓ
    (eventually_hasWardIdentityAt_bareQuadraticVertexSymbols hG k μ X₀ hℓ) i
    (LinearMap.trace ℂ (Unit → G.lieCSubmodule hG))
  simpa only [bareQuadraticVertexSymbols_f₀, LinearMap.smul_comp, map_smul, smul_eq_mul] using h

/-- **The tadpole of the vertices at the constant fields of the factor family at a constant
bracket** (Supplement `S-prop:bare-polarisation`, Step 3: `θ₁(ℓ, 0)[β, j]`, contracted with the
second field): the matrix

`T(k)(ℓ)_{μν} = (dim 𝔤)⁻¹ Σ_a tr(s₁'[k, ν, X_a](ℓ, 0)_{μ X_a} + s₁[k, μ, X_a](ℓ, 0)_{ν X_a})`,

`s₁[k, μ, X]`, `s₁'[k, μ, X]` the vertices of `bareQuadraticVertexSymbols hG k μ X` and `a`
running over the orthonormal basis of `𝔤`.  Written out with the Leibniz rule, the trace is that
of

`A₁'(ℓ, 0)_{μX} B_{νX} d(ℓ) + A₁(ℓ, 0)_{νX} B_{μX} d(ℓ) + A₀(ℓ) B_{μX} d₁(ℓ, 0)_{νX}
  + A₀(ℓ) B_{νX} d₁'(ℓ, 0)_{μX}`,

with `A = (Dᵀ D)⁻² Dᵀ`, `d = D + 2ι` and `B_{μX} = ½ Σ_ρ k_{ρμ} e_ρ ⁅X, ·⁆ π_ρ`: the terms of
second order of `A(b) ∘ ½⁅J(b), ·⁆ ∘ d(b)` in which one field is in the current `J₁ = 𝐇₀ b`, of
symbol `k`, and the other in `A` or in `d` at zero external momentum. -/
def bareQuadraticTadpole (ℓ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν ↦ (finrank ℝ (LieSpace hG) : ℂ)⁻¹ * ∑ a,
    LinearMap.trace ℂ (Unit → G.lieCSubmodule hG)
      ((bareQuadraticVertexSymbols hG k ν (stdOrthonormalBasis ℝ (LieSpace hG) a)).s₁' ℓ 0 μ
          (stdOrthonormalBasis ℝ (LieSpace hG) a) +
        (bareQuadraticVertexSymbols hG k μ (stdOrthonormalBasis ℝ (LieSpace hG) a)).s₁ ℓ 0 ν
          (stdOrthonormalBasis ℝ (LieSpace hG) a))

/-- The tadpole of the vertices at the constant fields is linear in the matrix of the bracket. -/
theorem bareQuadraticTadpole_smul (c : ℂ) (ℓ : EuclideanSpace ℝ (Fin 4)) :
    bareQuadraticTadpole hG (c • k) ℓ = c • bareQuadraticTadpole hG k ℓ := by
  ext μ ν
  simp only [bareQuadraticTadpole, Matrix.of_apply, Matrix.smul_apply,
    bareQuadraticVertexSymbols_smul_s₁, bareQuadraticVertexSymbols_smul_s₁', ← smul_add, map_smul,
    smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The entries of `Σ_i Σ_μ f(μ, i) (E_{μi} + E_{iμ})`. -/
private theorem sum_sum_smul_single_add_single_apply (f : Fin 4 → Fin 4 → ℂ) (μ ν : Fin 4) :
    (∑ i, ∑ ρ, f ρ i • (Matrix.single ρ i (1 : ℂ) + Matrix.single i ρ 1) :
      Matrix (Fin 4) (Fin 4) ℂ) μ ν = f μ ν + f ν μ := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single μ (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

variable {hG} in
/-- **The tadpole of the vertices at the constant fields is a sum of total derivatives of periodic
potentials of degree `-3`** (Supplement `S-prop:bare-polarisation`, Step 3:
"`θ₁(ℓ, 0)[β, j] = Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)` for `2π`-periodic `Φ_ν` … smooth away from `0`
with `|Φ_ν| ≤ C a⁻³`"), for matrices `κ(ξ) = O(|ξ|²)`: on the Brillouin zone off `0`,

`½ T(κ(ξ))(ℓ)_{μν} = -(i/2) (dim 𝔤)⁻¹ Σ_a tr(⁅X_a, ·⁆²) (∂_ν Φ(κ(ξ), μ) + ∂_μ Φ(κ(ξ), ν))(ℓ)`,

each vertex being the derivative of the scalar potential under the trace
(`hasLineDerivAt_quadraticInfraredScalar_mul_trace`), at the plane waves and at their conjugates
alike (`VertexSymbols.IsContDiffOff.apply_s₁_zero_right_eq_apply_s₁'`).  The potentials are
periodic (`quadraticInfraredScalar_add`) and `O(|ξ|² |ℓ|⁻³)` (`norm_quadraticInfraredScalar_le`),
and their derivatives, the traces of the vertices, are continuous off `2πℤ⁴`. -/
theorem nonempty_quadraticInfraredDivergence_bareQuadraticTadpole
    {κ : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ} {c : ℝ}
    (hκ : ∀ ξ ρ μ, ‖κ ξ ρ μ‖ ≤ c * ‖ξ‖ ^ 2) :
    Nonempty (QuadraticInfraredDivergence (n := 3) fun ℓ ξ ↦
      (1 / 2 : ℝ) • bareQuadraticTadpole hG (κ ξ) ℓ) := by
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ (LieSpace hG) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : _ → ℂ, t = fun a ↦ LinearMap.trace ℂ (Unit → G.lieCSubmodule hG)
    (cellAd hG Unit (b a) ∘ₗ cellAd hG Unit (b a)) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, c₀ = (2 : ℂ)⁻¹ * (finrank ℝ (LieSpace hG) : ℂ)⁻¹ := ⟨_, rfl⟩
  have hI : -Complex.I * c₀ * Complex.I = c₀ := by linear_combination (-c₀) * Complex.I_sq
  refine ⟨QuadraticInfraredDivergence.ofSumSMul (J := Fin (finrank ℝ (LieSpace hG)) × Fin 4)
    (φ := fun _ j ξ ℓ ↦ -Complex.I * c₀ * (quadraticInfraredScalar (κ ξ) j.2 ℓ * t j.1))
    (ψ := fun i j ξ ℓ ↦ c₀ * LinearMap.trace ℂ (Unit → G.lieCSubmodule hG)
      ((bareQuadraticVertexSymbols hG (κ ξ) j.2 (b j.1)).s₁ ℓ 0 i (b j.1)))
    (S := fun i j ↦ Matrix.single j.2 i (1 : ℂ) + Matrix.single i j.2 1)
    (c := fun j ↦ ‖c₀‖ * (π ^ 4 * (4 * |c|)) * ‖t j.1‖) (fun j ↦ by positivity)
    (fun i j ξ ℓ ↦ ?_) (fun i j ξ ℓ hℓ h0 ↦ ?_) (fun i j ξ ↦ ?_) (fun i j ξ ℓ hℓ h0 ↦ ?_)
    (fun ξ ℓ hℓ h0 ↦ ?_)⟩
  · rw [quadraticInfraredScalar_add (κ ξ) j.2 ℓ i]
  · have key := hasLineDerivAt_quadraticInfraredScalar_mul_trace hG (κ ξ) j.2 (b j.1)
      (notMem_cubicLattice_of_mem_cube hℓ h0) i
    rw [ht]
    refine (HasDerivAt.const_mul (-Complex.I * c₀) key).congr_deriv ?_
    rw [← mul_assoc, hI]
  · exact continuousOn_const.mul fun ℓ hℓ ↦
      ((isContDiffOff_bareQuadraticVertexSymbols hG (κ ξ) j.2 (b j.1)
        (n := 0)).continuousAt_s₁_zero_right
        (notMem_cubicLattice_of_mem_cube hℓ.1 hℓ.2) i (b j.1)
        (LinearMap.trace ℂ _)).continuousWithinAt
  · have h₁ := norm_quadraticInfraredScalar_le (κ ξ) j.2 hℓ h0
    have h₂ : ∑ ρ, ‖κ ξ ρ j.2‖ ≤ 4 * |c| * ‖ξ‖ ^ 2 :=
      (Finset.sum_le_sum fun ρ _ ↦ (hκ ξ ρ j.2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))).trans_eq (by simp; ring)
    have h₃ : ‖ℓ‖ ^ (-((3 : ℕ) : ℝ)) = (‖ℓ‖ ^ 3)⁻¹ := by
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
    calc ‖-Complex.I * c₀ * (quadraticInfraredScalar (κ ξ) j.2 ℓ * t j.1)‖
        = ‖c₀‖ * (‖quadraticInfraredScalar (κ ξ) j.2 ℓ‖ * ‖t j.1‖) := by simp
      _ ≤ ‖c₀‖ * (π ^ 4 * (4 * |c| * ‖ξ‖ ^ 2) * (‖ℓ‖ ^ 3)⁻¹ * ‖t j.1‖) := by
          gcongr
          exact h₁.trans (by gcongr)
      _ = ‖c₀‖ * (π ^ 4 * (4 * |c|)) * ‖t j.1‖ * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-((3 : ℕ) : ℝ)) := by
          rw [h₃]
          ring
  · subst hb
    have hℓ' := notMem_cubicLattice_of_mem_cube hℓ h0
    ext μ ν
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Matrix.sum_apply]
    simp only [sum_sum_smul_single_add_single_apply
      (fun ρ i ↦ c₀ * LinearMap.trace ℂ (Unit → G.lieCSubmodule hG)
        ((bareQuadraticVertexSymbols hG (κ ξ) ρ _).s₁ ℓ 0 i _))]
    have hs (a) : LinearMap.trace ℂ (Unit → G.lieCSubmodule hG)
        ((bareQuadraticVertexSymbols hG (κ ξ) ν (stdOrthonormalBasis ℝ (LieSpace hG) a)).s₁' ℓ 0 μ
          (stdOrthonormalBasis ℝ (LieSpace hG) a)) =
        LinearMap.trace ℂ (Unit → G.lieCSubmodule hG)
          ((bareQuadraticVertexSymbols hG (κ ξ) ν (stdOrthonormalBasis ℝ (LieSpace hG) a)).s₁ ℓ 0 μ
            (stdOrthonormalBasis ℝ (LieSpace hG) a)) :=
      ((isContDiffOff_bareQuadraticVertexSymbols hG (κ ξ) ν _
        (n := 0)).apply_s₁_zero_right_eq_apply_s₁' hℓ'
        (eventually_hasWardIdentityAt_bareQuadraticVertexSymbols hG (κ ξ) ν _ hℓ') μ
        (LinearMap.trace ℂ _)).symm
    rw [Matrix.smul_apply, bareQuadraticTadpole, Matrix.of_apply, Complex.real_smul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_add, hs a, hc₀]
    push_cast
    ring

end CoreLean.WilsonLoop
