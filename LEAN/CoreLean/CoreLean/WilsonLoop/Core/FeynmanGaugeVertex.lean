module

public import CoreLean.WilsonLoop.Core.FeynmanGhostBubble
public import CoreLean.WilsonLoop.Core.HessianVertexBlock
public import CoreLean.WilsonLoop.Core.MomentumSymbolsAPI
public import CoreLean.WilsonLoop.ForMathlib.Tactic.PhaseRing

/-!
# The vertex of first order of the Feynman gauge family

Supplement `S-eq:vertex-symbols`, `S-eq:chart-change`, `S-lem:naive-continuum`; Core
`def:hessian`, `def:differences`.  The vertex of first order of the Feynman gauge family
`𝐇 + D Dᵀ` (`bareFeynmanGaugeSymbols`) at the plane waves is, on the components `ρ, σ` of the
fibre and with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`),

`s₁(p', p)_ν[X] = e^{-ip_ν/2} (D(p' + p) v(p', p)_ν D(p')^*) ⊗ ⁅X, ·⁆`,
`v(ℓ, ξ)_ν = -i W(ℓ, ξ)_ν + ½ (s(ℓ) - s(ℓ + ξ)) E_νν`

(`bareFeynmanGaugeSymbols_s₁_apply`, `feynmanGaugeMidpointVertex`), with
`D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`): the vector vertex
`W(ℓ, ξ)_ν = (W(ℓ, ξ)_ρσ,ν)_ρσ` of `M̃` of `S-eq:vertex-symbols` (`vectorVertexSymbol`), read in
the midpoint phases, plus a term of the change of chart which carries the factor
`s(ℓ) - s(ℓ + ξ)` and sits on the entry `(ν, ν)`.

## The chart

The Lean family is in the chart `X ↦ e^{iX} U` of the configurations: the covariant derivative is
`D_U λ = Ad(U) λ(x + e) - λ(x)` and the curvature on a plaquette is twisted by `Ad(u₀)` and
`Ad(u₃)` (`plaqD1`).  In this chart the change of chart of `S-eq:chart-change` has the part of
first order `T = 1 + (i/2) ad b`, which gives the term `+½ (s(ℓ) - s(ℓ + ξ))` on the entry
`(ν, ν)`; the source's chart `e^{ib} e^{iX}` has `T = 1 - (i/2) ad b` and the opposite sign.
The infrared statement which uses the vertex
(`exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub`) asks for some numerator `N'`,
and does not depend on the chart.

## The proof

The vertex is the sum of those of the level Hessian and of `D Dᵀ`
(`bareFeynmanGaugeSymbols_s₁`).  That of the level Hessian is `H(p', p)_ν ⊗ ⁅X, ·⁆`, from the
derivatives `c_{klm} ⁅X, ·⁆` of the coefficients of its stencil
(`bondStencilVertexSymbol_levelHessianCoeff`, `levelHessianVertexMatrix`); that of `D Dᵀ` is
`(D Dᵀ)₁(p', p)_ν ⊗ ⁅X, ·⁆`, by the Leibniz rule
(`comp_bareAdjointCovariantDerivativeSymbols_s₁`, `covariantDerivativeVertexMatrix`).  The two
matrices add up to `e^{-ip_ν/2} D(p' + p) v(p', p)_ν D(p')^*`, a trigonometric identity
(`levelHessianVertexMatrix_add_covariantDerivativeVertexMatrix`), proved plane by plane from the
closed form of the vertex of the level Hessian
(`levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock`, `HessianVertexBlock.lean`).

## Main definitions

* `feynmanGaugeMidpointVertex ℓ ξ ν`: the vertex of first order of `𝐇 + D Dᵀ` in the midpoint
  phases, a matrix on the components.
* `covariantDerivativeVertexMatrix p' p ν`: the matrix of the vertex of first order of `D Dᵀ`.

## Main statements

* `comp_bareAdjointCovariantDerivativeSymbols_s₁`: the vertex of `D Dᵀ`.
* `levelHessianVertexMatrix_add_covariantDerivativeVertexMatrix`: the trigonometric identity.
* `bareFeynmanGaugeSymbols_s₁_apply`, `bareFeynmanGaugeSymbols_s₁'_eq`: the vertices of first
  order of `𝐇 + D Dᵀ`.

## Implementation notes

The trigonometric identity `levelHessianVertexMatrix_add_covariantDerivativeVertexMatrix` is
proved, plane by plane, from the closed form of the vertex of the level Hessian
(`HessianVertexBlock.lean`), each scalar identity by `phase_ring`.  Before it was proved, the
formula for the vertex, the coefficients `c_{klm}` (`plaqHessDerivCoeff`) and the identity were
checked numerically against a transcription of the Lean definitions, at random momenta, with
`𝔲(2)`, `𝔲(3)` coefficients, and at `p = 0` by hand; the numerics only checked the formula.

## References

* Supplement `S-eq:vertex-symbols`, `S-eq:chart-change`, `S-lem:naive-continuum`.
* Core `def:hessian`, `def:differences`.
-/

@[expose] public section

open Matrix Representation EuclideanSpace CoreLean.MomentumSymbols
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The vector vertex -/

section VectorVertex

variable {ι : Type*}

/-- **The diagonal of the vector vertex is the convective vertex**:
`W(ℓ, ξ)_ρρ = cos(ξ_ρ/2) (2ℓ + ξ)^`, the magnetic vertex vanishing on the diagonal. -/
theorem vectorVertexSymbol_self [Fintype ι] [DecidableEq ι] (ℓ ξ : EuclideanSpace ℝ ι) (ρ : ι) :
    vectorVertexSymbol ℓ ξ ρ ρ = Real.cos (ξ ρ / 2) • ghostVertexSymbol ℓ ξ := by
  simp [vectorVertexSymbol, magneticVertex_self]

/-- **The ghost vertex is periodic in the loop momentum** modulo `2π ℤ^ι`:
`(2(ℓ + γ) + ξ)^ = (2ℓ + ξ)^`, `sin(x + 2πn) = sin x`. -/
theorem ghostVertexSymbol_add_of_mem_cubicLattice (ℓ ξ : EuclideanSpace ℝ ι)
    {γ : EuclideanSpace ℝ ι} (hγ : γ ∈ cubicLattice ι π) :
    ghostVertexSymbol (ℓ + γ) ξ = ghostVertexSymbol ℓ ξ := by
  ext μ
  obtain ⟨n, hn⟩ := mem_cubicLattice.1 hγ μ
  rw [ghostVertexSymbol_apply, ghostVertexSymbol_apply, PiLp.add_apply, ← hn,
    show ℓ μ + (n : ℝ) * (2 * π) + ξ μ / 2 = ℓ μ + ξ μ / 2 + n * (2 * π) by ring,
    Real.sin_add_int_mul_two_pi]

end VectorVertex

/-! ### The vertices of first order of the Feynman gauge family -/

section Vertices

/-- **The vertex of first order of `𝐇 + D Dᵀ` in the midpoint phases**, a matrix on the
components of the fibre (Supplement `S-eq:vertex-symbols`, `S-eq:chart-change`):
`v(ℓ, ξ)_ν = -i W(ℓ, ξ)_ν + ½ (s(ℓ) - s(ℓ + ξ)) E_νν`, with the vector vertex
`W(ℓ, ξ)_ν = (W(ℓ, ξ)_ρσ,ν)_ρσ` of `M̃` (`vectorVertexSymbol`) — the vertex `W ad X` with
`ad X = -i ⁅X, ·⁆` — and the term of the changes of chart on the entry `(ν, ν)`. -/
def feynmanGaugeMidpointVertex (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  -Complex.I • Matrix.of (fun ρ σ ↦ (vectorVertexSymbol ℓ ξ ρ σ ν : ℂ)) +
    (((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 2 : ℝ) : ℂ) • Matrix.single ν ν 1

theorem feynmanGaugeMidpointVertex_apply (ℓ ξ : EuclideanSpace ℝ (Fin 4)) (ν ρ σ : Fin 4) :
    feynmanGaugeMidpointVertex ℓ ξ ν ρ σ =
      -Complex.I * vectorVertexSymbol ℓ ξ ρ σ ν +
        if ρ = ν ∧ σ = ν then (((Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) / 2 : ℝ) : ℂ) else 0 := by
  simp only [feynmanGaugeMidpointVertex, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  refine if_congr ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- **The matrix of the vertex of first order of `D Dᵀ` at `U = 1`** (Supplement
`S-eq:vertex-symbols`; Core `def:differences`): by the Leibniz rule (`VertexSymbols.comp`), the
vertex of `D` into the component `ν` after `f(p')^*`, and `f(p' + p)` after the vertex of `Dᵀ`
from the component `ν`: `(D Dᵀ)₁(p', p)_ν,ρσ` is
`δ_{ρν} e^{ip'_ν} (e^{-ip'_σ} - 1) - δ_{σν} (e^{i(p' + p)_ρ} - 1) e^{-i(p' + p)_ν}`. -/
def covariantDerivativeVertexMatrix (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun ρ σ ↦
    (if ρ = ν then Complex.exp (Complex.I * (p' ν : ℂ)) *
      (Complex.exp (-(Complex.I * (p' σ : ℂ))) - 1) else 0) -
    if σ = ν then (Complex.exp (Complex.I * ((p' + p) ρ : ℂ)) - 1) *
      Complex.exp (-(Complex.I * ((p' ν + p ν : ℝ) : ℂ))) else 0

/-- **The vertex of first order of `𝐇 + D Dᵀ` in the midpoint phases, summed over the
stencil** (Supplement `S-eq:vertex-symbols`, `S-eq:chart-change`, `S-lem:naive-continuum`): the
matrices of the vertices of the level Hessian (`levelHessianVertexMatrix`) and of `D Dᵀ`
(`covariantDerivativeVertexMatrix`) add up to `e^{-ip_ν/2} D(p' + p) v(p', p)_ν D(p')^*`, with
the vertex `v = -i W + ½ (s(p') - s(p' + p)) E_νν` in the midpoint phases
(`feynmanGaugeMidpointVertex`).

The vertex of the level Hessian is the sum `∑_{κ ≠ ν} B(ν, κ)` of the blocks of the planes
through `ν` (`levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock`), so that the identity is,
entry by entry, a trigonometric identity in the momenta of one plane: on the entry `(ν, ν)` the
blocks give `∑_{κ ≠ ν} (cos((p' + p)_κ) - cos p'_κ)`, the part `κ ≠ ν` of
`½ (s(p') - s(p' + p))`; on the entries `(ν, κ)`, `(κ, ν)` and `(κ, κ)` the block `B(ν, κ)` and
`D Dᵀ` give the magnetic and convective vertices.  Each identity of trigonometric polynomials is
decided in the phases of the half momenta (`phase_ring`). -/
theorem levelHessianVertexMatrix_add_covariantDerivativeVertexMatrix
    (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) :
    levelHessianVertexMatrix p' p ν + covariantDerivativeVertexMatrix p' p ν =
      Complex.exp (-(Complex.I * ((p ν / 2 : ℝ) : ℂ))) •
        (midpointPhase (p' + p) * feynmanGaugeMidpointVertex p' p ν * (midpointPhase p')ᴴ) := by
  ext ρ σ
  rw [levelHessianVertexMatrix_eq_sum_plaqHessVertexBlock]
  simp only [Matrix.add_apply, Matrix.smul_apply,
    midpointPhase_mul_mul_conjTranspose_midpointPhase_apply, feynmanGaugeMidpointVertex_apply,
    covariantDerivativeVertexMatrix, Matrix.of_apply, smul_eq_mul]
  by_cases hρ : ρ = ν <;> by_cases hσ : σ = ν
  · subst ρ σ
    have hD : (Del0 p'.ofLp - Del0 (p' + p).ofLp) / 2 =
        (Real.cos (p' ν + p ν) - Real.cos (p' ν)) +
          ∑ κ ∈ Finset.univ.erase ν, (Real.cos (p' κ + p κ) - Real.cos (p' κ)) := by
      rw [Del0_eq_sum_cos, Del0_eq_sum_cos, ← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
      simp only [WithLp.ofLp_add, Pi.add_apply]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun κ _ ↦ by ring
    rw [sum_erase_plaqHessVertexBlock_apply_self_self, vectorVertexSymbol_self, hD]
    simp only [ite_true, and_self, PiLp.smul_apply, smul_eq_mul, ghostVertexSymbol_apply,
      PiLp.add_apply, ← Complex.ofReal_sum]
    generalize ∑ κ ∈ Finset.univ.erase ν, (Real.cos (p' κ + p κ) - Real.cos (p' κ)) = S
    phase_ring
  · subst ρ
    rw [sum_erase_plaqHessVertexBlock_apply_self_of_ne _ _ _ hσ,
      plaqHessVertexBlock_apply_self_right (Ne.symm hσ)]
    simp only [vectorVertexSymbol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      magneticVertex_apply, PiLp.sub_apply, PiLp.single_apply, latticeMomentum_apply,
      Ne.symm hσ, hσ, ite_true, ite_false, and_false, PiLp.zero_apply]
    phase_ring
  · subst σ
    rw [sum_erase_plaqHessVertexBlock_apply_of_ne_self _ _ _ hρ,
      plaqHessVertexBlock_apply_right_self (Ne.symm hρ)]
    simp only [vectorVertexSymbol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      magneticVertex_apply, PiLp.sub_apply, PiLp.single_apply, latticeMomentum_apply,
      Ne.symm hρ, hρ, ite_true, ite_false, false_and, PiLp.zero_apply]
    phase_ring
  · rw [sum_erase_plaqHessVertexBlock_apply_of_ne_of_ne _ _ _ hρ hσ]
    by_cases hρσ : ρ = σ
    · subst σ
      rw [plaqHessVertexBlock_apply_right_right (Ne.symm hρ)]
      simp only [vectorVertexSymbol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        magneticVertex_apply, PiLp.sub_apply, PiLp.single_apply, latticeMomentum_apply,
        ghostVertexSymbol_apply, hρ, ite_true, ite_false, and_false]
      phase_ring
    · simp [vectorVertexSymbol, hρ, hσ, hρσ]

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- `star (e^{ix} - 1) = e^{-ix} - 1`. -/
private theorem star_exp_I_mul_sub_one (x : ℝ) :
    star (Complex.exp (Complex.I * x) - 1) = Complex.exp (-(Complex.I * x)) - 1 := by
  rw [star_sub, star_one, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]

/-- **The vertex of first order of `D Dᵀ` at the plane waves** (Supplement `S-eq:vertex-symbols`;
Core `def:differences`): by the Leibniz rule (`VertexSymbols.comp`) with the symbols of `D` and
`Dᵀ` (`bareCovariantDerivativeSymbols`, `bareAdjointCovariantDerivativeSymbols`,
`forwardDifferenceSymbol_apply`, `backwardDifferenceSymbol_apply`), it is
`(D Dᵀ)₁(p', p)_ν ⊗ ⁅X, ·⁆` (`covariantDerivativeVertexMatrix`). -/
theorem comp_bareAdjointCovariantDerivativeSymbols_s₁ (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) (X : LieSpace hG) :
    ((bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)).s₁
        p' p ν X =
      cellOperator fun b a : Fin 4 × Unit ↦
        covariantDerivativeVertexMatrix p' p ν b.1 a.1 • extendAd hG X := by
  refine LinearMap.ext fun v ↦ funext fun ⟨β, ⟨⟩⟩ ↦ ?_
  simp only [VertexSymbols.comp_s₁, bareCovariantDerivativeSymbols_s₁,
    bareCovariantDerivativeSymbols_f₀, bareAdjointCovariantDerivativeSymbols_s₁,
    bareAdjointCovariantDerivativeSymbols_f₀, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    forwardDifferenceSymbol_apply, backwardDifferenceSymbol_apply, cellOperator_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, LinearMap.coe_single, LinearMap.coe_proj,
    Function.eval, covariantDerivativeVertexMatrix, Matrix.of_apply, star_exp_I_mul_sub_one,
    map_sum, map_smul, Pi.single_apply]
  simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, one_smul, smul_sub, mul_smul, smul_neg, neg_sub, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Prod.mk.injEq, and_true,
    PUnit.default_eq_unit, smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs
  · rw [Finset.smul_sum, Finset.smul_sum]
    abel
  · abel


/-- **The vertex of first order of the Feynman gauge family at the plane waves** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:chart-change`): on the components of the
fibre, `s₁(p', p)_ν[X] = e^{-ip_ν/2} (D(p' + p) v(p', p)_ν D(p')^*) ⊗ ⁅X, ·⁆`, with the vertex
`v(ℓ, ξ)_ν = -i W(ℓ, ξ)_ν + ½ (s(ℓ) - s(ℓ + ξ)) E_νν` in the midpoint phases
(`feynmanGaugeMidpointVertex`): the source's vertex `W ad X` of `M̃` of `S-eq:vertex-symbols`
(`vectorVertexSymbol`, `ad X = -i ⁅X, ·⁆`), changed to the phases of the base points of the bonds
by `D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`) on the components and by `e^{-ip_ν/2}` on the
background, plus the term of first order of the change of chart, `½ (s(p') - s(p' + p))` on the
entry `(ν, ν)`, a multiple of the commutator of the Laplacian `s · 1` with `⁅b, ·⁆`.

The sign of that term is the one of the chart of the Lean family, `X ↦ e^{iX} U` (as
`D_U λ = Ad(U) λ(x + e) - λ(x)` and `plaqD1` show), in which `T = 1 + (i/2) ad b`; the source's
chart `e^{ib} e^{iX}` has `T = 1 - (i/2) ad b` in `S-eq:chart-change` and the opposite sign
(module docstring).

The vertex is the sum of those of the level Hessian (`bondStencilVertexSymbol_levelHessianCoeff`)
and of `D Dᵀ` (`comp_bareAdjointCovariantDerivativeSymbols_s₁`), whose matrices add up to the
midpoint form (`levelHessianVertexMatrix_add_covariantDerivativeVertexMatrix`). -/
theorem bareFeynmanGaugeSymbols_s₁_apply (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4)
    (X : LieSpace hG) :
    (bareFeynmanGaugeSymbols hG).s₁ p' p ν X =
      Complex.exp (-(Complex.I * ((p ν / 2 : ℝ) : ℂ))) • cellOperator fun b a : Fin 4 × Unit ↦
        (midpointPhase (p' + p) * feynmanGaugeMidpointVertex p' p ν * (midpointPhase p')ᴴ)
          b.1 a.1 • extendAd hG X := by
  simp only [bareFeynmanGaugeSymbols_s₁, VertexSymbols.add_s₁, Pi.add_apply,
    bareLevelHessianSymbols_s₁]
  simp only [bondStencilVertexSymbol_levelHessianCoeff,
    comp_bareAdjointCovariantDerivativeSymbols_s₁]
  rw [← cellOperator_add, ← cellOperator_fun_smul]
  congr 1
  funext b a
  rw [Pi.add_apply, Pi.add_apply, ← add_smul, ← Matrix.add_apply,
    levelHessianVertexMatrix_add_covariantDerivativeVertexMatrix, Matrix.smul_apply, smul_assoc]

/-- **The vertex of first order of the Feynman gauge family at the conjugate plane waves** is
that at the plane waves of `-p`: `s₁'(p', p) = s₁(p', -p)`, for the stencil of `𝐇` by definition
(`bareLevelHessianSymbols`) and for `D Dᵀ` by the Leibniz rule, `p' - p = p' + (-p)`. -/
theorem bareFeynmanGaugeSymbols_s₁'_eq (p' p : EuclideanSpace ℝ (Fin 4)) :
    (bareFeynmanGaugeSymbols hG).s₁' p' p = (bareFeynmanGaugeSymbols hG).s₁ p' (-p) := by
  funext μ X
  simp only [bareFeynmanGaugeSymbols_s₁', bareFeynmanGaugeSymbols_s₁, VertexSymbols.add_s₁',
    VertexSymbols.add_s₁, Pi.add_apply, VertexSymbols.comp_s₁', VertexSymbols.comp_s₁,
    bareLevelHessianSymbols_s₁', bareLevelHessianSymbols_s₁, bareCovariantDerivativeSymbols_s₁',
    bareCovariantDerivativeSymbols_s₁, bareAdjointCovariantDerivativeSymbols_s₁',
    bareAdjointCovariantDerivativeSymbols_s₁, sub_eq_add_neg, PiLp.neg_apply]
  rw [show p.ofLp μ + -p'.ofLp μ = -(p'.ofLp μ + -p.ofLp μ) by ring, Complex.ofReal_neg, mul_neg]

end Vertices

end CoreLean.WilsonLoop
