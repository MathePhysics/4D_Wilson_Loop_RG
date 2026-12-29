module

public import CoreLean.MomentumFibre
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Lagrange

/-!
# The symbol of the minimal form

The symbol `Δ̂_k(p)` of the action at the trivial background on the lattice `T^{(k)}` (Core
`prop:momentum-space`(iv), `eq:minimal-form`; Supplement `S-sec:k-step-total`): the Hermitian
matrix whose form is `½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²`, with upstream's symbols
`σ_{μν}` (`MomentumSymbols.sigma`) and `∂¹_μ(p) = e^{ip_μ} - 1` (`MomentumSymbols.d1sym`).

## Main definitions

* `CoreLean.WilsonLoop.curvatureVector p μ ν`: the vector `w^{μν}(p)` of the curvature of a plane
  wave in the plane `μν`.
* `CoreLean.WilsonLoop.curvatureNormSq p c`: `|∂¹b|² = ½ Σ_{μν} |∂¹_μ c_ν - ∂¹_ν c_μ|²`, the symbol
  of `⟨∂¹B, ∂¹B⟩`, the wedge norm `wedgeNormSq (d1sym p) c`.
* `CoreLean.WilsonLoop.minimalSymbol r p`: `Δ̂_k(p)` for `2r + 1 = L^k`.
* `CoreLean.WilsonLoop.minimalFormLowerConst`, `minimalFormUpperConst`: `γ'_0`, `γ'_1`.

## Main statements

* `minimalSymbol_form`: `star c ⬝ᵥ Δ̂_k(p) c = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²`, the
  weighted wedge norm `weightedWedgeNormSq σ(p) ∂¹(p) c`; `re_minimalSymbol_form`, its real part.
* `minimalFormLowerConst_mul_curvatureNormSq_le`, `re_minimalSymbol_form_le`: the bounds
  `γ'_0 |∂¹b|² ≤ Δ̂_k(p)[b] ≤ γ'_1 |∂¹b|²` (`S-eq:coarse-action-bounds`).
* `minimalSymbol_mulVec_d1sym`, `star_d1sym_vecMul_minimalSymbol`: `Δ̂_k(p)` annihilates the
  gradients, `Δ̂_k(p) v(p) = 0 = v(p)^* Δ̂_k(p)` with `v(p) = ∂¹(p)`.

## References

* Core `prop:momentum-space`(iv), `eq:minimal-form`.
* Supplement `S-sec:k-step-total`, `S-eq:coarse-action-bounds`.
-/

@[expose] public section

open Matrix CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The symbol of the action -/

/-- **The curvature vector** `w^{μν}(p) = ∂¹_μ(p) e_ν - ∂¹_ν(p) e_μ`, `∂¹_μ(p) = e^{ip_μ} - 1`
(`MomentumSymbols.d1sym`): the curvature of the plane wave `c e^{ip·y}` in the plane `μν` has
the amplitude `w^{μν} ⬝ᵥ c = ∂¹_μ c_ν - ∂¹_ν c_μ` (`curvatureVector_dotProduct`). -/
def curvatureVector (p : Fin 4 → ℝ) (μ ν : Fin 4) : Fin 4 → ℂ :=
  Pi.single ν (d1sym p μ) - Pi.single μ (d1sym p ν)

@[simp]
theorem curvatureVector_dotProduct (p : Fin 4 → ℝ) (μ ν : Fin 4) (c : Fin 4 → ℂ) :
    curvatureVector p μ ν ⬝ᵥ c = d1sym p μ * c ν - d1sym p ν * c μ := by
  simp [curvatureVector, sub_dotProduct, single_dotProduct]

/-- **The symbol of `⟨∂¹B, ∂¹B⟩`** at the plane wave `c e^{ip·y}`:
`|∂¹b|² = ½ Σ_{μν} |∂¹_μ c_ν - ∂¹_ν c_μ|²` per site (upstream's `MomentumTorus.energy1`), the
squared norm of the curl, the wedge norm `‖∂¹(p) ∧ c‖²`. -/
def curvatureNormSq (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) : ℝ :=
  wedgeNormSq (d1sym p) c

/-- `|∂¹b|² ≥ 0`. -/
theorem curvatureNormSq_nonneg (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) : 0 ≤ curvatureNormSq p c :=
  wedgeNormSq_nonneg _ _

/-- At the momentum `(t, 0, 0, 0)` and the amplitude `e₂`, `|∂¹b|² = |e^{it} - 1|²`. -/
theorem curvatureNormSq_single_zero_single_one (t : ℝ) :
    curvatureNormSq (Pi.single 0 t) (Pi.single 1 1) = ‖Complex.exp (Complex.I * t) - 1‖ ^ 2 := by
  simp [curvatureNormSq, wedgeNormSq, d1sym, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- **The symbol `Δ̂_k(p)` of the minimal form** (Core `prop:momentum-space`(iv),
`eq:minimal-form`; Supplement `S-sec:k-step-total`): the Hermitian matrix
`½ Σ_{μν} σ_{μν}(p) w̄^{μν} (w^{μν})ᵀ` of the curvature vectors `w^{μν}` (`curvatureVector`), with
upstream's `σ_{μν}` (`MomentumSymbols.sigma r`) for `2r + 1 = L^k`, so that
`star c ⬝ᵥ Δ̂_k(p) c = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²` (`minimalSymbol_form`).  This is
the minimum of `MomentumSymbols.fibre_minimum` over one fibre.  On a torus its form
`symbolForm` is upstream's right side `MomentumTorus.rhs` of Core `eq:minimal-form`, and it is a
lower bound of the action of every lift (`re_symbolForm_minimalSymbol_eq_rhs`,
`Scales.re_symbolForm_minimalSymbol_levelAverage_le`, `Core/FineMinimiser.lean`).  The
identification with the polarisation of the action (Core `lem:action-coefficient`(i)) is not yet a
Lean theorem. -/
def minimalSymbol (r : ℕ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, ∑ ν, (sigma r μ ν p / 2) •
    vecMulVec (star (curvatureVector p μ ν)) (curvatureVector p μ ν)

/-- **`Δ̂_k(p)` is Hermitian**: it is a real combination of the matrices `w̄ wᵀ`. -/
theorem isHermitian_minimalSymbol (r : ℕ) (p : Fin 4 → ℝ) : (minimalSymbol r p).IsHermitian := by
  simp only [Matrix.IsHermitian, minimalSymbol, conjTranspose_sum, conjTranspose_smul,
    conjTranspose_vecMulVec, star_star, star_trivial]

/-- **The form of the symbol of the action** (Core `eq:minimal-form` on one fibre):
`star c ⬝ᵥ Δ̂_k(p) c = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²`, the weighted wedge norm of
`∂¹(p)` and `c` with the weights `σ_{μν}(p)` (`weightedWedgeNormSq`). -/
theorem minimalSymbol_form (r : ℕ) (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) :
    star c ⬝ᵥ (minimalSymbol r p *ᵥ c) =
      (weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) c : ℂ) := by
  simp only [minimalSymbol, weightedWedgeNormSq, sum_mulVec, dotProduct_sum, smul_mulVec,
    vecMulVec_mulVec, dotProduct_smul, star_dotProduct_star, curvatureVector_dotProduct,
    op_smul_eq_smul, smul_eq_mul, Complex.star_def, Complex.mul_conj', Complex.real_smul]
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ring

/-- **The minimal form as a real number** (Core `eq:minimal-form` on one fibre):
`Re (star c ⬝ᵥ Δ̂_k(p) c) = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ c_ν - ∂¹_ν c_μ|²`. -/
theorem re_minimalSymbol_form (r : ℕ) (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) :
    (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re =
      weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) c := by
  rw [minimalSymbol_form, Complex.ofReal_re]

/-- **`γ'_0`** of Core `prop:momentum-space`(iv): `γ_0 γ_1^{-2}`, the lower bound of the symbols
`σ_{μν}` (`MomentumSymbols.sigma_bounds`). -/
def minimalFormLowerConst : ℝ :=
  (2 / Real.pi) ^ 12 / (Real.pi ^ 2 / 4 + Real.pi ^ 2 * (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4) ^ 2

/-- **`γ'_1`** of Core `prop:momentum-space`(iv): `γ_1 γ_0^{-2}`, the upper bound of the symbols
`σ_{μν}` (`MomentumSymbols.sigma_bounds`). -/
def minimalFormUpperConst : ℝ :=
  (Real.pi ^ 2 / 4 + Real.pi ^ 2 * (4 * (Real.pi ^ 2 / 3 - 1)) ^ 4) / ((2 / Real.pi) ^ 12) ^ 2

theorem minimalFormLowerConst_pos : 0 < minimalFormLowerConst := by
  unfold minimalFormLowerConst
  have := Real.pi_pos
  positivity

theorem minimalFormUpperConst_pos : 0 < minimalFormUpperConst := by
  unfold minimalFormUpperConst
  have := Real.pi_pos
  positivity

/-- **The lower bound of `S-eq:coarse-action-bounds`** at one momentum:
`γ'_0 |∂¹b|² ≤ Δ̂_k(p)[b]` for `p ∈ [-π, π]^4 \ {0}` (Core `prop:momentum-space`(iv)), from
`γ'_0 ≤ σ_{μν}(p)` (upstream's `MomentumSymbols.sigma_bounds`; as in its `fibre_comparison`). -/
theorem minimalFormLowerConst_mul_curvatureNormSq_le (r : ℕ) {p : Fin 4 → ℝ}
    (hp : ∀ i, |p i| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    minimalFormLowerConst * curvatureNormSq p c ≤ (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re := by
  rw [re_minimalSymbol_form]
  exact mul_wedgeNormSq_le_weightedWedgeNormSq (fun μ ν ↦ (sigma_bounds r μ ν hp hp0).1) _ _

/-- **The upper bound of `S-eq:coarse-action-bounds`** at one momentum:
`Δ̂_k(p)[b] ≤ γ'_1 |∂¹b|²` for `p ∈ [-π, π]^4 \ {0}` (Core `prop:momentum-space`(iv)), from
`σ_{μν}(p) ≤ γ'_1` (upstream's `MomentumSymbols.sigma_bounds`; as in its `fibre_comparison`). -/
theorem re_minimalSymbol_form_le (r : ℕ) {p : Fin 4 → ℝ} (hp : ∀ i, |p i| ≤ Real.pi)
    (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re ≤ minimalFormUpperConst * curvatureNormSq p c := by
  rw [re_minimalSymbol_form]
  exact weightedWedgeNormSq_le_mul_wedgeNormSq (fun μ ν ↦ (sigma_bounds r μ ν hp hp0).2) _ _

/-- The curvature of a gradient vanishes: `w^{μν}(p) ⬝ᵥ ∂¹(p) = 0`. -/
@[simp]
theorem curvatureVector_dotProduct_d1sym (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    curvatureVector p μ ν ⬝ᵥ d1sym p = 0 := by
  rw [curvatureVector_dotProduct, mul_comm, sub_self]

/-- **`Δ̂_k(p)` annihilates the gradients**: `Δ̂_k(p) v(p) = 0` for `v(p) = ∂¹(p)`, the symbol of
the difference of a `0`-form (Supplement `S-eq:level-symbols`, first relation, for the action). -/
theorem minimalSymbol_mulVec_d1sym (r : ℕ) (p : Fin 4 → ℝ) :
    minimalSymbol r p *ᵥ d1sym p = 0 := by
  simp [minimalSymbol, sum_mulVec, smul_mulVec, vecMulVec_mulVec, -curvatureVector_dotProduct]

/-- **`Δ̂_k(p)` annihilates the gradients on the left**: `v(p)^* Δ̂_k(p) = 0` (Supplement
`S-eq:level-symbols`, second relation, for the action). -/
theorem star_d1sym_vecMul_minimalSymbol (r : ℕ) (p : Fin 4 → ℝ) :
    star (d1sym p) ᵥ* minimalSymbol r p = 0 := by
  simp [minimalSymbol, vecMul_sum, vecMul_smul, vecMul_vecMulVec, star_dotProduct_star,
    -curvatureVector_dotProduct]

end CoreLean.WilsonLoop
