module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.Core.MinimalSymbol
public import CoreLean.WilsonLoop.Core.MomentumMinimalAPI
public import CoreLean.WilsonLoop.Core.Polarisation

/-!
# The forms of the levels, read on their symbols

Supplement `S-lem:level-sums` sums, over the levels `j ≤ k`, the forms
`R_j(V) = |T^{(j)}|⁻¹ Σ_{θ ≠ 0} Σ_{μν} tr(V̌_μ(θ)^* V̌_ν(θ)) r_{j,μν}(θ)` (`S-eq:level-form-symbol`)
of the transforms `V̌` of the fields of the level `j`, for matrix symbols `r_j` which annihilate
the gradients and are small at small momenta (`S-eq:level-symbols`).  This file treats one level:
the form, its blindness to the gradients, and the bound `S-eq:level-curvature-bound` of the form by
the transform of the curvature of the field, which is where the sum over the levels starts.

## Main definitions

* `CoreLean.WilsonLoop.symbolForm r W`: `R(V) = |T|⁻¹ Σ_{θ ≠ 0} W(θ)^* r(θ) W(θ)` on the torus
  `(ℤ/K)^4`, for the transform `W = V̌` of a field (one component in an orthonormal basis of `𝔤`).
* `CoreLean.WilsonLoop.IsLevelSymbol r α C_R ε`: the three relations `S-eq:level-symbols`,
  `r(θ)` annihilates `v(θ) = (e^{iθ_μ} - 1)_μ` on both sides (`Matrix.Annihilates`) and
  `‖r(θ)‖ ≤ C_R |θ|^{2+2α} + ε` for `θ ≠ 0`.

## Main statements

* `gradientSymbol_planeWave_eq_d1sym`, `minimalSymbol_annihilates`: the symbol of the gradients
  at a plane wave is `v(θ)`, and `Δ̂_k` annihilates it on both sides.
* `norm_star_dotProduct_mulVec_mul_le`: for a matrix `r` with `r v = 0 = v^* r`,
  `|x^* r x| |v|² ≤ ‖r‖ ‖v ∧ x‖²`, `‖v ∧ x‖² = ½ Σ_{μν} |v_μ x_ν - v_ν x_μ|²` (`wedgeNormSq`; the
  transversality argument of the proof of `S-lem:level-sums`, with Lagrange's identity).
* `symbolForm_add_smul_d1sym`: the first assertion of `S-lem:level-sums`, `R(V + dλ) = R(V)`, read
  on the transforms: `(dλ)ˇ(θ) = λ̌(θ) v(θ)`.
* `symbolForm_add`, `symbolForm_sub`, `symbolForm_smul`, `symbolForm_sum`: the form is linear in
  the symbol; `symbolForm_smul_field`: it is quadratic in the field.
* `IsLevelSymbol.norm_symbolForm_le`: `S-eq:level-curvature-bound`,
  `|R(V)| ≤ π²/4 |T|⁻¹ Σ_{θ ≠ 0} (C_R |θ|^{2α} + ε |θ|⁻²) ‖(dV)ˇ(θ)‖²`.
* `IsLevelSymbol.norm_symbolForm_le_of_sum_le`: the same with the two sums over the momenta
  bounded.

## Implementation notes

* **Momenta.**  The momenta of the torus `(ℤ/K)^4` of a level are the labels `θ`, with the momentum
  `momentum θ ∈ (-π, π]^4` in the units of the level; `|θ|² = Σ_μ (momentum θ μ)²` and
  `v(θ) = d1sym (momentum θ)`.  The curvature `(dV)ˇ(θ)_{μν} = v_μ V̌_ν - v_ν V̌_μ` has the squared
  norm `Σ_{μ<ν} = ½ Σ_{μν}`, which is `curvatureNormSq (momentum θ) (V̌ θ)`.
* **Norm.**  `‖r(θ)‖` is the operator norm of `ℂ^4` with the Euclidean norm
  (`Matrix.Norms.L2Operator`).
* **Name.**  `symbolForm` is the form of the remainder `R_j` of a level, read on its symbol; the
  form `Δ` of a level of the exact decomposition is `levelForm` (`Core/ExactDecomposition.lean`).
* **The transforms.**  The form is defined on the transform `W` of a field, and the blindness to
  the gradients is stated for `W + λ v`, the transform of `V + dλ` with `λ̌ = λ`.

## References

* Supplement `S-lem:level-sums` (`S-eq:level-symbols`, `S-eq:level-form-symbol`,
  `S-eq:level-curvature-bound`), `S-lem:alias-summability`(ii) (Lagrange's identity).
-/

@[expose] public section

open Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Transversal matrices -/

/-- `|x^* r y| ≤ ‖r‖ |x| |y|`, here with `x = y`: the form of a matrix is bounded by its operator
norm. -/
theorem norm_star_dotProduct_mulVec_le (r : Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 4 → ℂ) :
    ‖star x ⬝ᵥ (r *ᵥ x)‖ ≤ ‖r‖ * nsq x := by
  have hnsq (z : Fin 4 → ℂ) : nsq z = ‖(EuclideanSpace.equiv (Fin 4) ℂ).symm z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hcs := cs x (r *ᵥ x)
  have hop := l2_opNorm_mulVec r ((EuclideanSpace.equiv (Fin 4) ℂ).symm x)
  have hr : nsq (r *ᵥ x) ≤ (‖r‖ * Real.sqrt (nsq x)) ^ 2 := by
    rw [hnsq (r *ᵥ x), hnsq x, Real.sqrt_sq (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hip : star x ⬝ᵥ (r *ᵥ x) = ip x (r *ᵥ x) := rfl
  rw [hip]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity [nsq_nonneg x])).1 ?_
  calc ‖ip x (r *ᵥ x)‖ ^ 2 ≤ nsq x * nsq (r *ᵥ x) := hcs
    _ ≤ nsq x * (‖r‖ * Real.sqrt (nsq x)) ^ 2 := by gcongr; exact nsq_nonneg x
    _ = (‖r‖ * nsq x) ^ 2 := by rw [mul_pow, Real.sq_sqrt (nsq_nonneg x)]; ring

/-- **The transversality bound** (the proof of Supplement `S-lem:level-sums`, "Gradients and
transversality"): if `r v = 0` and `v^* r = 0`, the form `x^* r x` depends only on the component of
`x` orthogonal to `v`, whose squared norm times `|v|²` is, by Lagrange's identity, the squared norm
`‖v ∧ x‖² = ½ Σ_{μν} |v_μ x_ν - v_ν x_μ|²` of the curvature (`wedgeNormSq`); so
`|x^* r x| |v|² ≤ ‖r‖ ‖v ∧ x‖²`. -/
theorem norm_star_dotProduct_mulVec_mul_le {r : Matrix (Fin 4) (Fin 4) ℂ} {v : Fin 4 → ℂ}
    (hr : r.Annihilates v) (x : Fin 4 → ℂ) :
    ‖star x ⬝ᵥ (r *ᵥ x)‖ * nsq v ≤ ‖r‖ * wedgeNormSq v x := by
  rcases (nsq_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]
    positivity
  -- the component `y = x - t v` of `x` orthogonal to `v`
  set t : ℂ := ip v x / (nsq v : ℂ)
  set y : Fin 4 → ℂ := x - t • v
  have hnsq : (nsq v : ℂ) = ip v v := by
    simp only [nsq, ip, Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul']
  have hip : ip v y = 0 := by
    have : ip v y = ip v x - t * ip v v := by
      simp only [ip, y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun μ _ ↦ by ring)
    rw [this, ← hnsq, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hv.ne'), sub_self]
  have hxy : star x ⬝ᵥ (r *ᵥ x) = star y ⬝ᵥ (r *ᵥ y) := by
    rw [show x = y + t • v by simp [y]]
    exact (hr.smul_right t).star_add_dotProduct_mulVec_add y
  rw [← wedgeNormSq_sub_smul_right v x t, wedgeNormSq_eq_nsq_mul_nsq hip, hxy]
  calc ‖star y ⬝ᵥ (r *ᵥ y)‖ * nsq v ≤ ‖r‖ * nsq y * nsq v := by
        gcongr
        exact norm_star_dotProduct_mulVec_le r y
    _ = ‖r‖ * (nsq v * nsq y) := by ring

/-- The symbol of the gradients at the plane wave of `θ` is `v(θ) = (e^{iθ_μ} - 1)_μ`
(`MomentumSymbols.d1sym`). -/
theorem gradientSymbol_planeWave_eq_d1sym {K : ℕ} [NeZero K] (θ : Site K) :
    gradientSymbol (planeWave θ) = d1sym (momentum θ) := by
  ext μ
  rw [gradientSymbol_planeWave, d1sym, mul_comm]

/-- **`Δ̂_k(p)` annihilates the symbol of the gradients on both sides**: `Δ̂_k(p) v(p) = 0` and
`v(p)^* Δ̂_k(p) = 0` (`minimalSymbol_mulVec_d1sym`, `star_d1sym_vecMul_minimalSymbol`). -/
theorem minimalSymbol_annihilates (r : ℕ) (p : Fin 4 → ℝ) :
    (minimalSymbol r p).Annihilates (d1sym p) :=
  ⟨minimalSymbol_mulVec_d1sym r p, star_d1sym_vecMul_minimalSymbol r p⟩

/-! ### The form of a level -/

variable {K : ℕ} [NeZero K]

/-- **The form of a level** (Supplement `S-eq:level-form-symbol`): for a matrix symbol `r` on the
momenta of the torus `T = (ℤ/K)^4` of the level and the transform `W = V̌` of a field `V` of the
level (one component in an orthonormal basis of `𝔤`),
`R(V) = |T|⁻¹ Σ_{θ ≠ 0} Σ_{μν} \overline{V̌_μ(θ)} V̌_ν(θ) r_{μν}(θ)`.  For a field with values in
`𝔤^c` the source's form is the sum of these over the components.  The source defines `R_j(V)` by
this formula only for the fields with `V̌(0) = 0`, on which it is the form `R_j(V^*, V)` of the
kernel; the Lean form drops the term `θ = 0` for every `W`, and the fields of the levels have
`V̌(0) = 0` (`levelField_zero`). -/
def symbolForm (r : Site K → Matrix (Fin 4) (Fin 4) ℂ) (W : Site K → Fin 4 → ℂ) : ℂ :=
  ((K : ℂ) ^ 4)⁻¹ * ∑ θ with θ ≠ 0, star (W θ) ⬝ᵥ (r θ *ᵥ W θ)

/-- **The relations `S-eq:level-symbols`** of a symbol `r` on the momenta of a level, with
`v(θ) = (e^{iθ_μ} - 1)_μ` (`d1sym`) and `|θ|² = Σ_μ θ_μ²`: `r(θ) v(θ) = 0` and `v(θ)^* r(θ) = 0`
(`Matrix.Annihilates`; at `θ = 0` they are trivial, `v(0) = 0`), and `‖r(θ)‖ ≤ C_R |θ|^{2+2α} + ε`
for `θ ≠ 0`. -/
structure IsLevelSymbol (r : Site K → Matrix (Fin 4) (Fin 4) ℂ) (α CR ε : ℝ) : Prop where
  /-- `r(θ) v(θ) = 0` and `v(θ)^* r(θ) = 0`: the symbol annihilates the gradients on both sides
  (trivially at `θ = 0`, where `v(0) = 0`). -/
  annihilates : ∀ θ, (r θ).Annihilates (d1sym (momentum θ))
  /-- `‖r(θ)‖ ≤ C_R |θ|^{2+2α} + ε`. -/
  norm_le : ∀ θ ≠ 0, ‖r θ‖ ≤ CR * (∑ μ, momentum θ μ ^ 2) ^ (1 + α) + ε

/-- **The form of a level is blind to the gradients** (Supplement `S-lem:level-sums`, first
assertion): `R(V + dλ) = R(V)`, read on the transforms, `(V + dλ)ˇ(θ) = V̌(θ) + λ̌(θ) v(θ)`. -/
theorem symbolForm_add_smul_d1sym {r : Site K → Matrix (Fin 4) (Fin 4) ℂ}
    (hr : ∀ θ ≠ 0, (r θ).Annihilates (d1sym (momentum θ))) (W : Site K → Fin 4 → ℂ)
    (l : Site K → ℂ) :
    symbolForm r (fun θ ↦ W θ + l θ • d1sym (momentum θ)) = symbolForm r W := by
  unfold symbolForm
  refine congrArg _ (Finset.sum_congr rfl fun θ hθ ↦ ?_)
  exact ((hr θ (Finset.mem_filter.1 hθ).2).smul_right (l θ)).star_add_dotProduct_mulVec_add (W θ)

/-- The form is additive in the symbol. -/
theorem symbolForm_add (r s : Site K → Matrix (Fin 4) (Fin 4) ℂ) (W : Site K → Fin 4 → ℂ) :
    symbolForm (r + s) W = symbolForm r W + symbolForm s W := by
  simp only [symbolForm, Pi.add_apply, add_mulVec, dotProduct_add, Finset.sum_add_distrib,
    mul_add]

/-- The form is additive in the symbol. -/
theorem symbolForm_sub (r s : Site K → Matrix (Fin 4) (Fin 4) ℂ) (W : Site K → Fin 4 → ℂ) :
    symbolForm (r - s) W = symbolForm r W - symbolForm s W := by
  simp only [symbolForm, Pi.sub_apply, sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib,
    mul_sub]

/-- The form is homogeneous in the symbol. -/
theorem symbolForm_smul (c : ℂ) (r : Site K → Matrix (Fin 4) (Fin 4) ℂ) (W : Site K → Fin 4 → ℂ) :
    symbolForm (c • r) W = c * symbolForm r W := by
  simp only [symbolForm, Pi.smul_apply, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- **The form of a multiple of a field**: `R(aV) = |a|² R(V)`. -/
theorem symbolForm_smul_field (r : Site K → Matrix (Fin 4) (Fin 4) ℂ) (a : ℂ)
    (W : Site K → Fin 4 → ℂ) :
    symbolForm r (fun θ ↦ a • W θ) = (star a * a) * symbolForm r W := by
  simp only [symbolForm, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ ↦ by ring

/-- The form of a sum of symbols is the sum of the forms. -/
theorem symbolForm_sum {ι : Type*} (s : Finset ι) (r : ι → Site K → Matrix (Fin 4) (Fin 4) ℂ)
    (W : Site K → Fin 4 → ℂ) :
    symbolForm (∑ i ∈ s, r i) W = ∑ i ∈ s, symbolForm (r i) W := by
  simp only [symbolForm, Finset.sum_apply, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  exact Finset.sum_comm

namespace IsLevelSymbol

/-- **The bound of one term** of `S-eq:level-curvature-bound`: at a momentum `θ ≠ 0`,
`|W^* r W| ≤ π²/4 (C_R |θ|^{2α} + ε |θ|⁻²) ‖(dV)ˇ(θ)‖²`, from the transversality bound and
`|v(θ)|² ≥ 4π⁻²|θ|²` (`MomentumSymbols.Del0_bounds`). -/
theorem norm_star_dotProduct_mulVec_le {r : Site K → Matrix (Fin 4) (Fin 4) ℂ}
    {α CR ε : ℝ} (h : IsLevelSymbol r α CR ε) {θ : Site K} (hθ : θ ≠ 0) (x : Fin 4 → ℂ) :
    ‖star x ⬝ᵥ (r θ *ᵥ x)‖ ≤ Real.pi ^ 2 / 4 * (CR * (∑ μ, momentum θ μ ^ 2) ^ α +
      ε * (∑ μ, momentum θ μ ^ 2)⁻¹) * curvatureNormSq (momentum θ) x := by
  set s := ∑ μ, momentum θ μ ^ 2
  have hs : 0 < s := sum_momentum_sq_pos hθ
  have hπ := Real.pi_pos
  have hv : 4 / Real.pi ^ 2 * s ≤ nsq (d1sym (momentum θ)) :=
    (Del0_bounds fun μ ↦ abs_momentum_le θ μ).1
  have hv0 : 0 < nsq (d1sym (momentum θ)) := lt_of_lt_of_le (by positivity) hv
  have hc := curvatureNormSq_nonneg (momentum θ) x
  have key := norm_star_dotProduct_mulVec_mul_le (h.annihilates θ) x
  have hrpow : s ^ (1 + α) = s * s ^ α := by rw [Real.rpow_add hs, Real.rpow_one]
  have hle : ‖star x ⬝ᵥ (r θ *ᵥ x)‖ ≤
      ‖r θ‖ * curvatureNormSq (momentum θ) x / (4 / Real.pi ^ 2 * s) := by
    rw [le_div_iff₀ (by positivity)]
    calc ‖star x ⬝ᵥ (r θ *ᵥ x)‖ * (4 / Real.pi ^ 2 * s) ≤
        ‖star x ⬝ᵥ (r θ *ᵥ x)‖ * nsq (d1sym (momentum θ)) := by gcongr
      _ ≤ _ := key
  refine hle.trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc ‖r θ‖ * curvatureNormSq (momentum θ) x ≤ (CR * s ^ (1 + α) + ε) *
      curvatureNormSq (momentum θ) x := by gcongr; exact h.norm_le θ hθ
    _ = _ := by rw [hrpow]; field_simp

/-- **`S-eq:level-curvature-bound`** (the proof of Supplement `S-lem:level-sums`): for a symbol with
the relations `S-eq:level-symbols`,
`|R(V)| ≤ π²/4 |T|⁻¹ Σ_{θ ≠ 0} (C_R |θ|^{2α} + ε |θ|⁻²) ‖(dV)ˇ(θ)‖²`. -/
theorem norm_symbolForm_le {r : Site K → Matrix (Fin 4) (Fin 4) ℂ} {α CR ε : ℝ}
    (h : IsLevelSymbol r α CR ε) (W : Site K → Fin 4 → ℂ) :
    ‖symbolForm r W‖ ≤ Real.pi ^ 2 / 4 * ((K : ℝ) ^ 4)⁻¹ * ∑ θ with θ ≠ 0,
      (CR * (∑ μ, momentum θ μ ^ 2) ^ α + ε * (∑ μ, momentum θ μ ^ 2)⁻¹) *
        curvatureNormSq (momentum θ) (W θ) := by
  rw [symbolForm, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_comm (Real.pi ^ 2 / 4),
    mul_assoc, Finset.mul_sum]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ ↦ ?_)
  rw [← mul_assoc]
  exact h.norm_star_dotProduct_mulVec_le (Finset.mem_filter.1 hθ).2 _

/-- **The form of a level from the sums of its curvature** (the proof of Supplement
`S-lem:level-sums`, "The sum", one level): if `Σ_{θ ≠ 0} |θ|^{2α} ‖(dV)ˇ(θ)‖² ≤ A` and
`Σ_{θ ≠ 0} |θ|⁻² ‖(dV)ˇ(θ)‖² ≤ A₀`, then `|R(V)| ≤ π²/4 |T|⁻¹ (C_R A + ε A₀)`. -/
theorem norm_symbolForm_le_of_sum_le {r : Site K → Matrix (Fin 4) (Fin 4) ℂ} {α CR ε : ℝ}
    (h : IsLevelSymbol r α CR ε) (hCR : 0 ≤ CR) (hε : 0 ≤ ε) {W : Site K → Fin 4 → ℂ} {A A₀ : ℝ}
    (hA : ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2) ^ α * curvatureNormSq (momentum θ) (W θ) ≤ A)
    (hA₀ : ∑ θ with θ ≠ 0, (∑ μ, momentum θ μ ^ 2)⁻¹ * curvatureNormSq (momentum θ) (W θ) ≤ A₀) :
    ‖symbolForm r W‖ ≤ Real.pi ^ 2 / 4 * ((K : ℝ) ^ 4)⁻¹ * (CR * A + ε * A₀) := by
  refine (h.norm_symbolForm_le W).trans ?_
  gcongr
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  gcongr

end IsLevelSymbol

end CoreLean.WilsonLoop
