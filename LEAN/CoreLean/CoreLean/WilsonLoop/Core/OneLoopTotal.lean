import CoreLean.WilsonLoop.Core.GaussianTotal
import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
import CoreLean.WilsonLoop.Core.LevelBlochFunctional
import CoreLean.WilsonLoop.Core.LevelBlochTranslations
import CoreLean.WilsonLoop.Core.LevelLinearSetting
import CoreLean.WilsonLoop.Core.LevelStepLie
import CoreLean.WilsonLoop.Core.WindowIdentity

/-!
# The one-loop total: the forms of the window and their estimates

Steps 1–3 of the proof of Supplement `S-prop:one-loop-window` write the polarisation of the
Gaussian total `ℒ_k` at a plane wave of momentum `p` as the sum of three forms, in the limit along
the chain `𝔗_∞` (`S-eq:window-identity` and its limit, Step 2):

* the symbol `Π_{F_k}(p)` of the functional of the top level, bounded on compact sets of momenta
  with `p ≢ 0`, `2p ≢ 0` (`S-prop:top-level`);
* the alias sum `Π_{-F_0}(B^*, B) = |T^{(k)}| Σ_l ⟨ĉ(l), Ψ̃_0(a_0(p + l)) ĉ(l)⟩` of the bare
  polarisation `Ψ̃_0` read on the curvatures `ĉ(l)` of the minimiser at the aliases
  (`S-eq:bare-from-top-definition`), which is `c ln(1/η_k²) ⟨B^*, Δ_k B⟩` up to `C_F(p)`
  (`S-prop:bare-from-top`);
* the sum over the levels `Π_{𝒥_k}(B^*, B) = Σ_m R_m(V_m)` of the forms of the symbols
  `Π^{(m-1)}_𝒥` of the terms of the current, read on the fields of the levels
  (`S-prop:current-total`), which is bounded.

This file defines the two forms in momentum space, for any symbols, states the properties of the
symbols which the source proves (`S-prop:bare-polarisation`, `S-prop:current-terms`) as named
predicates, proves `S-prop:current-total` from `S-lem:level-sums` and `S-prop:bare-from-top` from
`S-lem:alias-summability`; and it states Steps 1–2, the decomposition of the Gaussian total into the
three forms in the limit along the chain.  `Core/OneLoopWindow.lean` composes them into the one-loop
total (`exists_gaussianTotal_symbol_sub_oneLoop_le`).

## Main definitions

* `CoreLean.WilsonLoop.bareFromTopForm Ψ r p c`: `Σ_l ½ ĉ(l)^* Ψ(a_0(p + l)) ĉ(l)`, the form
  `|T^{(k)}|⁻¹ Π_{-F_0}(B^*, B)` of `S-eq:bare-from-top-definition` for a symbol `Ψ` of `2`-forms,
  `2r + 1 = L^k`, `a_0 = L^{-k}`.
* `CoreLean.WilsonLoop.currentTotalForm S k R q c`: `|T^{(k)}|⁻¹ Σ_{m ≤ k} R_m(V_m)` with the
  symbols `r_m = R_{m-1}` (`S-prop:current-total`).
* `CoreLean.WilsonLoop.IsBarePolarisationSymbol c Ψ`: `Ψ(ξ) = c ln(1/|ξ|²) + R_0(ξ)` with `R_0`
  bounded on `[-π, π]^4 \ 0` (the conclusion of `S-prop:bare-polarisation`).
* `CoreLean.WilsonLoop.IsCurrentTermSymbol R C`: the symbol annihilates the gradients and
  `‖R(θ)‖ ≤ C |θ|³` for `|θ| ≤ π`, `‖R(θ)‖ ≤ C` (the conclusion of `S-prop:current-terms`).

## Main statements

* `norm_currentTotalForm_le`: **`S-prop:current-total`**, `|Π_{𝒥_k}| ≤ C_𝒥 |T^{(k)}| ‖B̂‖²`, from
  `S-lem:level-sums` (`norm_sum_symbolForm_levelField_le`).
* `exists_norm_bareFromTopForm_sub_le`: **`S-prop:bare-from-top`**, from
  `S-lem:alias-summability` (`sum_sq_aliasCurvatureNorm`, `sum_rpow_mul_sq_aliasCurvatureNorm_le`).
* `ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol`: **`S-prop:current-terms`**
  for the symbols `Π^{(j)}_𝒥` (sorried).
* `exists_gaussianTotal_symbol_sub_windowForms_le`: **Steps 1–2 of `S-prop:one-loop-window`**,
  with the symbols of `S-prop:top-level`, `S-prop:bare-polarisation` and `S-prop:current-terms`
  (sorried).

## Implementation notes

* **The symbols.**  The source's symbols `Π_{F_k}(p)`, `Ψ̃_0` and `Π^{(j)}_𝒥` are the
  infinite-volume limits of the polarisations of the functionals `F_k`, `F_0` and `𝒥^{(j)}` on the
  Bloch cosets of `p`, at the configuration `U(τ) = e^{i a_0 𝓗_k(τ B)}` in the Landau gauge.  The
  parts of the window identity are defined as functions of the fields of `T^{(k)}`, and the
  identity `S-eq:window-identity` holds for their symbols at the plane waves
  (`Core/WindowIdentity.lean`: `ZeroCouplingSetting.polarisationSymbol_gaussianTotal_eq_window`);
  the symbols `Π_{F_k}(p)` and `Π^{(j)}_𝒥` are defined as the limits of theirs along the chain
  (`ZeroCouplingSetting.topLevelSymbol`, `ZeroCouplingSetting.currentTermSymbol`), and
  `S-prop:top-level` and `S-prop:current-terms` are stated for them
  (`ZeroCouplingSetting.exists_norm_topLevelSymbol_le`,
  `ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol`, sorried).  The bare symbol
  `Ψ̃_0`, a symbol of `2`-forms of the bare lattice, is not yet defined.  Steps 1–2 are still
  stated with the three symbols existentially quantified, together with the properties which
  `S-prop:top-level`, `S-prop:bare-polarisation` and `S-prop:current-terms` prove of them: one
  statement, implied by the source's.  The two estimates whose proofs are reductions to those
  properties, `S-prop:bare-from-top` and `S-prop:current-total`, are stated and proved here for
  every symbol with the properties.
* **Amplitudes.**  As in `Core/GaussianTotal.lean`, the amplitude is one component `c ∈ ℂ^4` of the
  source's `B̂ ∈ (𝔤^c)^4` in an orthonormal basis of `𝔤`, `‖B̂‖² = nsq c`, and the forms are those
  of the source divided by `|T^{(k)}|`.
* **`2`-forms.**  The curvature `ĉ(l)` is indexed by all pairs `(μ, ν)`, with `‖ĉ‖² = ½ Σ_{μν}`;
  so the form of a symbol `Ψ` of `2`-forms is `½ ĉ^* Ψ ĉ`, and `Ψ = 1` gives `‖ĉ(l)‖²`.  The
  source's `Ψ̃_0` acts on `ran d̂`, where `ĉ(l)` lies; a symbol on the whole space with the same
  restriction (for instance `c ln(1/|ξ|²)` on the complement) has the same form and the same bound
  of `R_0`.  The diagonal unitary of `S-eq:bare-from-top-definition` which moves the phases of the
  `2`-forms commutes with the multiple of `1`, so the predicate holds for the conjugated symbol.

## References

* Supplement `S-prop:one-loop-window` (Steps 1–3, `S-eq:window-identity`,
  `S-eq:window-estimate`), `S-prop:top-level`, `S-prop:bare-from-top`
  (`S-eq:bare-from-top-definition`, `S-eq:bare-from-top`), `S-prop:bare-polarisation`
  (`S-eq:bare-polarisation`), `S-prop:current-total`, `S-prop:current-terms`, `S-lem:level-sums`,
  `S-lem:alias-summability`, `S-lem:infinite-volume`.
-/

open Filter Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The form of the bare polarisation seen from the level `k` -/

/-- **The form of the bare functional seen from the level `k`** (Supplement
`S-eq:bare-from-top-definition`, divided by `|T^{(k)}|`): for a symbol `Ψ` of `2`-forms,
`Σ_l ½ ĉ(l)^* Ψ(a_0(p + l)) ĉ(l)`, the sum over the aliases `p + l`, `l = 2πm`, `m ∈ box r`, of the
curvatures `ĉ(l)` of the minimiser (`aliasCurvature`), with the bare momenta `a_0(p + l)`,
`a_0 = (2r + 1)⁻¹ = L^{-k}`.  The factor `½` makes `½ ĉ^* ĉ = ‖ĉ‖² = Σ_{μ<ν} |ĉ_{μν}|²`. -/
def bareFromTopForm (Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (r : ℕ)
    (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) : ℂ :=
  ∑ m ∈ box r, (1 / 2 : ℂ) * (star (fun x : Fin 4 × Fin 4 ↦ aliasCurvature r p c m x.1 x.2) ⬝ᵥ
    (Ψ (((2 * r + 1 : ℕ) : ℝ)⁻¹ • shift p m) *ᵥ fun x ↦ aliasCurvature r p c m x.1 x.2))

/-- **The form of the bare polarisation** (Supplement `S-prop:bare-polarisation`,
`S-eq:bare-polarisation`): `Ψ(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with
`sup_{ξ ∈ [-π, π]^4 \ 0} ‖R_0(ξ)‖ < ∞`, `|ξ|² = Σ_μ ξ_μ²`.  The norm is the operator norm of
`ℂ^{4×4}`. -/
def IsBarePolarisationSymbol (c : ℝ)
    (Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  ∃ C : ℝ, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → (∀ μ, |ξ μ| ≤ Real.pi) →
    ‖Ψ ξ - ((c * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) • 1‖ ≤ C

/-- `|x^* A x| ≤ ‖A‖ |x|²` for a square matrix `A` over any finite index type, with the operator
norm of `ℓ²`. -/
theorem norm_star_dotProduct_mulVec_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * ∑ i, ‖x i‖ ^ 2 := by
  set e := (EuclideanSpace.equiv ι ℂ).symm
  have hx : ∑ i, ‖x i‖ ^ 2 = ‖e x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hip : star x ⬝ᵥ (A *ᵥ x) = inner ℂ (e x) (e (A *ᵥ x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hip, hx, sq, ← mul_assoc]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm ‖e x‖]
  exact mul_le_mul_of_nonneg_right (l2_opNorm_mulVec A (e x)) (norm_nonneg _)

/-- `|ln x| ≤ 8 x^{1/8} + ln C` for `x > 0` with `x⁻¹ ≤ C`, `C ≥ 1`: the logarithm grows more
slowly than any power at infinity, and is bounded below by `-ln C`. -/
theorem abs_log_le_rpow_add_log {x C : ℝ} (hx : 0 < x) (hC : 1 ≤ C) (hxC : x⁻¹ ≤ C) :
    |Real.log x| ≤ 8 * x ^ (1 / 8 : ℝ) + Real.log C := by
  have h8 : 0 ≤ 8 * x ^ (1 / 8 : ℝ) := by positivity
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  rcases le_or_gt 1 x with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 8)
    linarith [show x ^ (1 / 8 : ℝ) / (1 / 8) = 8 * x ^ (1 / 8 : ℝ) by ring]
  · rw [abs_of_neg (Real.log_neg hx h1), ← Real.log_inv]
    linarith [Real.log_le_log (inv_pos.2 hx) hxC]

section Alias

variable {r : ℕ} {p : Fin 4 → ℝ}

/-- **`Σ_l ‖ĉ(l)‖² = Δ̂_k(p)[c]`** (Supplement `S-lem:alias-summability`(i)): the squared norms of
the curvatures of the minimiser at the aliases add up to the minimal form, the energy of the
minimiser (`fibreEnergy_aliasMinimiser`). -/
theorem sum_sq_aliasCurvatureNorm (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    ∑ m ∈ box r, aliasCurvatureNorm r p c m ^ 2 = (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re := by
  simp only [sq_aliasCurvatureNorm, ← fibreEnergy_aliasMinimiser r hp hp0 c, fibreEnergy]

/-- **The squared form of `S-eq:alias-summability`**: for `α ∈ [0, 1)`,
`Σ_l |p + l|^{2α} ‖ĉ(l)‖² ≤ C(α)² |c|²`, from `Σ_l |p + l|^α ‖ĉ(l)‖ ≤ C(α) |c|`
(`sum_rpow_mul_aliasCurvatureNorm_le`), the terms being nonnegative. -/
theorem sum_rpow_mul_sq_aliasCurvatureNorm_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    ∑ m ∈ box r, (∑ μ, shift p m μ ^ 2) ^ α * aliasCurvatureNorm r p c m ^ 2 ≤
      aliasConst α ^ 2 * nsq c := by
  have hnn : ∀ m ∈ box r,
      0 ≤ (∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m :=
    fun m _ ↦ mul_nonneg (by positivity) (aliasCurvatureNorm_nonneg ..)
  calc _ = ∑ m ∈ box r, ((∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
    _ ≤ (∑ m ∈ box r, (∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg hnn
    _ ≤ (aliasConst α * √(nsq c)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg hnn)
          (sum_rpow_mul_aliasCurvatureNorm_le r hα₀ hα₁ hp hp0 c) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (nsq_nonneg c)]

/-- `ĉ(l)^* ĉ(l) = 2 ‖ĉ(l)‖²`, the form of `1` on the curvature indexed by all pairs `(μ, ν)`. -/
theorem star_aliasCurvature_dotProduct (c : Fin 4 → ℂ) (m : Fin 4 → ℤ) :
    star (fun x : Fin 4 × Fin 4 ↦ aliasCurvature r p c m x.1 x.2) ⬝ᵥ
        (fun x ↦ aliasCurvature r p c m x.1 x.2) =
      ((2 * aliasCurvatureNorm r p c m ^ 2 : ℝ) : ℂ) := by
  rw [aliasCurvatureNorm, Real.sq_sqrt (by positivity), dotProduct, Fintype.sum_prod_type]
  push_cast
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  ring

/-- `|ĉ(l)|² = 2 ‖ĉ(l)‖²` for the curvature indexed by all pairs `(μ, ν)`. -/
theorem sum_norm_sq_aliasCurvature (c : Fin 4 → ℂ) (m : Fin 4 → ℤ) :
    ∑ x : Fin 4 × Fin 4, ‖aliasCurvature r p c m x.1 x.2‖ ^ 2 =
      2 * aliasCurvatureNorm r p c m ^ 2 := by
  rw [aliasCurvatureNorm, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  ring

end Alias

/-- **The bare functional seen from the level `k`** (Supplement `S-prop:bare-from-top`,
`S-eq:bare-from-top`, divided by `|T^{(k)}|`): for a symbol `Ψ` of the form of
`S-prop:bare-polarisation` with the coefficient `c₀` and a compact set `𝒦` of momenta which does
not contain `0`, there is a number `C_F ≥ 0` such that for every `k`, with `2r + 1 = L^k`, every
`p ∈ 𝒦 ∩ [-π, π]^4` and every amplitude `c`,
`|Σ_l ½ ĉ(l)^* Ψ(a_0(p + l)) ĉ(l) - c₀ ln(1/η_k²) Δ̂_k(p)[c]| ≤ C_F |c|²`, `η_k = (2r + 1)⁻¹`.

The source states the bound with a number `C_F(p)` for each momentum `p ≠ 0` of `T^{(k)}`, which
depends on `p` through `|ln |p||` only, and takes its supremum over a compact set in Step 3 of
`S-prop:one-loop-window`; the statement here gives the uniform bound on every compact set of
`p ≠ 0` of `[-π, π]^4`, which contains the source's (`𝒦 = {p}`) and is the form Step 3 uses.

The proof is the source's: `ln(1/|ξ|²) = ln(1/η_k²) + ln(1/|p + l|²)`; the first term gives
`c₀ ln(1/η_k²) Σ_l ‖ĉ(l)‖² = c₀ ln(1/η_k²) Δ̂_k(p)[c]` (`S-lem:alias-summability`(i),
`sum_sq_aliasCurvatureNorm`); the second is at most
`|c₀| Σ_l (8 |p + l|^{1/4} + ln D) ‖ĉ(l)‖² ≤ |c₀| (8 C(1/8)² + C(0)² ln D) |c|²`, where
`|p|⁻² ≤ D` on `𝒦` and `|p + l|² ≥ π²` for `l ≠ 0` (`S-eq:alias-summability`,
`sum_rpow_mul_sq_aliasCurvatureNorm_le`); and `R_0` contributes at most
`sup ‖R_0‖ Σ_l ‖ĉ(l)‖² ≤ sup ‖R_0‖ C(0)² |c|²`.  The source bounds the last sum by
`γ'_1 |v(p)|² |c|²` (`S-eq:coarse-action-bounds`); the bound by `C(0)²` comes from the same
summability.  It uses no
result of Core `sec:variational`: the lift of the bare polarisation to the level `k`
(`S-lem:level-lift`(iv), which rests on Core `thm:background-field` and `lem:minimal-sums`) is part
of Steps 1–2 (`exists_gaussianTotal_symbol_sub_windowForms_le`), not of this statement. -/
theorem exists_norm_bareFromTopForm_sub_le {c₀ : ℝ}
    {Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hΨ : IsBarePolarisationSymbol c₀ Ψ) {𝒦 : Set (Fin 4 → ℝ)} (h𝒦 : IsCompact 𝒦)
    (h0 : (0 : Fin 4 → ℝ) ∉ 𝒦) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ r : ℕ, ∀ p ∈ 𝒦, (∀ μ, |p μ| ≤ Real.pi) → ∀ c : Fin 4 → ℂ,
      ‖bareFromTopForm Ψ r p c -
          ((c₀ * Real.log (((2 * r + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
            (star c ⬝ᵥ (minimalSymbol r p *ᵥ c))‖ ≤ CF * nsq c := by
  obtain ⟨C, hC⟩ := hΨ
  have hpos {q : Fin 4 → ℝ} (hq : q ≠ 0) : 0 < ∑ μ, q μ ^ 2 := by
    obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hq
    have hμ : q μ ≠ 0 := hμ
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (q ν)) (Finset.mem_univ μ))
  -- `|p|⁻²` is bounded on `𝒦`
  have hcont : ContinuousOn (fun q : Fin 4 → ℝ ↦ (∑ μ, q μ ^ 2)⁻¹) 𝒦 := by
    have hc : Continuous fun q : Fin 4 → ℝ ↦ ∑ μ, q μ ^ 2 := by fun_prop
    refine hc.continuousOn.inv₀ fun q hq ↦ (hpos ?_).ne'
    rintro rfl
    exact h0 hq
  obtain ⟨D, hD⟩ := h𝒦.exists_bound_of_continuousOn hcont
  set D' := max D 1
  set C' := max C 0
  have hD' : 1 ≤ D' := le_max_right _ _
  have hlogD' : 0 ≤ Real.log D' := Real.log_nonneg hD'
  refine ⟨|c₀| * (8 * aliasConst (1 / 8) ^ 2 + Real.log D' * aliasConst 0 ^ 2) +
    C' * aliasConst 0 ^ 2, by positivity, fun r p hp hpπ c ↦ ?_⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact h0 hp
  set n : ℝ := ((2 * r + 1 : ℕ) : ℝ) with hn_def
  have hn : 0 < n := by positivity
  set x : (Fin 4 → ℤ) → ℝ := fun m ↦ ∑ μ, shift p m μ ^ 2 with hx_def
  set N : (Fin 4 → ℤ) → ℝ := fun m ↦ aliasCurvatureNorm r p c m ^ 2
  set a : (Fin 4 → ℤ) → Fin 4 × Fin 4 → ℂ := fun m y ↦ aliasCurvature r p c m y.1 y.2
  -- the aliases stay away from `0`
  have hx {m : Fin 4 → ℤ} : 0 < x m ∧ (x m)⁻¹ ≤ D' := by
    by_cases hm0 : m = 0
    · subst hm0
      have hx0 : x 0 = ∑ μ, p μ ^ 2 := by simp [hx_def, shift]
      rw [hx0]
      have := hD p hp
      rw [Real.norm_eq_abs] at this
      exact ⟨hpos hp0, (le_abs_self _).trans (this.trans (le_max_left _ _))⟩
    · have h1 : 1 ≤ ∑ μ, (m μ : ℝ) ^ 2 := by
        obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hm0
        have hμ' : (1 : ℝ) ≤ |(m μ : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hμ
        exact ((one_le_sq_iff_one_le_abs _).2 hμ').trans
          (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (m ν : ℝ)) (Finset.mem_univ μ))
      have hπ : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hxm : 1 ≤ x m :=
        le_trans (by nlinarith) (pi_sq_mul_sum_sq_le_sum_shift_sq hpπ m)
      exact ⟨by linarith, (inv_le_one_of_one_le₀ hxm).trans hD'⟩
  -- the bare momenta `a_0 (p + l)` lie in `[-π, π]^4 \ 0`
  have hξsum (m : Fin 4 → ℤ) : ∑ μ, (n⁻¹ • shift p m) μ ^ 2 = n⁻¹ ^ 2 * x m := by
    simp [hx_def, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hξ0 (m : Fin 4 → ℤ) : n⁻¹ • shift p m ≠ 0 := by
    intro h
    have := hξsum m
    rw [h] at this
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    have := hx (m := m)
    nlinarith [pow_pos (inv_pos.2 hn) 2]
  have hξπ {m : Fin 4 → ℤ} (hm : m ∈ box r) (μ : Fin 4) :
      |(n⁻¹ • shift p m) μ| ≤ Real.pi := by
    have hmμ : |(m μ : ℝ)| ≤ r := by
      rw [← Int.cast_abs]
      exact_mod_cast mem_box hm μ
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
    calc |shift p m μ| ≤ |p μ| + 2 * Real.pi * |(m μ : ℝ)| := by
          simp only [shift]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      _ ≤ Real.pi + 2 * Real.pi * r := by gcongr; exact hpπ μ
      _ = n * Real.pi := by rw [hn_def]; push_cast; ring
  -- one alias: `½ ĉ^* Ψ ĉ - c₀ ln(1/η²) ‖ĉ‖² = ½ ĉ^* R_0 ĉ - c₀ ln |p + l|² ‖ĉ‖²`
  have hterm {m : Fin 4 → ℤ} (hm : m ∈ box r) :
      ‖(1 / 2 : ℂ) * (star (a m) ⬝ᵥ (Ψ (n⁻¹ • shift p m) *ᵥ a m)) -
          ((c₀ * Real.log (n ^ 2) : ℝ) : ℂ) * (N m : ℂ)‖ ≤
        (|c₀| * (8 * x m ^ (1 / 8 : ℝ) + Real.log D') + C') * N m := by
    obtain ⟨hxm, hxD⟩ := hx (m := m)
    set ξ := n⁻¹ • shift p m
    set E := Ψ ξ - ((c₀ * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) • 1
    have hE : ‖E‖ ≤ C' := (hC ξ (hξ0 m) (hξπ hm)).trans (le_max_left _ _)
    have hlog : Real.log (1 / ∑ μ, ξ μ ^ 2) = Real.log (n ^ 2) - Real.log (x m) := by
      rw [hξsum, one_div, mul_inv, inv_pow, inv_inv,
        Real.log_mul (by positivity) (inv_ne_zero hxm.ne'), Real.log_inv, sub_eq_add_neg]
    have haa : star (a m) ⬝ᵥ a m = ((2 * N m : ℝ) : ℂ) := star_aliasCurvature_dotProduct c m
    have hsplit : (1 / 2 : ℂ) * (star (a m) ⬝ᵥ (Ψ ξ *ᵥ a m)) -
        ((c₀ * Real.log (n ^ 2) : ℝ) : ℂ) * (N m : ℂ) =
        (1 / 2 : ℂ) * (star (a m) ⬝ᵥ (E *ᵥ a m)) - ((c₀ * Real.log (x m) : ℝ) : ℂ) * (N m : ℂ) := by
      have : Ψ ξ = E + ((c₀ * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) • 1 := by
        rw [sub_add_cancel]
      rw [this, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, haa, hlog]
      push_cast
      ring
    rw [hsplit]
    have hNm : 0 ≤ N m := sq_nonneg _
    have hEa : ‖star (a m) ⬝ᵥ (E *ᵥ a m)‖ ≤ C' * (2 * N m) := by
      refine (norm_star_dotProduct_mulVec_le_sum E (a m)).trans ?_
      rw [show ∑ y, ‖a m y‖ ^ 2 = 2 * N m from sum_norm_sq_aliasCurvature c m]
      exact mul_le_mul_of_nonneg_right hE (by positivity)
    have hl := abs_log_le_rpow_add_log hxm hD' hxD
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hNm]
    norm_num
    nlinarith [abs_nonneg c₀, mul_le_mul_of_nonneg_left hl (abs_nonneg c₀)]
  -- the sum over the aliases
  have hΔ : star c ⬝ᵥ (minimalSymbol r p *ᵥ c) = ((∑ m ∈ box r, N m : ℝ) : ℂ) := by
    rw [← ofReal_re_minimalSymbol_form, sum_sq_aliasCurvatureNorm hpπ hp0 c]
  have hS1 := sum_rpow_mul_sq_aliasCurvatureNorm_le (r := r) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num) hpπ hp0 c
  have hS0 := sum_rpow_mul_sq_aliasCurvatureNorm_le (r := r) le_rfl (by norm_num) hpπ hp0 c
  simp only [Real.rpow_zero, one_mul] at hS0
  rw [hΔ, Complex.ofReal_sum, Finset.mul_sum, bareFromTopForm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm ↦ hterm hm).trans ?_)
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have hC'0 : 0 ≤ C' := le_max_right _ _
  gcongr

/-! ### The total of the terms of the current -/

/-- **The form of the total of the terms of the current** (Supplement `S-prop:current-total`,
divided by `|T^{(k)}|`): `|T^{(k)}|⁻¹ Σ_{m=1}^k R_m(V_m)` with the forms `R_m` of the levels
(`symbolForm`, `S-eq:level-form-symbol`) of the symbols `r_m = R_{m-1}`, read at the momenta `θ`
of `T^{(m)}` in its units, on the fields `V_m` of the levels which the plane wave `c e^{ip·y}` of
momentum `p = momentum q` of `T^{(k)}` induces (`levelField`). -/
def currentTotalForm (S : Scales) (k : ℕ) (R : ℕ → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ)
    (q : Site (S.cellNum k)) (c : Fin 4 → ℂ) : ℂ :=
  ((S.cellNum k : ℂ) ^ 4)⁻¹ *
    ∑ j : Fin k, symbolForm (fun θ ↦ R j (momentum θ)) (levelField S k (j + 1) q c)

/-- **The bounds of the symbol of a term of the current** (Supplement `S-prop:current-terms` and
steps (e), (f) of its proof): the symbol `R = Π^{(j)}_𝒥` annihilates the gradients on both sides,
`R(θ) v(θ) = 0 = v(θ)^* R(θ)` with `v(θ) = (e^{iθ_μ} - 1)_μ`, and `‖R(θ)‖ ≤ C |θ|³` for `|θ| ≤ π`,
`‖R(θ)‖ ≤ C` for all `θ`, with `|θ|² = Σ_μ θ_μ²`. -/
structure IsCurrentTermSymbol (R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) : Prop where
  /-- The symbol annihilates the pure gauge fields, on both sides (steps (e), (f), the symbol
  being Hermitian). -/
  annihilates : ∀ θ, (R θ).Annihilates (d1sym θ)
  /-- `‖R(θ)‖ ≤ C |θ|³` for `|θ| ≤ π`. -/
  norm_le_cube : ∀ θ, ∑ μ, θ μ ^ 2 ≤ Real.pi ^ 2 → ‖R θ‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (3 / 2 : ℝ)
  /-- `‖R(θ)‖ ≤ C` for all `θ`. -/
  norm_le : ∀ θ, ‖R θ‖ ≤ C

/-- **The constant `C_𝒥` of `S-prop:current-total`**: `π² C(1/4)² C_R / (4(1 - L^{-1/2}))` with
`C_R = π^{1/2} C`, the source's `π^{5/2} C(1/4)² C / (4(1 - L^{-1/2}))`. -/
def currentTotalConst (L : ℕ) (C : ℝ) : ℝ :=
  Real.pi ^ 2 * aliasConst (1 / 4) ^ 2 * (C * (Real.pi ^ 2) ^ (1 / 4 : ℝ)) /
    (4 * (1 - (L : ℝ) ^ (-(2 * (1 / 4 : ℝ)))))

theorem currentTotalConst_nonneg {L : ℕ} (hL : 1 < L) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ currentTotalConst L C := by
  have : (L : ℝ) ^ (-(2 * (1 / 4 : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL) (by norm_num)
  unfold currentTotalConst
  exact div_nonneg (by positivity) (by linarith)

/-- **The symbol of a term of the current has the relations `S-eq:level-symbols`** with `α = 1/4`,
`C_R = π^{1/2} C` and `ε = 0` on the momenta of a level (the proof of Supplement
`S-prop:current-total`, "The symbols"): `|θ|³ ≤ π^{1/2} |θ|^{5/2}` for `|θ| ≤ π` and
`1 ≤ π^{1/2} |θ|^{5/2}` for `|θ| ≥ π`. -/
theorem IsCurrentTermSymbol.isLevelSymbol {R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ}
    (hR : IsCurrentTermSymbol R C) (hC : 0 ≤ C) (K : ℕ) [NeZero K] :
    IsLevelSymbol (fun θ : Site K ↦ R (momentum θ)) (1 / 4) (C * (Real.pi ^ 2) ^ (1 / 4 : ℝ))
      0 := by
  refine ⟨fun θ ↦ hR.annihilates _, fun θ _ ↦ ?_⟩
  set s := ∑ μ, momentum θ μ ^ 2
  have hs : 0 ≤ s := by positivity
  have hπ : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [add_zero, show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num, mul_assoc]
  rcases le_total s (Real.pi ^ 2) with h | h
  · refine (hR.norm_le_cube _ h).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [show (3 / 2 : ℝ) = 1 / 4 + 5 / 4 by norm_num, Real.rpow_add' hs (by norm_num)]
    gcongr
  · refine (hR.norm_le _).trans (le_mul_of_one_le_right hC ?_)
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hπ (by norm_num))
      (Real.one_le_rpow (hπ.trans h) (by norm_num))

/-- **The total of the terms of the current** (Supplement `S-prop:current-total`, divided by
`|T^{(k)}|`): for symbols `R_j` with the bounds of `S-prop:current-terms` with a constant `C ≥ 0`,
`|T^{(k)}|⁻¹ |Σ_{m=1}^k R_m(V_m)| ≤ C_𝒥 ‖B̂‖²`, with `C_𝒥` independent of `k` and of the torus
(`currentTotalConst`), for every momentum `p ≠ 0` of `T^{(k)}`.  The proof is the source's:
the symbols have the relations `S-eq:level-symbols` with `α = 1/4` and `ε = 0`
(`IsCurrentTermSymbol.isLevelSymbol`), and `S-lem:level-sums` (`norm_sum_symbolForm_levelField_le`)
gives the bound.  `S-prop:current-terms`, whose proof rests on Core `def:unit-form`, enters only
through the hypothesis on `R`, which
Steps 1–2 supply (`exists_gaussianTotal_symbol_sub_windowForms_le`). -/
theorem norm_currentTotalForm_le (S : Scales) {k : ℕ} (hk : k ≤ S.mT + S.k)
    {R : ℕ → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ j, IsCurrentTermSymbol (R j) C) {q : Site (S.cellNum k)} (hq : q ≠ 0)
    (c : Fin 4 → ℂ) :
    ‖currentTotalForm S k R q c‖ ≤ currentTotalConst S.L C * nsq c := by
  have hK : (0 : ℝ) < (S.cellNum k : ℝ) ^ 4 := pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 4
  have h := norm_sum_symbolForm_levelField_le S hk (fun j : Fin k ↦ fun θ ↦ R j (momentum θ))
    (by norm_num) (by norm_num) (by positivity) le_rfl
    (fun j ↦ (hR j).isLevelSymbol hC (S.cellNum (j + 1))) hq c
  rw [currentTotalForm, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hK]
  refine h.trans_eq ?_
  simp only [mul_zero, zero_div, add_zero, currentTotalConst]
  ring

/-! ### Steps 1–2: the decomposition of the Gaussian total -/

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The terms of the current** (Supplement `S-prop:current-terms`, with steps (e), (f) of its
proof): there is a constant `C ≥ 0`, depending on `L` and `G` only, such that in the regime, for
every level `j`, the symbol `Π^{(j)}_𝒥` of the term of the current
(`ZeroCouplingSetting.currentTermSymbol`) annihilates the gradients on both sides and has
`‖Π^{(j)}_𝒥(θ)‖ ≤ C |θ|³` for `|θ| ≤ π` and `‖Π^{(j)}_𝒥(θ)‖ ≤ C` for all `θ`
(`IsCurrentTermSymbol`).  The source's constant comes from the constants of the propagators of the
core at `U = 1`, which depend on `L` and `G` only.  The symbols are the limits of the coset sums,
which exist by `ZeroCouplingSetting.tendsto_currentWindowSymbol`; at `θ = 0` the symbol is `0`
(`ZeroCouplingSetting.currentTermSymbol_zero`). -/
theorem ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∀ j, IsCurrentTermSymbol (P.currentTermSymbol j) C := by
  sorry

/-- **Steps 1–2 of the one-loop window** (Supplement `S-prop:one-loop-window`, Step 1:
`S-eq:window-identity` on each torus; Step 2: its limit along the chain), with the symbols of the
three functionals and their properties: there is a symbol `Ψ` of the bare polarisation
(`S-prop:bare-polarisation`, `IsBarePolarisationSymbol` with the one-loop coefficient `c`), and in
the regime there are symbols `R_j = Π^{(j)}_𝒥` of the terms of the current with the bounds of
`S-prop:current-terms` with one constant, and for every compact set `𝒦` of momenta with `p ≢ 0`
and `2p ≢ 0` modulo `2π` a number `C_T` (`S-prop:top-level`) such that for every step `n + 1` and
`p ∈ 𝒦` there is a matrix `T = Π_{F_{n+1}}(p)` with `‖T‖ ≤ C_T` and numbers `ε(m) → 0` with
`|c^* Π̂_ℒ(p) c - (c^* T c + Π_{-F_0}[c] + Π_{𝒥}[c])| ≤ ε(m) |c|²`
on every torus `𝕋_m` of the chain which admits the step and on which `p` is a momentum, for every
amplitude `c`, with the forms `bareFromTopForm` and `currentTotalForm` of the source.

This composes, in the form in which Step 3 uses them, the following steps of the source:
* Step 1: `S-prop:gaussian-total` (`ℒ_k = Σ_{j<k} log Z^{(j)} + const`), the gauge invariance of
  `Z^{(j)}` and `S-lem:level-lift`(i) (the passage to `U(τ) = e^{i a_0 𝓗_k(τB)}`), the
  decomposition into the Bloch cosets of `p` and the telescoping by `S-eq:current-term`
  (`sum_sum_log_eq_sumBlochLevelFunctional_add`, `Core/OneLoopCosets.lean`);
* Step 2: the block of the cosets `ℤp` tends to `0`; the coset sums of `F_k` converge to
  `Π_{F_k}(p)` (the proof of `S-prop:top-level`); those of `-F_0` and `𝒥^{(j)}` are read on the
  lifts `a_0 H_k B`, `a_{j+1} Q_{j+1} H_k B` (`S-lem:level-lift`(iv)) and converge to the alias
  sums (`S-lem:infinite-volume`, `tendsto_finiteVolumeSum`);
* the properties of the limits: `S-prop:top-level` (`‖Π_{F_k}(p)‖ ≤ C_T(𝒦)`),
  `S-prop:bare-polarisation` and `S-prop:current-terms` (with steps (e), (f) of its proof).

**Status.**  `S-lem:level-lift`(i) and (iv) are proved
(`eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`,
`polarisationForm_comp_chainMinimiser`), and Core `thm:background-field` at the trivial base is
available
(`RetainedVariational.exists_trivialBackgroundField`).  The Landau-gauge configuration `U(τ)` is
defined (`ZeroCouplingSetting.chainLandauConfig`), and the decomposition of the terms `log Z^{(j)}`
over the Bloch cosets at it, with its telescoping, is proved
(`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add`).  The operators of the levels on
our lattice are defined (`Core/LevelOperators.lean`), and the telescoping holds at them at
`U(B)`, all translations being read from those of `T^{(n+1)}`
(`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`); at `U(B)`
they commute with `T_p` (`eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig`),
and the composite of the steps is the compression of `L^{2j} Q_j(U(B))`
(`eventually_seqComp_chainLevelStep_chainLandauConfig`).  The coarse gauge averages `P̃_j` are
defined, with `P̃_j P̃_jᵀ = 1` and `Q̃_j D̄_j = D̄_{j+1} P̃_j` (`Core/LevelGaugeAverage.lean`), and
the hypotheses `S-eq:linear-setting` hold on the cosets at `U(B)`
(`eventually_isLinearGaugeSetting_chainLandauConfig`), so that the terms of the current are the
defects of the one-loop factors
(`eventually_levelBlochCurrentTerm_eq_sub_log_levelBlochOneLoopFactor`); the open conditions behind
them are named sorried theorems (`Core/LevelLinearSetting.lean`).  The parts of the window
identity are defined as functions of the fields of `T^{(n+1)}`, and the identity holds for their
symbols at the plane waves (`ZeroCouplingSetting.polarisationSymbol_gaussianTotal_eq_window`), from
their regularity (`ZeroCouplingSetting.contDiffAt_windowFunctional`,
`ZeroCouplingSetting.contDiffAt_windowCurrentTerm`, sorried).  The symbols `Π_{F_k}(p)` and
`Π^{(j)}_𝒥` are defined as the limits of the coset sums along the chain
(`ZeroCouplingSetting.topLevelSymbol`, `ZeroCouplingSetting.currentTermSymbol`); the convergence
(`ZeroCouplingSetting.tendsto_topWindowSymbol`, `ZeroCouplingSetting.tendsto_currentWindowSymbol`),
`S-prop:top-level` (`ZeroCouplingSetting.exists_norm_topLevelSymbol_le`) and
`S-prop:current-terms` (`ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol`) are
stated for them, sorried.  What is not formalised is the bare symbol `Ψ̃_0` with
`S-prop:bare-polarisation`, the rest of Step 2 (the block of `ℤp` tends to `0`, and the coset sums
of `-F_0` and `𝒥_k` are read on the lifts of the levels), and the proofs of the statements above.
It is left as a sorry.

**Deviation.**  The source's symbols are definite objects; they are existentially quantified here.
`Π_{F_k}(p)` and `Π^{(j)}_𝒥` are now defined (`ZeroCouplingSetting.topLevelSymbol`,
`ZeroCouplingSetting.currentTermSymbol`), and the proof from Step 2 is to take them for `T` and
`R`; `Ψ̃_0` is not yet defined.  The statement is implied by the source's. -/
theorem exists_gaussianTotal_symbol_sub_windowForms_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      IsBarePolarisationSymbol G.oneLoopCoefficient Ψ ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CJ : ℝ, 0 ≤ CJ ∧
        ∃ R : ℕ → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ, (∀ j, IsCurrentTermSymbol (R j) CJ) ∧
        ∀ 𝒦 : Set (Fin 4 → ℝ), IsCompact 𝒦 →
          (∀ p ∈ 𝒦, (fun i ↦ (p i : Real.Angle)) ≠ 0 ∧
            (fun i ↦ ((2 * p i : ℝ) : Real.Angle)) ≠ 0) →
          ∃ CT : ℝ, 0 ≤ CT ∧ ∀ n : ℕ, ∀ p ∈ 𝒦, ∃ T : Matrix (Fin 4) (Fin 4) ℂ, ‖T‖ ≤ CT ∧
            ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
              ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
                ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
                  ∀ c : Fin 4 → ℂ,
                    ‖star c ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m) (planeWave q) *ᵥ c) -
                        (star c ⬝ᵥ (T *ᵥ c) + bareFromTopForm Ψ (Blocks.half L (n + 1)) p c +
                          currentTotalForm (P.chainScales n m) (n + 1) R q c)‖ ≤
                      ε m * nsq c := by
  -- Step 1: the normalisations `Z^{(j)}` at `U_{n+1}(e^{iτB})` are those at the configuration
  -- `U(τ)` in the Landau gauge, which commutes with the translations fixing `p`, so that each
  -- `log Z^{(j)}` splits over the Bloch cosets of `p` (the translations of `T^{(n+1)}` read on
  -- the levels by `levelTranslationHom`), and the sum telescopes by the abstract coset machinery
  have _ := @eventually_log_levelNormalisation_levelLandauConfig_eq_add_sum.{0}
  have _ := @eventually_sum_log_levelNormalisation_chainMinimiser_eq_add.{0, 0, 0}
  have _ := @ZeroCouplingSetting.centre_levelTranslationHom_eq_centre_last
  -- the same telescoping at the operators of the levels: `h(U)`, `Q̃_j`, `D̄_j` as real maps of the
  -- `𝔤`-valued forms, which commute with the translations fixing the configurations, so that the
  -- terms of the current are the defects of the one-loop factors, `h(U)` being symmetric
  have _ := @ZeroCouplingSetting.sum_log_levelNormalisation_eq_add_levelBlochFunctional.{0}
  have _ := @isIntertwiningMap_gaugeInvariantHessian.{0, 0}
  have _ := @isIntertwiningMap_levelStep.{0, 0}
  have _ := @isIntertwiningMap_levelGaugeAction.{0, 0}
  have _ := @seqComp_levelStep
  have _ := @isSymmetric_gaugeInvariantHessian
  -- the translations of the levels read from those of `T^{(n+1)}` (`ψ_j = L φ_j`), with the
  -- telescoping at the operators of the levels at `U(B)`; at `U(B)` the operators commute with
  -- `T_p`, and the composite of the real steps is the compression of `L^{2j} Q_j(U(B))`
  have _ := @eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional.{0}
  have _ := @eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig.{0}
  have _ := @eventually_seqComp_chainLevelStep_chainLandauConfig
  -- the coarse gauge averages `P̃_j`, with `P_j P_jᵀ = 1` and `Q_j D = D̄_j P_j`; the hypotheses
  -- `S-eq:linear-setting` on the cosets `𝒪 ≠ ℤp` at `U(B)`, and with them the terms of the current
  -- as the defects of the one-loop factors of the steps (`S-cor:one-step`).  Next: the symbols of
  -- `F_j` and `log Z^{(j)}[h]` on the cosets, the limits of their polarisations at `U(τ)`
  have _ := @seqComp_levelGaugeAverage_comp_adjoint
  have _ := @seqComp_levelStep_comp_levelGaugeAction
  have _ := @eventually_isLinearGaugeSetting_chainLandauConfig.{0}
  have _ := @eventually_levelBlochCurrentTerm_eq_sub_log_levelBlochOneLoopFactor.{0}
  -- the window identity for the symbols of its parts at the plane waves, and the symbols
  -- `Π_{F_k}(p)`, `Π^{(j)}_𝒥` as the limits of the parts along the chain, which are `T` and `R`
  -- (Step 2: the convergence of the parts; next, the bare symbol `Ψ̃_0`)
  have _ := @ZeroCouplingSetting.polarisationSymbol_gaussianTotal_eq_window
  have _ := @ZeroCouplingSetting.tendsto_topWindowSymbol
  have _ := @ZeroCouplingSetting.tendsto_currentWindowSymbol
  have _ := @ZeroCouplingSetting.exists_norm_topLevelSymbol_le
  have _ := @ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol
  sorry

end CoreLean.WilsonLoop
