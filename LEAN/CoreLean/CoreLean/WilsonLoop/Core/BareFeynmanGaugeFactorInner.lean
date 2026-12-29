module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeContDiff
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorChannelBounds
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeVanishing
public import CoreLean.WilsonLoop.Core.MomentumMonomialInner

/-!
# The integrand of the factor of the Feynman gauge determinant on the inner region

Supplement `S-prop:bare-polarisation`, Step 3: "In the inner region `|ℓ| < 2|ξ|`, where
`a + a' ≤ 5|ξ|`, the bounds of Step 2 apply", where Step 2 bounds the five terms of the integrand
`I(ℓ, ξ)` by `Ca⁻²`, `C(a + a')²a⁻²a'⁻²`, `C(a + a')a⁻³`, `C(a + a')²(a⁻¹a'⁻³ + a⁻³a'⁻¹)` and
`C(a + a')²a⁻²a'⁻²`, with `|𝐇₁| ≤ C(a + a')` and `|(DᵀD)₁| ≤ C(a + a')`.

On the inner region `a + a' ≤ C|ξ|`, so every term is a weighted monomial `C|ξ|^j a^{-p} a'^{-q}`
with `j + 2 ≥ p + q` and `p, q ≤ 3`, and the substitution `ℓ = |ξ|λ` bounds it by
`C|ξ| Σ_{k ∈ {0, ±1}} d(ℓ + kξ)⁻³` (the points `ℓ ≡ -ξ` and `ℓ ≡ ξ` are the singular points of the
two channels).  This reading of Step 3, and the resulting pointwise bound of the integrand, are
ours: the source integrates the bounds of the terms directly.

The vertices of first order of the level Hessian and of the ghost operator `Dᵀ D` vanish at zero
momenta (`firstOrderVanishesAtZero_bareLevelHessianSymbols`,
`firstOrderVanishesAtZero_bareGhostSymbols`, in `Core/BareFeynmanGaugeVanishing.lean`).  With the
weight `w = ξ` of these vertices, the vertices of `S_D 𝒲` are weighted monomials of total degree
`-2` in the distances `d(ℓ + kξ)` (`isBigO_bareFeynmanGaugeFactorVertexAdd_mul`,
`isBigO_bareFeynmanGaugeFactorVertexSub_mul`), and the scaling bound of the monomials on the inner
region (`isBigO_pow_mul_momentumMonomial_innerRegularPairs`) gives the bound
`|ξ| Σ_k d(ℓ + kξ)⁻³` of the integrand.

## Main statements

* `isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_inner`: on the inner regular pairs near `0`,
  the integrand of the factor is `O(|ξ| Σ_{k ∈ {0, ±1}} d(ℓ + kξ)⁻³)`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3).
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Real Topology LinearMap.ModuleTopology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The integrand on the inner region -/

/-- Checks the exponent conditions of `isBigO_pow_mul_momentumMonomial_innerRegularPairs` for the
monomials of `{-1, 0, 1}` built from `Pi.single`. -/
local macro "inner_exponent" : tactic =>
  `(tactic| first
    | (simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
       norm_num [Pi.single_apply])
    | norm_num [Finset.sum_insert, Pi.single_apply])

/-- **The integrand of the factor of the Feynman gauge determinant on the inner region**
(Supplement `S-prop:bare-polarisation`, Step 3): near `0`, on the pairs `(ℓ, ξ)` with `ξ ≠ 0`,
`ℓ ∈ [-c|ξ|, c|ξ|]⁴` off the singular points `ℓ ≡ 0, ±ξ` (`innerRegularPairs`), the trace formula
of the factor family is `O(|ξ| Σ_{k ∈ {0, ±1}} d(ℓ + kξ)⁻³)`.

The vertices `𝐇₁`, `𝐇₁'` and `(Dᵀ D)₁`, `(Dᵀ D)₁'` are `O(|ξ|)` there: they are smooth and vanish
at zero momenta (`VertexSymbols.FirstOrderVanishesAtZero.isBigO_s₁`), and `|ℓ| ≤ 2|c||ξ|`
(`norm_fst_le_of_mem_innerRegularPairs`).  With this weight the vertices of `S_D 𝒲` are weighted
monomials `|ξ|^j a^{-p} a'^{-q}` with `j + 2 = p + q`
(`isBigO_bareFeynmanGaugeFactorSymbols_s₁_mul`, `isBigO_bareFeynmanGaugeFactorVertexAdd_mul`,
`isBigO_bareFeynmanGaugeFactorVertexSub_mul`), each `O(|ξ| Σ_k d(ℓ + kξ)⁻³)` on the inner region
(`isBigO_pow_mul_momentumMonomial_innerRegularPairs`). -/
theorem isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_inner (c : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ x.1 x.2)
      =O[𝓝[innerRegularPairs {-1, 0, 1} c] 0]
        fun x ↦ ‖x.2‖ * ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  set l := 𝓝[innerRegularPairs (ι := Fin 4) {-1, 0, 1} c] 0 with hl_def
  set T : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
    ‖x.2‖ * ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) with hT_def
  have hl := eventually_momentumDist_pos_innerRegularPairs (ι := Fin 4) (K := {-1, 0, 1}) c
  have h0 : (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  have h1 : (1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  have hm1 : (-1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by decide
  -- the momenta tend to `0`, and are `O(|ξ|)`
  have htfst : Tendsto (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ x.1) l
      (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (continuous_fst.tendsto' 0 0 rfl)
  have htsnd : Tendsto (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ x.2) l
      (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (continuous_snd.tendsto' 0 0 rfl)
  have hfst := htfst.isBigO_one ℝ
  have hsnd := htsnd.isBigO_one ℝ
  have hfstO : (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ ‖x.1‖) =O[l]
      fun x ↦ ‖x.2‖ :=
    ((isBigO_fst_innerRegularPairs (K := {-1, 0, 1}) c).mono inf_le_right).norm_left
  have hw : ∀ {x' : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4)}, (∀ x, ‖x' x‖ ≤ ‖x.1‖ + ‖x.2‖) →
      (fun x ↦ ‖x' x‖ + ‖x.2‖) =O[l] Prod.snd := fun hx' ↦
    (((isBigO_of_le l fun x ↦ by
      rw [norm_norm, Real.norm_of_nonneg (by positivity)]
      exact hx' x).trans (hfstO.add (isBigO_refl _ _))).add (isBigO_refl _ _)).trans
      (isBigO_refl _ _).norm_left
  have hplus : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      ‖x.1 + x.2‖ ≤ ‖x.1‖ + ‖x.2‖ := fun x ↦ norm_add_le _ _
  have hminus : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      ‖x.1 - x.2‖ ≤ ‖x.1‖ + ‖x.2‖ := fun x ↦ norm_sub_le _ _
  have hself : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      ‖x.1‖ ≤ ‖x.1‖ + ‖x.2‖ := fun x ↦ le_add_of_nonneg_right (norm_nonneg _)
  have htplus := htfst.add htsnd
  have htminus := htfst.sub htsnd
  simp only [add_zero, sub_zero] at htplus htminus
  -- the vertices which vanish at zero momenta are `O(|ξ|)`
  have hHc := isContDiff_bareLevelHessianSymbols hG (n := 1)
  have hΓc := isContDiff_bareGhostSymbols hG (n := 1)
  have hH := firstOrderVanishesAtZero_bareLevelHessianSymbols hG
  have hΓ := firstOrderVanishesAtZero_bareGhostSymbols hG
  have hH₁ := fun ν X ↦ (hH.isBigO_s₁ hHc one_ne_zero ν X htfst htsnd).trans (hw hself)
  have hH₁' := fun μ X ↦ (hH.isBigO_s₁' hHc one_ne_zero μ X htfst htsnd).trans (hw hself)
  have hH₁p := fun μ X ↦ (hH.isBigO_s₁' hHc one_ne_zero μ X htplus htsnd).trans (hw hplus)
  have hH₁m := fun ν X ↦ (hH.isBigO_s₁ hHc one_ne_zero ν X htminus htsnd).trans (hw hminus)
  have hΓ₁p := fun μ X ↦ (hΓ.isBigO_s₁' hΓc one_ne_zero μ X htplus htsnd).trans (hw hplus)
  have hΓ₁m := fun ν X ↦ (hΓ.isBigO_s₁ hΓc one_ne_zero ν X htminus htsnd).trans (hw hminus)
  -- the weighted monomials are `O(|ξ| Σ_k d(ℓ + kξ)⁻³)` on the inner region
  have hK : ({-1, 0, 1} : Finset ℤ).Nonempty := Finset.insert_nonempty _ _
  have hT₂ : ∀ {e : ℤ → ℝ}, (∀ k ∈ ({-1, 0, 1} : Finset ℤ), -3 ≤ e k) →
      (1 : ℝ) ≤ (2 : ℕ) + (∑ k ∈ ({-1, 0, 1} : Finset ℤ), e k + 3) →
      (fun x ↦ ‖x.2‖ * ‖x.2‖ * momentumMonomial {-1, 0, 1} e x) =O[l] T := fun he ht ↦
    ((isBigO_pow_mul_momentumMonomial_innerRegularPairs hK he c 2 ht).congr_right
      fun x ↦ by rw [Real.rpow_one]).congr_left fun x ↦ by rw [sq]
  have hT₁ : ∀ {e : ℤ → ℝ}, (∀ k ∈ ({-1, 0, 1} : Finset ℤ), -3 ≤ e k) →
      (1 : ℝ) ≤ (1 : ℕ) + (∑ k ∈ ({-1, 0, 1} : Finset ℤ), e k + 3) →
      (fun x ↦ ‖x.2‖ * momentumMonomial {-1, 0, 1} e x) =O[l] T := fun he ht ↦
    ((isBigO_pow_mul_momentumMonomial_innerRegularPairs hK he c 1 ht).congr_right
      fun x ↦ by rw [Real.rpow_one]).congr_left fun x ↦ by rw [pow_one]
  have hT₀ : ∀ {e : ℤ → ℝ}, (∀ k ∈ ({-1, 0, 1} : Finset ℤ), -3 ≤ e k) →
      (1 : ℝ) ≤ (0 : ℕ) + (∑ k ∈ ({-1, 0, 1} : Finset ℤ), e k + 3) →
      momentumMonomial {-1, 0, 1} e =O[l] T := fun he ht ↦
    ((isBigO_pow_mul_momentumMonomial_innerRegularPairs hK he c 0 ht).congr_right
      fun x ↦ by rw [Real.rpow_one]).congr_left fun x ↦ by rw [pow_zero, one_mul]
  -- the vertices of `S_D 𝒲`
  have hx : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x = x.1 + (0 : ℤ) • x.2 := fun x ↦ by simp
  have hxp : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x + x.2 = x.1 + (1 : ℤ) • x.2 := fun x ↦ by simp
  have hW₁ := fun ν X ↦ isBigO_bareFeynmanGaugeFactorSymbols_s₁_mul hl h0 h1 (q := Prod.fst) hx
    hxp ν X (hH₁ ν X).norm_right
  have hW₁' := fun μ X ↦ isBigO_bareFeynmanGaugeFactorSymbols_s₁'_mul hl h0 h1 (q := Prod.fst) hx
    hxp μ X (hH₁p μ X).norm_right
  have hW₂ : ∀ μ ν X, (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareFeynmanGaugeFactorSymbols hG).s₂ x.1 x.2 μ ν X)) =O[l] T := fun μ ν X ↦ by
    simp only [bareFeynmanGaugeFactorSymbols_s₂_eq_add]
    refine isBigO_cellMap_add
      ((isBigO_bareFeynmanGaugeFactorVertexAdd_mul hl hfst hsnd h0 μ ν X h1 (hH₁ ν X) (hH₁p μ X)
        (hΓ₁p μ X)).trans ?_)
      ((isBigO_bareFeynmanGaugeFactorVertexSub_mul hl hfst hsnd h0 μ ν X hm1 (hH₁' μ X)
        (hH₁m ν X) (hΓ₁m ν X)).trans ?_)
    · exact (((((hT₂ (by inner_exponent) (by inner_exponent)).add
        (hT₂ (by inner_exponent) (by inner_exponent))).add
        (hT₁ (by inner_exponent) (by inner_exponent))).add
        (hT₀ (by inner_exponent) (by inner_exponent))).add
        (hT₂ (by inner_exponent) (by inner_exponent))).add
        (hT₁ (by inner_exponent) (by inner_exponent))
    · exact ((((hT₂ (by inner_exponent) (by inner_exponent)).add
        (hT₂ (by inner_exponent) (by inner_exponent))).add
        (hT₁ (by inner_exponent) (by inner_exponent))).add
        (hT₂ (by inner_exponent) (by inner_exponent))).add
        (hT₁ (by inner_exponent) (by inner_exponent))
  -- the bubble and the tadpole
  generalize bareFeynmanGaugeFactorSymbols hG = W at hW₁ hW₁' hW₂ ⊢
  refine (isBigO_oneLoopSymbol_cells (σ := W) (x' := Prod.fst) (x := Prod.snd)
    (w₀ := fun _ ↦ 1) (w₀' := fun _ ↦ 1) (isBigO_const_const _ one_ne_zero _)
    (isBigO_const_const _ one_ne_zero _) hW₁ hW₁' hW₂).trans ?_
  simp only [one_mul, mul_one]
  refine (isBigO_refl T l).norm_left.add (IsBigO.norm_left ?_)
  refine (((isBigO_refl (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
    ‖x.2‖ * ‖x.2‖) l).mul (isBigO_momentumMonomial_mul l (fun y ↦ y)
      (Pi.single 0 (-3) + Pi.single 1 1) (Pi.single 1 (-3) + Pi.single 0 1))).congr_left
      fun x ↦ by ring).trans (hT₂ (by inner_exponent) (by inner_exponent))

end CoreLean.WilsonLoop
