module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorBounds

/-!
# The vertex of second order of the factor of the Feynman gauge determinant, by channels

Supplement `S-prop:bare-polarisation`, Step 2: the vertex of second order of `S_D 𝒲` is the sum of
its two channels (`bareFeynmanGaugeFactorSymbols_s₂_eq_add`), the products with the internal lines
at `p' + p`, singular at `p' ≡ 0, -p`, and those with the internal lines at `p' - p`, singular at
`p' ≡ 0, p`.  Their products are bounded term by term by weighted monomials in the distances
`d(p' + kp)` (the calculus of `Core/BareFeynmanGaugeFactorBounds.lean`), with the weight `|w|` of
the vertices of first order of `𝐇` and `Dᵀ D`: `w = 1` on the bounded momenta, `w = p` near zero
momenta, where these vertices vanish.

## Main statements

* `isBigO_bareFeynmanGaugeFactorVertexAdd_mul`, `isBigO_bareFeynmanGaugeFactorVertexSub_mul`: the
  products of the two channels, term by term, with the weight of the vertices of `𝐇` and `Dᵀ D`.
* `isBigO_bareFeynmanGaugeFactorVertexAdd`, `isBigO_bareFeynmanGaugeFactorVertexSub`,
  `isBigO_bareFeynmanGaugeFactorSymbols_s₂`: on the bounded momenta, the channels are singular
  only at `p' ≡ 0, -p` and at `p' ≡ 0, p` respectively, with singularities of degree at most `3`.

## Implementation notes

See those of `Core/BareFeynmanGaugeFactorBounds.lean`: the vertex symbols are generalized before
the bounds are composed, and the products of the channels are matched with `convert … using 4`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2).
-/

@[expose] public section

open Asymptotics Filter Set CoreLean.MomentumSymbols
open scoped Real LinearMap.ModuleTopology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : Finset ℤ}
  {l : Filter (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}

/-- Compares two exponents of momentum monomials built from `Pi.single`, pointwise on `K`. -/
local macro "exponent_le" : tactic =>
  `(tactic| (intro j _
             simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply]
             split_ifs <;> norm_num))

section ChannelsWeighted

variable {hG} (hl : ∀ᶠ x in l, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2))
  (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  (hsnd : (Prod.snd : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  (h0 : (0 : ℤ) ∈ K) (μ ν : Fin 4) (X : LieSpace hG) {F : Type*} [SeminormedAddCommGroup F]
  {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → F}
include hl hfst hsnd h0

/-- **The channel of `(S_D 𝒲)₂` with the internal lines at `p' + p`, term by term** (Supplement
`S-prop:bare-polarisation`, Step 2: the terms of `I(ℓ, ξ)` with the internal lines at `ℓ + ξ`):
on bounded momenta off the singular points of `K ∋ 0, 1`, if the vertices `𝐇₁(p', p)`,
`𝐇₁'(p' + p, p)` and `(Dᵀ D)₁'(p' + p, p)` are `O(w)`, then the six products of
`bareFeynmanGaugeFactorVertexAdd` are `O` of the monomials in `a = d(p')`, `a' = d(p' + p)`
* `|w|² a⁻¹ a'⁻³`, `|w|² a⁻³ a'⁻¹`, `|w| a⁻³` (the vertices of `(Dᵀ D)⁻¹` and of `Dᵀ` against
  `𝒲₁`),
* `a⁻²` (the vertex `𝐇₂`), `|w|² a⁻² a'⁻²` (the internal line of `𝐇_S`), `|w| a⁻³`
  (`D₀ᵀ 𝐇_{S,1}'` against the vertex of `D`).

On the bounded momenta `w = 1` (`isBigO_bareFeynmanGaugeFactorVertexAdd`); near zero momenta,
where `𝐇₁` and `(Dᵀ D)₁'` vanish, `w = p` and every term has the total degree `-2`. -/
theorem isBigO_bareFeynmanGaugeFactorVertexAdd_mul (h1 : (1 : ℤ) ∈ K)
    (hH₁ : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁ x.1 x.2 ν X)) =O[l] w)
    (hH₁' : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁' (x.1 + x.2) x.2 μ X)) =O[l] w)
    (hΓ₁' : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareGhostSymbols hG).s₁' (x.1 + x.2) x.2 μ X)) =O[l] w) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (bareFeynmanGaugeFactorVertexAdd hG x.1 x.2 μ ν X)) =O[l]
      fun x ↦ ‖w x‖ * ‖w x‖ * momentumMonomial K (Pi.single 0 (-1) + Pi.single 1 (-3)) x +
        ‖w x‖ * ‖w x‖ * momentumMonomial K (Pi.single 0 (-3) + Pi.single 1 (-1)) x +
        ‖w x‖ * momentumMonomial K (Pi.single 0 (-3)) x +
        momentumMonomial K (Pi.single 0 (-2)) x +
        ‖w x‖ * ‖w x‖ * momentumMonomial K (Pi.single 0 (-2) + Pi.single 1 (-2)) x +
        ‖w x‖ * momentumMonomial K (Pi.single 0 (-3)) x := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x = x.1 + (0 : ℤ) • x.2 := fun x ↦ by simp
  have hxp : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x + x.2 = x.1 + (1 : ℤ) • x.2 := fun x ↦ by simp
  replace hH₁ := hH₁.norm_right
  replace hH₁' := hH₁'.norm_right
  replace hΓ₁' := hΓ₁'.norm_right
  simp only [bareFeynmanGaugeFactorVertexAdd, bareGhostInverseSymbols_s₁'_add]
  have hX := isBigO_bareSchurHessianSymbols_s₁_comp hl h0 h1 (q := Prod.fst) hx ν X hH₁ hxp
  have hB := isBigO_comp_bareSchurHessianSymbols_s₁'_add hl h0 h1 (q := Prod.fst) hx μ X hH₁'
    hxp
  obtain ⟨rp, hrp⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, x.1 + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hrp] at hB hH₁' hΓ₁' ⊢
  have hrp' : ∀ x, rp x = x.1 + (1 : ℤ) • x.2 := fun x ↦ hrp x ▸ hxp x
  have hΓ := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hΓp := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) h1 hrp'
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hDtp := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) h1 hrp'
  have hD := isBigO_bareCovariantDerivativeSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hPp := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) rp
  have hΔp := isBigO_bareCosetFeynmanInverseSymbols_f₀ hG (l := l) h1 hrp'
  have hΓvp := hΓ₁'.congr_right fun x ↦ (mul_one ‖w x‖).symm.trans
    (congrArg _ (momentumMonomial_zero (K := K) x).symm)
  have hDtvp := (isContinuous_bareAdjointCovariantDerivativeSymbols hG).isBigO_s₁'_momentumMonomial
    (K := K) hfst hsnd hrp' μ X
  have hDv := (isContinuous_bareCovariantDerivativeSymbols hG).isBigO_s₁_momentumMonomial
    (K := K) hfst hsnd (q := Prod.fst) hx ν X
  have hH₂ := (isContinuous_bareLevelHessianSymbols hG).isBigO_s₂_momentumMonomial
    (K := K) hfst hsnd (q := Prod.fst) hx μ ν X
  have hH₁m := hH₁.congr_right fun x ↦ (mul_one ‖w x‖).symm.trans
    (congrArg _ (momentumMonomial_zero (K := K) x).symm)
  have hH₁'m := hH₁'.congr_right fun x ↦ (mul_one ‖w x‖).symm.trans
    (congrArg _ (momentumMonomial_zero (K := K) x).symm)
  clear hH₁ hH₁' hΓ₁'
  generalize bareGhostInverseSymbols hG = Γi at *
  generalize bareGhostSymbols hG = Γ at *
  generalize bareAdjointCovariantDerivativeSymbols hG = Dt at *
  generalize bareCovariantDerivativeSymbols hG = D at *
  generalize bareSchurHessianSymbols hG = HS at *
  generalize bareLevelHessianSymbols hG = H at *
  generalize bareOneSubCosetRangeProjSymbols hG = P at *
  generalize bareCosetFeynmanInverseSymbols hG = Δi at *
  refine isBigO_cellMap_add_add (isBigO_cellMap_sub_sub (isBigO_cellMap_add_add
    (isBigO_cellMap_add_add (isBigO_cellMap_add_add ?_ ?_) ?_) ?_) ?_) ?_
  · have h1 := isBigO_cellMap_comp_mul_left hΓvp hΓp
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_neg h2
    have h4 := isBigO_cellMap_comp_mul_right hDtp hX
    have h5 := isBigO_cellMap_comp_mul_right hΓp h4
    have h6 := isBigO_cellMap_comp_mul h3 h5
    convert h6.trans (isBigO_mul_momentumMonomial_of_le hl
      (e' := Pi.single 0 (-1) + Pi.single 1 (-3)) (by exponent_le)
      fun x ↦ ‖w x‖ * ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp_mul_left hΓvp hΓp
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_neg h2
    have h4 := isBigO_cellMap_comp_mul_right hDtp hX
    have h5 := isBigO_cellMap_comp_mul h3 h4
    have h6 := isBigO_cellMap_comp_mul_right hΓ h5
    convert h6.trans (isBigO_mul_momentumMonomial_of_le hl
      (e' := Pi.single 0 (-3) + Pi.single 1 (-1)) (by exponent_le)
      fun x ↦ ‖w x‖ * ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp_mul_right hDtvp hX
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_comp_mul_right hΓ h2
    convert h3.trans (isBigO_mul_momentumMonomial_of_le hl (e' := Pi.single 0 (-3)) (by exponent_le)
      fun x ↦ ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp hH₂ hD
    have h2 := isBigO_cellMap_comp hDt h1
    have h3 := isBigO_cellMap_comp hΓ h2
    have h4 := isBigO_cellMap_comp hΓ h3
    convert h4.trans (isBigO_momentumMonomial_of_le hl (e' := Pi.single 0 (-2)) (by exponent_le))
      using 4
  · have h1 := isBigO_cellMap_comp_mul_left hH₁m hD
    have h2 := isBigO_cellMap_comp_mul_right hPp h1
    have h3 := isBigO_cellMap_comp_mul_right hΔp h2
    have h4 := isBigO_cellMap_comp_mul_right hPp h3
    have h5 := isBigO_cellMap_comp_mul hH₁'m h4
    have h6 := isBigO_cellMap_comp_mul_right hDt h5
    have h7 := isBigO_cellMap_comp_mul_right hΓ h6
    have h8 := isBigO_cellMap_comp_mul_right hΓ h7
    convert h8.trans (isBigO_mul_momentumMonomial_of_le hl
      (e' := Pi.single 0 (-2) + Pi.single 1 (-2)) (by exponent_le)
      fun x ↦ ‖w x‖ * ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp_mul_left hB hDv
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_comp_mul_right hΓ h2
    convert h3.trans (isBigO_mul_momentumMonomial_of_le hl (e' := Pi.single 0 (-3)) (by exponent_le)
      fun x ↦ ‖w x‖) using 4

/-- **The channel of `(S_D 𝒲)₂` with the internal lines at `p' - p`, term by term** (Supplement
`S-prop:bare-polarisation`, Step 2), the twin of `isBigO_bareFeynmanGaugeFactorVertexAdd_mul`: on
bounded momenta off the singular points of `K ∋ -1, 0`, if the vertices `𝐇₁'(p', p)`,
`𝐇₁(p' - p, p)` and `(Dᵀ D)₁(p' - p, p)` are `O(w)`, then the five products of
`bareFeynmanGaugeFactorVertexSub` are `O` of the monomials in `a = d(p')`, `a' = d(p' - p)`
`|w|² a⁻¹ a'⁻³`, `|w|² a⁻³ a'⁻¹`, `|w| a⁻³`, `|w|² a⁻² a'⁻²`, `|w| a⁻³`. -/
theorem isBigO_bareFeynmanGaugeFactorVertexSub_mul (hm1 : (-1 : ℤ) ∈ K)
    (hH₁' : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁' x.1 x.2 μ X)) =O[l] w)
    (hH₁ : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁ (x.1 - x.2) x.2 ν X)) =O[l] w)
    (hΓ₁ : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareGhostSymbols hG).s₁ (x.1 - x.2) x.2 ν X)) =O[l] w) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (bareFeynmanGaugeFactorVertexSub hG x.1 x.2 μ ν X)) =O[l]
      fun x ↦ ‖w x‖ * ‖w x‖ * momentumMonomial K (Pi.single 0 (-1) + Pi.single (-1) (-3)) x +
        ‖w x‖ * ‖w x‖ * momentumMonomial K (Pi.single 0 (-3) + Pi.single (-1) (-1)) x +
        ‖w x‖ * momentumMonomial K (Pi.single 0 (-3)) x +
        ‖w x‖ * ‖w x‖ * momentumMonomial K (Pi.single 0 (-2) + Pi.single (-1) (-2)) x +
        ‖w x‖ * momentumMonomial K (Pi.single 0 (-3)) x := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x = x.1 + (0 : ℤ) • x.2 := fun x ↦ by simp
  have hxm : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      Prod.fst x - x.2 = x.1 + (-1 : ℤ) • x.2 := fun x ↦ by simp [sub_eq_add_neg]
  replace hH₁ := hH₁.norm_right
  replace hH₁' := hH₁'.norm_right
  replace hΓ₁ := hΓ₁.norm_right
  simp only [bareFeynmanGaugeFactorVertexSub, bareGhostInverseSymbols_s₁_sub]
  have hX' := isBigO_bareSchurHessianSymbols_s₁'_comp hl h0 hm1 (q := Prod.fst) hx μ X hH₁' hxm
  have hB' := isBigO_comp_bareSchurHessianSymbols_s₁_sub hl h0 hm1 (q := Prod.fst) hx ν X hH₁
    hxm
  obtain ⟨rm, hrm⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, x.1 - x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hrm] at hB' hH₁ hΓ₁ ⊢
  have hrm' : ∀ x, rm x = x.1 + (-1 : ℤ) • x.2 := fun x ↦ hrm x ▸ hxm x
  have hΓ := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hΓm := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) hm1 hrm'
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hDtm := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hm1 hrm'
  have hD := isBigO_bareCovariantDerivativeSymbols_f₀ hG (l := l) h0 (q := Prod.fst) hx
  have hPm := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) rm
  have hΔm := isBigO_bareCosetFeynmanInverseSymbols_f₀ hG (l := l) hm1 hrm'
  have hΓvm := hΓ₁.congr_right fun x ↦ (mul_one ‖w x‖).symm.trans
    (congrArg _ (momentumMonomial_zero (K := K) x).symm)
  have hDtvm := (isContinuous_bareAdjointCovariantDerivativeSymbols hG).isBigO_s₁_momentumMonomial
    (K := K) hfst hsnd hrm' ν X
  have hDv' := (isContinuous_bareCovariantDerivativeSymbols hG).isBigO_s₁'_momentumMonomial
    (K := K) hfst hsnd (q := Prod.fst) hx μ X
  have hH₁'m := hH₁'.congr_right fun x ↦ (mul_one ‖w x‖).symm.trans
    (congrArg _ (momentumMonomial_zero (K := K) x).symm)
  have hH₁m := hH₁.congr_right fun x ↦ (mul_one ‖w x‖).symm.trans
    (congrArg _ (momentumMonomial_zero (K := K) x).symm)
  clear hH₁ hH₁' hΓ₁
  generalize bareGhostInverseSymbols hG = Γi at *
  generalize bareGhostSymbols hG = Γ at *
  generalize bareAdjointCovariantDerivativeSymbols hG = Dt at *
  generalize bareCovariantDerivativeSymbols hG = D at *
  generalize bareSchurHessianSymbols hG = HS at *
  generalize bareLevelHessianSymbols hG = H at *
  generalize bareOneSubCosetRangeProjSymbols hG = P at *
  generalize bareCosetFeynmanInverseSymbols hG = Δi at *
  refine isBigO_cellMap_add_add (isBigO_cellMap_sub_sub (isBigO_cellMap_add_add
    (isBigO_cellMap_add_add ?_ ?_) ?_) ?_) ?_
  · have h1 := isBigO_cellMap_comp_mul_left hΓvm hΓm
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_neg h2
    have h4 := isBigO_cellMap_comp_mul_right hDtm hX'
    have h5 := isBigO_cellMap_comp_mul_right hΓm h4
    have h6 := isBigO_cellMap_comp_mul h3 h5
    convert h6.trans (isBigO_mul_momentumMonomial_of_le hl
      (e' := Pi.single 0 (-1) + Pi.single (-1) (-3)) (by exponent_le)
      fun x ↦ ‖w x‖ * ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp_mul_left hΓvm hΓm
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_neg h2
    have h4 := isBigO_cellMap_comp_mul_right hDtm hX'
    have h5 := isBigO_cellMap_comp_mul h3 h4
    have h6 := isBigO_cellMap_comp_mul_right hΓ h5
    convert h6.trans (isBigO_mul_momentumMonomial_of_le hl
      (e' := Pi.single 0 (-3) + Pi.single (-1) (-1)) (by exponent_le)
      fun x ↦ ‖w x‖ * ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp_mul_right hDtvm hX'
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_comp_mul_right hΓ h2
    convert h3.trans (isBigO_mul_momentumMonomial_of_le hl (e' := Pi.single 0 (-3)) (by exponent_le)
      fun x ↦ ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp_mul_left hH₁'m hD
    have h2 := isBigO_cellMap_comp_mul_right hPm h1
    have h3 := isBigO_cellMap_comp_mul_right hΔm h2
    have h4 := isBigO_cellMap_comp_mul_right hPm h3
    have h5 := isBigO_cellMap_comp_mul hH₁m h4
    have h6 := isBigO_cellMap_comp_mul_right hDt h5
    have h7 := isBigO_cellMap_comp_mul_right hΓ h6
    have h8 := isBigO_cellMap_comp_mul_right hΓ h7
    convert h8.trans (isBigO_mul_momentumMonomial_of_le hl
      (e' := Pi.single 0 (-2) + Pi.single (-1) (-2)) (by exponent_le)
      fun x ↦ ‖w x‖ * ‖w x‖) using 4
  · have h1 := isBigO_cellMap_comp_mul_left hB' hDv'
    have h2 := isBigO_cellMap_comp_mul_right hΓ h1
    have h3 := isBigO_cellMap_comp_mul_right hΓ h2
    convert h3.trans (isBigO_mul_momentumMonomial_of_le hl (e' := Pi.single 0 (-3)) (by exponent_le)
      fun x ↦ ‖w x‖) using 4

end ChannelsWeighted

/-! ### The channels on the bounded momenta -/

section Channels

variable {hG} {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L)
  (hL₀ : ∀ p ∈ L, 0 < momentumDist p)
  (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ)) (μ ν : Fin 4) (X : LieSpace hG)
include hL hL₀ hfst

/-- **The channel of `(S_D 𝒲)₂` with the internal lines at `p' + p` has singularities of degree at
most `3` at `p' ≡ 0, -p`** (Supplement `S-prop:bare-polarisation`, Step 2: the terms of
`I(ℓ, ξ)` with the internal lines at `ℓ + ξ`, singular at `ℓ = 0` and `ℓ = -ξ`): on the regular
pairs of `{0, 1}` with `p` in a compact set `L` of momenta `p ≢ 0` and `p'` bounded,
`bareFeynmanGaugeFactorVertexAdd` is `O(d(p')⁻³ + d(p' + p)⁻³)`.  Its six products are monomials
in `d(p')`, `d(p' + p)` of degree at most `3` at each point, after `𝐇₀ D₀ = 0` and `D₀ᵀ 𝐇₀ = 0`
(`isBigO_bareFeynmanGaugeFactorVertexAdd_mul` with the weight `1`). -/
theorem isBigO_bareFeynmanGaugeFactorVertexAdd (hlL : l ≤ 𝓟 (regularPairs {0, 1} L)) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (bareFeynmanGaugeFactorVertexAdd hG x.1 x.2 μ ν X)) =O[l]
      fun x ↦ ∑ k ∈ ({0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  have hl : ∀ᶠ x in l, ∀ k ∈ ({0, 1} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2) :=
    hlL (fun _ hx ↦ hx.2)
  have hsnd := (isBigO_snd_one hL (fun _ hx ↦ hx.1 : regularPairs {0, 1} L ⊆ _)).mono hlL
  have hxp : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      x.1 + x.2 = x.1 + (1 : ℤ) • x.2 := fun x ↦ by simp
  have hxp₁ := isBigO_add_zsmul_one hfst hsnd (q := fun x ↦ x.1 + x.2) hxp
  have adj : ∀ {e : ℤ → ℝ}, -3 ≤ e 0 → -3 ≤ e 1 →
      momentumMonomial {0, 1} e =O[l]
        fun x ↦ ∑ k ∈ ({0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) :=
    fun h₀ h₁ ↦ (isBigO_momentumMonomial_sum subset_rfl (Finset.insert_nonempty _ _) hL
      (IsInfiniteVolumeIntegrand.singularPointsSeparated_pair.mono hL₀)
      (by simpa using And.intro h₀ h₁) fun _ hk hk' ↦ absurd hk hk').mono hlL
  refine (isBigO_bareFeynmanGaugeFactorVertexAdd_mul hl hfst hsnd (by decide) μ ν X
    (w := fun _ ↦ (1 : ℝ)) (by decide)
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁ ν X hfst hsnd)
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁' μ X hxp₁ hsnd)
    ((isContinuous_bareGhostSymbols hG).isBigO_s₁' μ X hxp₁ hsnd)).trans ?_
  simp only [norm_one, one_mul]
  exact (((((adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply])).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))

/-- **The channel of `(S_D 𝒲)₂` with the internal lines at `p' - p` has singularities of degree at
most `3` at `p' ≡ 0, p`** (Supplement `S-prop:bare-polarisation`, Step 2), the twin of
`isBigO_bareFeynmanGaugeFactorVertexAdd`: on the regular pairs of `{-1, 0}` with `p` in a compact
set `L` of momenta `p ≢ 0` and `p'` bounded, `bareFeynmanGaugeFactorVertexSub` is
`O(d(p' - p)⁻³ + d(p')⁻³)` (`isBigO_bareFeynmanGaugeFactorVertexSub_mul` with the weight
`1`). -/
theorem isBigO_bareFeynmanGaugeFactorVertexSub (hlL : l ≤ 𝓟 (regularPairs {-1, 0} L)) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (bareFeynmanGaugeFactorVertexSub hG x.1 x.2 μ ν X)) =O[l]
      fun x ↦ ∑ k ∈ ({-1, 0} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  have hl : ∀ᶠ x in l, ∀ k ∈ ({-1, 0} : Finset ℤ), 0 < momentumDist (x.1 + k • x.2) :=
    hlL (fun _ hx ↦ hx.2)
  have hsnd := (isBigO_snd_one hL (fun _ hx ↦ hx.1 : regularPairs {-1, 0} L ⊆ _)).mono hlL
  have hxm : ∀ x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      x.1 - x.2 = x.1 + (-1 : ℤ) • x.2 := fun x ↦ by simp [sub_eq_add_neg]
  have hxm₁ := isBigO_add_zsmul_one hfst hsnd (q := fun x ↦ x.1 - x.2) hxm
  have adj : ∀ {e : ℤ → ℝ}, -3 ≤ e (-1) → -3 ≤ e 0 →
      momentumMonomial {-1, 0} e =O[l]
        fun x ↦ ∑ k ∈ ({-1, 0} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) :=
    fun h₀ h₁ ↦ (isBigO_momentumMonomial_sum subset_rfl (Finset.insert_nonempty _ _) hL
      (IsInfiniteVolumeIntegrand.singularPointsSeparated_neg_pair.mono hL₀)
      (by simpa using And.intro h₀ h₁) fun _ hk hk' ↦ absurd hk hk').mono hlL
  refine (isBigO_bareFeynmanGaugeFactorVertexSub_mul hl hfst hsnd (by decide) μ ν X
    (w := fun _ ↦ (1 : ℝ)) (by decide)
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁' μ X hfst hsnd)
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁ ν X hxm₁ hsnd)
    ((isContinuous_bareGhostSymbols hG).isBigO_s₁ ν X hxm₁ hsnd)).trans ?_
  simp only [norm_one, one_mul]
  exact ((((adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply])).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))).add
    (adj (by norm_num [Pi.single_apply]) (by norm_num [Pi.single_apply]))

/-- **The vertices of second order of `S_D 𝒲` have singularities of degree at most `3`**
(Supplement `S-prop:bare-polarisation`, Step 2: the terms of `I(ℓ, ξ)` from `𝒲₂` and from the
vertices of `(Dᵀ D)⁻¹`): on the regular pairs of `{0, ±1}` with `p` in a compact set `L` of
momenta `p ≢ 0` and `p'` bounded, the vertex `(S_D 𝒲)₂(p', p)` is
`O(Σ_{k ∈ {0, ±1}} d(p' + kp)⁻³)`: it is the sum of its two channels
(`bareFeynmanGaugeFactorSymbols_s₂_eq_add`), singular at `p' ≡ 0, -p` and at `p' ≡ 0, p`
(`isBigO_bareFeynmanGaugeFactorVertexAdd`, `isBigO_bareFeynmanGaugeFactorVertexSub`). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₂ (hlL : l ≤ 𝓟 (regularPairs {-1, 0, 1} L)) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareFeynmanGaugeFactorSymbols hG).s₂ x.1 x.2 μ ν X)) =O[l]
      fun x ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-3 : ℝ) := by
  simp only [bareFeynmanGaugeFactorSymbols_s₂_eq_add]
  exact isBigO_cellMap_add
    ((isBigO_bareFeynmanGaugeFactorVertexAdd hL hL₀ hfst μ ν X
      (hlL.trans (principal_mono.2 (regularPairs_mono (by decide) subset_rfl)))).trans
      (isBigO_sum_rpow_neg_momentumDist_of_subset (by decide) _ _))
    ((isBigO_bareFeynmanGaugeFactorVertexSub hL hL₀ hfst μ ν X
      (hlL.trans (principal_mono.2 (regularPairs_mono (by decide) subset_rfl)))).trans
      (isBigO_sum_rpow_neg_momentumDist_of_subset (by decide) _ _))

end Channels

end CoreLean.WilsonLoop
