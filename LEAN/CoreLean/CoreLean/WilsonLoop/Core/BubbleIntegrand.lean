module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.SecondCentralDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The homogeneous bubble integrand — Taylor coefficient, second difference, homogeneity

The Balaban supplement reduces the logarithm of a lattice bubble (`lem:infrared`) to the
homogeneous integrand
`f(ℓ, ξ) = N₂(ℓ, ξ) / (|ℓ|² |ℓ + ξ|²)`, `ℓ ≠ 0`,
with a numerator `N₂ = n₀ + n₁ + n₂` homogeneous of degree `2` in `(ℓ, ξ)`: `n₀` quadratic in `ℓ`,
`n₁` bilinear, `n₂` quadratic in `ξ`.  Its part `f₂` of second order in `ξ` carries the
logarithm.  This file formalises the steps of the proof of `lem:infrared` (the annulus
`2|ξ| < |ℓ| < π/2`) about `f` and `f₂`, in a real inner product space `E` of any dimension, with
values in any real normed space `V`:

* `eq:f-two`, `f₂ = n₂/a² - 2 n₁ u/a³ - n₀ w/a³ + 4 n₀ u²/a⁴` with `a = |ℓ|²`, `u = ⟨ℓ, ξ⟩`,
  `w = |ξ|²`, as the Taylor coefficient of order two of `f(ℓ, ·)` at `0`;
* `eq:second-difference-identity`, the exact formula for `Δ²f - 2f₂`, where
  `Δ²f = f(ℓ, ξ) + f(ℓ, -ξ) - 2 f(ℓ, 0)` is the central second difference
  `secondCentralDiff ξ (f ℓ) 0`, and the bound `|Δ²f - 2f₂| ≤ C |ξ|⁴ |ℓ|⁻⁶` for `|ξ| ≤ |ℓ|/2`;
* the homogeneity of degree `-4` of `f₂(·, ξ)`, the bound `|f₂| ≤ C' |ξ|² |ℓ|⁻⁴`, and, in
  dimension `4`, the logarithmic shell integral
  `∫_{a < |ℓ| < b} f₂(ℓ, ξ) dℓ = ln(b/a) ∫_{S³} f₂(ω, ξ) dσ(ω)`;
* the smoothness of `f` and `f₂` away from their singularities and their integrability on shells.

The numerators form a real vector space, and `f₂` is linear in the numerator, as the vector bubble
of the Supplement needs (its numerator is a sum of the convective and magnetic numerators).

## Main definitions

* `CoreLean.WilsonLoop.BubbleNumerator E V`: the numerator `N₂`, given by `n₀, n₁, n₂`, with its
  structure of a real vector space; `BubbleNumerator.ofBilin Q`: the numerator
  `Q((ℓ, ξ), (ℓ, ξ))` of a bilinear map on `E × E`.
* `CoreLean.WilsonLoop.BubbleNumerator.integrand N ℓ ξ`: the integrand `f(ℓ, ξ)`.
* `CoreLean.WilsonLoop.BubbleNumerator.quadraticPart N ℓ ξ`: `f₂(ℓ, ξ)`, by `eq:f-two`;
  `BubbleNumerator.quadraticPartₗ`: as a linear map in `N`.

## Main statements

* `BubbleNumerator.iteratedFDeriv_two_integrand_zero`: `D²_ξ f(ℓ, 0)(ξ, ξ) = 2 f₂(ℓ, ξ)`, the
  definition of `f₂` in the Supplement, and `BubbleNumerator.iteratedDeriv_two_integrand_smul`:
  `∂²_t f(ℓ, tξ)|_{t=0} = 2 f₂(ℓ, ξ)`, the Supplement's computation.
* `BubbleNumerator.integrand_congr`, `BubbleNumerator.quadraticPart_congr`: `f` and `f₂` depend
  only on the function `N₂`.
* `BubbleNumerator.secondCentralDiff_integrand_sub_quadraticPart`:
  `eq:second-difference-identity`.
* `BubbleNumerator.norm_secondCentralDiff_integrand_sub_quadraticPart_le`:
  `|Δ²f - 2f₂| ≤ 32 (18 ‖n₀‖ + 5 ‖n₁‖ + 4 ‖n₂‖) |ξ|⁴ |ℓ|⁻⁶` for `|ξ| ≤ |ℓ|/2`.
* `BubbleNumerator.quadraticPart_smul_left`, `BubbleNumerator.quadraticPart_smul_right`:
  `f₂(rℓ, ξ) = r⁻⁴ f₂(ℓ, ξ)`, `f₂(ℓ, sξ) = s² f₂(ℓ, ξ)`.
* `BubbleNumerator.norm_quadraticPart_le`: `|f₂(ℓ, ξ)| ≤ (5 ‖n₀‖ + 2 ‖n₁‖ + ‖n₂‖) |ξ|² |ℓ|⁻⁴`.
* `BubbleNumerator.contDiffOn_integrand`, `BubbleNumerator.contDiffOn_quadraticPart`: smoothness;
  `BubbleNumerator.integrableOn_preimage_norm_integrand`,
  `BubbleNumerator.integrableOn_preimage_norm_quadraticPart`: integrability on shells.
* `BubbleNumerator.setIntegral_preimage_norm_Ioo_quadraticPart`: the shell integral in
  dimension `4`.

## Implementation notes

The Supplement defines `f₂` as the part quadratic in `ξ` of the Taylor expansion of `f(ℓ, ·)` at
`0`, and computes it by expanding `f(ℓ, tξ)` to second order in `t`; here `f₂` is defined by the
resulting formula `eq:f-two`, and `iteratedDeriv_two_integrand_smul`,
`iteratedFDeriv_two_integrand_zero` prove that it is that Taylor coefficient.  The numerator is
the structure `BubbleNumerator` of three continuous bilinear maps rather than a quadratic form on
`E × E`: every such form splits so (`ofBilin`), and the splitting is the one the Supplement
computes with.  Lean's convention `0⁻¹ = 0` makes `f` and `f₂` vanish at `ℓ = 0`, so that the
homogeneity and the Taylor characterisation hold for every `ℓ`.

Not formalised here, and owed: `lem:infrared` itself (the lattice bubble `I(ξ)` of
`eq:bubble-integral`, the expansion `eq:infrared-expansion` `I(ξ) = I(0) + Σ(ξ) ln(1/|ξ|) +
O(|ξ|²)`, and the smoothness of the one-propagator integrals), and the other steps of its proof:
the bounds on the lattice numerator, the calculus `DC(m)` of second differences with
`eq:product-difference` and the reciprocal rule, `h_s ∈ DC(0)`, the outer region, the inner ball,
`eq:annulus-split` with `F_r ∈ DC(-1)`, and the annulus integral of `|ξ|⁴ |ℓ|⁻⁶`.

## References

* Balaban supplement (`BALABAN_SUPPLEMENT.tex`), `lem:infrared` and its proof: `eq:f-two`,
  `eq:second-difference-identity`, the homogeneity and the polar coordinates on the annulus.
-/

@[expose] public section

open Set Metric Filter MeasureTheory Measure Module Real
open scoped RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The second derivative at `0` of `t ↦ (c + b t + e t²)⁻¹ (q₀ + t q₁ + t² q₂)`, `c ≠ 0`. -/
private theorem iteratedDeriv_two_inv_quadratic_smul {c b e : ℝ} (hc : c ≠ 0) (q₀ q₁ q₂ : V) :
    iteratedDeriv 2 (fun t : ℝ ↦ (c + b * t + e * t ^ 2)⁻¹ • (q₀ + t • q₁ + t ^ 2 • q₂)) 0 =
      (2 / c) • q₂ - (2 * b / c ^ 2) • q₁ + ((2 * b ^ 2 - 2 * c * e) / c ^ 3) • q₀ := by
  set P : ℝ → ℝ := fun t ↦ c + b * t + e * t ^ 2
  set Q : ℝ → V := fun t ↦ q₀ + t • q₁ + t ^ 2 • q₂
  have hP (t : ℝ) : HasDerivAt P (b + 2 * e * t) t := by
    convert (((hasDerivAt_id t).const_mul b).const_add c).add
      ((hasDerivAt_pow 2 t).const_mul e) using 1
    · ext; simp [P]
    · simp only [mul_one]; ring
  have hQ (t : ℝ) : HasDerivAt Q (q₁ + (2 * t) • q₂) t := by
    convert (((hasDerivAt_id t).smul_const q₁).const_add q₀).add
      ((hasDerivAt_pow 2 t).smul_const q₂) using 1
    · ext; simp [Q]
    · simp
  have hR : HasDerivAt (fun t : ℝ ↦ q₁ + (2 * t) • q₂) ((2 : ℝ) • q₂) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).smul_const q₂).const_add q₁ using 1
    · rfl
    · rw [mul_one]
  have hS : HasDerivAt (fun t : ℝ ↦ -(b + 2 * e * t)) (-(2 * e)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 * e)).const_add b).neg using 1
    · ext; simp
    · ring
  set D : ℝ → V := fun t ↦ (P t)⁻¹ • (q₁ + (2 * t) • q₂) + (-(b + 2 * e * t) / P t ^ 2) • Q t
  have hD (t : ℝ) (ht : P t ≠ 0) : HasDerivAt (fun t ↦ (P t)⁻¹ • Q t) (D t) t :=
    ((hP t).inv ht).smul (hQ t)
  have hP0 : P 0 = c := by simp [P]
  have hev : deriv (fun t ↦ (P t)⁻¹ • Q t) =ᶠ[𝓝 0] D :=
    ((hP 0).continuousAt.eventually_ne (hP0 ▸ hc)).mono fun t ht ↦ (hD t ht).deriv
  have hD' := (((hP 0).inv (hP0 ▸ hc)).smul hR).add
    ((hS.div ((hP 0).pow 2) (pow_ne_zero 2 (hP0 ▸ hc))).smul (hQ 0))
  change iteratedDeriv 2 (fun t ↦ (P t)⁻¹ • Q t) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  refine (hD'.deriv : deriv D 0 = _).trans ?_
  simp only [Pi.inv_apply, Pi.div_apply, Pi.pow_apply, hP0, Q]
  match_scalars <;> field_simp <;> ring

/-! ### The numerator -/

variable (E V) in
/-- **The numerator of a continuum bubble** (Supplement, proof of `lem:infrared`): a function
`N₂(ℓ, ξ) = n₀(ℓ, ℓ) + n₁(ℓ, ξ) + n₂(ξ, ξ)` homogeneous of degree `2` in `(ℓ, ξ)`, given by the
three bilinear maps `n₀` (the part quadratic in `ℓ`), `n₁` (the bilinear part) and `n₂` (the part
quadratic in `ξ`).  Every quadratic form on `E × E` has this form (`ofBilin`); the splitting is
not unique, but the integrand and `f₂` depend only on the function `N₂`
(`integrand_congr`, `quadraticPart_congr`). -/
@[ext]
structure BubbleNumerator where
  /-- The part `n₀(ℓ, ℓ)` quadratic in `ℓ`. -/
  n₀ : E →L[ℝ] E →L[ℝ] V
  /-- The bilinear part `n₁(ℓ, ξ)`. -/
  n₁ : E →L[ℝ] E →L[ℝ] V
  /-- The part `n₂(ξ, ξ)` quadratic in `ξ`. -/
  n₂ : E →L[ℝ] E →L[ℝ] V

namespace BubbleNumerator

variable (N : BubbleNumerator E V)

/-- The function `N₂(ℓ, ξ) = n₀(ℓ, ℓ) + n₁(ℓ, ξ) + n₂(ξ, ξ)` of a numerator. -/
@[coe]
def toFun (ℓ ξ : E) : V :=
  N.n₀ ℓ ℓ + N.n₁ ℓ ξ + N.n₂ ξ ξ

instance : CoeFun (BubbleNumerator E V) fun _ ↦ E → E → V :=
  ⟨toFun⟩

/-- The value of a numerator: `N₂(ℓ, ξ) = n₀(ℓ, ℓ) + n₁(ℓ, ξ) + n₂(ξ, ξ)`. -/
theorem apply_eq (ℓ ξ : E) : N ℓ ξ = N.n₀ ℓ ℓ + N.n₁ ℓ ξ + N.n₂ ξ ξ :=
  rfl

/-- `N₂` is homogeneous of degree `2`: `N₂(rℓ, rξ) = r² N₂(ℓ, ξ)`. -/
theorem apply_smul_smul (r : ℝ) (ℓ ξ : E) : N (r • ℓ) (r • ξ) = r ^ 2 • N ℓ ξ := by
  simp only [apply_eq, map_smul, smul_apply, smul_add, smul_smul, sq]

/-! ### The numerators as a vector space -/

section Module

/-- The three components of a numerator. -/
def toProd (N : BubbleNumerator E V) :
    (E →L[ℝ] E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V) :=
  (N.n₀, N.n₁, N.n₂)

theorem toProd_injective : Function.Injective (toProd (E := E) (V := V)) := fun N M h ↦ by
  simp only [toProd, Prod.mk.injEq] at h
  exact BubbleNumerator.ext h.1 h.2.1 h.2.2

instance : Zero (BubbleNumerator E V) := ⟨⟨0, 0, 0⟩⟩
instance : Add (BubbleNumerator E V) := ⟨fun N M ↦ ⟨N.n₀ + M.n₀, N.n₁ + M.n₁, N.n₂ + M.n₂⟩⟩
instance : Neg (BubbleNumerator E V) := ⟨fun N ↦ ⟨-N.n₀, -N.n₁, -N.n₂⟩⟩
instance : Sub (BubbleNumerator E V) := ⟨fun N M ↦ ⟨N.n₀ - M.n₀, N.n₁ - M.n₁, N.n₂ - M.n₂⟩⟩
instance {R : Type*} [Semiring R] [Module R V] [SMulCommClass ℝ R V] [ContinuousConstSMul R V] :
    SMul R (BubbleNumerator E V) :=
  ⟨fun r N ↦ ⟨r • N.n₀, r • N.n₁, r • N.n₂⟩⟩

variable (M : BubbleNumerator E V) (r : ℝ)

@[simp] theorem zero_n₀ : (0 : BubbleNumerator E V).n₀ = 0 := rfl
@[simp] theorem zero_n₁ : (0 : BubbleNumerator E V).n₁ = 0 := rfl
@[simp] theorem zero_n₂ : (0 : BubbleNumerator E V).n₂ = 0 := rfl
@[simp] theorem add_n₀ : (N + M).n₀ = N.n₀ + M.n₀ := rfl
@[simp] theorem add_n₁ : (N + M).n₁ = N.n₁ + M.n₁ := rfl
@[simp] theorem add_n₂ : (N + M).n₂ = N.n₂ + M.n₂ := rfl
@[simp] theorem neg_n₀ : (-N).n₀ = -N.n₀ := rfl
@[simp] theorem neg_n₁ : (-N).n₁ = -N.n₁ := rfl
@[simp] theorem neg_n₂ : (-N).n₂ = -N.n₂ := rfl
@[simp] theorem sub_n₀ : (N - M).n₀ = N.n₀ - M.n₀ := rfl
@[simp] theorem sub_n₁ : (N - M).n₁ = N.n₁ - M.n₁ := rfl
@[simp] theorem sub_n₂ : (N - M).n₂ = N.n₂ - M.n₂ := rfl
@[simp] theorem smul_n₀ : (r • N).n₀ = r • N.n₀ := rfl
@[simp] theorem smul_n₁ : (r • N).n₁ = r • N.n₁ := rfl
@[simp] theorem smul_n₂ : (r • N).n₂ = r • N.n₂ := rfl

/-- The numerators form a real vector space, componentwise. -/
instance : AddCommGroup (BubbleNumerator E V) :=
  toProd_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The components of a numerator, as an additive homomorphism. -/
def toProdAddMonoidHom :
    BubbleNumerator E V →+ (E →L[ℝ] E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V) where
  toFun := toProd
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (BubbleNumerator E V) :=
  toProd_injective.module ℝ toProdAddMonoidHom fun _ _ ↦ rfl

@[simp]
theorem coe_zero : ⇑(0 : BubbleNumerator E V) = 0 := by
  ext; simp [apply_eq]

@[simp]
theorem coe_add : ⇑(N + M) = ⇑N + ⇑M := by
  ext; simp only [apply_eq, add_n₀, add_n₁, add_n₂, add_apply, Pi.add_apply]; abel

@[simp]
theorem coe_neg : ⇑(-N) = -⇑N := by
  ext; simp only [apply_eq, neg_n₀, neg_n₁, neg_n₂, _root_.neg_apply, Pi.neg_apply]; abel

@[simp]
theorem coe_sub : ⇑(N - M) = ⇑N - ⇑M := by
  ext; simp only [apply_eq, sub_n₀, sub_n₁, sub_n₂, _root_.sub_apply, Pi.sub_apply]; abel

@[simp]
theorem coe_smul : ⇑(r • N) = r • ⇑N := by
  ext; simp only [apply_eq, smul_n₀, smul_n₁, smul_n₂, smul_apply, Pi.smul_apply, smul_add]

end Module

/-! ### A numerator from a bilinear map on `E × E` -/

/-- **The numerator of a bilinear map** `Q` on `E × E`: `N₂(ℓ, ξ) = Q((ℓ, ξ), (ℓ, ξ))`, for
instance the product of the linear parts of two vertices; `n₀ = Q(ι₁, ι₁)`,
`n₁ = Q(ι₁, ι₂) + Q(ι₂, ι₁)ᵀ`, `n₂ = Q(ι₂, ι₂)`. -/
def ofBilin (Q : E × E →L[ℝ] E × E →L[ℝ] V) : BubbleNumerator E V where
  n₀ := Q.bilinearComp (.inl ℝ E E) (.inl ℝ E E)
  n₁ := Q.bilinearComp (.inl ℝ E E) (.inr ℝ E E) + (Q.bilinearComp (.inr ℝ E E) (.inl ℝ E E)).flip
  n₂ := Q.bilinearComp (.inr ℝ E E) (.inr ℝ E E)

@[simp]
theorem ofBilin_apply (Q : E × E →L[ℝ] E × E →L[ℝ] V) (ℓ ξ : E) :
    ofBilin Q ℓ ξ = Q (ℓ, ξ) (ℓ, ξ) := by
  have h : ((ℓ, ξ) : E × E) = (ℓ, 0) + (0, ξ) := by simp
  rw [h]
  simp only [apply_eq, ofBilin, ContinuousLinearMap.bilinearComp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    map_add]
  abel

/-! ### The integrand and its Taylor coefficient `f₂` -/

/-- **The homogeneous bubble integrand** `f(ℓ, ξ) = N₂(ℓ, ξ) / (|ℓ|² |ℓ + ξ|²)` of the Supplement,
`lem:infrared`, `ℓ ≠ 0` (Lean's convention `0⁻¹ = 0` makes it `0` where the denominator
vanishes). -/
def integrand (ℓ ξ : E) : V :=
  (‖ℓ‖ ^ 2 * ‖ℓ + ξ‖ ^ 2)⁻¹ • N ℓ ξ

/-- **The integrand depends only on the function `N₂`**, not on its splitting. -/
theorem integrand_congr {N M : BubbleNumerator E V} (h : ∀ ℓ ξ, N ℓ ξ = M ℓ ξ) :
    N.integrand = M.integrand := by
  ext ℓ ξ
  rw [integrand, integrand, h]

/-- **The part of second order in `ξ` of the integrand**, Supplement `eq:f-two`:
`f₂ = n₂/a² - 2 n₁ u/a³ - n₀ w/a³ + 4 n₀ u²/a⁴`, with `a = |ℓ|²`, `u = ⟨ℓ, ξ⟩`, `w = |ξ|²` and
`n₀ = n₀(ℓ, ℓ)`, `n₁ = n₁(ℓ, ξ)`, `n₂ = n₂(ξ, ξ)`.  The Supplement defines `f₂` as the part
quadratic in `ξ` of the Taylor expansion of `f` at `ξ = 0`; `iteratedFDeriv_two_integrand_zero`
proves that this formula is that part, `D²_ξ f(ℓ, 0)(ξ, ξ) = 2 f₂(ℓ, ξ)`. -/
def quadraticPart (ℓ ξ : E) : V :=
  (‖ℓ‖ ^ 4)⁻¹ • N.n₂ ξ ξ - (2 * ⟪ℓ, ξ⟫ / ‖ℓ‖ ^ 6) • N.n₁ ℓ ξ -
    (‖ξ‖ ^ 2 / ‖ℓ‖ ^ 6) • N.n₀ ℓ ℓ + (4 * ⟪ℓ, ξ⟫ ^ 2 / ‖ℓ‖ ^ 8) • N.n₀ ℓ ℓ

@[simp]
theorem quadraticPart_zero_left (ξ : E) : N.quadraticPart 0 ξ = 0 := by
  simp [quadraticPart]

variable (V) in
/-- **`f₂(ℓ, ξ)` is linear in the numerator**, as a linear map. -/
def quadraticPartₗ (ℓ ξ : E) : BubbleNumerator E V →ₗ[ℝ] V where
  toFun N := N.quadraticPart ℓ ξ
  map_add' N M := by
    simp only [quadraticPart, add_n₀, add_n₁, add_n₂, add_apply, smul_add]
    abel
  map_smul' r N := by
    simp only [quadraticPart, smul_n₀, smul_n₁, smul_n₂, smul_apply, RingHom.id_apply,
      smul_sub, smul_add, smul_comm r]

@[simp]
theorem quadraticPartₗ_apply (ℓ ξ : E) : quadraticPartₗ V ℓ ξ N = N.quadraticPart ℓ ξ :=
  rfl

@[simp]
theorem quadraticPart_zero (ℓ ξ : E) : (0 : BubbleNumerator E V).quadraticPart ℓ ξ = 0 :=
  map_zero (quadraticPartₗ V ℓ ξ)

@[simp]
theorem quadraticPart_add (M : BubbleNumerator E V) (ℓ ξ : E) :
    (N + M).quadraticPart ℓ ξ = N.quadraticPart ℓ ξ + M.quadraticPart ℓ ξ :=
  map_add (quadraticPartₗ V ℓ ξ) N M

@[simp]
theorem quadraticPart_smul (r : ℝ) (ℓ ξ : E) :
    (r • N).quadraticPart ℓ ξ = r • N.quadraticPart ℓ ξ :=
  map_smul (quadraticPartₗ V ℓ ξ) r N

@[simp]
theorem quadraticPart_neg (ℓ ξ : E) : (-N).quadraticPart ℓ ξ = -N.quadraticPart ℓ ξ :=
  map_neg (quadraticPartₗ V ℓ ξ) N

@[simp]
theorem quadraticPart_sub (M : BubbleNumerator E V) (ℓ ξ : E) :
    (N - M).quadraticPart ℓ ξ = N.quadraticPart ℓ ξ - M.quadraticPart ℓ ξ :=
  map_sub (quadraticPartₗ V ℓ ξ) N M

theorem quadraticPart_sum {ι : Type*} (s : Finset ι) (N : ι → BubbleNumerator E V) (ℓ ξ : E) :
    (∑ i ∈ s, N i).quadraticPart ℓ ξ = ∑ i ∈ s, (N i).quadraticPart ℓ ξ :=
  map_sum (quadraticPartₗ V ℓ ξ) N s

theorem integrand_zero_right (ℓ : E) : N.integrand ℓ 0 = (‖ℓ‖ ^ 4)⁻¹ • N.n₀ ℓ ℓ := by
  simp [integrand, apply_eq, ← pow_add]

@[simp]
theorem integrand_zero_left : N.integrand 0 = 0 := by
  ext ξ
  simp [integrand]

/-- On the line `t ↦ (ℓ, tξ)`, the integrand is `(a² + 2au t + aw t²)⁻¹ (n₀ + t n₁ + t² n₂)`. -/
theorem integrand_smul_right (ℓ ξ : E) (t : ℝ) :
    N.integrand ℓ (t • ξ) =
      (‖ℓ‖ ^ 4 + 2 * ‖ℓ‖ ^ 2 * ⟪ℓ, ξ⟫ * t + ‖ℓ‖ ^ 2 * ‖ξ‖ ^ 2 * t ^ 2)⁻¹ •
        (N.n₀ ℓ ℓ + t • N.n₁ ℓ ξ + t ^ 2 • N.n₂ ξ ξ) := by
  rw [integrand, apply_eq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  simp only [map_smul, smul_apply, smul_smul, ← sq]
  congr 1
  ring

/-- **`f₂` is the Taylor coefficient of order two of the integrand along lines** (Supplement
`eq:f-two`): the second derivative of `t ↦ f(ℓ, tξ)` at `t = 0` is `2 f₂(ℓ, ξ)`.  The Supplement's
domain is `ℓ ≠ 0`; at `ℓ = 0` both sides vanish by the convention `0⁻¹ = 0`. -/
theorem iteratedDeriv_two_integrand_smul (ℓ ξ : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ N.integrand ℓ (t • ξ)) 0 = (2 : ℝ) • N.quadraticPart ℓ ξ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  have ha : ‖ℓ‖ ≠ 0 := norm_ne_zero_iff.2 hℓ
  simp_rw [integrand_smul_right]
  rw [iteratedDeriv_two_inv_quadratic_smul (pow_ne_zero 4 ha), quadraticPart]
  match_scalars <;> field_simp
  ring

/-- **`f₂` depends only on the function `N₂`**, not on its splitting into `n₀, n₁, n₂`. -/
theorem quadraticPart_congr {N M : BubbleNumerator E V} (h : ∀ ℓ ξ, N ℓ ξ = M ℓ ξ) :
    N.quadraticPart = M.quadraticPart := by
  ext ℓ ξ
  have := N.iteratedDeriv_two_integrand_smul ℓ ξ
  rw [integrand_congr h, M.iteratedDeriv_two_integrand_smul] at this
  exact (smul_right_injective V two_ne_zero this).symm

/-! ### Smoothness -/

/-- **The integrand is smooth** away from `ℓ = 0` and `ℓ + ξ = 0`, jointly in `(ℓ, ξ)`. -/
theorem contDiffOn_integrand {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (Function.uncurry N.integrand) {p | p.1 ≠ 0 ∧ p.1 + p.2 ≠ 0} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have h : ContDiff ℝ n (fun q : E × E ↦ ‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2) :=
    (contDiff_fst.norm_sq ℝ).mul ((contDiff_fst.add contDiff_snd).norm_sq ℝ)
  change ContDiffAt ℝ n (fun q : E × E ↦ (‖q.1‖ ^ 2 * ‖q.1 + q.2‖ ^ 2)⁻¹ •
    (N.n₀ q.1 q.1 + N.n₁ q.1 q.2 + N.n₂ q.2 q.2)) p
  exact (h.contDiffAt.fun_inv (by simp [hp.1, hp.2])).smul (by fun_prop)

/-- **The integrand is smooth in `ξ`** where `ℓ ≠ 0` and `ℓ + ξ ≠ 0`. -/
theorem contDiffAt_integrand {n : WithTop ℕ∞} {ℓ ξ : E} (hℓ : ℓ ≠ 0) (hξ : ℓ + ξ ≠ 0) :
    ContDiffAt ℝ n (N.integrand ℓ) ξ := by
  have hS : IsOpen {p : E × E | p.1 ≠ 0 ∧ p.1 + p.2 ≠ 0} :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_add)
  exact (N.contDiffOn_integrand.contDiffAt (hS.mem_nhds ⟨hℓ, hξ⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)

/-- **`f₂` is smooth** away from `ℓ = 0`, jointly in `(ℓ, ξ)`. -/
theorem contDiffOn_quadraticPart {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (Function.uncurry N.quadraticPart) {p | p.1 ≠ 0} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hp' : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have ha : ContDiff ℝ n (fun q : E × E ↦ ‖q.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have hw : ContDiffAt ℝ n (fun q : E × E ↦ ‖q.2‖ ^ 2) p := (contDiff_snd.norm_sq ℝ).contDiffAt
  have hu : ContDiffAt ℝ n (fun q : E × E ↦ ⟪q.1, q.2⟫) p :=
    (contDiff_fst.inner ℝ contDiff_snd).contDiffAt
  have hi (k : ℕ) : ContDiffAt ℝ n (fun q : E × E ↦ (‖q.1‖ ^ (2 * k))⁻¹) p := by
    simpa only [pow_mul] using (ha.pow k).contDiffAt.fun_inv (by simp [hp'])
  change ContDiffAt ℝ n (fun q : E × E ↦ N.quadraticPart q.1 q.2) p
  simp only [quadraticPart, div_eq_mul_inv]
  exact ((((hi 2).smul (by fun_prop)).sub (((contDiffAt_const.mul hu).mul (hi 3)).smul
    (by fun_prop))).sub ((hw.mul (hi 3)).smul (by fun_prop))).add
    (((contDiffAt_const.mul (hu.pow 2)).mul (hi 4)).smul (by fun_prop))

theorem continuousOn_integrand :
    ContinuousOn (Function.uncurry N.integrand) {p | p.1 ≠ 0 ∧ p.1 + p.2 ≠ 0} :=
  (N.contDiffOn_integrand (n := 0)).continuousOn

theorem continuousOn_quadraticPart :
    ContinuousOn (Function.uncurry N.quadraticPart) {p | p.1 ≠ 0} :=
  (N.contDiffOn_quadraticPart (n := 0)).continuousOn

/-- **`f₂` is the Taylor coefficient of order two of the integrand** (Supplement `eq:f-two`, the
definition of `f₂`): `D²_ξ f(ℓ, 0)(ξ, ξ) = 2 f₂(ℓ, ξ)`, so that
`f(ℓ, ξ) = f(ℓ, 0) + D_ξ f(ℓ, 0) ξ + f₂(ℓ, ξ) + O(|ξ|³)`.  The Supplement's domain is `ℓ ≠ 0`; at
`ℓ = 0` both sides vanish by the convention `0⁻¹ = 0`. -/
theorem iteratedFDeriv_two_integrand_zero (ℓ ξ : E) :
    iteratedFDeriv ℝ 2 (N.integrand ℓ) 0 (fun _ ↦ ξ) = (2 : ℝ) • N.quadraticPart ℓ ξ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  rw [← (N.contDiffAt_integrand (n := 2) hℓ (by rwa [add_zero])).iteratedDeriv_comp_line ξ
    le_rfl]
  simpa only [zero_add] using N.iteratedDeriv_two_integrand_smul ℓ ξ

/-! ### The second-difference identity and its bound -/

/-- **Supplement `eq:second-difference-identity`**: with `a = |ℓ|²`, `u = ⟨ℓ, ξ⟩`, `w = |ξ|²`,
`Δ²f - 2f₂ = 2 [n₀ (a²w² + aw³ - 12awu² - 4w²u² + 16u⁴) + 2 n₁ ua (2aw + w² - 4u²)
  + n₂ (-a³w - a²w² + 4a²u²)] / (a⁴ |ℓ + ξ|² |ℓ - ξ|²)`, for `ℓ ± ξ ≠ 0`. -/
theorem secondCentralDiff_integrand_sub_quadraticPart {ℓ ξ : E} (hp : ℓ + ξ ≠ 0)
    (hm : ℓ - ξ ≠ 0) :
    secondCentralDiff ξ (N.integrand ℓ) 0 - (2 : ℝ) • N.quadraticPart ℓ ξ =
      (2 / (‖ℓ‖ ^ 8 * ‖ℓ + ξ‖ ^ 2 * ‖ℓ - ξ‖ ^ 2)) •
        ((‖ℓ‖ ^ 4 * ‖ξ‖ ^ 4 + ‖ℓ‖ ^ 2 * ‖ξ‖ ^ 6 - 12 * ‖ℓ‖ ^ 2 * ‖ξ‖ ^ 2 * ⟪ℓ, ξ⟫ ^ 2 -
            4 * ‖ξ‖ ^ 4 * ⟪ℓ, ξ⟫ ^ 2 + 16 * ⟪ℓ, ξ⟫ ^ 4) • N.n₀ ℓ ℓ +
          (2 * ⟪ℓ, ξ⟫ * ‖ℓ‖ ^ 2 * (2 * ‖ℓ‖ ^ 2 * ‖ξ‖ ^ 2 + ‖ξ‖ ^ 4 - 4 * ⟪ℓ, ξ⟫ ^ 2)) •
            N.n₁ ℓ ξ +
          (4 * ‖ℓ‖ ^ 4 * ⟪ℓ, ξ⟫ ^ 2 - ‖ℓ‖ ^ 6 * ‖ξ‖ ^ 2 - ‖ℓ‖ ^ 4 * ‖ξ‖ ^ 4) • N.n₂ ξ ξ) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp [secondCentralDiff, integrand, quadraticPart]
  have ha : ‖ℓ‖ ≠ 0 := norm_ne_zero_iff.2 hℓ
  have hp' : ‖ℓ‖ ^ 2 + 2 * ⟪ℓ, ξ⟫ + ‖ξ‖ ^ 2 ≠ 0 := by
    rw [← norm_add_sq_real]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  have hm' : ‖ℓ‖ ^ 2 - 2 * ⟪ℓ, ξ⟫ + ‖ξ‖ ^ 2 ≠ 0 := by
    rw [← norm_sub_sq_real]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hm)
  simp only [secondCentralDiff, integrand, apply_eq, zero_add, zero_sub, ← sub_eq_add_neg,
    add_zero, map_neg,
    _root_.neg_apply, neg_neg, map_zero, quadraticPart, norm_add_sq_real, norm_sub_sq_real]
  match_scalars <;> field_simp <;> ring

/-- The bound of the coefficient of `n₀` in `eq:second-difference-identity`, for `|u| ≤ rs` and
`0 ≤ s ≤ r/2`. -/
private theorem abs_coeff_zero_le {r s u : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r / 2) (hu : |u| ≤ r * s) :
    |r ^ 4 * s ^ 4 + r ^ 2 * s ^ 6 - 12 * r ^ 2 * s ^ 2 * u ^ 2 - 4 * s ^ 4 * u ^ 2 + 16 * u ^ 4| ≤
      18 * (r ^ 4 * s ^ 4) := by
  have hU : u ^ 2 ≤ r ^ 2 * s ^ 2 := by rw [← mul_pow, ← sq_abs]; gcongr
  have hW : s ^ 2 ≤ r ^ 2 / 4 := by nlinarith
  have h1 : r ^ 2 * s ^ 6 ≤ r ^ 4 * s ^ 4 / 4 :=
    calc r ^ 2 * s ^ 6 = r ^ 2 * s ^ 4 * s ^ 2 := by ring
      _ ≤ r ^ 2 * s ^ 4 * (r ^ 2 / 4) := by gcongr
      _ = r ^ 4 * s ^ 4 / 4 := by ring
  have h2 : u ^ 4 ≤ r ^ 4 * s ^ 4 :=
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ ≤ (r ^ 2 * s ^ 2) ^ 2 := by gcongr
      _ = r ^ 4 * s ^ 4 := by ring
  have h3 : s ^ 4 * u ^ 2 ≤ r ^ 4 * s ^ 4 / 4 :=
    calc s ^ 4 * u ^ 2 ≤ s ^ 4 * (r ^ 2 * s ^ 2) := by gcongr
      _ = r ^ 2 * s ^ 6 := by ring
      _ ≤ r ^ 4 * s ^ 4 / 4 := h1
  have h4 : r ^ 2 * s ^ 2 * u ^ 2 ≤ r ^ 4 * s ^ 4 :=
    calc r ^ 2 * s ^ 2 * u ^ 2 ≤ r ^ 2 * s ^ 2 * (r ^ 2 * s ^ 2) := by gcongr
      _ = r ^ 4 * s ^ 4 := by ring
  have h5 : 0 ≤ r ^ 2 * s ^ 6 := by positivity
  have h6 : 0 ≤ s ^ 4 * u ^ 2 := by positivity
  have h7 : 0 ≤ r ^ 2 * s ^ 2 * u ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (u ^ 2)]

/-- The bound of the coefficient of `n₁` in `eq:second-difference-identity`. -/
private theorem abs_coeff_one_le {r s u : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r / 2) (hu : |u| ≤ r * s) :
    |2 * u * r ^ 2 * (2 * r ^ 2 * s ^ 2 + s ^ 4 - 4 * u ^ 2)| ≤ 5 * (r ^ 5 * s ^ 3) := by
  have hr : 0 ≤ r := by linarith
  have hU : u ^ 2 ≤ r ^ 2 * s ^ 2 := by rw [← mul_pow, ← sq_abs]; gcongr
  have hW : s ^ 4 ≤ r ^ 2 * s ^ 2 / 4 :=
    calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
      _ ≤ (r ^ 2 / 4) * s ^ 2 := by gcongr; nlinarith
      _ = r ^ 2 * s ^ 2 / 4 := by ring
  have hb : |2 * r ^ 2 * s ^ 2 + s ^ 4 - 4 * u ^ 2| ≤ 9 / 4 * (r ^ 2 * s ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, pow_nonneg hs 4]
  rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg r)]
  have h5 : 0 ≤ r ^ 5 * s ^ 3 := by positivity
  calc 2 * |u| * r ^ 2 * |2 * r ^ 2 * s ^ 2 + s ^ 4 - 4 * u ^ 2|
      ≤ 2 * (r * s) * r ^ 2 * (9 / 4 * (r ^ 2 * s ^ 2)) := by gcongr
    _ = 9 / 2 * (r ^ 5 * s ^ 3) := by ring
    _ ≤ 5 * (r ^ 5 * s ^ 3) := by linarith

/-- The bound of the coefficient of `n₂` in `eq:second-difference-identity`. -/
private theorem abs_coeff_two_le {r s u : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r / 2) (hu : |u| ≤ r * s) :
    |4 * r ^ 4 * u ^ 2 - r ^ 6 * s ^ 2 - r ^ 4 * s ^ 4| ≤ 4 * (r ^ 6 * s ^ 2) := by
  have hU : u ^ 2 ≤ r ^ 2 * s ^ 2 := by rw [← mul_pow, ← sq_abs]; gcongr
  have hW : s ^ 2 ≤ r ^ 2 / 4 := by nlinarith
  have h1 : r ^ 4 * u ^ 2 ≤ r ^ 6 * s ^ 2 :=
    calc r ^ 4 * u ^ 2 ≤ r ^ 4 * (r ^ 2 * s ^ 2) := by gcongr
      _ = r ^ 6 * s ^ 2 := by ring
  have h2 : r ^ 4 * s ^ 4 ≤ r ^ 6 * s ^ 2 / 4 :=
    calc r ^ 4 * s ^ 4 = r ^ 4 * s ^ 2 * s ^ 2 := by ring
      _ ≤ r ^ 4 * s ^ 2 * (r ^ 2 / 4) := by gcongr
      _ = r ^ 6 * s ^ 2 / 4 := by ring
  have h3 : 0 ≤ r ^ 4 * u ^ 2 := by positivity
  have h4 : 0 ≤ r ^ 4 * s ^ 4 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **The bound of the second difference** (Supplement, proof of `lem:infrared`):
`|Δ²f - 2f₂| ≤ C |ξ|⁴ |ℓ|⁻⁶` for `|ξ| ≤ |ℓ|/2`, with `C = 32 (18 ‖n₀‖ + 5 ‖n₁‖ + 4 ‖n₂‖)`. -/
theorem norm_secondCentralDiff_integrand_sub_quadraticPart_le {ℓ ξ : E} (h : ‖ξ‖ ≤ ‖ℓ‖ / 2) :
    ‖secondCentralDiff ξ (N.integrand ℓ) 0 - (2 : ℝ) • N.quadraticPart ℓ ξ‖ ≤
      32 * (18 * ‖N.n₀‖ + 5 * ‖N.n₁‖ + 4 * ‖N.n₂‖) * ‖ξ‖ ^ 4 / ‖ℓ‖ ^ 6 := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · obtain rfl : ξ = 0 := norm_le_zero_iff.1 (by simpa using h)
    simp
  set r := ‖ℓ‖
  set s := ‖ξ‖
  have hr : 0 < r := norm_pos_iff.2 hℓ
  have hs : 0 ≤ s := norm_nonneg ξ
  have hu : |⟪ℓ, ξ⟫| ≤ r * s := abs_real_inner_le_norm ℓ ξ
  have hp : r / 2 ≤ ‖ℓ + ξ‖ := by
    have := norm_sub_le (ℓ + ξ) ξ
    rw [add_sub_cancel_right] at this
    linarith
  have hm : r / 2 ≤ ‖ℓ - ξ‖ := by
    have := norm_add_le (ℓ - ξ) ξ
    rw [sub_add_cancel] at this
    linarith
  have hD : r ^ 12 / 16 ≤ r ^ 8 * ‖ℓ + ξ‖ ^ 2 * ‖ℓ - ξ‖ ^ 2 :=
    calc r ^ 12 / 16 = r ^ 8 * (r / 2) ^ 2 * (r / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [N.secondCentralDiff_integrand_sub_quadraticPart (norm_pos_iff.1 (by linarith))
    (norm_pos_iff.1 (by linarith)), norm_smul, Real.norm_of_nonneg (by positivity)]
  have hY : ‖(r ^ 4 * s ^ 4 + r ^ 2 * s ^ 6 - 12 * r ^ 2 * s ^ 2 * ⟪ℓ, ξ⟫ ^ 2 -
            4 * s ^ 4 * ⟪ℓ, ξ⟫ ^ 2 + 16 * ⟪ℓ, ξ⟫ ^ 4) • N.n₀ ℓ ℓ +
          (2 * ⟪ℓ, ξ⟫ * r ^ 2 * (2 * r ^ 2 * s ^ 2 + s ^ 4 - 4 * ⟪ℓ, ξ⟫ ^ 2)) • N.n₁ ℓ ξ +
          (4 * r ^ 4 * ⟪ℓ, ξ⟫ ^ 2 - r ^ 6 * s ^ 2 - r ^ 4 * s ^ 4) • N.n₂ ξ ξ‖ ≤
        r ^ 6 * s ^ 4 * (18 * ‖N.n₀‖ + 5 * ‖N.n₁‖ + 4 * ‖N.n₂‖) := by
    refine (norm_add₃_le).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have h0 := (abs_coeff_zero_le hs h hu)
    have h1 := (abs_coeff_one_le hs h hu)
    have h2 := (abs_coeff_two_le hs h hu)
    have k0 : ‖N.n₀ ℓ ℓ‖ ≤ ‖N.n₀‖ * r * r := N.n₀.le_opNorm₂ ℓ ℓ
    have k1 : ‖N.n₁ ℓ ξ‖ ≤ ‖N.n₁‖ * r * s := N.n₁.le_opNorm₂ ℓ ξ
    have k2 : ‖N.n₂ ξ ξ‖ ≤ ‖N.n₂‖ * s * s := N.n₂.le_opNorm₂ ξ ξ
    calc _ ≤ 18 * (r ^ 4 * s ^ 4) * (‖N.n₀‖ * r * r) + 5 * (r ^ 5 * s ^ 3) * (‖N.n₁‖ * r * s) +
          4 * (r ^ 6 * s ^ 2) * (‖N.n₂‖ * s * s) := by gcongr
      _ = _ := by ring
  calc 2 / (r ^ 8 * ‖ℓ + ξ‖ ^ 2 * ‖ℓ - ξ‖ ^ 2) * ‖_‖
      ≤ 2 / (r ^ 12 / 16) * (r ^ 6 * s ^ 4 * (18 * ‖N.n₀‖ + 5 * ‖N.n₁‖ + 4 * ‖N.n₂‖)) := by
        gcongr
    _ = _ := by field_simp; ring

/-! ### Homogeneity -/

/-- **`f₂(·, ξ)` is homogeneous of degree `-4`** (Supplement, proof of `lem:infrared`):
`f₂(rℓ, ξ) = r⁻⁴ f₂(ℓ, ξ)` for every real `r`. -/
theorem quadraticPart_smul_left (r : ℝ) (ℓ ξ : E) :
    N.quadraticPart (r • ℓ) ξ = (r ^ 4)⁻¹ • N.quadraticPart ℓ ξ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  have ha : ‖ℓ‖ ≠ 0 := norm_ne_zero_iff.2 hℓ
  simp only [quadraticPart, norm_smul, Real.norm_eq_abs, mul_pow, inner_smul_left, map_smul,
    smul_apply, smul_smul, (by decide : Even 4).pow_abs, (by decide : Even 6).pow_abs,
    (by decide : Even 8).pow_abs, conj_trivial]
  match_scalars <;> field_simp

/-- **`f₂(ℓ, ·)` is homogeneous of degree `2`**: `f₂(ℓ, sξ) = s² f₂(ℓ, ξ)`. -/
theorem quadraticPart_smul_right (s : ℝ) (ℓ ξ : E) :
    N.quadraticPart ℓ (s • ξ) = s ^ 2 • N.quadraticPart ℓ ξ := by
  simp only [quadraticPart, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    map_smul, smul_apply, smul_smul]
  match_scalars <;> ring

/-- **The bound of `f₂`**: `|f₂(ℓ, ξ)| ≤ (5 ‖n₀‖ + 2 ‖n₁‖ + ‖n₂‖) |ξ|² |ℓ|⁻⁴`, so that
`Σ(ξ) = O(|ξ|²)` (Supplement, proof of `lem:infrared`). -/
theorem norm_quadraticPart_le (ℓ ξ : E) :
    ‖N.quadraticPart ℓ ξ‖ ≤ (5 * ‖N.n₀‖ + 2 * ‖N.n₁‖ + ‖N.n₂‖) * ‖ξ‖ ^ 2 / ‖ℓ‖ ^ 4 := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  set r := ‖ℓ‖
  set s := ‖ξ‖
  have hr : 0 < r := norm_pos_iff.2 hℓ
  have hu : |⟪ℓ, ξ⟫| ≤ r * s := abs_real_inner_le_norm ℓ ξ
  have hu2 : ⟪ℓ, ξ⟫ ^ 2 ≤ (r * s) ^ 2 := by rw [← sq_abs]; gcongr
  have k0 : ‖N.n₀ ℓ ℓ‖ ≤ ‖N.n₀‖ * r * r := N.n₀.le_opNorm₂ ℓ ℓ
  have k1 : ‖N.n₁ ℓ ξ‖ ≤ ‖N.n₁‖ * r * s := N.n₁.le_opNorm₂ ℓ ξ
  have k2 : ‖N.n₂ ξ ξ‖ ≤ ‖N.n₂‖ * s * s := N.n₂.le_opNorm₂ ξ ξ
  have htri (A B C D : V) : ‖A - B - C + D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact norm_sub_le _ _
  refine (htri _ _ _ _).trans ?_
  have h4 : |(4 : ℝ)| = 4 := abs_of_nonneg (by norm_num)
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_div, abs_mul, abs_pow, abs_two, h4,
    abs_of_nonneg (norm_nonneg ℓ), abs_of_nonneg (norm_nonneg ξ), abs_of_nonneg (sq_nonneg ⟪ℓ, ξ⟫)]
  calc _ ≤ (r ^ 4)⁻¹ * (‖N.n₂‖ * s * s) + 2 * (r * s) / r ^ 6 * (‖N.n₁‖ * r * s) +
        s ^ 2 / r ^ 6 * (‖N.n₀‖ * r * r) + 4 * (r * s) ^ 2 / r ^ 8 * (‖N.n₀‖ * r * r) := by
        gcongr
    _ = _ := by field_simp; ring

/-- **`f₂(·, ξ)` is integrable on every shell** `{a ≤ |ℓ| ≤ b}`, `a > 0`. -/
theorem integrableOn_preimage_norm_quadraticPart [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (ξ : E) {I : Set ℝ} {a b : ℝ}
    (ha : 0 < a) (hI : I ⊆ Icc a b) :
    IntegrableOn (fun ℓ ↦ N.quadraticPart ℓ ξ) (norm ⁻¹' I) μ :=
  integrableOn_preimage_norm_of_continuousOn μ (N.continuousOn_quadraticPart.comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ h ↦ h) ha hI

/-- **`f(·, ξ)` is integrable on every shell** `{a ≤ |ℓ| ≤ b}` with `|ξ| < a`. -/
theorem integrableOn_preimage_norm_integrand [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {ξ : E} {I : Set ℝ} {a b : ℝ}
    (hξ : ‖ξ‖ < a) (hI : I ⊆ Icc a b) :
    IntegrableOn (fun ℓ ↦ N.integrand ℓ ξ) (norm ⁻¹' I) μ := by
  refine integrableOn_preimage_norm_of_continuousOn_Icc μ (N.continuousOn_integrand.comp
    (continuous_id.prodMk continuous_const).continuousOn fun ℓ hℓ ↦ ?_) hI
  have h : ‖ξ‖ < ‖ℓ‖ := hξ.trans_le hℓ.1
  refine ⟨norm_pos_iff.1 ((norm_nonneg ξ).trans_lt h), fun h0 ↦ ?_⟩
  rw [show ℓ = -ξ from eq_neg_of_add_eq_zero_left h0, norm_neg] at h
  exact lt_irrefl _ h

/-- **The integral of `f₂` over a spherical shell** (Supplement, proof of `lem:infrared`): in
dimension `4`, `f₂(·, ξ)` is homogeneous of degree `-4`, so that
`∫_{a < |ℓ| < b} f₂(ℓ, ξ) dℓ = ln(b/a) ∫_{S³} f₂(ω, ξ) dσ(ω)`. -/
theorem setIntegral_preimage_norm_Ioo_quadraticPart [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (hE : finrank ℝ E = 4) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ξ : E) :
    ∫ ℓ in norm ⁻¹' Ioo a b, N.quadraticPart ℓ ξ ∂μ =
      Real.log (b / a) • ∫ ω, N.quadraticPart ω ξ ∂μ.toSphere := by
  refine setIntegral_preimage_norm_Ioo_of_homogeneous_neg_finrank μ ha hab fun ω _ r hr ↦ ?_
  rw [quadraticPart_smul_left, hE, Nat.cast_ofNat, Real.rpow_neg (ha.trans hr.1).le]
  norm_cast

/-- On the unit sphere, `f₂(ω, ξ) = n₂ - 2u n₁ - w n₀ + 4u² n₀` (Supplement `eq:f-two` at
`|ℓ| = 1`). -/
theorem quadraticPart_of_norm_eq_one {ω : E} (hω : ‖ω‖ = 1) (ξ : E) :
    N.quadraticPart ω ξ = N.n₂ ξ ξ - (2 * ⟪ω, ξ⟫) • N.n₁ ω ξ - ‖ξ‖ ^ 2 • N.n₀ ω ω +
      (4 * ⟪ω, ξ⟫ ^ 2) • N.n₀ ω ω := by
  simp [quadraticPart, hω]

end BubbleNumerator

end CoreLean.WilsonLoop
