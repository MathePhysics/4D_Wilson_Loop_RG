module

public import CoreLean.MomentumPhi
public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.Core.HessianStencil
public import CoreLean.WilsonLoop.Core.StencilSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.StencilAdjoint

/-!
# The symbols of the lattice Laplacians at `U = 1`

Supplement `S-eq:feynman-functional`: "At `U = 1` both `𝐇 + D_U D_Uᵀ` and `D_Uᵀ D_U` are the
lattice Laplacian, with the symbol `s(ℓ)` on each component", `s(p) = Σ_μ |e^{ip_μ} - 1|²`
(`MomentumSymbols.Del0`).  This file sets up the stencils and proves the identities of their
matrix symbols; the fibre symbols of the complex extensions of the operators on the
`𝔤^c`-valued forms of the tori are derived from them in `Core.SymbolsAtOne`
(`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`,
`hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`).

The covariant derivative `D = D(1)` at the spacing `a` is the forward difference
`(Dλ)_μ(x) = a⁻¹ (λ(x + e_μ) - λ(x))`, a stencil (`ofLp_covariantDerivative_one_apply`); by
summation by parts (`sum_inner_scalarStencilOp_apply`) its adjoint is the backward difference
`(Dᵀ A)(x) = a⁻¹ Σ_μ (A_μ(x - e_μ) - A_μ(x))` (`adjoint_covariantDerivative_one`), the stencil of
the opposite shifts and the transposed coefficients `ds1Coeff`, and so is its complex
extension (`extendHom_adjoint_covariantDerivative_one`); it is also the compression
`covariantDivergence` of upstream's `D^*_U` at `U = 1` (`covariantDivergence_one`).  The
symbols of these stencils are matrices (`scalarStencilSymbol`): `f_μ = e^{ip_μ} - 1` for `D` at
`a = 1` (`scalarStencilSymbol_unitShift_d0Coeff`), its conjugate transpose for `Dᵀ`
(`scalarStencilSymbol_unitShift_ds1Coeff`), and for `𝐇(1) = ∂ᵀ∂` the product of the symbols
`F_{(μ,ν), i} = f_μ δ_{iν} - f_ν δ_{iμ}` of `∂` and `F'_{μ, (κ,ν)} = [ν = μ ≠ κ] f̄_κ` of `∂ᵀ`
(`scalarStencilSymbol_hessShift_hessCoeff`).  Then `f^* f = s`
(`conjTranspose_mul_scalarStencilSymbol_unitShift_d0Coeff`), `F' F + f f^* = s · 1`
(`scalarStencilSymbol_hessShift_hessCoeff_add_mul_conjTranspose`, from
`F' F = |f|² 1 - f f^*`, `sum_ite_ne_mul_sub_mul_ite`) and `F f = 0`
(`scalarStencilSymbol_unitShift_d1Coeff_mul_d0Coeff`).

## Main statements

* `ofLp_covariantDerivative_one_apply`, `ofLp_adjoint_covariantDerivative_one_apply`: `D(1)` and
  `D(1)ᵀ` on the `𝔤`-valued forms are the forward and backward differences.
* `covariantDivergence_one`: so is the compression of upstream's `D^*_U` at `U = 1`.
* `extendHom_adjoint_covariantDerivative_one`: the complex extension of `D(1)ᵀ` is a stencil.
* `sum_ite_ne_mul_sub_mul_ite`: the symbol-level identity `i_g (f ∧ e_i) = ⟨g, f⟩ e_i - g_i f`.
* `conjTranspose_mul_scalarStencilSymbol_unitShift_d0Coeff`,
  `scalarStencilSymbol_hessShift_hessCoeff_add_mul_conjTranspose`: `f^* f = s` and
  `F' F + f f^* = s · 1`.
* `scalarStencilSymbol_unitShift_d1Coeff_mul_d0Coeff`,
  `scalarStencilSymbol_hessShift_hessCoeff_mul_d0Coeff`: `F f = 0` and `F' F f = 0`.

## References

* Supplement `S-eq:feynman-functional`, `S-sec:symbols` ("Symbols"); Core `def:differences`,
  `def:hessian`.
-/

@[expose] public section

open Filter Representation AddAction CoreLean.MomentumSymbols
open scoped Matrix InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open scoped LieSpace

variable {N n : ℕ}

/-! ### The divergence and the phases of the unit shifts -/

/-- The shifts `-σ e_ρ` are the opposites of the shifts `σ e_ρ`. -/
theorem unitShift_neg (σ : ℤ) : unitShift (-σ) = -unitShift σ := by
  funext r μ
  cases r <;> simp [unitShift, Pi.single_apply, apply_ite Neg.neg]

@[simp]
theorem unitShift_none (σ : ℤ) : unitShift σ none = 0 :=
  rfl

@[simp]
theorem unitShift_some (σ : ℤ) (ρ : Fin 4) : unitShift σ (some ρ) = Pi.single ρ σ :=
  rfl

/-- **The phase of the shift `σ e_ρ`** in the symbols: `p · (σ e_ρ) = σ p_ρ`. -/
@[simp]
theorem sum_ofReal_mul_intCast_single {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (ρ : ι) (σ : ℤ) : ∑ j, (p j : ℂ) * ((Pi.single ρ σ : ι → ℤ) j : ℂ) = σ * p ρ := by
  simp [Pi.single_apply, mul_comm]

/-! ### The covariant derivative at `U = 1` and its adjoint on the `𝔤`-valued forms -/

section Real

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The covariant derivative at `U = 1` on the `𝔤`-valued forms is the forward difference**
`(Dλ)_μ(x) = a⁻¹ (λ(x + e_μ) - λ(x))` (Core `def:differences`(i), (v)): its complex extension
is the stencil of `extend_covariantDerivative_one`, which has real coefficients. -/
theorem ofLp_covariantDerivative_one_apply (a : ℝ) (f : LieSpace.L2 hG (Site n))
    (b : Fin 4 × Site n) :
    (covariantDerivative hG (a : ℂ) (1 : Config N n) f).ofLp b =
      scalarStencilOp ℝ (fun r μ ↦ (unitShift 1 r μ : ZMod n)) (a⁻¹ • d0Coeff)
        (fun c : Unit × Site n ↦ f.ofLp c.2) b := by
  apply (LieSpace.realForm hG).incl_injective
  have h := congrFun (LinearMap.congr_fun (extend_covariantDerivative_one hG a (n := n))
    ((RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).incl f)) b
  rw [RealForm.extendHom_incl, RealForm.piLp_incl_apply] at h
  rw [h]
  simp [map_sum, map_smul]

/-- **The adjoint of the covariant derivative at `U = 1` is the backward difference**
`(Dᵀ A)(x) = a⁻¹ Σ_μ (A_μ(x - e_μ) - A_μ(x))`, the stencil of the opposite shifts and the
transposed coefficients (`ds1Coeff`) read at the one component of the fields `Unit × Site n`:
summation by parts (`sum_inner_scalarStencilOp_apply`).  It is upstream's covariant divergence
at `U = 1` (`adjoint_covariantDerivative`, `covariantDivergence_one`). -/
theorem adjoint_covariantDerivative_one [NeZero n] (a : ℝ) :
    (covariantDerivative hG (a : ℂ) (1 : Config N n)).adjoint =
      (WithLp.linearEquiv 2 ℝ (Site n → LieSpace hG)).symm.toLinearMap ∘ₗ
        LinearMap.funLeft ℝ _ (fun x : Site n ↦ ((), x)) ∘ₗ
        scalarStencilOp ℝ (fun r μ ↦ (unitShift (-1) r μ : ZMod n)) (a⁻¹ • ds1Coeff) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).toLinearMap := by
  refine ((LinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  have h := sum_inner_scalarStencilOp_apply (fun r μ ↦ (unitShift (-1) r μ : ZMod n))
    (a⁻¹ • ds1Coeff) g.ofLp fun c : Unit × Site n ↦ f.ofLp c.2
  have hv : -(fun r μ ↦ (unitShift (-1) r μ : ZMod n)) = fun r μ ↦ (unitShift 1 r μ : ZMod n) :=
    funext fun r ↦ funext fun μ ↦ by simp [unitShift_neg]
  rw [hv, Fintype.sum_prod_type, Fintype.sum_unique] at h
  simp only [PiLp.inner_apply, ofLp_covariantDerivative_one_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply]
  exact h

/-- The values of the backward difference `D(1)ᵀ` (`adjoint_covariantDerivative_one`). -/
theorem ofLp_adjoint_covariantDerivative_one_apply [NeZero n] (a : ℝ)
    (g : LieSpace.L2 hG (Fin 4 × Site n)) (x : Site n) :
    ((covariantDerivative hG (a : ℂ) (1 : Config N n)).adjoint g).ofLp x =
      scalarStencilOp ℝ (fun r μ ↦ (unitShift (-1) r μ : ZMod n)) (a⁻¹ • ds1Coeff) g.ofLp
        ((), x) := by
  rw [adjoint_covariantDerivative_one]
  rfl

/-- **The covariant divergence at `U = 1` is the backward difference**
`(D^* A)(x) = a⁻¹ Σ_μ (A_μ(x - e_μ) - A_μ(x))` on the `𝔤`-valued forms (Core
`def:differences`(i)): upstream's `D^*_U` compressed to the `𝔤`-valued forms
(`covariantDivergence`) is the adjoint of `D(1)` (`adjoint_covariantDerivative`), which is the
stencil of `adjoint_covariantDerivative_one`. -/
theorem covariantDivergence_one [NeZero n] (a : ℝ) :
    covariantDivergence hG (1 : Config N n) (a : ℂ) =
      (WithLp.linearEquiv 2 ℝ (Site n → LieSpace hG)).symm.toLinearMap ∘ₗ
        LinearMap.funLeft ℝ _ (fun x : Site n ↦ ((), x)) ∘ₗ
        scalarStencilOp ℝ (fun r μ ↦ (unitShift (-1) r μ : ZMod n)) (a⁻¹ • ds1Coeff) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).toLinearMap := by
  rw [← adjoint_covariantDerivative, adjoint_covariantDerivative_one]

/-- **The complex extension of the adjoint of the covariant derivative at `U = 1` is a
stencil**, the backward difference on the `𝔤^c`-valued forms
(`ofLp_adjoint_covariantDerivative_one_apply`), read at the one component of the fields
`Unit × Site n`. -/
theorem extendHom_adjoint_covariantDerivative_one [NeZero n] (a : ℝ) :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG (a : ℂ) (1 : Config N n)).adjoint =
      LinearMap.funLeft ℂ _ (fun x : Site n ↦ ((), x)) ∘ₗ
        scalarStencilOp ℂ (fun r μ ↦ (unitShift (-1) r μ : ZMod n)) (a⁻¹ • ds1Coeff) := by
  refine (RealForm.eq_extendHom_of_incl _ _ fun g ↦ funext fun x ↦ ?_).symm
  simp [ofLp_adjoint_covariantDerivative_one_apply, map_sum, map_smul]

end Real

/-! ### The symbols of the differences -/

section Symbols

variable (p : EuclideanSpace ℝ (Fin 4))

/-- **The symbol of the gradient** `∂` of the `0`-forms: `f_μ(p) = e^{ip_μ} - 1`. -/
@[simp]
theorem scalarStencilSymbol_unitShift_d0Coeff (μ : Fin 4) (u : Unit) :
    scalarStencilSymbol (unitShift 1) d0Coeff p μ u = Complex.exp (Complex.I * p μ) - 1 := by
  simp [Fintype.sum_option, d0Coeff, sub_eq_neg_add, apply_ite ((↑) : ℝ → ℂ)]

/-- **The symbol of the divergence** `∂ᵀ` of the `1`-forms is the conjugate transpose of that of
the gradient (`scalarStencilSymbol_neg_transpose`). -/
theorem scalarStencilSymbol_unitShift_ds1Coeff :
    scalarStencilSymbol (unitShift (-1)) ds1Coeff p =
      (scalarStencilSymbol (unitShift 1) d0Coeff p)ᴴ := by
  rw [unitShift_neg]
  exact scalarStencilSymbol_neg_transpose _ _ _

/-- **The symbol of the differential** `∂` of the `1`-forms:
`F_{(μ,ν), i}(p) = f_μ(p) δ_{iν} - f_ν(p) δ_{iμ}`, `f_μ(p) = e^{ip_μ} - 1`. -/
theorem scalarStencilSymbol_unitShift_d1Coeff (b : Fin 4 × Fin 4) (i : Fin 4) :
    scalarStencilSymbol (unitShift 1) d1Coeff p b i =
      (Complex.exp (Complex.I * p b.1) - 1) * (if i = b.2 then 1 else 0) -
        (Complex.exp (Complex.I * p b.2) - 1) * (if i = b.1 then 1 else 0) := by
  simp only [scalarStencilSymbol_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, d1Coeff, ite_and, Fintype.sum_option, unitShift_none, Pi.zero_apply,
    Int.cast_zero, mul_zero, Finset.sum_const_zero, Complex.exp_zero, Complex.ofReal_sub,
    apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero, mul_sub, mul_ite, mul_one,
    unitShift_some, sum_ofReal_mul_intCast_single, Int.cast_one, one_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

/-- **The symbol of the codifferential** `∂ᵀ` of the `2`-forms:
`F'_{μ, (κ,ν)}(p) = f̄_κ(p)` if `ν = μ ≠ κ`, and `0` otherwise. -/
theorem scalarStencilSymbol_unitShift_ds2Coeff (μ : Fin 4) (b : Fin 4 × Fin 4) :
    scalarStencilSymbol (unitShift (-1)) ds2Coeff p μ b =
      if b.2 = μ ∧ b.1 ≠ μ then star (Complex.exp (Complex.I * p b.1) - 1) else 0 := by
  simp only [Int.reduceNeg, scalarStencilSymbol_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, ds2Coeff, ne_eq, ite_and, ite_not, Fintype.sum_option, unitShift_none,
    Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Complex.exp_zero,
    Complex.ofReal_neg, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero, Complex.ofReal_one, mul_neg,
    mul_ite, mul_one, unitShift_some, sum_ofReal_mul_intCast_single, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_sub, RCLike.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, star_one]
  split_ifs <;> ring_nf

/-- **The symbol of `𝐇(1) = ∂ᵀ ∂` is the product of the symbols** of `∂ᵀ` and `∂`
(`scalarStencilSymbol_comp`). -/
theorem scalarStencilSymbol_hessShift_hessCoeff :
    scalarStencilSymbol hessShift hessCoeff p =
      scalarStencilSymbol (unitShift (-1)) ds2Coeff p *
        scalarStencilSymbol (unitShift 1) d1Coeff p :=
  scalarStencilSymbol_comp _ _ _ _ _

/-- **The symbol of `∂ᵀ ∂` on the `0`-forms is the lattice Laplacian**:
`f^* f = Σ_μ |e^{ip_μ} - 1|² = s(p)` (`Del0`). -/
theorem conjTranspose_mul_scalarStencilSymbol_unitShift_d0Coeff :
    (scalarStencilSymbol (unitShift 1) d0Coeff p)ᴴ *
        scalarStencilSymbol (unitShift 1) d0Coeff p = (Del0 p.ofLp : ℂ) • 1 := by
  ext u u'
  obtain rfl : u = u' := Subsingleton.elim _ _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, scalarStencilSymbol_unitShift_d0Coeff,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Del0, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- **The interior product of an exterior product** on the symbols: for `f, g : ι → R`,
`Σ_{κ ≠ μ} g_κ (f_κ δ_{iμ} - f_μ δ_{iκ}) = ⟨g, f⟩ δ_{μi} - f_μ g_i`, the `μ`-component of
`i_g (f ∧ e_i) = ⟨g, f⟩ e_i - g_i f` (the pairs `(κ, μ)`, `κ ≠ μ`, are the `2`-forms).  With
`g = f̄` it is the identity `F' F = |f|² 1 - f f^*` behind
`scalarStencilSymbol_hessShift_hessCoeff_add_mul_conjTranspose`. -/
theorem sum_ite_ne_mul_sub_mul_ite {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f g : ι → R) (μ i : ι) :
    (∑ κ, if κ ≠ μ then
        g κ * ((f κ * if i = μ then 1 else 0) - f μ * if i = κ then 1 else 0) else 0) =
      (∑ κ, g κ * f κ) * (if μ = i then 1 else 0) - f μ * g i := by
  by_cases h : i = μ
  · subst h
    have hκ (κ : ι) : (if κ ≠ i then
        g κ * ((f κ * if i = i then 1 else 0) - f i * if i = κ then 1 else 0) else 0) =
          g κ * f κ - if κ = i then g i * f i else 0 := by
      by_cases hκ : κ = i
      · simp [hκ]
      · simp [hκ, Ne.symm hκ]
    rw [Finset.sum_congr rfl fun κ _ ↦ hκ κ, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, mul_one]
    ring
  · have hκ (κ : ι) : (if κ ≠ μ then
        g κ * ((f κ * if i = μ then 1 else 0) - f μ * if i = κ then 1 else 0) else 0) =
          -if κ = i then g i * f μ else 0 := by
      by_cases hκ : κ = i
      · subst hκ
        simp [h]
      · by_cases hκμ : κ = μ <;> simp [hκ, hκμ, h, Ne.symm h, Ne.symm hκ]
    rw [Finset.sum_congr rfl fun κ _ ↦ hκ κ, Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Ne.symm h, ite_false, mul_zero]
    ring

/-- **The symbol of `∂ᵀ ∂ + ∂ ∂ᵀ` on the `1`-forms is the lattice Laplacian on each
component**:
`F' F + f f^* = s(p) · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²` (`Del0`). -/
theorem scalarStencilSymbol_hessShift_hessCoeff_add_mul_conjTranspose :
    scalarStencilSymbol hessShift hessCoeff p +
        scalarStencilSymbol (unitShift 1) d0Coeff p *
          (scalarStencilSymbol (unitShift 1) d0Coeff p)ᴴ = (Del0 p.ofLp : ℂ) • 1 := by
  ext μ i
  rw [Matrix.add_apply, scalarStencilSymbol_hessShift_hessCoeff]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, scalarStencilSymbol_unitShift_ds2Coeff,
    scalarStencilSymbol_unitShift_d1Coeff, Matrix.conjTranspose_apply,
    scalarStencilSymbol_unitShift_d0Coeff, Fintype.sum_unique, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Del0, Complex.ofReal_sum, ite_and, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_ite_ne_mul_sub_mul_ite (fun κ ↦ Complex.exp (Complex.I * p κ) - 1)
    (fun κ ↦ star (Complex.exp (Complex.I * p κ) - 1)), sub_add_cancel]
  congr 1
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']

/-- **The curvature of a gradient vanishes on the symbols**: `F f = 0`, the `(μ, ν)`-component
being `f_μ f_ν - f_ν f_μ` (Core `lem:covariance`(iii) at `U = 1`). -/
theorem scalarStencilSymbol_unitShift_d1Coeff_mul_d0Coeff :
    scalarStencilSymbol (unitShift 1) d1Coeff p * scalarStencilSymbol (unitShift 1) d0Coeff p =
      0 := by
  ext b u
  simp only [Matrix.mul_apply, scalarStencilSymbol_unitShift_d1Coeff,
    scalarStencilSymbol_unitShift_d0Coeff, sub_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.zero_apply]
  ring

/-- **The symbol of `𝐇(1) = ∂ᵀ ∂` annihilates that of the gradient**: `F' F f = 0`
(`scalarStencilSymbol_unitShift_d1Coeff_mul_d0Coeff`). -/
theorem scalarStencilSymbol_hessShift_hessCoeff_mul_d0Coeff :
    scalarStencilSymbol hessShift hessCoeff p * scalarStencilSymbol (unitShift 1) d0Coeff p =
      0 := by
  rw [scalarStencilSymbol_hessShift_hessCoeff, Matrix.mul_assoc,
    scalarStencilSymbol_unitShift_d1Coeff_mul_d0Coeff, Matrix.mul_zero]

end Symbols


end CoreLean.WilsonLoop
