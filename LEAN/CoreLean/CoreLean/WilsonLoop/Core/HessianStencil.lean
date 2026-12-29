module

public import CoreLean.ActionQuadratic
public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.DifferencesOneMap
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.TorusStencil
public import CoreLean.WilsonLoop.GaugeGroup.PreservesLie

/-!
# The differences and the Hessian at `U = 1` are stencils

At the trivial configuration the differences of the lattice are plain differences, the
covariant derivative of the `0`-forms is the gradient `∂` (`D0L_one_apply`), and the Hessian of
the Wilson action is `𝐇(1) = ∂^T ∂` (upstream's `RetainedUnit.hessLin_oneC`; Core `def:hessian`,
`def:differences`): finite difference operators with coefficients which do not depend on the
torus, stencils (`scalarStencilOp`) with integer shifts.  So is the complex
extension of the Hessian of the `𝔤`-valued forms (`levelHessian`), on the `𝔤^c`-valued forms
(`extend_levelHessian_one`), and so is that of the covariant derivative, read on the fields with
one component (`extend_covariantDerivative_one`).  This is the input of the locality of `𝐇(1)`
and of the coarse gauge actions `D̄_j(1)` in Supplement `S-sec:symbols`, "Symbols".

## Main definitions

* `unitShift σ`: the shifts `0` and `σ e_ρ` of the differences.
* `d0Coeff`, `ds1Coeff`, `d1Coeff`, `ds2Coeff`: the coefficients of `∂` on the `0`-forms, of
  `∂^T` on the `1`-forms, of `∂` on the `1`-forms and of `∂^T` on the `2`-forms.
* `hessShift`, `hessCoeff`: the shifts and the coefficients of `𝐇(1) = ∂^T ∂`.

## Main statements

* `D0L_one_apply`, `Ds1_one_apply`, `D1_one_apply`, `Ds2_one_apply`: `∂` and `∂^T` are
  stencils.
* `extend_covariantDerivative_one`: so is the complex extension of `covariantDerivative hG a 1`,
  on the fields `Unit × Site n`.
* `hessLin_one_apply`: `𝐇(1)` is the stencil of the shifts `hessShift` and the coefficients
  `hessCoeff`.
* `extend_levelHessian_one`: so is the complex extension of `levelHessian hG 1`.

## References

* Core `def:differences`, `def:hessian`; Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean

open GaugeGroup

namespace WilsonLoop

variable {N n : ℕ}

/-! ### The differences at `U = 1` -/

/-- **The shifts of the differences**: `0` and `σ e_ρ`. -/
def unitShift (σ : ℤ) : Option (Fin 4) → Fin 4 → ℤ
  | none => 0
  | some ρ => Pi.single ρ σ

theorem intCast_unitShift_none (σ : ℤ) : (fun μ ↦ (unitShift σ none μ : ZMod n)) = 0 := by
  funext μ
  simp [unitShift]

theorem intCast_unitShift_some (σ : ℤ) (ρ : Fin 4) :
    (fun μ ↦ (unitShift σ (some ρ) μ : ZMod n)) = (σ : ZMod n) • unit n ρ := by
  funext μ
  by_cases h : μ = ρ
  · subst h
    simp [unitShift, unit]
  · simp [unitShift, unit, h]

/-- **The coefficients of the gradient `∂` of the `0`-forms**, read on the fields with one
component: `(∂λ)_μ(x) = λ(x + e_μ) - λ(x)` (Core `def:differences`(i), (v)). -/
def d0Coeff : Option (Fin 4) → Fin 4 → Unit → ℝ
  | none, _, _ => -1
  | some ρ, μ, _ => if ρ = μ then 1 else 0

/-- **The covariant derivative at `U = 1` is a stencil**, the gradient at the spacing `a`, on the
fields `Unit × Site n` with one component (Core `def:differences`(i), (v)). -/
theorem D0L_one_apply (a : ℝ) (l : Form0 N n) (μ : Fin 4) (x : Site n) :
    SequenceOperators.D0L (a : ℂ) (1 : Config N n) l μ x = scalarStencilOp ℂ
      (fun p μ ↦ (unitShift 1 p μ : ZMod n)) (a⁻¹ • d0Coeff) (fun b : Unit × Site n ↦ l b.2)
        (μ, x) := by
  rw [scalarStencilOp_apply, Fintype.sum_option]
  simp [SequenceOperators.D0L, D0, Dfw, d0Coeff, intCast_unitShift_none, intCast_unitShift_some,
    ← Complex.coe_smul, sub_eq_add_neg, add_comm]

/-- **The coefficients of the divergence `∂ᵀ` of the `1`-forms**, the transposes of those of the
gradient (`d0Coeff`): with the shifts `0` and `-e_ρ` (`unitShift (-1)`),
`(∂ᵀ A)(x) = Σ_μ (A_μ(x - e_μ) - A_μ(x))` (Core `def:differences`). -/
def ds1Coeff : Option (Fin 4) → Unit → Fin 4 → ℝ :=
  fun r _ μ ↦ d0Coeff r μ ()

/-- **Upstream's divergence at `U = 1` is a stencil**, the backward differences
`(D^* A)(x) = a⁻¹ Σ_μ (A_μ(x - e_μ) - A_μ(x))` at the spacing `a`, with values on the fields
`Unit × Site n` with one component (Core `def:differences`(i), (v)); the companion of
`D0L_one_apply`. -/
theorem Ds1_one_apply (a : ℝ) (A : Form1 N n) (x : Site n) :
    Ds1 (a : ℂ) (1 : Config N n) A x = scalarStencilOp ℂ
      (fun r μ ↦ (unitShift (-1) r μ : ZMod n)) (a⁻¹ • ds1Coeff)
        (fun b : Fin 4 × Site n ↦ A b.1 b.2) ((), x) := by
  rw [scalarStencilOp_apply, Fintype.sum_option]
  simp [Ds1, Dbw, ds1Coeff, d0Coeff, intCast_unitShift_none, intCast_unitShift_some,
    ← Complex.coe_smul, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

/-- **The coefficients of the differential `∂` of the `1`-forms**: `(∂A)_{μν}(x)` is
`A_ν(x + e_μ) - A_μ(x + e_ν) + A_μ(x) - A_ν(x)`. -/
def d1Coeff : Option (Fin 4) → Fin 4 × Fin 4 → Fin 4 → ℝ
  | none, b, i => (if i = b.1 then 1 else 0) - (if i = b.2 then 1 else 0)
  | some ρ, b, i => (if ρ = b.1 ∧ i = b.2 then 1 else 0) - (if ρ = b.2 ∧ i = b.1 then 1 else 0)

/-- **The coefficients of the codifferential `∂^T` of the `2`-forms**: `(∂^T F)_μ(x)` is
`Σ_{ν ≠ μ} (F_{νμ}(x - e_ν) - F_{νμ}(x))`. -/
def ds2Coeff : Option (Fin 4) → Fin 4 → Fin 4 × Fin 4 → ℝ
  | none, μ, b => -(if b.2 = μ ∧ b.1 ≠ μ then 1 else 0)
  | some ρ, μ, b => if ρ = b.1 ∧ b.2 = μ ∧ b.1 ≠ μ then 1 else 0

/-- **`∂` at `U = 1` is a stencil** (Core `def:differences`(ii) at the spacing `1`; upstream's
`RetainedSmallField.D1_oneC`). -/
theorem D1_one_apply (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 1 (1 : Config N n) A μ ν x = scalarStencilOp ℂ (fun p μ ↦ (unitShift 1 p μ : ZMod n))
      d1Coeff (fun a ↦ A a.1 a.2) ((μ, ν), x) := by
  rw [show (1 : Config N n) = RelativeAverage.oneC from rfl, RetainedSmallField.D1_oneC,
    scalarStencilOp_apply, Fintype.sum_option]
  simp [d1Coeff, sub_smul, Finset.sum_sub_distrib, ite_and, intCast_unitShift_none,
    intCast_unitShift_some]
  abel

/-- **`∂^T` at `U = 1` is a stencil** (Core `def:differences`(ii) at the spacing `1`). -/
theorem Ds2_one_apply (F : Form2 N n) (μ : Fin 4) (x : Site n) :
    Ds2 1 (1 : Config N n) F μ x =
      scalarStencilOp ℂ (fun p μ ↦ (unitShift (-1) p μ : ZMod n)) ds2Coeff
        (fun a ↦ F a.1.1 a.1.2 a.2) (μ, x) := by
  rw [scalarStencilOp_apply, Fintype.sum_option]
  simp only [Ds2, ne_eq, Dbw, inv_one, Config.val, Bool.false_eq_true, ↓reduceIte, Pi.one_apply,
    sub_eq_add_neg, Ad_one, smul_add, one_smul, smul_neg, ite_not, ds2Coeff, ite_and,
    Int.reduceNeg, intCast_unitShift_none, add_zero, neg_smul, ite_smul, zero_smul,
    Finset.sum_neg_distrib, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ,
    intCast_unitShift_some, Int.cast_neg, Int.cast_one, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq]
  rw [neg_add_eq_sub, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> abel

/-- **The complex extension of the covariant derivative of the `𝔤`-valued `0`-forms at `U = 1` is
a stencil**, the gradient at the spacing `a` on the `𝔤^c`-valued fields `Unit × Site n`
(`D0L_one_apply`, `extendHom_compressForm01L2_eq`). -/
theorem extend_covariantDerivative_one {G : GaugeGroup N} (hG : G.LieInput) (a : ℝ) :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG (a : ℂ) (1 : Config N n)) =
      scalarStencilOp ℂ (fun p μ ↦ (unitShift 1 p μ : ZMod n)) (a⁻¹ • d0Coeff) ∘ₗ
        LinearMap.funLeft ℂ _ Prod.snd := by
  refine extendHom_compressForm01L2_eq hG (fun f μ x ↦ ?_) fun F μ x ↦ ?_
  · rw [D0L_one_apply]
    apply scalarStencilOp_apply_mem (M := G.lieSubmodule hG)
    exact fun b ↦ LieSpace.valL2_apply_mem f b.2
  · simp only [LinearMap.comp_apply, D0L_one_apply, scalarStencilOp_apply,
      LinearMap.funLeft_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]

/-! ### The Hessian at `U = 1` -/

variable [NeZero n]

/-- **The shifts of `𝐇(1) = ∂^T ∂`**: the sums of those of `∂^T` and of `∂`. -/
def hessShift (q : Option (Fin 4) × Option (Fin 4)) : Fin 4 → ℤ :=
  unitShift (-1) q.1 + unitShift 1 q.2

/-- **The coefficients of `𝐇(1) = ∂^T ∂`**: the products of those of `∂^T` and of `∂`, summed
over the plaquette components. -/
def hessCoeff (q : Option (Fin 4) × Option (Fin 4)) (μ i : Fin 4) : ℝ :=
  ∑ b, ds2Coeff q.1 μ b * d1Coeff q.2 b i

omit [NeZero n] in
theorem intCast_hessShift : (fun q μ ↦ (hessShift q μ : ZMod n)) = fun q ↦
    (fun μ ↦ (unitShift (-1) q.1 μ : ZMod n)) + fun μ ↦ (unitShift 1 q.2 μ : ZMod n) := by
  funext q μ
  simp [hessShift]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The Hessian at `U = 1` is a stencil**: `𝐇(1) = ∂^T ∂` (upstream's
`RetainedUnit.hessLin_oneC`), the composite of the stencils `∂` and `∂^T` (`D1_one_apply`,
`Ds2_one_apply`, `scalarStencilOp_comp`). -/
theorem hessLin_one_apply (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    hessLin 1 hG one_ne_zero (1 : Config N n) A μ x =
      scalarStencilOp ℂ (fun q μ ↦ (hessShift q μ : ZMod n)) hessCoeff (fun a ↦ A a.1 a.2)
        (μ, x) := by
  have h1 : (1 : Config N n) = RelativeAverage.oneC := rfl
  rw [h1, RetainedUnit.hessLin_oneC hG one_ne_zero A, ← h1, Ds2_one_apply]
  have hD : (fun a : (Fin 4 × Fin 4) × Site n ↦ D1 1 (1 : Config N n) A a.1.1 a.1.2 a.2) =
      scalarStencilOp ℂ (fun p μ ↦ (unitShift 1 p μ : ZMod n)) d1Coeff (fun a ↦ A a.1 a.2) :=
    funext fun a ↦ D1_one_apply A a.1.1 a.1.2 a.2
  rw [hD, ← LinearMap.comp_apply, scalarStencilOp_comp, intCast_hessShift]
  simp only [scalarStencilOp_apply, hessCoeff]

/-- **The Hessian at `U = 1` preserves the `𝔤`-valued forms**: it commutes with the pointwise real
linear maps (`hessLin_one_map`). -/
theorem hessLin_one_apply_mem {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) (μ : Fin 4)
    (x : Site n) : hessLin 1 hG one_ne_zero (1 : Config N n) A μ x ∈ G.lie :=
  (GaugeGroup.preservesLie_uncurry_of_comp_comm hG fun f A ↦
    hessLin_one_map hG (a := 1) (by simp) f A).apply_mem (A := Function.uncurry A)
    (fun b ↦ hA b.1 b.2) (μ, x)

/-- **The complex extension of the Hessian of the `𝔤`-valued forms at `U = 1` is a stencil**, the
stencil `𝐇(1) = ∂^T ∂` on the `𝔤^c`-valued forms (`hessLin_one_apply`,
`extendHom_compressForm1L2_eq`). -/
theorem extend_levelHessian_one :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extend (levelHessian hG (1 : Config N n)) =
      scalarStencilOp ℂ (fun q μ ↦ (hessShift q μ : ZMod n)) hessCoeff := by
  rw [← RealForm.extendHom_self, levelHessian]
  refine extendHom_compressForm1L2_eq hG (fun f μ x ↦ hessLin_one_apply_mem hG
    (fun μ x ↦ LieSpace.valForm1L2_apply_mem f μ x) μ x) fun F μ x ↦ ?_
  simp only [hessLin_one_apply, scalarStencilOp_apply, Submodule.coe_sum,
    Submodule.coe_smul_of_tower]

end WilsonLoop

end CoreLean
