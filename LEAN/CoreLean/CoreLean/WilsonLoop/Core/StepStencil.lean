module

public import CoreLean.WilsonLoop.Core.FaceSpread
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.LevelOperatorsOne
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Stencil

@[expose] public section

/-!
# The step at `U = 1` is a decimated stencil

At the trivial configuration the linear part of the relative average is the straight average
(Core `prop:relative-average`(v), `prop:momentum-space`(i); `sq_smul_Qstep_one_apply`): `L² Q(1) A`
at the bond `(y, μ)` of `T^{(j+1)}` is `L⁻³ Σ_{x ∈ [-h, h]⁴} Σ_{i < L} A_μ(Ly + x + i e_μ)`.  This
is a stencil of `T^{(j)}` with integer shifts and coefficients which do not depend on the torus,
the shifts `x + i e_ρ` and the coefficient `L⁻³` from the component `ρ` to itself (`stepShift`,
`stepCoeff`), read at the sites `Ly` of the coarse lattice: `L² Q(1)` is the pull-back along
`(μ, y) ↦ (μ, Ly)` of the stencil (`sq_smul_Qstep_one_apply_stencil`).  The coefficients are
real, so the stencil preserves the `𝔤`-valued forms, and the complex extension of the step
`Q̃_j(1)` of the levels is the same decimated stencil on the `𝔤^c`-valued forms
(`extend_levelStep_inBall_one`).  This is the input of the locality of `Q̃_j(1)` in Supplement
`S-sec:symbols`, "Symbols".

The decimation `y ↦ Ly` reads the integer points: `L` times the residue of `z` modulo `nn (j + 1)`
is the residue of `L z` modulo `nn j = L nn (j + 1)` (`MultiscaleAverages.up_intCast`).

## Main definitions

* `MultiscaleAverages.stepShift h`, `MultiscaleAverages.stepCoeff h`: the shifts and the
  coefficients of the stencil of `L² Q(1)`.
* `MultiscaleAverages.stepStencil h m k j V`: the decimated stencil, on the fields with values in
  `V`.

## Main statements

* `MultiscaleAverages.up_intCast`: the decimation of the residue of `z` is that of `L z`.
* `MultiscaleAverages.stepStencil_apply`: the decimated stencil is the straight average.
* `MultiscaleAverages.sq_smul_Qstep_one_apply_stencil`: `L² Q(1)` is the decimated stencil.
* `MultiscaleAverages.sq_smul_Qstep_one_apply_mem`: it preserves the `𝔤`-valued forms.
* `WilsonLoop.extend_levelStep_inBall_one`: so is the complex extension of `Q̃_j(1)`.

## References

* Core `prop:relative-average`(v), `prop:momentum-space`(i); Supplement `S-sec:symbols`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace MultiscaleAverages

open LatticePaths BlockPaths

variable {h m k j : ℕ}

/-- **The decimation reads the integer points**: for `j < k`, `L` times the residue of `z` modulo
`nn (j + 1)` is the residue of `L z` modulo `nn j = L nn (j + 1)`
(`ZMod.natCast_mul_val_intCast`). -/
theorem up_intCast (hj : j < k) (z : Fin 4 → ℤ) :
    up h m k j (fun ν ↦ (z ν : ZMod (nn h m k (j + 1)))) =
      fun ν ↦ (((2 * h + 1 : ℕ) * z ν : ℤ) : ZMod (nn h m k j)) :=
  funext fun ν ↦ ZMod.natCast_mul_val_intCast (nn_succ h m k j hj) (z ν)

variable (h) in
/-- **The shifts of the stencil of the step at `U = 1`**: `x + i e_ρ` for the component `ρ`, the
points `x ∈ [-h, h]⁴` of the block (`BlockPaths.offP`) and `0 ≤ i < L`, `L = 2h + 1`. -/
def stepShift (p : Fin 4 × Pts h × Fin (2 * h + 1)) : Fin 4 → ℤ :=
  offP h p.2.1 + Pi.single p.1 (p.2.2 : ℤ)

variable (h) in
/-- **The coefficients of the stencil of the step at `U = 1`**: `L⁻³` from the component `ρ` of
the shift to itself, `0` otherwise. -/
def stepCoeff (p : Fin 4 × Pts h × Fin (2 * h + 1)) (μ' μ : Fin 4) : ℝ :=
  if p.1 = μ' ∧ μ = μ' then (((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ else 0

variable (h m k j) in
/-- **The operator of the step at `U = 1`** (Core `prop:relative-average`(v),
`prop:momentum-space`(i)): the stencil of the shifts `stepShift` and the coefficients `stepCoeff`
of `T^{(j)}`, read at the bonds `(Ly, μ)` of `T^{(j+1)}`, on the fields with values in any space
`V`:
`f ↦ ((μ, y) ↦ L⁻³ Σ_{x ∈ [-h, h]⁴} Σ_{i < L} f(μ, Ly + x + i e_μ))` (`stepStencil_apply`).  It is
`L² Q(1)` (`sq_smul_Qstep_one_apply_stencil`). -/
def stepStencil (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [SMulCommClass ℂ ℝ V] :
    (Fin 4 × Site (nn h m k j) → V) →ₗ[ℂ] (Fin 4 × Site (nn h m k (j + 1)) → V) :=
  LinearMap.funLeft ℂ V (Prod.map id (up h m k j)) ∘ₗ
    scalarStencilOp ℂ (fun p σ ↦ (stepShift h p σ : ZMod (nn h m k j))) (stepCoeff h)

theorem stepStencil_apply {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [SMulCommClass ℂ ℝ V] (f : Fin 4 × Site (nn h m k j) → V) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    stepStencil h m k j V f (μ, y) = (((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ • ∑ x : Pts h,
      ∑ i : Fin (2 * h + 1), f (μ, ofs (up h m k j y) (offP h x) + (i : ℕ) • unit _ μ) := by
  rw [stepStencil, LinearMap.comp_apply, LinearMap.funLeft_apply, scalarStencilOp_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single μ]
  · simp only [Prod.map_fst, Prod.map_snd, id_eq, stepCoeff, true_and, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (up h m k j y + fun σ ↦ (stepShift h (μ, x, i) σ : ZMod (nn h m k j))) =
      ofs (up h m k j y) (offP h x + Pi.single μ (i : ℤ)) from rfl, ofs_add_single,
      natCast_zsmul]
  · exact fun ρ _ hρ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [stepCoeff, hρ]
  · exact fun hμ ↦ absurd (Finset.mem_univ μ) hμ

/-- **At the trivial configuration the step is a decimated stencil** (Core
`prop:relative-average`(v), `prop:momentum-space`(i)): `L² Q(1) A` at the bond `(y, μ)` of
`T^{(j+1)}` is `stepStencil` at `(y, μ)` (`sq_smul_Qstep_one_apply`, `stepStencil_apply`). -/
theorem sq_smul_Qstep_one_apply_stencil (A : Form1 N (nn h m k j)) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • Qstep h m k j 1 A) μ y =
      stepStencil h m k j _ (fun a ↦ A a.1 a.2) (μ, y) := by
  rw [stepStencil_apply, sq_smul_Qstep_one_apply, ← Complex.coe_smul]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ (Fin.sum_univ_eq_sum_range
    (fun i ↦ A μ (ofs (up h m k j y) (offP h x) + i • unit _ μ)) _).symm

/-- **The step at `U = 1` preserves the `𝔤`-valued forms** (Core `prop:momentum-space`(i)):
the coefficients of its stencil are real (`sq_smul_Qstep_one_apply_stencil`). -/
theorem sq_smul_Qstep_one_apply_mem {G : GaugeGroup N} (hG : G.LieInput)
    {A : Form1 N (nn h m k j)} (hA : ∀ μ x, A μ x ∈ G.lie) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • Qstep h m k j 1 A) μ y ∈ G.lie := by
  rw [sq_smul_Qstep_one_apply_stencil, stepStencil, LinearMap.comp_apply]
  exact scalarStencilOp_apply_mem (M := G.lieSubmodule hG) _ _ (fun a ↦ hA a.1 a.2) _

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup MultiscaleAverages

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The complex extension of the step at `U = 1` is a decimated stencil**: on the `𝔤^c`-valued
`1`-forms, `Q̃_j(1)` is `stepStencil`, the stencil of the shifts `stepShift` and the coefficients
`stepCoeff` of `T^{(j)}` read at the bonds `(Ly, μ)` (`levelStep_inBall_one`,
`sq_smul_Qstep_one_apply_stencil`, `extendHom_compressForm1L2_eq`), for every radius `r` of the
averages. -/
theorem extend_levelStep_inBall_one {h m k j : ℕ} (r : ℝ) (hj : j ≤ k) :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
        (levelStep hG h m k (Average.InBall r) Average.logU 1 j) = stepStencil h m k j _ := by
  rw [levelStep_inBall_one hG r hj]
  refine extendHom_compressForm1L2_eq hG (fun f μ y ↦ sq_smul_Qstep_one_apply_mem hG
    (fun μ x ↦ LieSpace.valForm1L2_apply_mem f μ x) μ y) fun F μ y ↦ ?_
  rw [LinearMap.smul_apply, sq_smul_Qstep_one_apply_stencil, stepStencil_apply,
    stepStencil_apply]
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum]

end WilsonLoop

end CoreLean
