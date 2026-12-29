module

public import CoreLean.LevelsBridge
public import CoreLean.WilsonLoop.Core.StepStencil
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Transpose

/-!
# The transpose of the face spread is a decimated stencil

The face spread (`MultiscaleAverages.faceSpread`; our construction, a right inverse of the straight
average `L² Q(1)`) puts `L⁻¹ C_μ(y)` on the bonds `(Ly + p_⊥ + h e_μ, μ)` of the middle face of the
block `B(Ly)`.  Its transpose for the sums of the trace forms reads a `1`-form `A` of `T^{(j)}` at
these bonds: `(μ, y) ↦ L⁻² Σ_{p ∈ [-h, h]⁴} A_μ(Ly + p_⊥ + h e_μ)`, each face site being counted
`L` times.  This is a stencil of `T^{(j)}` with integer shifts and real coefficients which do not
depend on the torus (`faceShift`, `faceCoeff`), read at the sites `Ly` of the coarse lattice, as
the step at `U = 1` is (`MultiscaleAverages.stepStencil`).  So:

* the face spread commutes with the translations of the coarse lattice, which act on the fine one
  through the decimation `y ↦ Ly` (`faceSpread_translate`);
* the compression of the face stencil to the `𝔤`-valued forms is the transpose of that of the face
  spread (`WilsonLoop.adjoint_compressL2_faceStencil`), and its complex extension is the face
  stencil on the `𝔤^c`-valued forms (`WilsonLoop.extendHom_compressL2_faceStencil`).

These are the inputs of the symbol of the face spread along a chain of tori, which is a right
inverse of the symbol of the step (Supplement `S-eq:linear-setting`, "`Q` is onto", read on the
symbols).

## Main definitions

* `MultiscaleAverages.faceShift h`, `MultiscaleAverages.faceCoeff h`: the shifts and coefficients
  of the stencil of the transpose of the face spread.
* `MultiscaleAverages.faceStencil h m k j V`: the decimated stencil, on the fields with values in
  `V`.

## Main statements

* `MultiscaleAverages.faceSite_add`, `MultiscaleAverages.faceSpread_translate`: the face sites and
  the face spread commute with the translations.
* `MultiscaleAverages.faceStencil_apply`: the face stencil reads the face sites.
* `MultiscaleAverages.sum_traceForm_faceStencil`: it is the transpose of the face spread.
* `WilsonLoop.compressForm1L2_Qstep_one_comp_compressForm1L2_faceSpread`: the compression of the
  face spread is a right inverse of that of `L² Q(1)`.
* `WilsonLoop.adjoint_compressL2_faceStencil`, `WilsonLoop.extendHom_compressL2_faceStencil`: the
  compression of the face stencil is the transpose of that of the face spread; its complex
  extension is the face stencil itself.

## References

* Core `prop:relative-average`(v), `prop:momentum-space`(i),(iv); Supplement
  `S-eq:linear-setting`, `S-sec:symbols`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MultiscaleAverages

open LatticePaths BlockPaths

variable {h m k j : ℕ}

/-! ### The face spread commutes with the translations -/

/-- **The face sites move with the decimation**: for `j < k`, the face site of the block of
`t + y` is `Lt` plus that of the block of `y` (`LevelsBridge.up_add`). -/
theorem faceSite_add (hj : j < k) (μ : Fin 4) (t y : Site (nn h m k (j + 1))) (p : Pts h) :
    faceSite h m k j μ (t + y) p = up h m k j t + faceSite h m k j μ y p := by
  rw [faceSite, faceSite, LevelsBridge.up_add h m k j hj, ofs, ofs, add_assoc]

/-- **The face spread commutes with the translations** of the coarse lattice, acting on the fine
one through the decimation: for `j < k`, the face spread of `C` translated by `t` is the face spread
of `C` translated by `Lt` (`faceSite_add`). -/
theorem faceSpread_translate (hj : j < k) (t : Site (nn h m k (j + 1)))
    (C : Form1 N (nn h m k (j + 1))) :
    faceSpread h m k j (fun μ y ↦ C μ (t + y)) =
      fun μ s ↦ faceSpread h m k j C μ (up h m k j t + s) := by
  funext μ s
  simp only [faceSpread_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun y ↦ ?_
  simp only [Equiv.coe_addLeft, faceSite_add hj, add_right_inj]

/-! ### Its transpose is a decimated stencil -/

variable (h) in
/-- **The shifts of the stencil of the transpose of the face spread**: the offset
`p_⊥ + h e_ρ` of the face site of the bond in the direction `ρ`, for the points `p ∈ [-h, h]⁴` of
the block (`faceSite`). -/
def faceShift (p : Fin 4 × Pts h) : Fin 4 → ℤ :=
  Function.update (offP h p.2) p.1 h

variable (h) in
/-- **The coefficients of the stencil of the transpose of the face spread**: `L⁻²` from the
component `ρ` of the shift to itself, `0` otherwise. -/
def faceCoeff (p : Fin 4 × Pts h) (μ' μ : Fin 4) : ℝ :=
  if p.1 = μ' ∧ μ = μ' then (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0

variable (h m k j) in
/-- **The face stencil**, the transpose of the face spread (`sum_traceForm_faceStencil`): the
stencil of the shifts `faceShift` and the coefficients `faceCoeff` of `T^{(j)}`, read at the bonds
`(Ly, μ)` of `T^{(j+1)}`, on the fields with values in any space `V`:
`f ↦ ((μ, y) ↦ L⁻² Σ_{p ∈ [-h, h]⁴} f(μ, Ly + p_⊥ + h e_μ))` (`faceStencil_apply`). -/
def faceStencil (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [SMulCommClass ℂ ℝ V] :
    (Fin 4 × Site (nn h m k j) → V) →ₗ[ℂ] (Fin 4 × Site (nn h m k (j + 1)) → V) :=
  LinearMap.funLeft ℂ V (Prod.map id (up h m k j)) ∘ₗ
    scalarStencilOp ℂ (fun p σ ↦ (faceShift h p σ : ZMod (nn h m k j))) (faceCoeff h)

/-- **The face stencil is a stencil followed by a decimation**, by definition: it is the stencil
of the shifts `faceShift` and coefficients `faceCoeff`, read at the sites `Ly`. -/
theorem faceStencil_eq_funLeft_comp_scalarStencilOp (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [SMulCommClass ℂ ℝ V] :
    faceStencil h m k j V = LinearMap.funLeft ℂ V (Prod.map id (up h m k j)) ∘ₗ
      scalarStencilOp ℂ (fun p σ ↦ (faceShift h p σ : ZMod (nn h m k j))) (faceCoeff h) :=
  rfl

/-- **The face stencil reads the face sites**: at the bond `(y, μ)` of `T^{(j+1)}` it is `L⁻²` times
the sum of `f` over the bonds `(Ly + p_⊥ + h e_μ, μ)` of the middle face of the block `B(Ly)`, each
face site being counted `L` times (`faceSite`). -/
theorem faceStencil_apply {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [SMulCommClass ℂ ℝ V] (f : Fin 4 × Site (nn h m k j) → V) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    faceStencil h m k j V f (μ, y) =
      (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ • ∑ p : Pts h, f (μ, faceSite h m k j μ y p) := by
  rw [faceStencil, LinearMap.comp_apply, LinearMap.funLeft_apply, scalarStencilOp_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single μ]
  · simp only [Prod.map_fst, Prod.map_snd, id_eq, faceCoeff, true_and, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum]
    rfl
  · exact fun ρ _ hρ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [faceCoeff, hρ]
  · exact fun hμ ↦ absurd (Finset.mem_univ μ) hμ

/-- **The face stencil preserves the `𝔤`-valued forms**: its coefficients are real. -/
theorem faceStencil_apply_mem {G : GaugeGroup N} (hG : G.LieInput)
    {f : Fin 4 × Site (nn h m k j) → Mat} (hf : ∀ b, f b ∈ G.lie)
    (b : Fin 4 × Site (nn h m k (j + 1))) :
    faceStencil h m k j Mat f b ∈ G.lie :=
  scalarStencilOp_apply_mem (M := G.lieSubmodule hG) _ _ hf _

/-- **The face stencil is the transpose of the face spread** for the sums of the trace forms
`⟨X, Y⟩ = Re tr X^* Y`: both sides are `L⁻² Σ_{μ, y, p} ⟨f(μ, Ly + p_⊥ + h e_μ), C_μ(y)⟩`
(`faceStencil_apply`, `faceSpread_apply`). -/
theorem sum_traceForm_faceStencil (f : Fin 4 × Site (nn h m k j) → Mat)
    (C : Form1 N (nn h m k (j + 1))) :
    ∑ b, traceForm N (faceStencil h m k j Mat f b) (C b.1 b.2) =
      ∑ b, traceForm N (f b) (faceSpread h m k j C b.1 b.2) := by
  have hL : (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ = (((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [Fintype.sum_prod_type, faceStencil_apply, faceSpread_apply, hL, Complex.coe_smul,
    map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [apply_ite (traceForm N _), map_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup MultiscaleAverages

variable {G : GaugeGroup N} (hG : G.LieInput) {h m k j : ℕ}

/-- **The compression of the face spread is a right inverse of that of `L² Q(1)`** (Core
`prop:relative-average`(v), `prop:momentum-space`(i)): for `j < k`, on the `𝔤`-valued `1`-forms
(`Qstep_one_faceSpread`), the face spread preserving them (`faceSpread_mem_lie`). -/
theorem compressForm1L2_Qstep_one_comp_compressForm1L2_faceSpread (hj : j < k) :
    LieSpace.compressForm1L2 hG
        (((((2 * h + 1 : ℕ) : ℂ) ^ 2) • Qstep h m k j (1 : Config N (nn h m k j))).restrictScalars
          ℝ) ∘ₗ LieSpace.compressForm1L2 hG ((faceSpread h m k j).restrictScalars ℝ) =
      LinearMap.id := by
  rw [← LieSpace.compressForm1L2_comp_of_mapsTo _ (T' := (faceSpread h m k j).restrictScalars ℝ)
    fun f μ x ↦ faceSpread_mem_lie hG (LieSpace.valForm1L2_apply_mem f) μ x,
    ← LieSpace.compressForm1L2_id (hG := hG)]
  exact congrArg _ (LinearMap.ext fun C ↦ Qstep_one_faceSpread hj C)

/-- **The compression of the face stencil is the transpose of that of the face spread**
(`sum_traceForm_faceStencil`, `LieSpace.adjoint_compressL2`). -/
theorem adjoint_compressL2_faceStencil :
    (LieSpace.compressL2 hG ((faceStencil h m k j Mat).restrictScalars ℝ)).adjoint =
      LieSpace.compressForm1L2 hG ((faceSpread h m k j).restrictScalars ℝ) := by
  rw [LieSpace.compressForm1L2_eq_compressL2]
  exact LieSpace.adjoint_compressL2 fun _ g ↦
    sum_traceForm_faceStencil _ (Function.curry (LieSpace.valL2 hG _ g))

/-- **The complex extension of the compression of the face stencil is the face stencil** on the
`𝔤^c`-valued forms (`faceStencil_apply_mem`, `extendHom_compressL2_eq`). -/
theorem extendHom_compressL2_faceStencil :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
        (LieSpace.compressL2 hG ((faceStencil h m k j Mat).restrictScalars ℝ)) =
      faceStencil h m k j (G.lieCSubmodule hG) := by
  refine extendHom_compressL2_eq hG (fun f ↦ faceStencil_apply_mem hG
    (LieSpace.valL2_apply_mem f)) fun F b ↦ ?_
  rw [faceStencil_apply, faceStencil_apply]
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum]

end WilsonLoop

end CoreLean
