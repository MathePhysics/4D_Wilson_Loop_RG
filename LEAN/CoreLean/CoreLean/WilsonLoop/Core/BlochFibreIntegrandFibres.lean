import CoreLean.WilsonLoop.Core.BlochFibreIntegrand
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.FieldExtend

/-!
# The one-loop integrand of a covariant family through the Bloch fibres

Supplement `S-sec:symbols`, "Symbols": "`𝓜` is the one-loop integrand of its Bloch form, with
internal lines at the quasi-momenta `p'` and `p' + p`".  The integrand `blochFibreIntegrand` of a
family `A` of operators at the fibre `χ` and the plane wave of `q` is, entry by entry,
`(dim E)⁻¹ Σ_a Φ_χ(B̄_{μa}, B_{νa})` at the complex plane waves `B_{νa} = e_ν e^{ip·y} T_a`
(`blochFibreIntegrand_apply`), with the one-loop form `Φ_χ` extended to the complex fields
(`LinearMap.fieldExtend₂`): a vertex `tr(Q_χ b̃ Ã₂[B̄, B])` and a bubble
`tr(Q_χ b̃ Ã₁[B̄] b̃ Ã₁[B])`, `Ã₁`, `Ã₂` the complex extensions of the first and second
derivatives of `A` at `0` (`fieldExtend₂_fibreOneLoopForm`).

When the family is covariant under all the translations of the torus,
`A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹`, and `b` commutes with them (as at `U = 1`), the derivatives are
covariant too (`ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp`), so that
`Ã₁[B]` shifts the quasi-momenta by the plane wave `ψ_q` of `B`, `Ã₁[B̄]` by `-ψ_q`, and
`Ã₂[B̄, B]` commutes with the translations (`LinearMap.fieldExtend_mem_isotypic`,
`Representation.mem_isotypic_linHom_iff`).  The traces are then traces of products of Bloch
fibres (`Representation.IsTwistedIntertwiningMap.blochFibre_comp`): the vertex is
`tr(b̂(χ) Ã₂[B̄, B]^(χ))`, and the bubble is
`tr(b̂(χ) Ã₁[B̄]^(ψ_q + χ) b̂(ψ_q + χ) Ã₁[B]^(χ))`, with its internal lines at `χ` and
`ψ_q + χ` (`blochFibreIntegrand_apply_eq_trace_blochFibre`).  On the tori acting on themselves
the fibres of the stencils are their symbols (`blochFibre_stencilOp_planeWave`), so this is the
step from the integrand to functions of the momenta `p'` and `p' + p`.

## Main statements

* `planeWaveField_mem_isotypic`, `star_planeWaveField_mem_isotypic`: the plane waves of `q` and
  their conjugates lie in the isotypic components of `ψ_q` and `-ψ_q`.
* `blochFibreIntegrand_apply`: the entries of the integrand are the complex extensions of the
  one-loop form at the plane waves.
* `fieldExtend₂_fibreOneLoopForm`: the vertex and the bubble at the complex fields.
* `fderiv_apply_of_covariant`, `fderiv_fderiv_apply_of_covariant`: the first and second
  derivatives at `0` of a covariant family are covariant.
* `blochFibreIntegrand_apply_eq_trace_blochFibre`: for a covariant family, the vertex and the
  bubble are traces of products of Bloch fibres at `χ` and `ψ_q + χ`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Filter Finset Matrix Module Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

variable {K : ℕ} [NeZero K]

/-! ### The plane waves as Bloch waves -/

/-- **The plane waves of `q` are Bloch waves of `ψ_q`**: `B(μ, g + x) = ψ_q(g) B(μ, x)` for
`B = c e^{ip·y}`. -/
theorem planeWaveField_mem_isotypic (q : Site K) (c : Fin 4 → ℂ) :
    planeWaveField q c ∈
      (translation ℂ ℂ (Site K) (Fin 4 × Site K)).isotypic (planeWave q) := fun g ↦ by
  funext b
  simp only [translation_apply, planeWaveField, AddAction.prodSnd_vadd, vadd_eq_add,
    AddChar.map_add_eq_mul, Pi.smul_apply, smul_eq_mul, toAdd_ofAdd]
  ring

/-- **The conjugate plane waves of `q` are Bloch waves of `-ψ_q`**. -/
theorem star_planeWaveField_mem_isotypic (q : Site K) (c : Fin 4 → ℂ) :
    star (planeWaveField q c) ∈
      (translation ℂ ℂ (Site K) (Fin 4 × Site K)).isotypic (-planeWave q) := fun g ↦ by
  funext b
  have h := congrFun (planeWaveField_mem_isotypic q c g) b
  simp only [translation_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [translation_apply, Pi.star_apply, h, star_mul', Pi.smul_apply, smul_eq_mul,
    AddChar.neg_apply, AddChar.map_neg_eq_conj, RCLike.star_def]

/-! ### The entries of the integrand at the complex plane waves -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The entries of a bilinear form read at the plane waves** (the entries of
`W_q^* [Φ] W_q`): `(dim E)⁻¹ Σ_a Φ(B̄_{μa}, B_{νa})` with the complex plane waves
`B_{νa} = e_ν e^{ip·y} T_a`, `T_a` the orthonormal basis of `E` of `bilinearCoeff`. -/
theorem conjTranspose_planeWaveMatrix_mul_matrixOf_bilinearCoeff_mul_apply
    (Φ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ) (q : Site K)
    (μ ν : Fin 4) :
    ((planeWaveMatrix q)ᴴ * Matrix.of (bilinearCoeff Φ) * planeWaveMatrix q) μ ν =
      (finrank ℝ E : ℂ)⁻¹ * ∑ a, LinearMap.fieldExtend₂ Φ.toLinearMap₁₂
        (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1)))
        (planeWaveField q (Pi.single ν 1)) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, bilinearCoeff,
    LinearMap.fieldExtend₂, ContinuousLinearMap.toLinearMap₁₂_apply, planeWaveMatrix,
    Pi.star_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Finset.mul_sum, Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ sum_congr rfl fun a _ ↦ ?_
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe]
  ring

/-! ### The one-loop form at the complex fields -/

section OneLoopForm

variable {H β V W : Type*} [AddCommGroup H] [Fintype H] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {σ : Representation ℂ (Multiplicative H) W}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ W] in
/-- **The one-loop form at the complex fields** `w ⊗ X`, `w' ⊗ X`: the vertex
`tr(Q_χ b̃ Ã₂[w ⊗ X, w' ⊗ X])` minus the bubble `tr(Q_χ b̃ Ã₁[w ⊗ X] b̃ Ã₁[w' ⊗ X])`, with the
complex extensions `Ã₁`, `Ã₂` of `A₁`, `A₂` (`LinearMap.fieldExtend`, `LinearMap.fieldExtend₂`). -/
theorem fieldExtend₂_fibreOneLoopForm (e : RealForm V W) (χ : AddChar H ℂ) (b : V →L[ℝ] V)
    (A₁ : (β → E) →L[ℝ] V →L[ℝ] V) (A₂ : (β → E) →L[ℝ] (β → E) →L[ℝ] V →L[ℝ] V) (X : E)
    (w w' : β → ℂ) :
    LinearMap.fieldExtend₂ (fibreOneLoopForm σ e χ b A₁ A₂).toLinearMap₁₂ X w w' =
      LinearMap.trace ℂ W (σ.isotypicProj χ ∘ₗ e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          LinearMap.fieldExtend₂ (A₂.toLinearMap₁₂.compr₂ e.extendCLM) X w w') -
        LinearMap.trace ℂ W (σ.isotypicProj χ ∘ₗ e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          LinearMap.fieldExtend (e.extendCLM ∘ₗ (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)) X w ∘ₗ
          e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          LinearMap.fieldExtend (e.extendCLM ∘ₗ (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)) X w') := by
  set L₁ := e.extendCLM ∘ₗ (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)
  set B := e.extend (b : V →ₗ[ℝ] V)
  have hbub : σ.isotypicProj χ ∘ₗ B ∘ₗ LinearMap.fieldExtend L₁ X w ∘ₗ B ∘ₗ
      LinearMap.fieldExtend L₁ X w' = ∑ x, ∑ y, (w x * w' y) •
        (σ.isotypicProj χ ∘ₗ B ∘ₗ L₁ (Pi.single x X) ∘ₗ B ∘ₗ L₁ (Pi.single y X)) := by
    simp only [LinearMap.fieldExtend_apply, ← Module.End.mul_eq_comp, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have hver : σ.isotypicProj χ ∘ₗ B ∘ₗ
      LinearMap.fieldExtend₂ (A₂.toLinearMap₁₂.compr₂ e.extendCLM) X w w' =
      ∑ x, ∑ y, (w x * w' y) • (σ.isotypicProj χ ∘ₗ B ∘ₗ
        e.extend (A₂ (Pi.single x X) (Pi.single y X) : V →ₗ[ℝ] V)) := by
    simp only [LinearMap.fieldExtend₂, ← Module.End.mul_eq_comp, Finset.mul_sum, mul_smul_comm]
    rfl
  rw [hbub, hver, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, ← smul_sub]
  change _ • fibreOneLoopForm σ e χ b A₁ A₂ (Pi.single x X) (Pi.single y X) = _
  rw [fibreOneLoopForm_apply, fibreTrace_apply, fibreTrace_apply]
  simp only [ContinuousLinearMap.toLinearMap_mul, Module.End.mul_eq_comp, e.extend_comp, L₁, B,
    LinearMap.comp_apply, RealForm.extendCLM_apply, ContinuousLinearMap.coe_coe,
    LinearMap.comp_assoc]

end OneLoopForm

/-! ### The derivatives of a covariant family -/

section Covariant

variable {G X V : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : Representation ℝ G X} {ρ : Representation ℝ G V} {A : X → V →L[ℝ] V}

/-- The operator `ρ(g)` of a representation on a finite-dimensional space, as a continuous linear
equivalence. -/
private def repCLE {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (π : Representation ℝ G Y) (g : G) : Y ≃L[ℝ] Y :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (π.toHomUnits g)).toContinuousLinearEquiv

private theorem repCLE_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (π : Representation ℝ G Y) (g : G) (y : Y) :
    repCLE π g y = π g y :=
  rfl

private theorem repCLE_symm_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (π : Representation ℝ G Y) (g : G) (y : Y) :
    (repCLE π g).symm y = π g⁻¹ y :=
  rfl

/-- A covariant family `A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹` is `A ∘ τ_g = c_g ∘ A` for the conjugation
`c_g` as a continuous linear equivalence. -/
private theorem comp_repCLE_eq (hA : ∀ g x, (A (τ g x) : V →ₗ[ℝ] V) = ρ.linHom ρ g (A x))
    (g : G) : A ∘ repCLE τ g = (repCLE ρ g).arrowCongr (repCLE ρ g) ∘ A := by
  funext x
  refine ContinuousLinearMap.coe_injective ?_
  rw [Function.comp_apply, Function.comp_apply, repCLE_apply, hA]
  ext v
  simp [Representation.linHom_apply, ContinuousLinearEquiv.arrowCongr_apply, repCLE_apply,
    repCLE_symm_apply]

/-- **The first derivative of a covariant family is covariant**: if
`A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹`, then `DA(0)[τ_g x] = ρ(g) DA(0)[x] ρ(g)⁻¹`
(`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`).  No differentiability is
needed. -/
theorem fderiv_apply_of_covariant (hA : ∀ g x, (A (τ g x) : V →ₗ[ℝ] V) = ρ.linHom ρ g (A x))
    (g : G) (x : X) :
    (fderiv ℝ A 0 (τ g x) : V →ₗ[ℝ] V) = ρ.linHom ρ g (fderiv ℝ A 0 x) := by
  have h := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp (repCLE τ g)
    ((repCLE ρ g).arrowCongr (repCLE ρ g)) (x := 0)
    (Filter.Eventually.of_forall fun y ↦ congrFun (comp_repCLE_eq hA g) y) x
  rw [map_zero] at h
  rw [← repCLE_apply τ, h]
  ext v
  simp [Representation.linHom_apply, ContinuousLinearEquiv.arrowCongr_apply, repCLE_apply,
    repCLE_symm_apply]

/-- **The second derivative of a covariant family is covariant**: if
`A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹`, then `D²A(0)[τ_g x, τ_g y] = ρ(g) D²A(0)[x, y] ρ(g)⁻¹`
(`ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp`). -/
theorem fderiv_fderiv_apply_of_covariant
    (hA : ∀ g x, (A (τ g x) : V →ₗ[ℝ] V) = ρ.linHom ρ g (A x)) (g : G) (x y : X) :
    (fderiv ℝ (fderiv ℝ A) 0 (τ g x) (τ g y) : V →ₗ[ℝ] V) =
      ρ.linHom ρ g (fderiv ℝ (fderiv ℝ A) 0 x y) := by
  have h := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp (repCLE τ g)
    ((repCLE ρ g).arrowCongr (repCLE ρ g)) (x := 0)
    (Filter.Eventually.of_forall fun y ↦ congrFun (comp_repCLE_eq hA g) y) x y
  rw [map_zero] at h
  rw [← repCLE_apply τ, ← repCLE_apply τ g y, h]
  ext v
  simp [Representation.linHom_apply, ContinuousLinearEquiv.arrowCongr_apply, repCLE_apply,
    repCLE_symm_apply]

end Covariant

/-! ### The integrand through the Bloch fibres -/

section Integrand

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
/-- **The entries of the one-loop integrand at the complex plane waves**: the entry `(μ, ν)` of
`blochFibreIntegrand` is `(dim E)⁻¹ Σ_a [tr(Q_χ b̃ Ã₂[B̄_{μa}, B_{νa}]) -
tr(Q_χ b̃ Ã₁[B̄_{μa}] b̃ Ã₁[B_{νa}])]`, with the complex plane waves `B_{νa} = e_ν e^{ip·y} T_a`
and the complex extensions `Ã₁`, `Ã₂` of the derivatives `DA(0)`, `D²A(0)`. -/
theorem blochFibreIntegrand_apply (σ : Representation ℂ (Multiplicative (Site K)) W)
    (e : RealForm V W) (b : V →L[ℝ] V) (A : (Fin 4 × Site K → E) → V →L[ℝ] V) (q : Site K)
    (χ : AddChar (Site K) ℂ) (μ ν : Fin 4) :
    blochFibreIntegrand σ e b A q χ μ ν = (finrank ℝ E : ℂ)⁻¹ * ∑ a,
      (LinearMap.trace ℂ W (σ.isotypicProj χ ∘ₗ e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          LinearMap.fieldExtend₂ ((fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ e.extendCLM)
            (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1)))
            (planeWaveField q (Pi.single ν 1))) -
        LinearMap.trace ℂ W (σ.isotypicProj χ ∘ₗ e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          LinearMap.fieldExtend (e.extendCLM ∘ₗ
            (fderiv ℝ A 0 : (Fin 4 × Site K → E) →ₗ[ℝ] V →L[ℝ] V))
            (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1))) ∘ₗ
          e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          LinearMap.fieldExtend (e.extendCLM ∘ₗ
            (fderiv ℝ A 0 : (Fin 4 × Site K → E) →ₗ[ℝ] V →L[ℝ] V))
            (stdOrthonormalBasis ℝ E a) (planeWaveField q (Pi.single ν 1)))) := by
  rw [blochFibreIntegrand, conjTranspose_planeWaveMatrix_mul_matrixOf_bilinearCoeff_mul_apply]
  simp only [fieldExtend₂_fibreOneLoopForm]

variable {Y D V' : Type*} [AddAction (Site K) Y] [Finite Y] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']

/-- **The one-loop integrand of a covariant family through the Bloch fibres** (Supplement
`S-sec:symbols`, "Symbols": "`𝓜` is the one-loop integrand of its Bloch form, with internal lines
at the quasi-momenta `p'` and `p' + p`").  Let the real fields `V` carry the translations `ρ` of
the torus, complexified by the translations of the complex fields `Y → V'`, with a fundamental
chart `c` of `Y`.  If the family `A` is covariant under all the translations,
`A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹`, and `b` commutes with them, then the entry `(μ, ν)` of the
integrand at the fibre `χ` is
`(dim E)⁻¹ Σ_a [tr(b̂(χ) Ã₂[B̄_{μa}, B_{νa}]^(χ)) -
tr(b̂(χ) Ã₁[B̄_{μa}]^(ψ_q + χ) b̂(ψ_q + χ) Ã₁[B_{νa}]^(χ))]`: the internal lines of the bubble
are the fibres at `χ` and `ψ_q + χ`. -/
theorem blochFibreIntegrand_apply_eq_trace_blochFibre (c : AddAction.FundamentalChart (Site K) D Y)
    {ρ : Representation ℝ (Multiplicative (Site K)) V} {e : RealForm V (Y → V')}
    (hρσ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V}
    (hA : ∀ g x, (A (translation ℝ E (Site K) (Fin 4 × Site K) g x) : V →ₗ[ℝ] V) =
      ρ.linHom ρ g (A x))
    {b : V →L[ℝ] V} (hb : ρ.IsIntertwiningMap ρ (b : V →ₗ[ℝ] V)) (q : Site K)
    (χ : AddChar (Site K) ℂ) (μ ν : Fin 4) :
    blochFibreIntegrand (translation ℂ V' (Site K) Y) e b A q χ μ ν =
      (finrank ℝ E : ℂ)⁻¹ * ∑ a,
      (LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) ∘ₗ
          blochFibre c c χ (LinearMap.fieldExtend₂
            ((fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ e.extendCLM)
            (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1)))
            (planeWaveField q (Pi.single ν 1)))) -
        LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) ∘ₗ
          blochFibre c c (planeWave q + χ) (LinearMap.fieldExtend (e.extendCLM ∘ₗ
            (fderiv ℝ A 0 : (Fin 4 × Site K → E) →ₗ[ℝ] V →L[ℝ] V))
            (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1)))) ∘ₗ
          blochFibre c c (planeWave q + χ) (e.extend (b : V →ₗ[ℝ] V)) ∘ₗ
          blochFibre c c χ (LinearMap.fieldExtend (e.extendCLM ∘ₗ
            (fderiv ℝ A 0 : (Fin 4 × Site K → E) →ₗ[ℝ] V →L[ℝ] V))
            (stdOrthonormalBasis ℝ E a) (planeWaveField q (Pi.single ν 1))))) := by
  have : NeZero (Fintype.card (Site K) : ℂ) := ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  rw [blochFibreIntegrand_apply]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  set σ := translation ℂ V' (Site K) Y
  set τ := translation ℝ E (Site K) (Fin 4 × Site K)
  set L₁ := e.extendCLM ∘ₗ (fderiv ℝ A 0 : (Fin 4 × Site K → E) →ₗ[ℝ] V →L[ℝ] V)
  set L₂ := (fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ e.extendCLM
  set B := e.extend (b : V →ₗ[ℝ] V)
  have hB : σ.IsIntertwiningMap σ B := hρσ.isIntertwiningMap_extend hb
  have hL₁ : ∀ g x, L₁ (τ g x) = σ.linHom σ g (L₁ x) := fun g x ↦ by
    simp only [L₁, LinearMap.comp_apply, RealForm.extendCLM_apply, ContinuousLinearMap.coe_coe]
    rw [fderiv_apply_of_covariant hA, hρσ.extend_linHom_apply]
  have hL₂ : ∀ g x y, L₂ (τ g x) (τ g y) = σ.linHom σ g (L₂ x y) := fun g x y ↦ by
    change e.extendCLM (fderiv ℝ (fderiv ℝ A) 0 (τ g x) (τ g y)) =
      σ.linHom σ g (e.extendCLM (fderiv ℝ (fderiv ℝ A) 0 x y))
    rw [RealForm.extendCLM_apply, RealForm.extendCLM_apply, fderiv_fderiv_apply_of_covariant hA,
      hρσ.extend_linHom_apply]
  have hw := mem_isotypic_linHom_iff.1 (LinearMap.fieldExtend_mem_isotypic hL₁
    (stdOrthonormalBasis ℝ E a) (planeWaveField_mem_isotypic q (Pi.single ν 1)))
  have hw' := mem_isotypic_linHom_iff.1 (LinearMap.fieldExtend_mem_isotypic hL₁
    (stdOrthonormalBasis ℝ E a) (star_planeWaveField_mem_isotypic q (Pi.single μ 1)))
  have h₂ := mem_isotypic_linHom_iff.1 (LinearMap.fieldExtend₂_mem_isotypic hL₂
    (stdOrthonormalBasis ℝ E a) (star_planeWaveField_mem_isotypic q (Pi.single μ 1))
    (planeWaveField_mem_isotypic q (Pi.single ν 1)))
  rw [neg_add_cancel, isTwistedIntertwiningMap_zero_iff] at h₂
  have hBL := hB.isTwistedIntertwiningMap.comp hw
  rw [zero_add] at hBL
  have hL'BL := hw'.comp hBL
  rw [neg_add_cancel, isTwistedIntertwiningMap_zero_iff] at hL'BL
  rw [(hB.comp h₂).trace_isotypicProj_comp c, (hB.comp hL'BL).trace_isotypicProj_comp c,
    h₂.blochFibre_comp B, hL'BL.blochFibre_comp B, hBL.blochFibre_comp, hw.blochFibre_comp]

end Integrand

end CoreLean.WilsonLoop
