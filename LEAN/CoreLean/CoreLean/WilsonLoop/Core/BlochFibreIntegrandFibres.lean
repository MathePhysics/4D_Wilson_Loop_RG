module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrand
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ExtendSingle

/-!
# The one-loop integrand of a covariant family through the Bloch fibres

Supplement `S-sec:symbols`, "Symbols": "`𝓜` is the one-loop integrand of its Bloch form, with
internal lines at the quasi-momenta `p'` and `p' + p`".  The integrand `blochFibreIntegrand` of a
family `A` of operators at the fibre `χ` and the plane wave of `q` is the form `W_q^* [Φ_χ] W_q`
(`planeWaveForm`) of the one-loop form `Φ_χ`.  Its entries are
`(dim E)⁻¹ Σ_a Φ̃_χ(B̄_{μa}, B_{νa})` at the complex plane waves `B_{νa} = e_ν e^{ip·y} T_a`
(`planeWaveForm_apply`, `blochFibreIntegrand_apply`), with `Φ̃_χ` the extension of `Φ_χ` to the
complex fields (`LinearMap.extendSingle₂`): a vertex `tr(Q_χ b̃ Ã₂[B̄, B])` and a bubble
`tr(Q_χ b̃ Ã₁[B̄] b̃ Ã₁[B])`, `Ã₁`, `Ã₂` the complex extensions of `A₁`, `A₂`
(`extendSingle₂_fibreOneLoopForm`).

When `A₁` and `A₂` are covariant under all the translations, `A₁(τ_g x) = ρ(g) A₁(x) ρ(g)⁻¹`,
and `b` commutes with them (as at `U = 1`), `Ã₁[B]` shifts the quasi-momenta by the character
`ψ` of `B`, `Ã₁[B̄]` by `-ψ`, and `Ã₂[B̄, B]` commutes with the translations
(`LinearMap.extendSingle_mem_isotypic`, `Representation.mem_isotypic_linHom_iff`).  The traces are
then traces of products of Bloch fibres
(`Representation.IsTwistedIntertwiningMap.blochFibre_comp`): the vertex is
`tr(b̂(χ) Ã₂[B̄, B]^(χ))`, and the bubble is `tr(b̂(χ) Ã₁[B̄]^(ψ + χ) b̂(ψ + χ) Ã₁[B]^(χ))`, with
its internal lines at `χ` and `ψ + χ` (`extendSingle₂_fibreOneLoopForm_eq_trace_blochFibre`).  For
a family covariant near `0` the derivatives at `0` are covariant
(`Representation.fderiv_apply_of_covariant`), which gives the form of the integrand
(`blochFibreIntegrand_apply_eq_trace_blochFibre`).  On the tori acting on themselves the fibres of
the stencils are their symbols (`blochFibre_stencilOp_planeWave`), so this is the step from the
integrand to functions of the momenta `p'` and `p' + p`.

## Main definitions

* `complexVertex e e' A X w`, `complexVertex₂ e e' A X w w'`: the vertices `Ã₁[w ⊗ X]` and
  `Ã₂[w ⊗ X, w' ⊗ X]` of a family at the complex fields, between real forms `e` and `e'`.

## Main statements

* `planeWaveField_mem_isotypic`, `star_planeWaveField_mem_isotypic`: the plane waves of `q` and
  their conjugates lie in the isotypic components of `ψ_q` and `-ψ_q`.
* `planeWaveForm_apply`, `blochFibreIntegrand_apply`: the entries at the complex plane waves.
* `extendSingle₂_fibreOneLoopForm`: the vertex and the bubble at the complex fields.
* `extendSingle₂_fibreOneLoopForm_eq_trace_blochFibre`: for covariant `A₁`, `A₂`, the vertex and
  the bubble are traces of products of Bloch fibres at `χ` and `ψ + χ`.
* `blochFibreIntegrand_apply_eq_trace_blochFibre`: the same for the integrand of a family
  covariant near `0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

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

/-! ### The form of a bilinear map at the plane waves -/

section PlaneWaveForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The entries of the form at the plane waves**: `(dim E)⁻¹ Σ_a Φ̃(B̄_{μa}, B_{νa})` at the
complex plane waves `B_{νa} = e_ν e^{ip·y} T_a`, `T_a` the orthonormal basis of `E` of
`bilinearCoeff`. -/
theorem planeWaveForm_apply (Φ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ)
    (q : Site K) (μ ν : Fin 4) :
    planeWaveForm Φ q μ ν =
      (finrank ℝ E : ℂ)⁻¹ * ∑ a, LinearMap.extendSingle₂ Φ.toLinearMap₁₂
        (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1)))
        (planeWaveField q (Pi.single ν 1)) := by
  simp only [planeWaveForm, Matrix.mul_apply, conjTranspose_apply, of_apply, bilinearCoeff,
    LinearMap.extendSingle₂, ContinuousLinearMap.toLinearMap₁₂_apply, planeWaveMatrix,
    Pi.star_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Finset.mul_sum, Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ sum_congr rfl fun a _ ↦ ?_
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe]
  ring

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℂ W]

/-- **The one-loop integrand of the Bloch form is the form of the one-loop form at the plane
waves.** -/
theorem blochFibreIntegrand_eq_planeWaveForm (σ : Representation ℂ (Multiplicative (Site K)) W)
    (e : RealForm V W) (b : V →L[ℝ] V) (A : (Fin 4 × Site K → E) → V →L[ℝ] V) (q : Site K)
    (χ : AddChar (Site K) ℂ) :
    blochFibreIntegrand σ e b A q χ =
      planeWaveForm (fibreOneLoopForm σ e χ b (fderiv ℝ A 0) (fderiv ℝ (fderiv ℝ A) 0)) q :=
  rfl

/-- **The entries of the one-loop integrand at the complex plane waves**: the entry `(μ, ν)` of
`blochFibreIntegrand` is `(dim E)⁻¹ Σ_a Φ̃_χ(B̄_{μa}, B_{νa})`, with the one-loop form `Φ_χ` of
`DA(0)`, `D²A(0)` extended to the complex plane waves `B_{νa} = e_ν e^{ip·y} T_a`. -/
theorem blochFibreIntegrand_apply (σ : Representation ℂ (Multiplicative (Site K)) W)
    (e : RealForm V W) (b : V →L[ℝ] V) (A : (Fin 4 × Site K → E) → V →L[ℝ] V) (q : Site K)
    (χ : AddChar (Site K) ℂ) (μ ν : Fin 4) :
    blochFibreIntegrand σ e b A q χ μ ν = (finrank ℝ E : ℂ)⁻¹ * ∑ a,
      LinearMap.extendSingle₂
        (fibreOneLoopForm σ e χ b (fderiv ℝ A 0) (fderiv ℝ (fderiv ℝ A) 0)).toLinearMap₁₂
        (stdOrthonormalBasis ℝ E a) (star (planeWaveField q (Pi.single μ 1)))
        (planeWaveField q (Pi.single ν 1)) :=
  planeWaveForm_apply _ q μ ν

end PlaneWaveForm

/-! ### The one-loop form at the complex fields -/

section OneLoopForm

variable {H β E V W : Type*} [AddCommGroup H] [Fintype H] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]

/-- **The one-loop form at the complex fields** `w ⊗ X`, `w' ⊗ X`: the vertex
`tr(Q_χ b̃ Ã₂[w ⊗ X, w' ⊗ X])` minus the bubble `tr(Q_χ b̃ Ã₁[w ⊗ X] b̃ Ã₁[w' ⊗ X])`, with the
complex extensions `Ã₁`, `Ã₂` of `A₁`, `A₂` (`LinearMap.extendSingle`,
`LinearMap.extendSingle₂`). -/
theorem extendSingle₂_fibreOneLoopForm (σ : Representation ℂ (Multiplicative H) W)
    (e : RealForm V W) (χ : AddChar H ℂ) (b : V →L[ℝ] V) (A₁ : (β → E) →L[ℝ] V →L[ℝ] V)
    (A₂ : (β → E) →L[ℝ] (β → E) →L[ℝ] V →L[ℝ] V) (X : E) (w w' : β → ℂ) :
    LinearMap.extendSingle₂ (fibreOneLoopForm σ e χ b A₁ A₂).toLinearMap₁₂ X w w' =
      LinearMap.trace ℂ W (σ.isotypicProj χ ∘ₗ e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          LinearMap.extendSingle₂ (A₂.toLinearMap₁₂.compr₂ e.extendContinuousAlgHom.toLinearMap)
            X w w') -
        LinearMap.trace ℂ W (σ.isotypicProj χ ∘ₗ e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          (e.extendContinuousAlgHom.toLinearMap ∘ₗ (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)).extendSingle
            X w ∘ₗ
          e.extend (b : V →ₗ[ℝ] V) ∘ₗ
          (e.extendContinuousAlgHom.toLinearMap ∘ₗ (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)).extendSingle
            X w') := by
  set L₁ := e.extendContinuousAlgHom.toLinearMap ∘ₗ (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)
  set B := e.extend (b : V →ₗ[ℝ] V)
  have hbub : σ.isotypicProj χ ∘ₗ B ∘ₗ LinearMap.extendSingle L₁ X w ∘ₗ B ∘ₗ
      LinearMap.extendSingle L₁ X w' = ∑ x, ∑ y, (w x * w' y) •
        (σ.isotypicProj χ ∘ₗ B ∘ₗ L₁ (Pi.single x X) ∘ₗ B ∘ₗ L₁ (Pi.single y X)) := by
    simp only [LinearMap.extendSingle_apply, ← Module.End.mul_eq_comp, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have hver : σ.isotypicProj χ ∘ₗ B ∘ₗ
      LinearMap.extendSingle₂ (A₂.toLinearMap₁₂.compr₂ e.extendContinuousAlgHom.toLinearMap) X
        w w' =
      ∑ x, ∑ y, (w x * w' y) • (σ.isotypicProj χ ∘ₗ B ∘ₗ
        e.extend (A₂ (Pi.single x X) (Pi.single y X) : V →ₗ[ℝ] V)) := by
    simp only [LinearMap.extendSingle₂, ← Module.End.mul_eq_comp, Finset.mul_sum, mul_smul_comm]
    rfl
  rw [hbub, hver, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, ← smul_sub]
  change _ • fibreOneLoopForm σ e χ b A₁ A₂ (Pi.single x X) (Pi.single y X) = _
  rw [fibreOneLoopForm_apply, fibreTrace_apply, fibreTrace_apply]
  simp only [ContinuousLinearMap.toLinearMap_mul, Module.End.mul_eq_comp, e.extend_comp, L₁, B,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, RealForm.extendContinuousAlgHom_apply,
    ContinuousLinearMap.coe_coe, LinearMap.comp_assoc]

end OneLoopForm

/-! ### The integrand of covariant families through the Bloch fibres -/

section Covariant

variable {H β D Y E V V' : Type*} [AddCommGroup H] [Fintype H] [Fintype β] [DecidableEq β]
  [AddAction H β] [AddAction H Y] [Finite Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup V']
  [Module ℂ V'] [FiniteDimensional ℂ V']

/-- **The one-loop form of covariant operators through the Bloch fibres** (Supplement
`S-sec:symbols`, "Symbols": "`𝓜` is the one-loop integrand of its Bloch form, with internal lines
at the quasi-momenta `p'` and `p' + p`").  Let the real fields `V` carry a representation `ρ` of
the translations `H`, complexified by the translations of the complex fields `Y → V'`, with a
fundamental chart `c` of `Y`.  If `A₁` and `A₂` are covariant under all the translations,
`A₁(τ_g x) = ρ(g) A₁(x) ρ(g)⁻¹` and `A₂(τ_g x, τ_g y) = ρ(g) A₂(x, y) ρ(g)⁻¹`, `b` commutes with
them, and the coefficients `w`, `w'` are plane waves of the characters `-ψ` and `ψ`, then the
one-loop form at the fibre `χ` and the complex fields `w ⊗ X`, `w' ⊗ X` is
`tr(b̂(χ) Ã₂[w, w']^(χ)) - tr(b̂(χ) Ã₁[w]^(ψ + χ) b̂(ψ + χ) Ã₁[w']^(χ))`: the internal lines of
the bubble are the fibres at `χ` and `ψ + χ`. -/
theorem extendSingle₂_fibreOneLoopForm_eq_trace_blochFibre (c : AddAction.FundamentalChart H D Y)
    {ρ : Representation ℝ (Multiplicative H) V} {e : RealForm V (Y → V')}
    (hρσ : e.IsComplexification ρ (translation ℂ V' H Y)) {b : V →L[ℝ] V}
    (hb : ρ.IsIntertwiningMap ρ (b : V →ₗ[ℝ] V)) {A₁ : (β → E) →L[ℝ] V →L[ℝ] V}
    {A₂ : (β → E) →L[ℝ] (β → E) →L[ℝ] V →L[ℝ] V}
    (hA₁ : ∀ g x, (A₁ (translation ℝ E H β g x) : V →ₗ[ℝ] V) = ρ.linHom ρ g (A₁ x))
    (hA₂ : ∀ g x y, (A₂ (translation ℝ E H β g x) (translation ℝ E H β g y) : V →ₗ[ℝ] V) =
      ρ.linHom ρ g (A₂ x y))
    (χ : AddChar H ℂ) (X : E) {ψ : AddChar H ℂ} {w w' : β → ℂ}
    (hw : w ∈ (translation ℂ ℂ H β).isotypic (-ψ)) (hw' : w' ∈ (translation ℂ ℂ H β).isotypic ψ) :
    LinearMap.extendSingle₂ (fibreOneLoopForm (translation ℂ V' H Y) e χ b A₁ A₂).toLinearMap₁₂
        X w w' =
      LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) ∘ₗ
          blochFibre c c χ (LinearMap.extendSingle₂
            (A₂.toLinearMap₁₂.compr₂ e.extendContinuousAlgHom.toLinearMap) X w w')) -
        LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) ∘ₗ
          blochFibre c c (ψ + χ) ((e.extendContinuousAlgHom.toLinearMap ∘ₗ
            (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)).extendSingle X w) ∘ₗ
          blochFibre c c (ψ + χ) (e.extend (b : V →ₗ[ℝ] V)) ∘ₗ
          blochFibre c c χ ((e.extendContinuousAlgHom.toLinearMap ∘ₗ
            (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)).extendSingle X w')) := by
  have : NeZero (Fintype.card H : ℂ) := ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  set σ := translation ℂ V' H Y
  set τ := translation ℝ E H β
  set L₁ := e.extendContinuousAlgHom.toLinearMap ∘ₗ (A₁ : (β → E) →ₗ[ℝ] V →L[ℝ] V)
  set L₂ := A₂.toLinearMap₁₂.compr₂ e.extendContinuousAlgHom.toLinearMap
  set B := e.extend (b : V →ₗ[ℝ] V)
  have hB : σ.IsIntertwiningMap σ B := hρσ.isIntertwiningMap_extend hb
  have hL₁ : ∀ g x, L₁ (τ g x) = σ.linHom σ g (L₁ x) := fun g x ↦ by
    simp only [L₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      RealForm.extendContinuousAlgHom_apply, ContinuousLinearMap.coe_coe]
    rw [hA₁, hρσ.extend_linHom_apply]
  have hL₂ : ∀ g x y, L₂ (τ g x) (τ g y) = σ.linHom σ g (L₂ x y) := fun g x y ↦ by
    change e.extendContinuousAlgHom (A₂ (τ g x) (τ g y)) =
      σ.linHom σ g (e.extendContinuousAlgHom (A₂ x y))
    rw [RealForm.extendContinuousAlgHom_apply, RealForm.extendContinuousAlgHom_apply, hA₂,
      hρσ.extend_linHom_apply]
  have h₁ := mem_isotypic_linHom_iff.1 (LinearMap.extendSingle_mem_isotypic hL₁ X hw')
  have h₁' := mem_isotypic_linHom_iff.1 (LinearMap.extendSingle_mem_isotypic hL₁ X hw)
  have h₂ := mem_isotypic_linHom_iff.1 (LinearMap.extendSingle₂_mem_isotypic hL₂ X hw hw')
  rw [neg_add_cancel, isTwistedIntertwiningMap_zero_iff] at h₂
  have hBL := hB.isTwistedIntertwiningMap.comp h₁
  rw [zero_add] at hBL
  have hL'BL := h₁'.comp hBL
  rw [neg_add_cancel, isTwistedIntertwiningMap_zero_iff] at hL'BL
  rw [extendSingle₂_fibreOneLoopForm, (hB.comp h₂).trace_isotypicProj_comp c,
    (hB.comp hL'BL).trace_isotypicProj_comp c, h₂.blochFibre_comp B, hL'BL.blochFibre_comp B,
    hBL.blochFibre_comp, h₁.blochFibre_comp]

end Covariant

/-! ### The vertices at the complex fields -/

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]

/-- **The vertex of first order of a family at a complex field** (Supplement
`S-eq:vertex-symbols`, `V¹[m_ξ β]`): `Ã₁[w ⊗ X]`, the complex extension of `DA(0)` in the
direction of the field `b ↦ w(b) X`, as a map between the complex spaces `V₁`, `W₁` of which `V`,
`W` are real forms (`RealForm.extendHom`, `LinearMap.extendSingle`).  For a family of operators
`A : (β → E) → V →L[ℝ] V` it is `complexVertex e e A`; families between different spaces, such as
the covariant derivative `b ↦ D_{e^{ib}}` from the `0`-forms to the `1`-forms, are the factors of
the families of the operators of the cosets (`complexVertex_comp`). -/
def complexVertex (e : RealForm V V₁) (e' : RealForm W W₁) (A : (β → E) → V →L[ℝ] W) (X : E)
    (w : β → ℂ) : V₁ →ₗ[ℂ] W₁ :=
  ((e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ) ∘ₗ
    (fderiv ℝ A 0 : (β → E) →ₗ[ℝ] V →L[ℝ] W)).extendSingle X w

/-- **The vertex of second order of a family at two complex fields** (Supplement
`S-eq:vertex-symbols`, `V²[m_{-ξ} β', m_ξ β]`): `Ã₂[w ⊗ X, w' ⊗ X]`, the complex extension of
`D²A(0)` in the directions of the fields `b ↦ w(b) X` and `b ↦ w'(b) X`
(`LinearMap.extendSingle₂`). -/
def complexVertex₂ (e : RealForm V V₁) (e' : RealForm W W₁) (A : (β → E) → V →L[ℝ] W) (X : E)
    (w w' : β → ℂ) : V₁ →ₗ[ℂ] W₁ :=
  LinearMap.extendSingle₂
    ((fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ (e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ))
    X w w'

/-- The vertex of first order is `Σ_b w(b) (DA(0)[X 𝟙_b])~`. -/
theorem complexVertex_apply (e : RealForm V V₁) (e' : RealForm W W₁) (A : (β → E) → V →L[ℝ] W)
    (X : E) (w : β → ℂ) :
    complexVertex e e' A X w =
      ∑ b, w b • e.extendHom e' (fderiv ℝ A 0 (Pi.single b X) : V →ₗ[ℝ] W) :=
  LinearMap.extendSingle_apply _ X w

/-- The vertex of second order is `Σ_{b, b'} w(b) w'(b') (D²A(0)[X 𝟙_b, X 𝟙_{b'}])~`. -/
theorem complexVertex₂_apply (e : RealForm V V₁) (e' : RealForm W W₁) (A : (β → E) → V →L[ℝ] W)
    (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' = ∑ b, ∑ b', (w b * w' b') •
      e.extendHom e' (fderiv ℝ (fderiv ℝ A) 0 (Pi.single b X) (Pi.single b' X) : V →ₗ[ℝ] W) :=
  rfl

/-- For a family of operators the vertex of first order is the extension along the algebra
homomorphism `RealForm.extendContinuousAlgHom`. -/
theorem complexVertex_self (e : RealForm V V₁) (A : (β → E) → V →L[ℝ] V) (X : E) (w : β → ℂ) :
    complexVertex e e A X w =
      (e.extendContinuousAlgHom.toLinearMap ∘ₗ
        (fderiv ℝ A 0 : (β → E) →ₗ[ℝ] V →L[ℝ] V)).extendSingle X w := by
  simp only [complexVertex, LinearMap.extendSingle_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coeLM_apply, RealForm.extendHom_self, AlgHom.toLinearMap_apply,
    RealForm.extendContinuousAlgHom_apply]

/-- For a family of operators the vertex of second order is the extension along the algebra
homomorphism `RealForm.extendContinuousAlgHom`. -/
theorem complexVertex₂_self (e : RealForm V V₁) (A : (β → E) → V →L[ℝ] V) (X : E)
    (w w' : β → ℂ) :
    complexVertex₂ e e A X w w' = LinearMap.extendSingle₂
      ((fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ e.extendContinuousAlgHom.toLinearMap)
      X w w' := by
  simp only [complexVertex₂, LinearMap.extendSingle₂, LinearMap.compr₂_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply, RealForm.extendHom_self,
    AlgHom.toLinearMap_apply, RealForm.extendContinuousAlgHom_apply]

end Vertex

section Family

variable {D Y E V V' : Type*} [AddAction (Site K) Y] [Finite Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

/-- **The one-loop integrand of a covariant family through the Bloch fibres** (Supplement
`S-sec:symbols`, "Symbols").  If the family `A` is covariant near `0` under all the translations
of the torus, `A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹` for `x` near `0`, and `b` commutes with them, then the
entry `(μ, ν)` of the integrand at the fibre `χ` is
`(dim E)⁻¹ Σ_a [tr(b̂(χ) Ã₂[B̄_{μa}, B_{νa}]^(χ)) -
tr(b̂(χ) Ã₁[B̄_{μa}]^(ψ_q + χ) b̂(ψ_q + χ) Ã₁[B_{νa}]^(χ))]`, with `Ã₁ = complexVertex e e A`,
`Ã₂ = complexVertex₂ e e A` the complex extensions of `DA(0)`, `D²A(0)`: the internal lines of the
bubble are the fibres at `χ` and `ψ_q + χ` (`extendSingle₂_fibreOneLoopForm_eq_trace_blochFibre`).
-/
theorem blochFibreIntegrand_apply_eq_trace_blochFibre (c : AddAction.FundamentalChart (Site K) D Y)
    {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {e : RealForm V (Y → V')} (hρσ : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    {A : (Fin 4 × Site K → E) → V →L[ℝ] V}
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ ρ A 0)
    {b : V →L[ℝ] V} (hb : ρ.IsIntertwiningMap ρ (b : V →ₗ[ℝ] V)) (q : Site K)
    (χ : AddChar (Site K) ℂ) (μ ν : Fin 4) :
    blochFibreIntegrand (translation ℂ V' (Site K) Y) e b A q χ μ ν =
      (finrank ℝ E : ℂ)⁻¹ * ∑ a,
      (LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) *
          blochFibre c c χ (complexVertex₂ e e A (stdOrthonormalBasis ℝ E a)
            (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))) -
        LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend (b : V →ₗ[ℝ] V)) *
          blochFibre c c (planeWave q + χ) (complexVertex e e A (stdOrthonormalBasis ℝ E a)
            (star (planeWaveField q (Pi.single μ 1)))) *
          blochFibre c c (planeWave q + χ) (e.extend (b : V →ₗ[ℝ] V)) *
          blochFibre c c χ (complexVertex e e A (stdOrthonormalBasis ℝ E a)
            (planeWaveField q (Pi.single ν 1))))) := by
  simp only [complexVertex_self, complexVertex₂_self]
  rw [blochFibreIntegrand_apply]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  refine extendSingle₂_fibreOneLoopForm_eq_trace_blochFibre c hρσ hb (fun g x ↦ ?_)
    (fun g x y ↦ ?_) χ _ (star_planeWaveField_mem_isotypic q _) (planeWaveField_mem_isotypic q _)
  · simpa only [map_zero] using Representation.fderiv_apply_of_covariant (hA g) x
  · simpa only [map_zero] using Representation.fderiv_fderiv_apply_of_covariant (hA g) x y

end Family

end CoreLean.WilsonLoop
