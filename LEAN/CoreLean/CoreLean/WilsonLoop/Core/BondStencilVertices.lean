module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import CoreLean.WilsonLoop.Core.OneLoopSymbol
public import CoreLean.WilsonLoop.Core.StencilSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiMap
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The vertices of bond-local stencils

Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof ("Trigonometric
polynomials"), `S-sec:symbols`, "Symbols".  The operators of the lattice at the configuration
`U = e^{ib}` are stencils whose coefficients are functions of the field `b` on finitely many
bonds near the site: the covariant derivative `(D_U λ)_μ(x) = Ad(U_μ(x)) λ(x + e_μ) - λ(x)` has
the coefficient `Ad(e^{i b_μ(x)})` on the shift `e_μ`, its adjoint the coefficient
`Ad(e^{-i b_μ(x - e_μ)})` on the shift `-e_μ`, and the level Hessian has coefficients which are
functions of `b` on the plaquettes near `x`.  Such a family is a **bond-local stencil**
(`IsBondLocalStencil`):

`(A(b) f)(x, d') = Σ_r Σ_d C_{r d' d}(b(κ_1, x + w_1), …, b(κ_J, x + w_J)) f(x + v_r, d)`

on the fields with a fundamental chart `(x, d)` of the translations, with integer shifts `v_r`,
slots `(κ_j, x + w_j)` (bonds of direction `κ_j` at the offsets `w_j ∈ ℤ⁴`), and coefficients
`C_{r d' d}` which do not depend on the torus.  More generally a **decimated bond-local stencil**
(`IsDecimatedBondLocalStencil`) maps the fields of a torus `(ℤ/n₀)^4` to those of a torus
`(ℤ/n')^4`, `b` being a field on the bonds of a torus `(ℤ/n)^4`, reading the fields at the points
`ι₀(y)` of a decimation `ι₀ : (ℤ/n')^4 → (ℤ/n₀)^4` and the slots at the points `ι(y)` of a
decimation `ι : (ℤ/n')^4 → (ℤ/n)^4`: the steps of the block averages read the fields and the
configuration of the fine lattice at the sites `Ly` of the coarse one (`ι₀ = ι`), the maps of the
central bonds read the fields of the coarse lattice at its sites and the configuration of the fine
one at their images (`ι₀ = id`).  A bond-local stencil is the case `ι₀ = ι = id`.

Its derivatives in `b` are again bond-local stencils, with the derivatives of the coefficients
(`IsBondLocalStencil.ofLp_fderiv_apply`, `IsBondLocalStencil.ofLp_fderiv_fderiv_apply`), so its
vertices at a complex field `w ⊗ X` are stencils whose coefficients are the vertices of the
coefficients at the field `w` read at the slots, modulated by `x ↦ w` along the translations.
Their fibres at a character `χ` are therefore products of `χ(v_r)` and of the vertices of the
coefficients (`IsBondLocalStencil.blochFibre_complexVertex`,
`IsBondLocalStencil.blochFibre_complexVertex₂`).  At the plane waves `ψ_q` and on the Bloch waves
of `q'` the vertices have the explicit symbols

* `s₁(p', p)_ν[X] = Σ_r e^{ip'·v_r} C̃¹_r[(δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`,
* `s₁'(p', p) = s₁(p', -p)` at the conjugate plane waves,
* `s₂(p', p)_{μν}[X] = Σ_r e^{ip'·v_r}
  C̃²_r[(δ_{κ_j μ} e^{-ip·w_j})_j ⊗ X, (δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`,

trigonometric polynomials in `(p', p)` with no singular points, the same on every torus
(`bondStencilVertexSymbol`, `bondStencilVertexSymbol₂`,
`hasVertexSymbols_of_isBondLocalStencil`).

## Main definitions

* `IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A`: the family `A` is the bond-local stencil with
  the shifts `v`, the slots `(κ, w)` and the coefficients `C`, the fields read at the decimation
  `ι₀` and the slots at the decimation `ι`.
* `IsBondLocalStencil c c' v κ w C A`: the case `ι₀ = ι = id`.
* `bondStencilVertexSymbol`, `bondStencilVertexSymbol₂`: the symbols of its vertices.

## Main statements

* `IsBondLocalStencil.extendHom_apply_zero`: at `b = 0` it is the stencil `stencilOp` of its
  coefficients at `0`.
* `IsDecimatedBondLocalStencil.contDiffAt`, `IsDecimatedBondLocalStencil.ofLp_fderiv_apply`,
  `IsDecimatedBondLocalStencil.ofLp_fderiv_fderiv_apply`: the same for decimated stencils.
* `IsDecimatedBondLocalStencil.comp_field`: a decimated stencil in a field read from another field.
* `IsBondLocalStencil.contDiffAt`: a bond-local stencil with coefficients of class `Cᵏ` at `0` is
  of class `Cᵏ` at `0`.
* `IsBondLocalStencil.ofLp_fderiv_apply`, `IsBondLocalStencil.ofLp_fderiv_fderiv_apply`: its
  first and second derivatives at `0` are the stencils of the derivatives of the coefficients.
* `IsBondLocalStencil.blochFibre_complexVertex`, `IsBondLocalStencil.blochFibre_complexVertex₂`:
  the fibres of its vertices at a character.
* `complexVertex_apply_eval`, `complexVertex₂_apply_eval`: the vertices of a coefficient which
  depends on one slot.
* `hasVertexSymbols_of_isBondLocalStencil`: the vertices of a family of bond-local stencils have
  the symbols `bondStencilVertexSymbol`, `bondStencilVertexSymbol₂`.

## References

* Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof ("Trigonometric
  polynomials"), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open AddAction Filter Function Representation
open scoped Topology Real ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {D D' J P E V₀ W₀ V' W' : Type*} [Fintype D] [Fintype J] [Fintype P] [NormedAddCommGroup E]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

/-! ### Decimated bond-local stencils -/

section Decimated

variable [NormedSpace ℝ E] {n₀ n n' : ℕ} [NeZero n] {Y Y' : Type*} [AddAction (Site n₀) Y]
  [AddAction (Site n') Y'] [Fintype Y] [Fintype Y']

/-- **A decimated bond-local stencil** (Supplement `S-sec:symbols`, "Symbols": the operators are
local, with coefficients which are functions of the configuration near the site; the step of the
averages reads the fine lattice at the sites `Ly` of the coarse one): a family `A(b)` of maps from
the fields `Y → V₀` of a torus `(ℤ/n₀)^4` to the fields `Y' → W₀` of a torus `(ℤ/n')^4`, `b` a
field on the bonds of a torus `(ℤ/n)^4`, which on the fundamental charts `c`, `c'` reads
`(A(b) f)(y, d') = Σ_r Σ_d C_{r d' d}(b(κ_j, ι(y) + w_j))_j f(ι₀(y) + v_r, d)`:
the stencil with the integer shifts `v_r` and the coefficients `C_{r d' d}` of the field `b` at the
slots `(κ_j, x + w_j)`, the fields read at the points `ι₀(y)` and the slots at the points `ι(y)`
of two decimations.  For `ι₀ = ι = id` it is a bond-local stencil (`IsBondLocalStencil`). -/
def IsDecimatedBondLocalStencil (c : FundamentalChart (Site n₀) D Y)
    (c' : FundamentalChart (Site n') D' Y') (ι₀ : Site n' → Site n₀) (ι : Site n' → Site n)
    (v : P → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ)
    (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)
    (A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) :
    Prop :=
  ∀ b f y d', (A b f).ofLp (c'.equiv (y, d')) =
    ∑ r, ∑ d, C r d' d (fun j ↦ b (κ j, ι y + fun i ↦ (w j i : ZMod n)))
      (f.ofLp (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d)))

/-- **A decimated stencil in a field read bond by bond from another field** `b ↦ ι ∘ b` is the
decimated stencil whose coefficients are read at `ι` of the slots. -/
theorem IsDecimatedBondLocalStencil.comp_field {D D' P J E E₁ V W Y Y' : Type*} [Fintype D]
    [Fintype P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n₀ n n' : ℕ} [AddAction (Site n₀) Y] [AddAction (Site n') Y']
    {c : AddAction.FundamentalChart (Site n₀) D Y} {c' : AddAction.FundamentalChart (Site n') D' Y'}
    {ι₀ : Site n' → Site n₀} {ι : Site n' → Site n} {v : P → Fin 4 → ℤ} {κ : J → Fin 4}
    {w : J → Fin 4 → ℤ} {C : P → D' → D → (J → E) → V →L[ℝ] W}
    {A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W)}
    (h : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A) (φ : E₁ → E) :
    IsDecimatedBondLocalStencil c c' ι₀ ι v κ w (fun r d' d b ↦ C r d' d (φ ∘ b))
      fun b ↦ A (φ ∘ b) :=
  fun b f y d' ↦ h (φ ∘ b) f y d'

namespace IsDecimatedBondLocalStencil

variable {c : FundamentalChart (Site n₀) D Y} {c' : FundamentalChart (Site n') D' Y'}
  {ι₀ : Site n' → Site n₀} {ι : Site n' → Site n} {v : P → Fin 4 → ℤ} {κ : J → Fin 4}
  {w : J → Fin 4 → ℤ} {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}
  {A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)}

/-- The field at the slots of the site `x`: `b ↦ (b(κ_j, x + w_j))_j`. -/
private def slots (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n) :
    (Fin 4 × Site n → E) →L[ℝ] (J → E) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (κ j, x + fun i ↦ (w j i : ZMod n))

omit [NeZero n] [Fintype J] in
private theorem slots_apply (x : Site n) (b : Fin 4 × Site n → E) :
    slots κ w x b = fun j ↦ b (κ j, x + fun i ↦ (w j i : ZMod n)) :=
  rfl

/-- The value of `A(b) f` at a point, as a continuous linear function of `A(b)`. -/
private def evalAt (f : PiLp 2 (fun _ : Y ↦ V₀)) (y : Y') :
    (PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) →L[ℝ] W₀ :=
  (PiLp.proj 2 (fun _ : Y' ↦ W₀) y).comp (ContinuousLinearMap.apply ℝ _ f)

private theorem evalAt_apply (f : PiLp 2 (fun _ : Y ↦ V₀)) (y : Y')
    (T : PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) :
    evalAt f y T = (T f).ofLp y :=
  rfl

omit [NeZero n] [Fintype J] in
/-- The values of a decimated bond-local stencil at a point of the chart, as functions of the
field. -/
private theorem evalAt_comp (hA : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A)
    (f : PiLp 2 (fun _ : Y ↦ V₀)) (y : Site n') (d' : D') :
    (fun b ↦ evalAt (W₀ := W₀) f (c'.equiv (y, d')) (A b)) = fun b ↦
      ∑ r, ∑ d, ContinuousLinearMap.apply ℝ W₀
        (f.ofLp (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))) (C r d' d (slots κ w (ι y) b)) :=
  funext fun b ↦ hA b f y d'

/-- **A decimated bond-local stencil with coefficients of class `Cᵏ` at `0` is of class `Cᵏ` at
`0`**: its values at the points are finite sums of the coefficients at the slots
(`contDiffWithinAt_clm_apply`, `contDiffAt_piLp`). -/
theorem contDiffAt [FiniteDimensional ℝ V₀] {k : WithTop ℕ∞}
    (hA : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ k (C r d' d) 0) : ContDiffAt ℝ k A 0 := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro f
  rw [contDiffWithinAt_univ, contDiffAt_piLp]
  intro y'
  obtain ⟨⟨y, d'⟩, rfl⟩ := c'.equiv.surjective y'
  change ContDiffAt ℝ k (fun b ↦ evalAt (W₀ := W₀) f (c'.equiv (y, d')) (A b)) 0
  rw [evalAt_comp hA]
  refine ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun d _ ↦ ?_
  have h := hC r d' d
  rw [← map_zero (slots (E := E) κ w (ι y))] at h
  exact (ContinuousLinearMap.contDiff _).contDiffAt.comp 0
    (h.comp 0 (slots (E := E) κ w (ι y)).contDiff.contDiffAt)

-- `Fintype Y`, `Fintype Y'` enter the statement only through the `Prop`-valued instances behind
-- the norms of the operators on `PiLp 2 _` (the linter's `Finite` does not elaborate).
set_option linter.unusedFintypeInType false in
/-- **The derivative of a decimated bond-local stencil at `0` is the decimated stencil of the
derivatives of its coefficients**:
`(DA(0)[h] f)(y, d') = Σ_r Σ_d DC_{r d' d}(0)[(h(κ_j, ι(y) + w_j))_j] f(ι₀(y) + v_r, d)`. -/
theorem ofLp_fderiv_apply [FiniteDimensional ℝ V₀]
    (hA : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0) (h : Fin 4 × Site n → E)
    (f : PiLp 2 (fun _ : Y ↦ V₀)) (y : Site n') (d' : D') :
    (fderiv ℝ A 0 h f).ofLp (c'.equiv (y, d')) =
      ∑ r, ∑ d, fderiv ℝ (C r d' d) 0 (fun j ↦ h (κ j, ι y + fun i ↦ (w j i : ZMod n)))
        (f.ofLp (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))) := by
  set ev := evalAt (W₀ := W₀) f (c'.equiv (y, d'))
  have h1 : HasFDerivAt (fun b ↦ ev (A b)) (ev.comp (fderiv ℝ A 0)) 0 :=
    ev.hasFDerivAt.comp 0 ((hA.contDiffAt hC).differentiableAt one_ne_zero).hasFDerivAt
  have h2 (r : P) (d : D) : HasFDerivAt
      (fun b ↦ ContinuousLinearMap.apply ℝ W₀
        (f.ofLp (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d)))
        (C r d' d (slots (E := E) κ w (ι y) b)))
      ((ContinuousLinearMap.apply ℝ W₀
        (f.ofLp (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d)))).comp
        ((fderiv ℝ (C r d' d) 0).comp (slots (E := E) κ w (ι y)))) 0 := by
    have hd := ((hC r d' d).differentiableAt one_ne_zero).hasFDerivAt
    rw [← map_zero (slots (E := E) κ w (ι y))] at hd
    rw [← map_zero (slots (E := E) κ w (ι y))]
    exact (ContinuousLinearMap.hasFDerivAt _).comp 0
      (hd.comp 0 (slots (E := E) κ w (ι y)).hasFDerivAt)
  rw [evalAt_comp hA] at h1
  have h3 := (HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun d _ ↦ h2 r d).unique h1
  have h4 := congrArg (fun L ↦ L h) h3
  simpa [ev, evalAt_apply, slots_apply] using h4.symm

set_option linter.unusedFintypeInType false in
/-- **The second derivative of a decimated bond-local stencil at `0` is the decimated stencil of
the second derivatives of its coefficients**: `(D²A(0)[h, h'] f)(y, d') = Σ_r Σ_d
D²C_{r d' d}(0)[(h(κ_j, ι(y) + w_j))_j, (h'(κ_j, ι(y) + w_j))_j] f(ι₀(y) + v_r, d)`. -/
theorem ofLp_fderiv_fderiv_apply [FiniteDimensional ℝ V₀]
    (hA : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) (h h' : Fin 4 × Site n → E)
    (f : PiLp 2 (fun _ : Y ↦ V₀)) (y : Site n') (d' : D') :
    (fderiv ℝ (fderiv ℝ A) 0 h h' f).ofLp (c'.equiv (y, d')) =
      ∑ r, ∑ d, fderiv ℝ (fderiv ℝ (C r d' d)) 0
        (fun j ↦ h (κ j, ι y + fun i ↦ (w j i : ZMod n)))
        (fun j ↦ h' (κ j, ι y + fun i ↦ (w j i : ZMod n)))
        (f.ofLp (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))) := by
  set ev := evalAt (W₀ := W₀) f (c'.equiv (y, d'))
  have hCs (r : P) (d : D) :
      ContDiffAt ℝ 2 (fun b ↦ C r d' d (slots (E := E) κ w (ι y) b)) 0 := by
    have h0 := hC r d' d
    rw [← map_zero (slots (E := E) κ w (ι y))] at h0
    exact h0.comp 0 (slots (E := E) κ w (ι y)).contDiff.contDiffAt
  set u : P → D → V₀ := fun r d ↦ f.ofLp (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))
  set g : P → D → (Fin 4 × Site n → E) → W₀ :=
    fun r d b ↦ ContinuousLinearMap.apply ℝ W₀ (u r d) (C r d' d (slots (E := E) κ w (ι y) b))
  have hg (r : P) (d : D) : ContDiffAt ℝ 2 (g r d) 0 :=
    (ContinuousLinearMap.contDiff _).contDiffAt.comp 0 (hCs r d)
  have h1 := ev.fderiv_fderiv_comp_left_apply (hA.contDiffAt hC) h h'
  rw [evalAt_comp hA, fderiv_fderiv_sum (f := fun r b ↦ ∑ d, g r d b) _
    fun r _ ↦ ContDiffAt.sum fun d _ ↦ hg r d] at h1
  simp only [FunLike.coe_sum, Finset.sum_apply] at h1
  rw [evalAt_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fderiv_fderiv_sum (f := g r) _ fun d _ ↦ hg r d]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ContinuousLinearMap.fderiv_fderiv_comp_left_apply _ (hCs r d)]
  have h0 := hC r d' d
  rw [← map_zero (slots (E := E) κ w (ι y))] at h0
  rw [(slots (E := E) κ w (ι y)).fderiv_fderiv_comp_right_apply h0, map_zero]
  rfl

end IsDecimatedBondLocalStencil

end Decimated

/-! ### Bond-local stencils on a torus -/

section Torus

variable [NormedSpace ℝ E] {n : ℕ} [NeZero n] {Y Y' : Type*} [AddAction (Site n) Y]
  [AddAction (Site n) Y'] [Fintype Y] [Fintype Y']

/-- **A bond-local stencil** (Supplement `S-sec:symbols`, "Symbols": the operators are local, with
coefficients which are functions of the configuration near the site): a family `A(b)` of maps
from the fields `Y → V₀` to the fields `Y' → W₀`, `b` a field on the bonds, which on the
fundamental charts `c`, `c'` reads
`(A(b) f)(x, d') = Σ_r Σ_d C_{r d' d}(b(κ_j, x + w_j))_j f(x + v_r, d)`:
a stencil with the integer shifts `v_r`, whose coefficients are functions `C_{r d' d}` of the
field `b` at the slots `(κ_j, x + w_j)`, the bonds of direction `κ_j` at the offsets `w_j`: the
decimated bond-local stencil without decimation, `ι₀ = ι = id`. -/
abbrev IsBondLocalStencil (c : FundamentalChart (Site n) D Y)
    (c' : FundamentalChart (Site n) D' Y') (v : P → Fin 4 → ℤ) (κ : J → Fin 4)
    (w : J → Fin 4 → ℤ) (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)
    (A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) :
    Prop :=
  IsDecimatedBondLocalStencil c c' id id v κ w C A

namespace IsBondLocalStencil

variable {c : FundamentalChart (Site n) D Y} {c' : FundamentalChart (Site n) D' Y'}
  {v : P → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
  {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}
  {A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)}

/-- **A bond-local stencil with coefficients of class `Cᵏ` at `0` is of class `Cᵏ` at `0`**
(`IsDecimatedBondLocalStencil.contDiffAt`). -/
theorem contDiffAt [FiniteDimensional ℝ V₀] {k : WithTop ℕ∞}
    (hA : IsBondLocalStencil c c' v κ w C A) (hC : ∀ r d' d, ContDiffAt ℝ k (C r d' d) 0) :
    ContDiffAt ℝ k A 0 :=
  IsDecimatedBondLocalStencil.contDiffAt hA hC

set_option linter.unusedFintypeInType false in
/-- **The derivative of a bond-local stencil at `0` is the stencil of the derivatives of its
coefficients**: `(DA(0)[h] f)(x, d') = Σ_r Σ_d DC_{r d' d}(0)[(h(κ_j, x + w_j))_j] f(x + v_r, d)`
(`IsDecimatedBondLocalStencil.ofLp_fderiv_apply`). -/
theorem ofLp_fderiv_apply [FiniteDimensional ℝ V₀] (hA : IsBondLocalStencil c c' v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0) (h : Fin 4 × Site n → E)
    (f : PiLp 2 (fun _ : Y ↦ V₀)) (x : Site n) (d' : D') :
    (fderiv ℝ A 0 h f).ofLp (c'.equiv (x, d')) =
      ∑ r, ∑ d, fderiv ℝ (C r d' d) 0 (fun j ↦ h (κ j, x + fun i ↦ (w j i : ZMod n)))
        (f.ofLp (c.equiv (x + fun i ↦ (v r i : ZMod n), d))) :=
  IsDecimatedBondLocalStencil.ofLp_fderiv_apply hA hC h f x d'

set_option linter.unusedFintypeInType false in
/-- **The second derivative of a bond-local stencil at `0` is the stencil of the second
derivatives of its coefficients**: `(D²A(0)[h, h'] f)(x, d') = Σ_r Σ_d
D²C_{r d' d}(0)[(h(κ_j, x + w_j))_j, (h'(κ_j, x + w_j))_j] f(x + v_r, d)`
(`IsDecimatedBondLocalStencil.ofLp_fderiv_fderiv_apply`). -/
theorem ofLp_fderiv_fderiv_apply [FiniteDimensional ℝ V₀] (hA : IsBondLocalStencil c c' v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) (h h' : Fin 4 × Site n → E)
    (f : PiLp 2 (fun _ : Y ↦ V₀)) (x : Site n) (d' : D') :
    (fderiv ℝ (fderiv ℝ A) 0 h h' f).ofLp (c'.equiv (x, d')) =
      ∑ r, ∑ d, fderiv ℝ (fderiv ℝ (C r d' d)) 0 (fun j ↦ h (κ j, x + fun i ↦ (w j i : ZMod n)))
        (fun j ↦ h' (κ j, x + fun i ↦ (w j i : ZMod n)))
        (f.ofLp (c.equiv (x + fun i ↦ (v r i : ZMod n), d))) :=
  IsDecimatedBondLocalStencil.ofLp_fderiv_fderiv_apply hA hC h h' f x d'

/-! ### The stencil at `b = 0` -/

section Zero

variable (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')

omit [NormedSpace ℝ E] [NeZero n] [Fintype Y] [Fintype Y'] [Fintype J] in
/-- **At `b = 0` a bond-local stencil is the stencil of its coefficients at `0`**, through the
charts: the complex extension of `A(0)` reads, on the fields `g` on `Y`, as the stencil with the
shifts `v` and the coefficients `C̃_{r d' d}(0)` (`stencilOp`) on the fields `(d, x) ↦ g(c(x, d))`.
This is the operator at `U = 1`, whose fibres are the stencil symbols (`stencilSymbol`). -/
theorem extendHom_apply_zero (hA : IsBondLocalStencil c c' v κ w C A) (g : Y → V') (x : Site n)
    (d' : D') :
    (RealForm.piLp (fun _ : Y ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' ↦ e₀') 2)
        (A 0 : PiLp 2 (fun _ : Y ↦ V₀) →ₗ[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) g (c'.equiv (x, d')) =
      stencilOp (fun r i ↦ (v r i : ZMod n))
        (fun r d' d ↦ e₀.extendHom e₀' (C r d' d 0 : V₀ →ₗ[ℝ] W₀))
        (fun b : D × Site n ↦ g (c.equiv (b.2, b.1))) (d', x) := by
  have h (a : PiLp 2 (fun _ : Y ↦ V₀)) :
      ((A 0 : PiLp 2 (fun _ : Y ↦ V₀) →ₗ[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) a).ofLp
      (c'.equiv (x, d')) = ∑ k : P × D, (C k.1 d' k.2 0 : V₀ →ₗ[ℝ] W₀)
        (a.ofLp (c.equiv (x + fun i ↦ (v k.1 i : ZMod n), k.2))) := by
    rw [ContinuousLinearMap.coe_coe, hA 0 a x d', Fintype.sum_prod_type]
    rfl
  rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀' _ _ h, stencilOp_apply, Fintype.sum_prod_type]

end Zero

/-! ### The fibres of the vertices -/

section Fibre

variable [DecidableEq J] (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')

/-- **The fibres of the vertices of first order of a bond-local stencil** at a character `χ`: the
vertex `Ã₁[wt ⊗ X]` at a complex field `wt` on the bonds is the stencil whose coefficients are the
vertices `C̃¹_{r d' d}[wt(κ_j, x + w_j) ⊗ X]` of the coefficients at the field read at the slots, so
its fibre at `χ` is `Σ_r χ(v_r) C̃¹_r[(wt(κ_j, w_j))_j ⊗ X]`: the fibre reads the vertex at the
base cell `x = 0` on the Bloch wave `f(x + v_r, d) = χ(x + v_r) u(d)`. -/
theorem blochFibre_complexVertex [FiniteDimensional ℝ V₀] (hA : IsBondLocalStencil c c' v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0) (χ : AddChar (Site n) ℂ) (X : E)
    (wt : Fin 4 × Site n → ℂ) :
    blochFibre c c' χ (complexVertex (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A X wt) =
      ∑ r, χ (fun i ↦ (v r i : ZMod n)) • cellOperator fun d' d ↦
        complexVertex e₀ e₀' (C r d' d) X fun j ↦ wt (κ j, fun i ↦ (w j i : ZMod n)) := by
  ext u d'
  have hk (h : Fin 4 × Site n → E) : (RealForm.piLp (fun _ : Y ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ : Y' ↦ e₀') 2) (fderiv ℝ A 0 h : _ →ₗ[ℝ] _) (blochWave c χ u)
        (c'.equiv (0, d')) = ∑ r, ∑ d, χ (fun i ↦ (v r i : ZMod n)) •
          e₀.extendHom e₀' (fderiv ℝ (C r d' d) 0
            (fun j ↦ h (κ j, fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀) (u d) := by
    rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀'
      (fun k : P × D ↦ c.equiv (0 + fun i ↦ (v k.1 i : ZMod n), k.2))
      (fun k ↦ (fderiv ℝ (C k.1 d' k.2) 0
        (fun j ↦ h (κ j, 0 + fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀))
      (fun a ↦ by
        rw [ContinuousLinearMap.coe_coe, hA.ofLp_fderiv_apply hC, Fintype.sum_prod_type]
        rfl)]
    simp only [Fintype.sum_prod_type, blochWave_apply_equiv, map_smul, zero_add]
  have hv (r : P) (d : D) : complexVertex e₀ e₀' (C r d' d) X
      (fun j ↦ wt (κ j, fun i ↦ (w j i : ZMod n))) = ∑ b, wt b • e₀.extendHom e₀'
        (fderiv ℝ (C r d' d) 0
          (fun j ↦ (Pi.single b X : Fin 4 × Site n → E) (κ j, fun i ↦ (w j i : ZMod n))) :
            V₀ →ₗ[ℝ] W₀) := by
    have h := LinearMap.extendSingle_comp_funLeft ((e₀.extendHom e₀' ∘ₗ
      ContinuousLinearMap.coeLM ℝ) ∘ₗ (fderiv ℝ (C r d' d) 0 : (J → E) →ₗ[ℝ] V₀ →L[ℝ] W₀))
      (fun j ↦ (κ j, fun i ↦ (w j i : ZMod n))) X wt
    rw [LinearMap.extendSingle_apply] at h
    exact h.symm
  simp only [blochFibre_apply, blochRestrict_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, cellOperator_apply, hv]
  simp only [complexVertex_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, hk, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ smul_comm _ _ _

/-- **The fibres of the vertices of second order of a bond-local stencil** at a character `χ`:
`Σ_r χ(v_r) C̃²_r[(wt(κ_j, w_j))_j ⊗ X, (wt'(κ_j, w_j))_j ⊗ X]`
(`IsBondLocalStencil.blochFibre_complexVertex`). -/
theorem blochFibre_complexVertex₂ [FiniteDimensional ℝ V₀]
    (hA : IsBondLocalStencil c c' v κ w C A) (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0)
    (χ : AddChar (Site n) ℂ) (X : E) (wt wt' : Fin 4 × Site n → ℂ) :
    blochFibre c c' χ (complexVertex₂ (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A X wt wt') =
      ∑ r, χ (fun i ↦ (v r i : ZMod n)) • cellOperator fun d' d ↦
        complexVertex₂ e₀ e₀' (C r d' d) X (fun j ↦ wt (κ j, fun i ↦ (w j i : ZMod n)))
          fun j ↦ wt' (κ j, fun i ↦ (w j i : ZMod n)) := by
  ext u d'
  have hk (h h' : Fin 4 × Site n → E) : (RealForm.piLp (fun _ : Y ↦ e₀) 2).extendHom
      (RealForm.piLp (fun _ : Y' ↦ e₀') 2) (fderiv ℝ (fderiv ℝ A) 0 h h' : _ →ₗ[ℝ] _)
        (blochWave c χ u) (c'.equiv (0, d')) = ∑ r, ∑ d, χ (fun i ↦ (v r i : ZMod n)) •
          e₀.extendHom e₀' (fderiv ℝ (fderiv ℝ (C r d' d)) 0
            (fun j ↦ h (κ j, fun i ↦ (w j i : ZMod n)))
            (fun j ↦ h' (κ j, fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀) (u d) := by
    rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀'
      (fun k : P × D ↦ c.equiv (0 + fun i ↦ (v k.1 i : ZMod n), k.2))
      (fun k ↦ (fderiv ℝ (fderiv ℝ (C k.1 d' k.2)) 0
        (fun j ↦ h (κ j, 0 + fun i ↦ (w j i : ZMod n)))
        (fun j ↦ h' (κ j, 0 + fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀))
      (fun a ↦ by
        rw [ContinuousLinearMap.coe_coe, hA.ofLp_fderiv_fderiv_apply hC, Fintype.sum_prod_type]
        rfl)]
    simp only [Fintype.sum_prod_type, blochWave_apply_equiv, map_smul, zero_add]
  have hv (r : P) (d : D) : complexVertex₂ e₀ e₀' (C r d' d) X
      (fun j ↦ wt (κ j, fun i ↦ (w j i : ZMod n)))
      (fun j ↦ wt' (κ j, fun i ↦ (w j i : ZMod n))) = ∑ b, ∑ b', (wt b * wt' b') •
        e₀.extendHom e₀' (fderiv ℝ (fderiv ℝ (C r d' d)) 0
          (fun j ↦ (Pi.single b X : Fin 4 × Site n → E) (κ j, fun i ↦ (w j i : ZMod n)))
          (fun j ↦ (Pi.single b' X : Fin 4 × Site n → E) (κ j, fun i ↦ (w j i : ZMod n))) :
            V₀ →ₗ[ℝ] W₀) :=
    (LinearMap.extendSingle₂_compl₁₂_funLeft
      ((fderiv ℝ (fderiv ℝ (C r d' d)) 0).toLinearMap₁₂.compr₂
        (e₀.extendHom e₀' ∘ₗ ContinuousLinearMap.coeLM ℝ))
      (fun j ↦ (κ j, fun i ↦ (w j i : ZMod n))) X wt wt').symm
  simp only [blochFibre_apply, blochRestrict_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, cellOperator_apply, hv]
  simp only [complexVertex₂_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, hk, Finset.smul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4 × Site n)))
    (t := (Finset.univ : Finset P)),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin 4 × Site n))) (t := (Finset.univ : Finset D))]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl
    fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ smul_comm _ _ _

end Fibre

end IsBondLocalStencil

end Torus

/-! ### Coefficients on one slot -/

section Coefficients

variable [NormedSpace ℝ E] [DecidableEq J] (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')

omit [Fintype D] [Fintype P] in
/-- **The vertices of a constant coefficient vanish.** -/
@[simp]
theorem complexVertex_const (T : V₀ →L[ℝ] W₀) (X : E) (w : J → ℂ) :
    complexVertex e₀ e₀' (fun _ : J → E ↦ T) X w = 0 := by
  simp [complexVertex_apply]

omit [Fintype D] [Fintype P] in
/-- **The vertices of second order of a constant coefficient vanish.** -/
@[simp]
theorem complexVertex₂_const (T : V₀ →L[ℝ] W₀) (X : E) (w w' : J → ℂ) :
    complexVertex₂ e₀ e₀' (fun _ : J → E ↦ T) X w w' = 0 := by
  simp [complexVertex₂_apply]

omit [Fintype D] [Fintype P] in
/-- **The vertex of a coefficient which depends on one slot** `j₀`:
`(F ∘ ev_{j₀})~₁[w ⊗ X] = w(j₀) F̃'(0)[X]`. -/
theorem complexVertex_apply_eval {F : E → V₀ →L[ℝ] W₀} (hF : DifferentiableAt ℝ F 0) (j₀ : J)
    (X : E) (w : J → ℂ) :
    complexVertex e₀ e₀' (fun b ↦ F (b j₀)) X w =
      w j₀ • e₀.extendHom e₀' (fderiv ℝ F 0 X : V₀ →ₗ[ℝ] W₀) := by
  have hd : fderiv ℝ (fun b : J → E ↦ F (b j₀)) 0 =
      (fderiv ℝ F 0).comp (ContinuousLinearMap.proj j₀) :=
    (hF.hasFDerivAt.comp (0 : J → E) (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : J ↦ E) j₀).hasFDerivAt).fderiv
  simp [complexVertex_apply, hd, Pi.single_apply, apply_ite]

omit [Fintype D] [Fintype P] in
/-- **The vertex of second order of a coefficient which depends on one slot** `j₀`:
`(F ∘ ev_{j₀})~₂[w ⊗ X, w' ⊗ X] = w(j₀) w'(j₀) F̃''(0)[X, X]`. -/
theorem complexVertex₂_apply_eval {F : E → V₀ →L[ℝ] W₀} (hF : ContDiffAt ℝ 2 F 0) (j₀ : J)
    (X : E) (w w' : J → ℂ) :
    complexVertex₂ e₀ e₀' (fun b ↦ F (b j₀)) X w w' =
      (w j₀ * w' j₀) • e₀.extendHom e₀' (fderiv ℝ (fderiv ℝ F) 0 X X : V₀ →ₗ[ℝ] W₀) := by
  have hd (u u' : J → E) : fderiv ℝ (fderiv ℝ fun b : J → E ↦ F (b j₀)) 0 u u' =
      fderiv ℝ (fderiv ℝ F) 0 (u j₀) (u' j₀) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ E) j₀).fderiv_fderiv_comp_right_apply
      hF u u'
  rw [complexVertex₂_apply, Fintype.sum_eq_single j₀ fun b hb ↦ ?_]
  · rw [Fintype.sum_eq_single j₀ fun b' hb' ↦ ?_]
    · simp [hd]
    · simp [hd, Pi.single_eq_of_ne' hb']
  · simp [hd, Pi.single_eq_of_ne' hb]

end Coefficients

/-! ### The symbols of the vertices -/

section Symbols

variable [NormedSpace ℝ E] [DecidableEq J] (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')
  (v : P → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ)
  (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)

/-- **The symbol of the vertices of first order of a bond-local stencil** (Supplement
`S-eq:vertex-symbols`): `s₁(p', p)_ν[X] = Σ_r e^{ip'·v_r} C̃¹_r[(δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`,
the stencil symbol at `p'` (the Bloch wave) of the vertices of the coefficients at the plane wave
of momentum `p` in the direction `ν`, read at the slots (`complexVertex`).  At the conjugate plane
waves the symbol is `s₁(p', -p)`. -/
def bondStencilVertexSymbol (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) (X : E) :
    (D → V') →ₗ[ℂ] (D' → W') :=
  ∑ r, Complex.exp (Complex.I * ∑ i, (p' i * v r i : ℝ)) • cellOperator fun d' d ↦
    complexVertex e₀ e₀' (C r d' d) X fun j ↦
      (Pi.single ν 1 : Fin 4 → ℂ) (κ j) * Complex.exp (Complex.I * ∑ i, (p i * w j i : ℝ))

/-- **The symbol of the vertices of second order of a bond-local stencil** (Supplement
`S-eq:vertex-symbols`): `s₂(p', p)_{μν}[X] = Σ_r e^{ip'·v_r}
C̃²_r[(δ_{κ_j μ} e^{-ip·w_j})_j ⊗ X, (δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`, the vertices of second order
of the coefficients at the conjugate plane wave in the direction `μ` and the plane wave in the
direction `ν` (`complexVertex₂`). -/
def bondStencilVertexSymbol₂ (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) (X : E) :
    (D → V') →ₗ[ℂ] (D' → W') :=
  ∑ r, Complex.exp (Complex.I * ∑ i, (p' i * v r i : ℝ)) • cellOperator fun d' d ↦
    complexVertex₂ e₀ e₀' (C r d' d) X
      (fun j ↦ (Pi.single μ 1 : Fin 4 → ℂ) (κ j) *
        Complex.exp (Complex.I * ∑ i, ((-p) i * w j i : ℝ)))
      fun j ↦ (Pi.single ν 1 : Fin 4 → ℂ) (κ j) * Complex.exp (Complex.I * ∑ i, (p i * w j i : ℝ))

/-- The symbol of first order as a trigonometric polynomial in `(p', p)`. -/
theorem bondStencilVertexSymbol_eq (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) (X : E) :
    bondStencilVertexSymbol e₀ e₀' v κ w C p' p ν X = ∑ r, ∑ j,
      (Complex.exp (Complex.I * ∑ i, (p' i * v r i : ℝ)) * ((Pi.single ν 1 : Fin 4 → ℂ) (κ j) *
        Complex.exp (Complex.I * ∑ i, (p i * w j i : ℝ)))) • cellOperator fun d' d ↦
          e₀.extendHom e₀' (fderiv ℝ (C r d' d) 0 (Pi.single j X) : V₀ →ₗ[ℝ] W₀) := by
  simp only [bondStencilVertexSymbol, complexVertex_apply, cellOperator_fun_sum,
    cellOperator_fun_smul, Finset.smul_sum, smul_smul]

/-- The symbol of second order as a trigonometric polynomial in `(p', p)`. -/
theorem bondStencilVertexSymbol₂_eq (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) (X : E) :
    bondStencilVertexSymbol₂ e₀ e₀' v κ w C p' p μ ν X = ∑ r, ∑ j, ∑ j',
      (Complex.exp (Complex.I * ∑ i, (p' i * v r i : ℝ)) *
        ((Pi.single μ 1 : Fin 4 → ℂ) (κ j) * Complex.exp (Complex.I * ∑ i, ((-p) i * w j i : ℝ)) *
          ((Pi.single ν 1 : Fin 4 → ℂ) (κ j') *
            Complex.exp (Complex.I * ∑ i, (p i * w j' i : ℝ))))) • cellOperator fun d' d ↦
          e₀.extendHom e₀' (fderiv ℝ (fderiv ℝ (C r d' d)) 0 (Pi.single j X) (Pi.single j' X) :
            V₀ →ₗ[ℝ] W₀) := by
  simp only [bondStencilVertexSymbol₂, complexVertex₂_apply, cellOperator_fun_sum,
    cellOperator_fun_smul, Finset.smul_sum, smul_smul]

variable [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]

/-- The symbol of first order is jointly continuous in `(p', p)`. -/
theorem continuous_bondStencilVertexSymbol (ν : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      bondStencilVertexSymbol e₀ e₀' v κ w C x.1 x.2 ν X := by
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  have := IsModuleTopology.toContinuousSMul ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  simp only [bondStencilVertexSymbol_eq]
  fun_prop

/-- The symbol of second order is jointly continuous in `(p', p)`. -/
theorem continuous_bondStencilVertexSymbol₂ (μ ν : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      bondStencilVertexSymbol₂ e₀ e₀' v κ w C x.1 x.2 μ ν X := by
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  have := IsModuleTopology.toContinuousSMul ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  simp only [bondStencilVertexSymbol₂_eq]
  fun_prop

end Symbols

/-! ### The symbols of the vertices of a family of bond-local stencils -/

section Vertices

variable [InnerProductSpace ℝ E] [DecidableEq J] [FiniteDimensional ℝ V₀]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {Y Y' : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)] [∀ K : ℕ+, AddAction (Site K) (Y' K)]
  [∀ K, Fintype (Y K)] [∀ K, Fintype (Y' K)]

/-- **The vertices of a family of bond-local stencils have explicit symbols** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof, "Trigonometric polynomials";
`S-sec:symbols`, "Symbols"): if on every torus the family `A_K(q)` is the bond-local stencil with
the shifts `v`, the slots `(κ, w)` and coefficients `C` of class `C²` at `0`, which do not depend
on the torus, its vertices at the plane waves have the symbols

* `s₁(p', p)_ν[X] = Σ_r e^{ip'·v_r} C̃¹_r[(δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`,
* `s₁'(p', p)_μ[X] = s₁(p', -p)_μ[X]` at the conjugate plane waves,
* `s₂(p', p)_{μν}[X] = Σ_r e^{ip'·v_r}
  C̃²_r[(δ_{κ_j μ} e^{-ip·w_j})_j ⊗ X, (δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`

(`bondStencilVertexSymbol`, `bondStencilVertexSymbol₂`): trigonometric polynomials in `(p', p)`,
continuous everywhere, equal to the fibres on every torus
(`IsBondLocalStencil.blochFibre_complexVertex`, `IsBondLocalStencil.blochFibre_complexVertex₂`,
`planeWave_intCast_eq_exp_torusMomentum`).  The families `b ↦ D_{e^{ib}}` and `b ↦ D_{e^{ib}}ᵀ`
are of this form (`hasVertexSymbols_bareCovariantDerivativeFamily`,
`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`), and so is the level Hessian
`b ↦ 𝐇(e^{ib})` (`hasVertexSymbols_bareLevelHessianFamily`). -/
theorem hasVertexSymbols_of_isBondLocalStencil
    {c : ∀ K : ℕ+, FundamentalChart (Site K) D (Y K)}
    {c' : ∀ K : ℕ+, FundamentalChart (Site K) D' (Y' K)} (e₀ : RealForm V₀ V')
    (e₀' : RealForm W₀ W') {v : P → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
    {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) →
      PiLp 2 (fun _ : Y K ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' K ↦ W₀)}
    (hA : ∀ K q, IsBondLocalStencil (c K) (c' K) v κ w C (A K q))
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) :
    HasVertexSymbols c c' (fun K ↦ RealForm.piLp (fun _ : Y K ↦ e₀) 2)
      (fun K ↦ RealForm.piLp (fun _ : Y' K ↦ e₀') 2) A
      (fun p' p ν X ↦ bondStencilVertexSymbol e₀ e₀' v κ w C p' p ν X)
      (fun p' p μ X ↦ bondStencilVertexSymbol e₀ e₀' v κ w C p' (-p) μ X)
      (fun p' p μ ν X ↦ bondStencilVertexSymbol₂ e₀ e₀' v κ w C p' p μ ν X) where
  vertex ν X :=
    { periodic_left ℓ hℓ p' p := by
        simp only [bondStencilVertexSymbol, ← intPhase_def, intPhase_add_of_mem_cubicLattice _ hℓ]
      periodic_right ℓ hℓ p' p := by
        simp only [bondStencilVertexSymbol, ← intPhase_def, intPhase_add_of_mem_cubicLattice _ hℓ]
      continuousOn := (continuous_bondStencilVertexSymbol e₀ e₀' v κ w C ν X).continuousOn
      eventually_apply_torusMomentum := Eventually.of_forall fun K q q' _ ↦ by
        rw [(hA K q).blochFibre_complexVertex e₀ e₀' fun r d' d ↦ (hC r d' d).of_le one_le_two]
        simp only [bondStencilVertexSymbol, planeWaveField,
          planeWave_intCast_eq_exp_torusMomentum] }
  vertex' μ X :=
    { periodic_left ℓ hℓ p' p := by
        simp only [bondStencilVertexSymbol, ← intPhase_def, intPhase_add_of_mem_cubicLattice _ hℓ]
      periodic_right ℓ hℓ p' p := by
        simp only [bondStencilVertexSymbol, neg_add, ← intPhase_def,
          intPhase_add_of_mem_cubicLattice _ (neg_mem hℓ)]
      continuousOn := ((continuous_bondStencilVertexSymbol e₀ e₀' v κ w C μ X).comp
        (continuous_fst.prodMk continuous_snd.neg)).continuousOn
      eventually_apply_torusMomentum := Eventually.of_forall fun K q q' _ ↦ by
        rw [(hA K q).blochFibre_complexVertex e₀ e₀' fun r d' d ↦ (hC r d' d).of_le one_le_two]
        simp only [bondStencilVertexSymbol, planeWaveField, Pi.star_apply, star_mul',
          planeWave_intCast_eq_exp_torusMomentum, star_exp_I_mul_sum, Pi.single_apply,
          apply_ite star, star_one, star_zero] }
  vertex₂ μ ν X :=
    { periodic_left ℓ hℓ p' p := by
        simp only [bondStencilVertexSymbol₂, ← intPhase_def, intPhase_add_of_mem_cubicLattice _ hℓ]
      periodic_right ℓ hℓ p' p := by
        simp only [bondStencilVertexSymbol₂, neg_add, ← intPhase_def,
          intPhase_add_of_mem_cubicLattice _ hℓ,
          intPhase_add_of_mem_cubicLattice _ (neg_mem hℓ)]
      continuousOn := (continuous_bondStencilVertexSymbol₂ e₀ e₀' v κ w C μ ν X).continuousOn
      eventually_apply_torusMomentum := Eventually.of_forall fun K q q' _ ↦ by
        rw [(hA K q).blochFibre_complexVertex₂ e₀ e₀' hC]
        simp only [bondStencilVertexSymbol₂, planeWaveField, Pi.star_apply, star_mul',
          planeWave_intCast_eq_exp_torusMomentum, star_exp_I_mul_sum, Pi.single_apply,
          apply_ite star, star_one, star_zero] }

end Vertices

end CoreLean.WilsonLoop
