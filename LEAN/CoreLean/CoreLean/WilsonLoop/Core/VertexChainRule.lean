module

public import CoreLean.WilsonLoop.Core.OneLoopSymbol
public import CoreLean.WilsonLoop.Core.TorusSymbolLinear
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equivariant
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormBilin
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreWave

/-!
# The chain rule for the symbols of the vertices

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:top-taylor`: the operators of
the levels at the configuration `U(B)` in the Landau gauge are families `B ↦ G(Φ(B))` of an
operator `G(z)` of a field `z` of a finer lattice (a coordinate of the configuration, such as its
logarithm) along an analytic map `B ↦ Φ(B)` of the fields `B` of the top lattice, `Φ(0) = 0`.  The
vertices of such a composite are read off the derivatives of `G` and of `Φ` at `0`:

* `Ã₁[w ⊗ X] = G̃₁[Φ̃₁[w ⊗ X]]` (`complexVertex_comp_complexFieldDeriv`);
* `Ã₂[w ⊗ X, w' ⊗ X] = G̃₂[Φ̃₁[w ⊗ X], Φ̃₁[w' ⊗ X]] + G̃₁[Φ̃₂[w ⊗ X, w' ⊗ X]]`
  (`complexVertex₂_comp_complexFieldDeriv`),

with `Φ̃₁`, `Φ̃₂` the complex extensions of the first and second derivatives of `Φ` at `0` at the
complex fields (`complexFieldDeriv`, `complexFieldDeriv₂`; the second derivative is twice the
coefficient of second order of the Taylor series) and `G̃₁`, `G̃₂` those of the derivatives of `G`
at `0` along the real form of the fields `z` (`complexDerivMap`, `complexDeriv₂Map`).  The vertex
of a family of the fields is its derivative extended to the complex field `w ⊗ X`
(`complexVertex_eq_complexDerivMap`).

At the plane waves of the label `q` of the top lattice, the derivatives of an equivariant `Φ` are
Bloch waves on the finer lattice, of the quasi-momenta `p`, `-p` and `0`
(`complexFieldDeriv_mem_isotypic`, `complexFieldDeriv₂_mem_isotypic`), whose values on a cell
have symbols `φ₁(p)`, `φ₁'(p)`, `φ₂(p)` (`HasTaylorSymbolsAlong`,
`HasTaylorSymbolsAlong.of_isEquivariantNear`).  The fibres of the vertices of `G` at such Bloch
waves are linear in their values on the cell, with symbols `g₁(p', p)`, `g₁'(p', p)`, `g₁₀(p')`,
`g₂(p', p)` (`HasBlochVertexSymbolsAlong`).  Then the vertices of the composite have the symbols

* `s₁(p', p)_ν[X] = g₁(p', p)[φ₁(p)_ν X]`, `s₁'(p', p)_μ[X] = g₁'(p', p)[φ₁'(p)_μ X]`,
* `s₂(p', p)_{μν}[X] = g₂(p', p)[φ₁'(p)_μ X, φ₁(p)_ν X] + g₁₀(p')[φ₂(p)_{μν} X]`

(`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`): **the chain rule for the symbols of the
vertices**.  The symbols are read through the coordinates of the values on the cell, a
finite-dimensional space (`IsTorusSymbolOn.linearMap_apply`,
`IsTorusSymbolOn.linearMap_apply₂`).

## Main definitions

* `complexFieldDeriv ez Φ X w`, `complexFieldDeriv₂ ez Φ X w w'`: the derivatives of `Φ` at `0` at
  the complex fields `w ⊗ X`.
* `complexDerivMap ez e e' G`, `complexDeriv₂Map ez e e' G`: the complex (bi)linear extensions of
  the derivatives of `G` at `0`.
* `HasTaylorCellSymbols₁Along l cz ez Φ φ₁ φ₁'`: the values on the cell of the derivatives of
  first order of `Φ` at the plane waves have the symbols `φ₁`, `φ₁'`.
* `HasTaylorCellSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂`: moreover that of the second derivative has the
  symbol `φ₂`.
* `HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁'`: eventually the derivatives of first order at the
  plane waves are Bloch waves, and their values on the cell have the symbols `φ₁`, `φ₁'`.
* `HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂`: moreover the derivatives are Bloch waves.
* `HasBlochVertexSymbolsOn R L l c c' cz e e' ez G g₁ g₁' g₁₀ g₂`: the vertices of `G` at the
  Bloch waves have the symbols `g₁`, `g₁'`, `g₁₀`, `g₂` on the readings `R` of their singular
  shifts; `HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂`: off their singular points.

## Main statements

* `LinearMap.extendSingle_comp`, `complexVertex_eq_complexDerivMap`: the vertices as derivatives
  at complex fields.
* `extendSingle_fderiv_comp`, `extendSingle₂_fderiv_fderiv_comp`: the chain rule at the complex
  fields, read through a real linear map to a complex space.
* `complexVertex_comp_complexFieldDeriv`, `complexVertex₂_comp_complexFieldDeriv`: the vertices of
  a composite.
* `complexFieldDeriv_mem_isotypic`, `complexFieldDeriv₂_mem_isotypic`: the derivatives of an
  equivariant map at the plane waves are Bloch waves; `HasTaylorSymbolsAlong.of_isEquivariantNear`.
* `HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`: **the chain rule for the symbols of the
  vertices**.
* `complexDerivMap_congr_of_eventuallyEq`, `complexDeriv₂Map_congr_of_eventuallyEq`: maps which
  agree near `0` have the same derivatives at `0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor`.
-/

@[expose] public section

open Filter Function Representation AddAction
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The derivatives at the complex fields -/

/-- **A complex linear map after a real linear map of the fields, at the complex fields**:
`(T ∘ L)~[w ⊗ X] = T(L̃[w ⊗ X])`. -/
theorem LinearMap.extendSingle_comp {β E M M' : Type*} [Fintype β] [DecidableEq β]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (T : M →ₗ[ℂ] M') (L : (β → E) →ₗ[ℝ] M) (X : E) (w : β → ℂ) :
    ((T.restrictScalars ℝ) ∘ₗ L).extendSingle X w = T (L.extendSingle X w) := by
  simp only [LinearMap.extendSingle_apply, map_sum, map_smul, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]

section ComplexDeriv

variable {β E Z Vz : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz] [Module ℂ Vz]
  (ez : RealForm Z Vz)

/-- **The derivative at `0` of a map of the fields at a complex field** `w ⊗ X`:
`Φ̃₁[w ⊗ X] = Σ_b w(b) DΦ(0)[X 𝟙_b]`, in the complex space `Vz` of which `Z` is a real form
(`LinearMap.extendSingle`). -/
def complexFieldDeriv (Φ : (β → E) → Z) (X : E) (w : β → ℂ) : Vz :=
  (ez.incl ∘ₗ (fderiv ℝ Φ 0 : (β → E) →ₗ[ℝ] Z)).extendSingle X w

theorem complexFieldDeriv_apply (Φ : (β → E) → Z) (X : E) (w : β → ℂ) :
    complexFieldDeriv ez Φ X w = ∑ b, w b • ez.incl (fderiv ℝ Φ 0 (Pi.single b X)) :=
  LinearMap.extendSingle_apply _ X w

/-- **The second derivative at `0` of a map of the fields at two complex fields** `w ⊗ X`,
`w' ⊗ X`: `Φ̃₂[w ⊗ X, w' ⊗ X] = Σ_{b, b'} w(b) w'(b') D²Φ(0)[X 𝟙_b, X 𝟙_{b'}]`
(`LinearMap.extendSingle₂`), twice the coefficient of second order of the Taylor series. -/
def complexFieldDeriv₂ (Φ : (β → E) → Z) (X : E) (w w' : β → ℂ) : Vz :=
  LinearMap.extendSingle₂ ((fderiv ℝ (fderiv ℝ Φ) 0).toLinearMap₁₂.compr₂ ez.incl) X w w'

theorem complexFieldDeriv₂_apply (Φ : (β → E) → Z) (X : E) (w w' : β → ℂ) :
    complexFieldDeriv₂ ez Φ X w w' = ∑ b, ∑ b', (w b * w' b') •
      ez.incl (fderiv ℝ (fderiv ℝ Φ) 0 (Pi.single b X) (Pi.single b' X)) :=
  rfl

/-- **The second derivative of a continuous linear map vanishes**: its derivative is constant, so
`T̃₂[w ⊗ X, w' ⊗ X] = 0`. -/
@[simp]
theorem complexFieldDeriv₂_continuousLinearMap (T : (β → E) →L[ℝ] Z) (X : E) (w w' : β → ℂ) :
    complexFieldDeriv₂ ez T X w w' = 0 := by
  have h : fderiv ℝ (⇑T) = fun _ ↦ T := funext fun _ ↦ T.fderiv
  simp [complexFieldDeriv₂_apply, h]

section ReadOut

variable {Y M : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup M] [Module ℂ M]
  (L : Y →ₗ[ℝ] M)

/-- **The chain rule of the first order at the complex fields**, read through a real linear map
`L` to a complex space: for `Ψ = F ∘ Φ` near `0`, `Φ(0) = 0`,
`(L DΨ(0))~[w ⊗ X] = (L DF(0))~[Φ̃₁[w ⊗ X]]`.  With `L` the inclusion of a real form this is the
derivative of the composite (`complexFieldDeriv_comp`), with `L` the extension of the operators
the vertex of a composite family (`complexVertex_comp_complexFieldDeriv`). -/
theorem extendSingle_fderiv_comp {Ψ : (β → E) → Y} {F : Z → Y} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : DifferentiableAt ℝ F 0)
    (hΦ : DifferentiableAt ℝ Φ 0) (hΦ₀ : Φ 0 = 0) (X : E) (w : β → ℂ) :
    (L ∘ₗ (fderiv ℝ Ψ 0 : (β → E) →ₗ[ℝ] Y)).extendSingle X w =
      ez.extendLinear (L ∘ₗ (fderiv ℝ F 0 : Z →ₗ[ℝ] Y)) (complexFieldDeriv ez Φ X w) := by
  have hd : fderiv ℝ Ψ 0 = (fderiv ℝ F 0).comp (fderiv ℝ Φ 0) := by
    rw [hΨ.fderiv_eq, show (fun b ↦ F (Φ b)) = F ∘ Φ from rfl,
      fderiv_comp 0 (by rw [hΦ₀]; exact hF) hΦ, hΦ₀]
  rw [complexFieldDeriv, ← LinearMap.extendSingle_comp]
  congr 2
  refine LinearMap.ext fun h ↦ ?_
  simp [hd, RealForm.extendLinear_incl]

/-- **The chain rule of the second order at the complex fields**, read through a real linear map
`L` to a complex space: for `Ψ = F ∘ Φ` near `0`, `Φ(0) = 0`, both of class `C²` at `0`,
`(L D²Ψ(0))~[w ⊗ X, w' ⊗ X] = (L DF(0))~[Φ̃₂[w ⊗ X, w' ⊗ X]] + (L D²F(0))~[Φ̃₁[w ⊗ X], Φ̃₁[w' ⊗ X]]`
(`fderiv_fderiv_comp_apply`, `RealForm.extendLinear₂`).  With `L` the inclusion of a real form this
is the derivative of the composite (`complexFieldDeriv₂_comp`), with `L` the extension of the
operators the vertex of a composite family (`complexVertex₂_comp_complexFieldDeriv`). -/
theorem extendSingle₂_fderiv_fderiv_comp {Ψ : (β → E) → Y} {F : Z → Y} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : ContDiffAt ℝ 2 F 0) (hΦ : ContDiffAt ℝ 2 Φ 0)
    (hΦ₀ : Φ 0 = 0) (X : E) (w w' : β → ℂ) :
    LinearMap.extendSingle₂ ((fderiv ℝ (fderiv ℝ Ψ) 0).toLinearMap₁₂.compr₂ L) X w w' =
      ez.extendLinear (L ∘ₗ (fderiv ℝ F 0 : Z →ₗ[ℝ] Y)) (complexFieldDeriv₂ ez Φ X w w') +
        ez.extendLinear₂ ez ((fderiv ℝ (fderiv ℝ F) 0).toLinearMap₁₂.compr₂ L)
          (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') := by
  have hd (u v : β → E) : fderiv ℝ (fderiv ℝ Ψ) 0 u v =
      fderiv ℝ F 0 (fderiv ℝ (fderiv ℝ Φ) 0 u v) +
        fderiv ℝ (fderiv ℝ F) 0 (fderiv ℝ Φ 0 u) (fderiv ℝ Φ 0 v) := by
    rw [hΨ.fderiv.fderiv_eq, add_comm]
    have := fderiv_fderiv_comp_apply (f := F) (g := Φ) (by rw [hΦ₀]; exact hF) hΦ u v
    rw [hΦ₀] at this
    exact this
  have h₂ : ez.extendLinear₂ ez ((fderiv ℝ (fderiv ℝ F) 0).toLinearMap₁₂.compr₂ L)
        (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') =
      ∑ b, ∑ b', (w b * w' b') • L (fderiv ℝ (fderiv ℝ F) 0 (fderiv ℝ Φ 0 (Pi.single b X))
        (fderiv ℝ Φ 0 (Pi.single b' X))) := by
    simp only [complexFieldDeriv_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, RealForm.extendLinear₂_incl_incl, LinearMap.compr₂_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by rw [mul_comm]
  rw [h₂, complexFieldDeriv₂_apply, LinearMap.extendSingle₂, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  simp [hd, smul_add, RealForm.extendLinear_incl]

end ReadOut

variable {V W V₁ W₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁)

/-- **The derivative at `0` of a family of maps of a field `z`, extended to the complex fields**:
`G̃₁[z̃]`, complex linear in `z̃ ∈ Vz`, with `G̃₁[z] = (DG(0) z)~` on the real fields
(`complexDerivMap_incl`; `RealForm.extendLinear`, `RealForm.extendHom`). -/
def complexDerivMap (G : Z → V →L[ℝ] W) : Vz →ₗ[ℂ] V₁ →ₗ[ℂ] W₁ :=
  ez.extendLinear
    ((e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ) ∘ₗ (fderiv ℝ G 0 : Z →ₗ[ℝ] V →L[ℝ] W))

@[simp]
theorem complexDerivMap_incl (G : Z → V →L[ℝ] W) (z : Z) :
    complexDerivMap ez e e' G (ez.incl z) = e.extendHom e' (fderiv ℝ G 0 z : V →ₗ[ℝ] W) := by
  simp [complexDerivMap]

/-- **The second derivative at `0` of a family of maps of a field `z`, extended to the complex
fields**: `G̃₂[z̃, z̃']`, complex bilinear, with `G̃₂[z, z'] = (D²G(0)[z, z'])~` on the real fields
(`complexDeriv₂Map_incl_incl`). -/
def complexDeriv₂Map (G : Z → V →L[ℝ] W) : Vz →ₗ[ℂ] Vz →ₗ[ℂ] V₁ →ₗ[ℂ] W₁ :=
  ez.extendLinear₂ ez
    ((fderiv ℝ (fderiv ℝ G) 0).toLinearMap₁₂.compr₂ (e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ))

@[simp]
theorem complexDeriv₂Map_incl_incl (G : Z → V →L[ℝ] W) (z z' : Z) :
    complexDeriv₂Map ez e e' G (ez.incl z) (ez.incl z') =
      e.extendHom e' (fderiv ℝ (fderiv ℝ G) 0 z z' : V →ₗ[ℝ] W) := by
  simp [complexDeriv₂Map]

/-- **The vertex of a family of maps of the fields is its derivative at the complex field**
`w ⊗ X`: `Ã₁[w ⊗ X] = Ã'(0)[w ⊗ X]`, the fields `β → E` being a real form of the complex fields
`β → E'` (`RealForm.extendLinear_pi_smul_incl`). -/
theorem complexVertex_eq_complexDerivMap {E' : Type*} [AddCommGroup E'] [Module ℂ E']
    (eE : RealForm E E') (A : (β → E) → V →L[ℝ] W) (X : E) (w : β → ℂ) :
    complexVertex e e' A X w =
      complexDerivMap (RealForm.pi fun _ : β ↦ eE) e e' A fun b ↦ w b • eE.incl X :=
  (RealForm.extendLinear_pi_smul_incl eE _ X w).symm

/-- **The vertex of first order of a composite** `b ↦ G(Φ(b))`, `Φ(0) = 0`:
`Ã₁[w ⊗ X] = G̃₁[Φ̃₁[w ⊗ X]]`, the chain rule read at the complex fields.  The family need only
agree with the composite near `0`. -/
theorem complexVertex_comp_complexFieldDeriv {A : (β → E) → V →L[ℝ] W} {G : Z → V →L[ℝ] W}
    {Φ : (β → E) → Z} (hA : A =ᶠ[𝓝 0] fun b ↦ G (Φ b)) (hG : DifferentiableAt ℝ G 0)
    (hΦ : DifferentiableAt ℝ Φ 0) (hΦ₀ : Φ 0 = 0) (X : E) (w : β → ℂ) :
    complexVertex e e' A X w = complexDerivMap ez e e' G (complexFieldDeriv ez Φ X w) :=
  extendSingle_fderiv_comp ez _ hA hG hΦ hΦ₀ X w

/-- **The vertex of second order of a composite** `b ↦ G(Φ(b))`, `Φ(0) = 0`:
`Ã₂[w ⊗ X, w' ⊗ X] = G̃₂[Φ̃₁[w ⊗ X], Φ̃₁[w' ⊗ X]] + G̃₁[Φ̃₂[w ⊗ X, w' ⊗ X]]`, the chain rule of the
second order (`fderiv_fderiv_comp_apply`) read at the complex fields. -/
theorem complexVertex₂_comp_complexFieldDeriv {A : (β → E) → V →L[ℝ] W} {G : Z → V →L[ℝ] W}
    {Φ : (β → E) → Z} (hA : A =ᶠ[𝓝 0] fun b ↦ G (Φ b)) (hG : ContDiffAt ℝ 2 G 0)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hΦ₀ : Φ 0 = 0) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' A X w w' =
      complexDeriv₂Map ez e e' G (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') +
        complexDerivMap ez e e' G (complexFieldDeriv₂ ez Φ X w w') := by
  rw [add_comm]
  exact extendSingle₂_fderiv_fderiv_comp ez _ hA hG hΦ hΦ₀ X w w'

end ComplexDeriv

section Equivariant

variable {β E Z Vz H : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [AddCommGroup Vz] [Module ℂ Vz] [AddCommGroup H] [AddAction H β]
  {ez : RealForm Z Vz} {ζ : Representation ℝ (Multiplicative H) Z}
  {σ : Representation ℂ (Multiplicative H) Vz} {Φ : (β → E) → Z}

/-- **The derivative of an equivariant map at a Bloch wave of `ψ` is a Bloch wave of `ψ`**: if
`Φ` is equivariant near `0` under the translations of the fields and `ζ`, and `σ` complexifies
`ζ`, then `Φ̃₁[w ⊗ X]` lies in the isotypic component of `ψ` with `w`
(`LinearMap.extendSingle_mem_isotypic`). -/
theorem complexFieldDeriv_mem_isotypic (hζ : ez.IsComplexification ζ σ)
    (hΦ : (translation ℝ E H β).IsEquivariantNear ζ Φ 0) (X : E) {ψ : AddChar H ℂ} {w : β → ℂ}
    (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ) : complexFieldDeriv ez Φ X w ∈ σ.isotypic ψ :=
  LinearMap.extendSingle_mem_isotypic (fun g x ↦ by
    have h := hΦ.fderiv_apply g x
    rw [map_zero] at h
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, h, hζ g]) X hw

/-- **The second derivative of an equivariant map at Bloch waves of `ψ` and `ψ'` is a Bloch wave
of `ψ + ψ'`** (`LinearMap.extendSingle₂_mem_isotypic`). -/
theorem complexFieldDeriv₂_mem_isotypic (hζ : ez.IsComplexification ζ σ)
    (hΦ : (translation ℝ E H β).IsEquivariantNear ζ Φ 0) (X : E) {ψ ψ' : AddChar H ℂ}
    {w w' : β → ℂ} (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ)
    (hw' : w' ∈ (translation ℂ ℂ H β).isotypic ψ') :
    complexFieldDeriv₂ ez Φ X w w' ∈ σ.isotypic (ψ + ψ') :=
  LinearMap.extendSingle₂_mem_isotypic (fun g x y ↦ by
    have h := hΦ.fderiv_fderiv_apply g x y
    rw [map_zero] at h
    simp [h, hζ g]) X hw hw'

end Equivariant

/-- The plane wave of `-q` is the conjugate character. -/
theorem planeWave_neg {d n : ℕ} [NeZero n] (q : Fin d → ZMod n) :
    planeWave (-q) = -planeWave q := by
  ext x
  simp [planeWave_apply, AddChar.neg_apply, neg_dotProduct]

/-- The plane wave of `0` is the trivial character `0`. -/
theorem planeWave_zero_eq_zero {d n : ℕ} [NeZero n] :
    planeWave (0 : Fin d → ZMod n) = 0 := by
  ext x
  simp

section PlaneWave

attribute [local instance] AddAction.prodSnd

variable {K : ℕ} [NeZero K] {E Z Vz : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup Vz] [Module ℂ Vz] {ez : RealForm Z Vz}
  {ζ : Representation ℝ (Multiplicative (Site K)) Z}
  {σ : Representation ℂ (Multiplicative (Site K)) Vz} {Φ : (Fin 4 × Site K → E) → Z}

/-- **The second derivative of an equivariant map at the conjugate plane wave and the plane wave
of `q` is a Bloch wave of `0`** (`complexFieldDeriv₂_mem_isotypic`), the characters of `-q` and `q`
adding up to the trivial one. -/
theorem complexFieldDeriv₂_planeWaveField_mem_isotypic_zero (hζ : ez.IsComplexification ζ σ)
    (hΦ : (translation ℝ E (Site K) (Fin 4 × Site K)).IsEquivariantNear ζ Φ 0)
    (q : Site K) (μ ν : Fin 4) (X : E) :
    complexFieldDeriv₂ ez Φ X (star (planeWaveField q (Pi.single μ 1)))
      (planeWaveField q (Pi.single ν 1)) ∈ σ.isotypic (planeWave 0) := by
  have := complexFieldDeriv₂_mem_isotypic hζ hΦ X
    (star_planeWaveField_mem_isotypic q (Pi.single μ 1))
    (planeWaveField_mem_isotypic q (Pi.single ν 1))
  rwa [neg_add_cancel, ← planeWave_zero_eq_zero] at this

end PlaneWave

/-! ### The symbols of the derivatives of a map of the fields -/

section Taylor

attribute [local instance] AddAction.prodSnd

variable {Dz E Z' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup Z'] [Module ℂ Z']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Yz Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

variable (l : Filter α) (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
  (ez : ∀ a, RealForm (Z a) (Yz a → Z'))

/-- **The values on the cell of the coefficients of first order of a map of the fields have
symbols along `l`** (Supplement `S-lem:top-taylor` (i); `S-sec:symbols`, "Symbols"): for maps
`Φ_a` from the fields of the tori `(ℤ/K_a)^4` to fields `z` on finer lattices with the fundamental
charts `cz a`, the values on the cell of the coefficients of first order at the plane wave of `q`
and at its conjugate have symbols `φ₁(p)`, `φ₁'(p)` in the momentum `p` of `q`, continuous off
`p ≡ 0`, read through every coordinate of the values on the cell. -/
structure HasTaylorCellSymbols₁Along (Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a)
    (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z') : Prop where
  /-- The values on the cell of the coefficient of first order have the symbol `φ₁`. -/
  symbol₁ : ∀ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
    (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
      (planeWaveField q (Pi.single ν 1))))) fun _ p ↦ ℓ (φ₁ p ν X)
  /-- The values on the cell of the coefficient at the conjugate plane wave have the symbol
  `φ₁'`. -/
  symbol₁' : ∀ μ X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
    (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1)))))) fun _ p ↦ ℓ (φ₁' p μ X)

/-- **The values on the cell of the Taylor coefficients of a map of the fields have symbols along
`l`** (Supplement `S-lem:top-taylor` (i); `S-sec:symbols`, "Symbols"): those of first order have
the symbols `φ₁`, `φ₁'` (`HasTaylorCellSymbols₁Along`), and that of the coefficient of second order
at the pair of the conjugate plane wave and the plane wave of `q` has the symbol `φ₂(p)`.  With the
Bloch-wave property of the coefficients, which holds for the equivariant maps
(`HasTaylorSymbolsAlong.of_isEquivariantNear`), this is `HasTaylorSymbolsAlong`. -/
structure HasTaylorCellSymbolsAlong (Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a)
    (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z')
    (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z') : Prop
    extends HasTaylorCellSymbols₁Along l cz ez Φ φ₁ φ₁' where
  /-- The values on the cell of the coefficient of second order have the symbol `φ₂`. -/
  symbol₂ : ∀ μ ν X (ℓ : Module.Dual ℂ (Dz → Z')), IsTorusSymbolAlong l K ∅
    (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv₂ (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (φ₂ p μ ν X)

/-- **The coefficients of first order of a map of the fields are Bloch waves with symbols along
`l`** (Supplement `S-lem:top-taylor` (i), `S-sec:symbols`, "Symbols"): eventually along `l` the
coefficients of first order at the plane wave of `q` and at its conjugate are Bloch waves of `q`
and `-q`, and their values on the cell have the symbols `φ₁(p)`, `φ₁'(p)`
(`HasTaylorCellSymbols₁Along`).  The data of first order of `HasTaylorSymbolsAlong`. -/
structure HasTaylorSymbols₁Along (Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a)
    (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z') : Prop
    extends HasTaylorCellSymbols₁Along l cz ez Φ φ₁ φ₁' where
  /-- The coefficient of first order at the plane wave of `q` is a Bloch wave of `q`. -/
  mem_isotypic : ∀ᶠ a in l, ∀ (q : Site (K a)) ν X, complexFieldDeriv (ez a) (Φ a) X
    (planeWaveField q (Pi.single ν 1)) ∈
      (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave q)
  /-- The coefficient of first order at the conjugate plane wave is a Bloch wave of `-q`. -/
  mem_isotypic' : ∀ᶠ a in l, ∀ (q : Site (K a)) μ X, complexFieldDeriv (ez a) (Φ a) X
    (star (planeWaveField q (Pi.single μ 1))) ∈
      (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave (-q))

/-- **The Taylor coefficients of a map of the fields have symbols along `l`** (Supplement
`S-lem:top-taylor` (i): the coefficients `A_n` of `U(τ)` commute with the translations of
`T^{(k)}`; `S-sec:symbols`, "Symbols"): eventually along `l` the coefficients of first order at the
plane wave of `q` and at its conjugate are Bloch waves of `q` and `-q` (`HasTaylorSymbols₁Along`),
the coefficient of second order at the pair is a Bloch wave of `0` (a field invariant under the
translations), and their values on the cell have symbols (`HasTaylorCellSymbolsAlong`).

For a map equivariant under the translations near `0` the coefficients are Bloch waves
(`HasTaylorSymbolsAlong.of_isEquivariantNear`); the fields `mem_isotypic`, `mem_isotypic'`,
`mem_isotypic₂` record this. -/
structure HasTaylorSymbolsAlong (Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a)
    (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z')
    (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z') : Prop
    extends HasTaylorCellSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂,
      HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁' where
  /-- The coefficient of second order at the pair is a Bloch wave of `0`. -/
  mem_isotypic₂ : ∀ᶠ a in l, ∀ (q : Site (K a)) μ ν X, complexFieldDeriv₂ (ez a) (Φ a) X
    (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)) ∈
      (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave 0)

variable {l cz ez}

section OfEquivariant

variable [FiniteDimensional ℝ E] [∀ a, FiniteDimensional ℝ (Z a)]
  {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}

/-- **The coefficients of first order of an equivariant map are Bloch waves**
(`complexFieldDeriv_mem_isotypic`), so the symbols of their values on the cell
(`HasTaylorCellSymbols₁Along`) are all `HasTaylorSymbols₁Along` asks. -/
theorem HasTaylorSymbols₁Along.of_isEquivariantNear
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hΦ : ∀ a, (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsEquivariantNear (ζ a) (Φ a) 0)
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
    (h : HasTaylorCellSymbols₁Along l cz ez Φ φ₁ φ₁') :
    HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁' where
  toHasTaylorCellSymbols₁Along := h
  mem_isotypic := .of_forall fun a q _ X ↦
    complexFieldDeriv_mem_isotypic (hζ a) (hΦ a) X (planeWaveField_mem_isotypic q _)
  mem_isotypic' := .of_forall fun a q _ X ↦ by
    rw [planeWave_neg]
    exact complexFieldDeriv_mem_isotypic (hζ a) (hΦ a) X (star_planeWaveField_mem_isotypic q _)

/-- **The derivatives of an equivariant map have symbols when their values on the cell do**: for
maps `Φ_a` equivariant near `0` under the translations of the fields and representations `ζ_a`
complexified to the translations of the complex fields `z`, the derivatives at the plane waves are
Bloch waves (`complexFieldDeriv_mem_isotypic`, `complexFieldDeriv₂_mem_isotypic`,
`planeWaveField_mem_isotypic`, `star_planeWaveField_mem_isotypic`), so the symbols of their values
on the cell (`HasTaylorCellSymbolsAlong`) are all `HasTaylorSymbolsAlong` asks. -/
theorem HasTaylorSymbolsAlong.of_isEquivariantNear
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hΦ : ∀ a, (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsEquivariantNear (ζ a) (Φ a) 0)
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z'}
    (h : HasTaylorCellSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂) :
    HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂ :=
  { HasTaylorSymbols₁Along.of_isEquivariantNear hζ hΦ h.toHasTaylorCellSymbols₁Along, h with
    mem_isotypic₂ := .of_forall fun _ q μ ν X ↦
      complexFieldDeriv₂_planeWaveField_mem_isotypic_zero (hζ _) (hΦ _) q μ ν X }

end OfEquivariant

end Taylor

/-! ### Maps which agree near `0` -/

section Congr

variable {Z₀ Vz₀ V₀ W₀ V₁ W₁ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [AddCommGroup Vz₀] [Module ℂ Vz₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁]
  [Module ℂ W₁] (ez₀ : RealForm Z₀ Vz₀) (e₀ : RealForm V₀ V₁) (e₀' : RealForm W₀ W₁)
  {G₀ G₀' : Z₀ → V₀ →L[ℝ] W₀}

/-- **Maps which agree near `0` have the same complex derivative at `0`.** -/
theorem complexDerivMap_congr_of_eventuallyEq (h : G₀' =ᶠ[nhds 0] G₀) :
    complexDerivMap ez₀ e₀ e₀' G₀' = complexDerivMap ez₀ e₀ e₀' G₀ := by
  rw [complexDerivMap, complexDerivMap, h.fderiv_eq]

/-- **Maps which agree near `0` have the same complex second derivative at `0`.** -/
theorem complexDeriv₂Map_congr_of_eventuallyEq (h : G₀' =ᶠ[nhds 0] G₀) :
    complexDeriv₂Map ez₀ e₀ e₀' G₀' = complexDeriv₂Map ez₀ e₀ e₀' G₀ := by
  rw [complexDeriv₂Map, complexDeriv₂Map, h.fderiv.fderiv_eq]

end Congr

/-! ### The symbols of the vertices at the Bloch waves -/

section Symbols

attribute [local instance] AddAction.prodSnd

variable {D D' Dz E V' W' Z' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

variable (R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
  (L : ∀ a, Site (K a) → Site (K a) → Prop)
  (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
  (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
  (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
  (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
  (ez : ∀ a, RealForm (Z a) (Yz a → Z'))

/-- **The vertices of a family of maps of a field `z` at the Bloch waves have symbols on a reading
of their singular shifts** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): the
fibres at the plane wave of `q'` of the derivative of first order of `G_a(q)` at `0`, at the Bloch
waves of `q`, `-q` and `0` with the values `u` on the cell, and of the derivative of second order
at the Bloch waves of `-q` and `q`, have the symbols `g₁(p', p) u`, `g₁'(p', p) u`, `g₁₀(p') u`
and `g₂(p', p) u u'` on the readings `R {0, 1}`, `R {-1, 0}`, `R {0}` and `R {-1, 0, 1}` of their
singular shifts, with the condition `L` on the labels.

Off the singular points it is `HasBlochVertexSymbolsAlong`; read everywhere, it is
`HasBlochVertexFibresAlong` (`Core/BlochVertexFibres.lean`). -/
structure HasBlochVertexSymbolsOn [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
    (G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) : Prop where
  /-- The vertices at the Bloch waves of `q` have the symbols `g₁`. -/
  vertex : ∀ u, IsTorusSymbolOn l K (R {0, 1}) L (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDerivMap (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave q) u))) fun p' p ↦ g₁ p' p u
  /-- The vertices at the Bloch waves of `-q` have the symbols `g₁'`. -/
  vertex' : ∀ u, IsTorusSymbolOn l K (R {-1, 0}) L (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDerivMap (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave (-q)) u))) fun p' p ↦ g₁' p' p u
  /-- The vertices at the Bloch waves of `0` have the symbols `g₁₀`. -/
  vertex₀ : ∀ u, IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDerivMap (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave 0) u))) fun p' _ ↦ g₁₀ p' u
  /-- The vertices of second order at the Bloch waves of `-q` and `q` have the symbols `g₂`. -/
  vertex₂ : ∀ u u', IsTorusSymbolOn l K (R {-1, 0, 1}) L (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexDeriv₂Map (ez a) (e a) (e' a) (G a q)
      (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')))
      fun p' p ↦ g₂ p' p u u'

/-- **The vertices of a family of maps of a field `z` at the Bloch waves have symbols along `l`**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): the fibres at the plane wave of
`q'` of the derivative of first order of `G_a(q)` at `0`, at the Bloch waves of `q`, `-q` and `0`
with the values `u` on the cell, and of the derivative of second order at the Bloch waves of `-q`
and `q`, have symbols linear in the values on the cell:

* `g₁(p', p) u` at the Bloch waves of `q`, singular at `p' ≡ 0, -p`;
* `g₁'(p', p) u` at the Bloch waves of `-q`, singular at `p' ≡ 0, p`;
* `g₁₀(p') u` at the Bloch waves of `0`, singular at `p' ≡ 0`;
* `g₂(p', p) u u'` for the second derivative, singular at `p' ≡ 0, ±p`.

For the bond-local stencils of the fine lattice (`IsBondLocalStencil`), read in charts of a
coarser lattice affine in integer coordinates, such as the charts of the tower, the symbols are
trigonometric polynomials, produced by `hasStencilBlochVertexSymbolsAlong_of_isBondLocalStencil`
(`Core/StencilBlochVertices.lean`).

It is `HasBlochVertexSymbolsOn` on the regular pairs of momenta `torusSymbolRegularSet` and the
regular pairs of labels `TorusSymbolRegularLabels`. -/
abbrev HasBlochVertexSymbolsAlong [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
    (G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W'))
    (g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) : Prop :=
  HasBlochVertexSymbolsOn torusSymbolRegularSet (TorusSymbolRegularLabels K) l c c' cz e e' ez G g₁
    g₁' g₁₀ g₂

variable {R L l c c' cz e e' ez}

/-- **The symbols of the vertices on a reading are symbols on every smaller one**, read at fewer
labels (`IsTorusSymbolOn.mono`). -/
theorem HasBlochVertexSymbolsOn.mono [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
    {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (h : HasBlochVertexSymbolsOn R L l c c' cz e e' ez G g₁ g₁' g₁₀ g₂)
    {R' : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L' : ∀ a, Site (K a) → Site (K a) → Prop} (hR : ∀ S, R' S ⊆ R S)
    (hL : ∀ a q' q, L' a q' q → L a q' q) :
    HasBlochVertexSymbolsOn R' L' l c c' cz e e' ez G g₁ g₁' g₁₀ g₂ where
  vertex u := (h.vertex u).mono (hR _) hL
  vertex' u := (h.vertex' u).mono (hR _) hL
  vertex₀ u := (h.vertex₀ u).mono (hR _) hL
  vertex₂ u u' := (h.vertex₂ u u').mono (hR _) hL

/-- **The chain rule for the symbols of the vertices** (Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`, `S-lem:top-taylor`): if, eventually along `l`, the families `A_a(q)` agree
near `0` with the composites `b ↦ G_a(q)(Φ_a(b))` of families `G_a(q)` of maps of the fields `z`
and of maps `Φ_a` of the fields, `Φ_a(0) = 0`, both of class `C²` at `0`, whose vertices at the
Bloch waves and whose Taylor coefficients have symbols, then the vertices of `A` have the symbols

* `s₁(p', p)_ν X = g₁(p', p)[φ₁(p)_ν X]`, `s₁'(p', p)_μ X = g₁'(p', p)[φ₁'(p)_μ X]`,
* `s₂(p', p)_{μν} X = g₂(p', p)[φ₁'(p)_μ X, φ₁(p)_ν X] + g₁₀(p')[φ₂(p)_{μν} X]`:

the vertices of the composite are those of `G` at the derivatives of `Φ`
(`complexVertex_comp_complexFieldDeriv`, `complexVertex₂_comp_complexFieldDeriv`), which are Bloch
waves, and the symbols are linear in their values on the cell
(`IsTorusSymbolOn.linearMap_apply`, `IsTorusSymbolOn.linearMap_apply₂`). -/
theorem HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp [Finite Dz] [Module.Finite ℂ Z']
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
    {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hG : HasBlochVertexSymbolsAlong l c c' cz e e' ez G g₁ g₁' g₁₀ g₂)
    {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a}
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z'}
    (hΦ : HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂)
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    (hA : ∀ᶠ a in l, ∀ q, A a q =ᶠ[𝓝 0] fun b ↦ G a q (Φ a b))
    (hG₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (G a q) 0) (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0)
    (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0) :
    HasVertexSymbolsAlong l c c' e e' A (fun p' p ν X ↦ g₁ p' p (φ₁ p ν X))
      (fun p' p μ X ↦ g₁' p' p (φ₁' p μ X))
      (fun p' p μ ν X ↦ g₂ p' p (φ₁' p μ X) (φ₁ p ν X) + g₁₀ p' (φ₂ p μ ν X)) where
  vertex ν X := by
    refine (IsTorusSymbolOn.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)
        (complexDerivMap (ez a) (e a) (e' a) (G a q))) hG.vertex
      fun ℓ ↦ (hΦ.symbol₁ ν X ℓ).mono (Finset.empty_subset _)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hA, hG₂, hΦ₂, hΦ₀, hΦ.mem_isotypic] with a hA hG₂ hΦ₂ hΦ₀ hiso q' q _
    rw [blochFibreWaveₗ_apply, blochWave_blochRestrict _ _ (hiso q ν X),
      ← complexVertex_comp_complexFieldDeriv (ez a) (e a) (e' a) (hA q)
        ((hG₂ q).differentiableAt (by norm_num)) (hΦ₂.differentiableAt (by norm_num)) hΦ₀]
  vertex' μ X := by
    refine (IsTorusSymbolOn.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave (-q))
        (complexDerivMap (ez a) (e a) (e' a) (G a q))) hG.vertex'
      fun ℓ ↦ (hΦ.symbol₁' μ X ℓ).mono (Finset.empty_subset _)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hA, hG₂, hΦ₂, hΦ₀, hΦ.mem_isotypic'] with a hA hG₂ hΦ₂ hΦ₀ hiso' q' q _
    rw [blochFibreWaveₗ_apply, blochWave_blochRestrict _ _ (hiso' q μ X),
      ← complexVertex_comp_complexFieldDeriv (ez a) (e a) (e' a) (hA q)
        ((hG₂ q).differentiableAt (by norm_num)) (hΦ₂.differentiableAt (by norm_num)) hΦ₀]
  vertex₂ μ ν X := by
    have h₂ := IsTorusSymbolOn.linearMap_apply₂
      (L := fun a q' q ↦ (blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)) ∘ₗ
        (complexDeriv₂Map (ez a) (e a) (e' a) (G a q)) ∘ₗ blochWave (cz a) (planeWave (-q)))
      hG.vertex₂ (fun ℓ ↦ (hΦ.symbol₁' μ X ℓ).mono (Finset.empty_subset _))
      fun ℓ ↦ (hΦ.symbol₁ ν X ℓ).mono (Finset.empty_subset _)
    have h₁ := IsTorusSymbolOn.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave 0)
        (complexDerivMap (ez a) (e a) (e' a) (G a q)))
      (fun u ↦ IsTorusSymbolAlong.mono (S' := {-1, 0, 1}) (hG.vertex₀ u) (by decide))
      fun ℓ ↦ (hΦ.symbol₂ μ ν X ℓ).mono (Finset.empty_subset _)
    have : ContinuousAdd ((D → V') →ₗ[ℂ] (D' → W')) := IsModuleTopology.toContinuousAdd ℂ _
    refine (h₂.add h₁).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hA, hG₂, hΦ₂, hΦ₀, hΦ.mem_isotypic, hΦ.mem_isotypic', hΦ.mem_isotypic₂]
      with a hA hG₂ hΦ₂ hΦ₀ hiso hiso' hiso₂ q' q _
    simp only [LinearMap.comp_apply, blochFibreWaveₗ_apply]
    rw [blochWave_blochRestrict _ _ (hiso' q μ X), blochWave_blochRestrict _ _ (hiso q ν X),
      blochWave_blochRestrict _ _ (hiso₂ q μ ν X), ← blochFibre_add,
      ← complexVertex₂_comp_complexFieldDeriv (ez a) (e a) (e' a) (hA q) (hG₂ q) hΦ₂ hΦ₀]

end Symbols

end CoreLean.WilsonLoop
