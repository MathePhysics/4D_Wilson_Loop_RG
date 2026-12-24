module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochKernel
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Stencil

@[expose] public section

/-!
# The Bloch fibres of stencils

A stencil `(T f)(i', x) = Σ_p Σ_i A(p, i', i) f(i, x + v_p)` on the fields `ι × G → V` of an
abelian group `G` (`stencilOp`) commutes with the translations of `G`
(`isIntertwiningMap_stencilOp`), and its Bloch fibre at a character `χ`, in the chart of `G`
acting on itself with one point in the cell (`AddAction.FundamentalChart.self`, read on the
components by `AddAction.FundamentalChart.prodSnd`), is the matrix of operators
`Σ_p χ(v_p) A(p, i', i)`: the stencil with the shifts `v_p` replaced by the phases `χ(v_p)`
(`blochFibre_stencilOp`).  On a torus, with `χ` the plane wave of a momentum `p` and integer
shifts, these are the phases `e^{ip·v_p}`: the *symbol* of the stencil (Supplement
`S-sec:symbols`, "Symbols"), a trigonometric polynomial in `p` which does not depend on the torus.

Multiplying by a character `ψ` (`modulationOp ψ`, `(M_ψ f)(i, x) = ψ(x) f(i, x)`) shifts the
quasi-momenta by `ψ` (`isTwistedIntertwiningMap_modulationOp`), and does not change the values on
the cell at the origin, so that a modulated stencil `M_ψ T` has the fibre of `T`, read from the
fibre `χ` to the fibre `ψ + χ` (`blochFibre_modulationOp_comp`,
`IsTwistedIntertwiningMap.apply_blochWave`).  The first order terms of the local operators of a
lattice gauge theory along a plane wave of momentum `p` at the trivial configuration are of this
kind, with `ψ` the plane wave.

## Main definitions

* `modulationOp ψ`: the multiplication of the fields on `ι × G` by the character `ψ`.

## Main statements

* `isIntertwiningMap_stencilOp`: stencils commute with the translations.
* `isTwistedIntertwiningMap_modulationOp`: the modulation by `ψ` shifts the quasi-momenta by `ψ`.
* `blochFibre_stencilOp`: the fibre of a stencil at `χ` is `Σ_p χ(v_p) A(p)`.
* `blochFibre_modulationOp_comp`: the modulation does not change the fibres.

## Implementation notes

The fields on the sites of `G` are the fields on `ι × G` with `ι` a one-point type, and the cell
of the chart is `ι × Unit`.  The translations act on `ι × G` through the second factor
(`AddAction.prodSnd`, installed locally as in `Core/TorusStencil.lean`).
-/

open AddAction

namespace Representation

attribute [local instance] AddAction.prodSnd

variable {k G P ι ι' V W : Type*} [AddCommGroup G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- **Stencils commute with the translations**: `(T f)(i', g + x) = Σ_p Σ_i A(p, i', i)
f(i, g + x + v_p)`. -/
theorem isIntertwiningMap_stencilOp [Fintype P] [Fintype ι] (v : P → G)
    (A : P → ι' → ι → V →ₗ[k] W) :
    (translation k V G (ι × G)).IsIntertwiningMap (translation k W G (ι' × G))
      (stencilOp v A) :=
  ⟨fun g f ↦ funext fun b ↦ by
    rw [translation_apply, stencilOp_apply, stencilOp_apply]
    simp only [translation_apply, AddAction.prodSnd_vadd, vadd_eq_add, add_assoc]⟩

variable (ι V) in
/-- **The modulation by a character** `ψ` of the fields on `ι × G`: `(M_ψ f)(i, x) = ψ(x) f(i, x)`.
It shifts the quasi-momenta by `ψ` (`isTwistedIntertwiningMap_modulationOp`). -/
def modulationOp (ψ : AddChar G k) : (ι × G → V) →ₗ[k] (ι × G → V) :=
  LinearMap.pi fun b ↦ ψ b.2 • LinearMap.proj b

@[simp]
theorem modulationOp_apply (ψ : AddChar G k) (f : ι × G → V) (b : ι × G) :
    modulationOp ι V ψ f b = ψ b.2 • f b :=
  rfl

/-- **The modulation by `ψ` shifts the quasi-momenta by `ψ`**:
`(M_ψ f)(i, g + x) = ψ(g) ψ(x) f(i, g + x)`. -/
theorem isTwistedIntertwiningMap_modulationOp (ψ : AddChar G k) :
    (translation k V G (ι × G)).IsTwistedIntertwiningMap (translation k V G (ι × G)) ψ
      (modulationOp ι V ψ) :=
  ⟨fun g f ↦ funext fun b ↦ by
    simp [AddAction.prodSnd_vadd, vadd_eq_add, AddChar.map_add_eq_mul, mul_smul]⟩

end CommSemiring

section CommRing

variable [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- **The fibre of a stencil is the stencil with the shifts replaced by phases**: in the chart of
`G` acting on itself (`FundamentalChart.self`), the Bloch fibre of `stencilOp v A` at `χ` is the
matrix `Σ_p χ(v_p) A(p, i', i)` on the cells `ι × Unit`.  For a plane wave `χ = e^{ip·}` it is the
symbol `Σ_p e^{ip·v_p} A(p)` of the stencil. -/
theorem blochFibre_stencilOp [Fintype P] [Fintype ι] (χ : AddChar G k) (v : P → G)
    (A : P → ι' → ι → V →ₗ[k] W) :
    blochFibre ((FundamentalChart.self G).prodSnd ι) ((FundamentalChart.self G).prodSnd ι') χ
        (stencilOp v A) =
      cellOperator fun b a ↦ ∑ p, χ (v p) • A p b.1 a.1 := by
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  have hw (i : ι) (x : G) :
      blochWave ((FundamentalChart.self G).prodSnd ι) χ w (i, x) = χ x • w (i, ()) :=
    blochWave_apply_equiv ((FundamentalChart.self G).prodSnd ι) χ w x (i, ())
  simp only [blochFibre_apply, blochRestrict_apply, FundamentalChart.prodSnd_equiv_apply,
    FundamentalChart.self_equiv_apply, stencilOp_apply, zero_add, hw, map_smul, cellOperator_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_comm

/-- **The modulation does not change the fibres**: `M_ψ` is the identity on the cell at the
origin, where `ψ = 1`, so the fibre of `M_ψ T` at `χ`, read from the fibre `χ` to the fibre
`ψ + χ`, is that of `T`. -/
theorem blochFibre_modulationOp_comp {D : Type*} {X : Type*} [AddAction G X]
    (c : FundamentalChart G D X) (χ ψ : AddChar G k) (T : (X → V) →ₗ[k] (ι' × G → W)) :
    blochFibre c ((FundamentalChart.self G).prodSnd ι') χ (modulationOp ι' W ψ ∘ₗ T) =
      blochFibre c ((FundamentalChart.self G).prodSnd ι') χ T :=
  LinearMap.ext fun w ↦ funext fun b ↦ by
    simp [blochFibre_apply, blochRestrict_apply, FundamentalChart.prodSnd_equiv_apply]

end CommRing

end Representation
