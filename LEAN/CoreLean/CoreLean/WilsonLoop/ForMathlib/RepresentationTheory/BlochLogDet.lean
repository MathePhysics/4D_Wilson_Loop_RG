module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Det
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlock
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# The one-loop coefficient of a coset sum of `log det`

Let `ρ` be an orthogonal representation of a finite abelian group `H` (the translations of a
torus) on a finite-dimensional real inner product space `V` (the fields), and `ψ₀` a character
of `H` (the plane wave of a momentum `p`).  For a curve `A(t)` of operators of `V` (the operators
of a level at the background `U(tB)`), the coset sum `Σ_𝒪 log det A(t)_𝒪` over a set of real
Bloch blocks `X_𝒪` (`Representation.blochBlockMap`; the cosets `𝒪 ≠ ℤp` in the source) has the
second derivative

`Σ_𝒪 [tr(a_𝒪⁻¹ A''_𝒪) - tr(a_𝒪⁻¹ A'_𝒪 a_𝒪⁻¹ A'_𝒪)]`,   `a = A(t)`,

wherever the blocks `a_𝒪` are invertible: the second-order coefficient of Supplement
`S-sec:symbols` ("On the coset `𝒪 ≠ ℤp` the second-order coefficient in `t` of each quantity of
this section, restricted to `X_𝒪`, is …"), a vertex term and a bubble term on each coset.

## Main definitions

* `Representation.blochBlockMapL ρ ψ₀ j`: the block `X ↦ X_𝒪` of the operators on the real Bloch
  block of `j = {𝒪, -𝒪}`, as a continuous linear map of the operators.

## Main statements

* `Representation.eventually_hasDerivAt_sum_log_det_blochBlockMap`: the first derivative of the
  coset sum, `Σ_𝒪 tr(A_𝒪⁻¹ A'_𝒪)`, near a point where the blocks are invertible.
* `Representation.hasDerivAt_deriv_sum_log_det_blochBlockMap`: **the second derivative of the
  coset sum** is `Σ_𝒪 [tr(a_𝒪⁻¹ A''_𝒪) - tr(a_𝒪⁻¹ A'_𝒪 a_𝒪⁻¹ A'_𝒪)]`.

## Implementation notes

* The blocks are compressions (`Representation.blochBlockMap`), so that they are defined, and
  linear, for every operator; for the operators which commute with the translations `T_p` they
  are the restrictions (`Representation.IsKerIntertwining.blochBlockMap_eq_restrict`), and the
  coset sums are those of the source.  The statements are about any finite set of blocks; the
  source's coset sums are over `AddChar.nonzeroBlochPairs ψ₀`.
* The operators are continuous linear maps, and the statements are the specialisations of the
  calculus of finite sums of `log det` (`hasDerivAt_deriv_sum_log_det_comp`) to the blocks.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"), `S-prop:top-level`
  (e), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Topology Finset ContinuousLinearMap

noncomputable section

namespace Representation

variable {H V : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (ρ : Representation ℝ (Multiplicative H) V) (ψ₀ : AddChar H ℂ)

/-- **The block of an operator on the real Bloch block of `j`**, as a continuous linear map of
the operators: `X ↦ X_𝒪`, the compression `Representation.blochBlockMap` (the restriction, for the
operators which commute with `T_p`). -/
def blochBlockMapL (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (V →L[ℝ] V) →L[ℝ] (ρ.blochBlock ψ₀ j →L[ℝ] ρ.blochBlock ψ₀ j) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap (blochBlockMap ρ ρ ψ₀ (X : V →ₗ[ℝ] V) j)
      map_add' := fun X Y ↦ by
        ext1 v
        simp [toLinearMap_add, blochBlockMap_add]
      map_smul' := fun c X ↦ by
        ext1 v
        simp [toLinearMap_smul] }

@[simp]
theorem toLinearMap_blochBlockMapL_apply (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))
    (X : V →L[ℝ] V) :
    ((ρ.blochBlockMapL ψ₀ j X : ρ.blochBlock ψ₀ j →L[ℝ] ρ.blochBlock ψ₀ j) :
      ρ.blochBlock ψ₀ j →ₗ[ℝ] ρ.blochBlock ψ₀ j) = blochBlockMap ρ ρ ψ₀ (X : V →ₗ[ℝ] V) j :=
  rfl

variable {ρ ψ₀} {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
  {A A' : ℝ → V →L[ℝ] V} {t : ℝ}

/-- **The first derivative of a coset sum of `log det`**: if `A` has the derivative `A'(u)` at
every `u` near `t`, and the blocks of `A(t)` in `s` are invertible, then near `t` the coset sum
`Σ_{𝒪 ∈ s} log det A(u)_𝒪` has the derivative `Σ_{𝒪 ∈ s} tr(A(u)_𝒪⁻¹ A'(u)_𝒪)`
(`eventually_hasDerivAt_sum_log_det_comp`). -/
theorem eventually_hasDerivAt_sum_log_det_blochBlockMap (hA : ∀ᶠ u in 𝓝 t, HasDerivAt A (A' u) u)
    (hu : ∀ j ∈ s, IsUnit (ρ.blochBlockMapL ψ₀ j (A t))) :
    ∀ᶠ u in 𝓝 t, HasDerivAt
      (fun u ↦ ∑ j ∈ s, Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A u : V →ₗ[ℝ] V) j)))
      (∑ j ∈ s, LinearMap.trace ℝ (ρ.blochBlock ψ₀ j)
        ((Ring.inverse (ρ.blochBlockMapL ψ₀ j (A u)) * ρ.blochBlockMapL ψ₀ j (A' u) :
          ρ.blochBlock ψ₀ j →L[ℝ] ρ.blochBlock ψ₀ j) : ρ.blochBlock ψ₀ j →ₗ[ℝ] ρ.blochBlock ψ₀ j))
      u :=
  eventually_hasDerivAt_sum_log_det_comp (Φ := ρ.blochBlockMapL ψ₀) hA hu

/-- **The second derivative of a coset sum of `log det`** (Supplement `S-sec:symbols`, "the
second-order coefficient in `t` of each quantity of this section, restricted to `X_𝒪`";
`S-prop:top-level` (e)): if `A` has the derivative `A'` near `t`, `A'` has the derivative `A''`
at `t`, and the blocks of `a = A(t)` in `s` are invertible, then the coset sum
`Σ_{𝒪 ∈ s} log det A_𝒪` has the second derivative
`Σ_{𝒪 ∈ s} [tr(a_𝒪⁻¹ A''_𝒪) - tr(a_𝒪⁻¹ A'_𝒪 a_𝒪⁻¹ A'_𝒪)]` at `t`
(`hasDerivAt_deriv_sum_log_det_comp`).  For `A(t) = a + t v¹ + t² v²` at `t = 0` it is
`Σ_𝒪 [2 tr(a_𝒪⁻¹ v²_𝒪) - tr(a_𝒪⁻¹ v¹_𝒪 a_𝒪⁻¹ v¹_𝒪)]`. -/
theorem hasDerivAt_deriv_sum_log_det_blochBlockMap {A'' : V →L[ℝ] V}
    (hA : ∀ᶠ u in 𝓝 t, HasDerivAt A (A' u) u) (hA' : HasDerivAt A' A'' t)
    (hu : ∀ j ∈ s, IsUnit (ρ.blochBlockMapL ψ₀ j (A t))) :
    HasDerivAt
      (deriv fun u ↦ ∑ j ∈ s, Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A u : V →ₗ[ℝ] V) j)))
      (∑ j ∈ s, (LinearMap.trace ℝ (ρ.blochBlock ψ₀ j)
          ((Ring.inverse (ρ.blochBlockMapL ψ₀ j (A t)) * ρ.blochBlockMapL ψ₀ j A'' :
            ρ.blochBlock ψ₀ j →L[ℝ] ρ.blochBlock ψ₀ j) :
              ρ.blochBlock ψ₀ j →ₗ[ℝ] ρ.blochBlock ψ₀ j) -
        LinearMap.trace ℝ (ρ.blochBlock ψ₀ j)
          ((Ring.inverse (ρ.blochBlockMapL ψ₀ j (A t)) * ρ.blochBlockMapL ψ₀ j (A' t) *
              Ring.inverse (ρ.blochBlockMapL ψ₀ j (A t)) * ρ.blochBlockMapL ψ₀ j (A' t) :
            ρ.blochBlock ψ₀ j →L[ℝ] ρ.blochBlock ψ₀ j) :
              ρ.blochBlock ψ₀ j →ₗ[ℝ] ρ.blochBlock ψ₀ j))) t :=
  hasDerivAt_deriv_sum_log_det_comp (Φ := ρ.blochBlockMapL ψ₀) hA hA' hu

end Representation
