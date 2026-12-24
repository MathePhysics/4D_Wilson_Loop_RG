module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

@[expose] public section

/-!
# The Bloch components of an operator, and the trace of a product

Let `H` act on finite sets `X`, `Y` with fundamental charts `c`, `c'` (cells `D`, `D'`), and let
`T : (X → V) → (Y → W)` be any linear map.  Its **Bloch component** from a character `χ` to a
character `χ'` is the operator on the functions on the cells by which `Q_{χ'} T` acts on the Bloch
waves of `χ`: `Q_{χ'} T (blochWave χ v) = blochWave χ' (T_{χ'χ} v)`
(`Representation.blochComponent`, `Representation.isotypicProj_apply_blochWave`).  For `χ' = χ`
it is the Bloch fibre of `Q_χ T` (`Representation.blochComponent_eq_blochFibre`), the fibre of `T`
when `T` commutes with the translations, and then the components with `χ' ≠ χ` vanish
(`Representation.IsIntertwiningMap.blochComponent_self`,
`Representation.IsIntertwiningMap.blochComponent_of_ne`).  An operator which commutes only with
the translations `T_p = ker ψ₀` (the derivative of an operator along a plane wave of momentum `p`)
has components only between characters of the same coset of `ℤψ₀`
(`Representation.IsKerIntertwining.blochComponent_of_ne`).

The components of a composite through `Q_{χ'}` compose
(`Representation.blochComponent_comp_isotypicProj_comp`), and the trace of a product on the
isotypic component of `χ` is a sum over the intermediate characters of traces of products of
components (`Representation.trace_isotypicProj_comp_isotypicProj_comp`,
`Representation.trace_isotypicProj_comp_comp`):
`tr(Q_χ T₂ T₁) = Σ_{χ'} tr(T₂,_{χχ'} T₁,_{χ'χ})`.  For operators commuting with `T_p`, the
coset rule restricts the sum to the characters `χ'` of the coset `χ + ℤψ₀`.

Supplement `S-sec:symbols`, "Symbols", uses a finer rule: along a plane wave of momentum `p`, the
first derivative `v¹` of an operator shifts the quasi-momentum by `±p` only (`χ' ∈ {χ ± ψ₀}`), so
that the second-order coefficient of `log det` has the integrand
`tr(a(p')⁻¹v²) - tr(a(p')⁻¹v¹a(p' ± p)⁻¹v¹)`.  Only the coset rule is proved here
(`Representation.IsKerIntertwining.blochComponent_of_ne`); the `±p` selection rule is open.

## Main definitions

* `Representation.blochComponent c c' χ χ' T`: the component of `T` from `χ` to `χ'`, the
  Bloch fibre of `Q_{χ'} T`.

## Main statements

* `Representation.isotypicProj_apply_blochWave`:
  `Q_{χ'} T (blochWave χ v) = blochWave χ' (T_{χ'χ} v)`.
* `Representation.IsIntertwiningMap.blochComponent_self`,
  `Representation.IsIntertwiningMap.blochComponent_of_ne`,
  `Representation.IsKerIntertwining.blochComponent_of_ne`.
* `Representation.blochComponent_comp_isotypicProj_comp`: `(T₂ Q_{χ'} T₁)_{χ''χ} =
  T₂,_{χ''χ'} T₁,_{χ'χ}`.
* `Representation.trace_isotypicProj_comp_isotypicProj_comp`,
  `Representation.trace_isotypicProj_comp_comp`: the cyclic trace identity.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols").
-/

open AddAction Module

namespace Representation

section Field

variable {k H D D' D'' X Y Z V W U : Type*} [Field k] [AddCommGroup H] [Fintype H]
  [AddAction H X] [AddAction H Y] [AddAction H Z] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup U] [Module k U] (c : FundamentalChart H D X)
  (c' : FundamentalChart H D' Y) (c'' : FundamentalChart H D'' Z) (χ χ' χ'' : AddChar H k)

/-- **The Bloch component of an operator from `χ` to `χ'`**: `v ↦ Q_{χ'} T (blochWave χ v)` read
on the cell, the operator on the functions on the cells by which `Q_{χ'} T` acts on the Bloch
waves of `χ` (`isotypicProj_apply_blochWave`); the `(χ', χ)` entry of `T` in the decomposition into
the isotypic components (Supplement `S-sec:symbols`, "Symbols"). -/
noncomputable def blochComponent (T : (X → V) →ₗ[k] (Y → W)) : (D → V) →ₗ[k] (D' → W) :=
  blochFibre c c' χ ((translation k W H Y).isotypicProj χ' ∘ₗ T)

theorem blochComponent_apply (T : (X → V) →ₗ[k] (Y → W)) (v : D → V) :
    blochComponent c c' χ χ' T v =
      blochRestrict k c' ((translation k W H Y).isotypicProj χ' (T (blochWave c χ v))) :=
  rfl

/-- **The component from `χ` to `χ'` is the fibre of `Q_{χ'} T`.** -/
theorem blochComponent_eq_blochFibre (T : (X → V) →ₗ[k] (Y → W)) :
    blochComponent c c' χ χ' T = blochFibre c c' χ ((translation k W H Y).isotypicProj χ' ∘ₗ T) :=
  rfl

/-- **`Q_{χ'} T` maps the Bloch waves of `χ` to those of `χ'` through the component**:
`Q_{χ'} T (blochWave χ v) = blochWave χ' (T_{χ'χ} v)`. -/
theorem isotypicProj_apply_blochWave (T : (X → V) →ₗ[k] (Y → W)) (v : D → V) :
    (translation k W H Y).isotypicProj χ' (T (blochWave c χ v)) =
      blochWave c' χ' (blochComponent c c' χ χ' T v) :=
  (blochWave_blochRestrict c' χ' (isotypicProj_mem_isotypic _ χ' _)).symm

/-- **The components of a composite through `Q_{χ'}` compose**:
`(T₂ Q_{χ'} T₁)_{χ''χ} = T₂,_{χ''χ'} T₁,_{χ'χ}`. -/
theorem blochComponent_comp_isotypicProj_comp (T₁ : (X → V) →ₗ[k] (Y → W))
    (T₂ : (Y → W) →ₗ[k] (Z → U)) :
    blochComponent c c'' χ χ'' (T₂ ∘ₗ (translation k W H Y).isotypicProj χ' ∘ₗ T₁) =
      blochComponent c' c'' χ' χ'' T₂ ∘ₗ blochComponent c c' χ χ' T₁ :=
  LinearMap.ext fun v ↦ by
    rw [blochComponent_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      isotypicProj_apply_blochWave c c' χ χ' T₁ v]
    rfl

/-- **The trace of `Q_χ T₂ Q_{χ'} T₁` is the trace of the product of the components**
`T₂,_{χχ'} T₁,_{χ'χ}` on the functions on the cell of `X`. -/
theorem trace_isotypicProj_comp_isotypicProj_comp [Finite X] [FiniteDimensional k V]
    (T₁ : (X → V) →ₗ[k] (Y → W)) (T₂ : (Y → W) →ₗ[k] (X → V)) :
    LinearMap.trace k (X → V) ((translation k V H X).isotypicProj χ ∘ₗ T₂ ∘ₗ
        (translation k W H Y).isotypicProj χ' ∘ₗ T₁) =
      LinearMap.trace k (D → V)
        (blochComponent c' c χ' χ T₂ ∘ₗ blochComponent c c' χ χ' T₁) := by
  rw [trace_isotypicProj_comp_eq_trace_blochFibre c, ← blochComponent_eq_blochFibre,
    blochComponent_comp_isotypicProj_comp]

variable [NeZero (Fintype.card H : k)]

variable {c c' χ χ'} in
/-- **The diagonal component of an operator commuting with the translations is its fibre.** -/
theorem IsIntertwiningMap.blochComponent_self {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T) :
    blochComponent c c' χ χ T = blochFibre c c' χ T :=
  hT.blochFibre_isotypicProj_comp c χ

variable {c c' χ χ'} in
/-- **An operator commuting with the translations has no components between distinct
characters.** -/
theorem IsIntertwiningMap.blochComponent_of_ne {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T) (hχ : χ ≠ χ') :
    blochComponent c c' χ χ' T = 0 :=
  LinearMap.ext fun v ↦ by
    rw [blochComponent_apply, isotypicProj_apply_of_mem_of_ne hχ
      (mapsTo_isotypic hT χ (blochWave_mem_isotypic c χ v)), map_zero, LinearMap.zero_apply]

end Field

section Complex

variable {H D D' X Y V W : Type*} [AddCommGroup H] [Fintype H] [AddAction H X] [AddAction H Y]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (c : FundamentalChart H D X)
  (c' : FundamentalChart H D' Y) (χ : AddChar H ℂ)

/-- **The cyclic trace identity**: `tr(Q_χ T₂ T₁) = Σ_{χ'} tr(T₂,_{χχ'} T₁,_{χ'χ})`, the trace of
`T₂ T₁` on the isotypic component of `χ` as a sum over the intermediate characters `χ'` of the
traces of the products of the Bloch components (`Σ_{χ'} Q_{χ'} = 1`). -/
theorem trace_isotypicProj_comp_comp [Finite X] [FiniteDimensional ℂ V]
    (T₁ : (X → V) →ₗ[ℂ] (Y → W)) (T₂ : (Y → W) →ₗ[ℂ] (X → V)) :
    LinearMap.trace ℂ (X → V) ((translation ℂ V H X).isotypicProj χ ∘ₗ T₂ ∘ₗ T₁) =
      ∑ χ' : AddChar H ℂ, LinearMap.trace ℂ (D → V)
        (blochComponent c' c χ' χ T₂ ∘ₗ blochComponent c c' χ χ' T₁) := by
  have h : (translation ℂ V H X).isotypicProj χ ∘ₗ T₂ ∘ₗ T₁ = ∑ χ' : AddChar H ℂ,
      (translation ℂ V H X).isotypicProj χ ∘ₗ T₂ ∘ₗ (translation ℂ W H Y).isotypicProj χ' ∘ₗ T₁ :=
    LinearMap.ext fun x ↦ by
      rw [LinearMap.sum_apply]
      simp only [LinearMap.comp_apply]
      rw [← map_sum, ← map_sum, ← LinearMap.sum_apply,
        (translation ℂ W H Y).completeOrthogonalIdempotents_isotypicProj.complete,
        one_apply_eq_self]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun χ' _ ↦ trace_isotypicProj_comp_isotypicProj_comp c c' χ χ' T₁ T₂

variable {c c' χ} in
/-- **An operator commuting with the translations `T_p = ker ψ₀` has components only within the
cosets of `ℤψ₀`**: `T_{χ'χ} = 0` when `χ'` and `χ` lie in distinct cosets (the coset rule,
Supplement `S-sec:symbols`, "Cosets").  The derivative of an operator along a plane wave of
momentum `p` commutes with `T_p`, so it joins only characters of the same coset.  The finer rule
of the source, that a first derivative shifts the quasi-momentum by `±p` only (`χ' ∈ {χ ± ψ₀}`),
is not proved here. -/
theorem IsKerIntertwining.blochComponent_of_ne {ψ₀ : AddChar H ℂ} {T : (X → V) →ₗ[ℂ] (Y → W)}
    (hT : (translation ℂ V H X).IsKerIntertwining (translation ℂ W H Y) ψ₀ T) {χ' : AddChar H ℂ}
    (hχ : (χ : AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀) ≠ χ') :
    blochComponent c c' χ χ' T = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  -- the Bloch wave lies in the Bloch block of the coset of `χ`, which `T` preserves
  have hT' : T (blochWave c χ v) =
      (translation ℂ W H Y).blochProj ψ₀ χ (T (blochWave c χ v)) := by
    conv_lhs => rw [← blochProj_apply_of_mem_isotypic (ψ₀ := ψ₀) (blochWave_mem_isotypic c χ v)]
    exact LinearMap.congr_fun (blochProj_intertwining ψ₀ hT _) _
  rw [blochComponent_apply, hT', ← LinearMap.comp_apply (isotypicProj _ χ'),
    isotypicProj_comp_blochProj_of_ne _ (Ne.symm hχ), LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

end Complex

end Representation
