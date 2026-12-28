module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.FundamentalChartSubtype

/-!
# The Bloch fibres of the compressions to invariant subsets

Let `c : H × D ≃ X` be a fundamental chart of an action and `{x | p x}` an invariant subset whose
membership is read on the cell, `p (c (h, d)) ↔ q d`, with its chart `H × {d | q d}`
(`AddAction.FundamentalChart.subtype`).  The compression of an operator `T` of the functions on
`X` to the functions on the subsets, `f ↦ (T (ext f))|_{p}` with the extension by zero `ext`
(`LinearMap.piCompress`), has at every character the compression of the fibre of `T` to the
functions on the subsets of the cells (`Representation.blochFibre_piCompress`): the Bloch waves of
the subset are the Bloch waves of their extensions by zero to the cells
(`Representation.extendByZero_blochWave_subtype`,
`Representation.blochFibre_comp_extendByZero_subtype`), and the restriction to the cell of the
subset reads the restriction to the cell (`Representation.blochFibre_funLeft_subtype_comp`).

Along an equivalence `e : X ≃ X'` intertwining the actions, with the chart `c.map e` of `X'`, the
Bloch waves are those of `c` read along `e⁻¹` and the restriction to the cell reads along `e`, so
the fibre of an operator `T` of the functions on `X'` is the fibre in `c` of `T` read back along
the equivalences (`Representation.blochFibre_map`), as for two lattices of equal sizes.

For the fields of a lattice this reads the symbols of the operators on a subset of the bonds,
such as the bonds which are not central, on the symbols of the operators on all the bonds.

## Main statements

* `Representation.extendByZero_blochWave_subtype`: the extension by zero of a Bloch wave of the
  subset is the Bloch wave of the extension by zero.
* `Representation.blochFibre_comp_extendByZero_subtype`,
  `Representation.blochFibre_funLeft_subtype_comp`: the fibres of an operator extended by zero
  from, or restricted to, an invariant subset.
* `Representation.blochFibre_piCompress`: the fibre of a compression is the compression of the
  fibre.
* `Representation.blochFibre_map`: the fibre in charts transported along equivalences of the sets
  (`AddAction.FundamentalChart.map`) is the fibre of the operator read back along them.

## Implementation notes

Goes with the Bloch fibres of `BlochFibre.lean` (the fundamental charts
`AddAction.FundamentalChart` of a free action and the Bloch waves); with them, a Mathlib
candidate for a new file in `Mathlib/RepresentationTheory/`.
The compressions `LinearMap.piCompress` are in `LinearAlgebra/PiCompress.lean`.
-/

@[expose] public section

open AddAction Function

namespace Representation

variable {k H D D' X Y V W : Type*} [CommRing k] [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {c : FundamentalChart H D X} {c' : FundamentalChart H D' Y}
  {p : X → Prop} {q : D → Prop} {hpq : ∀ h d, p (c.equiv (h, d)) ↔ q d}
  [AddAction H (Subtype p)]
  {hvadd : ∀ (g : H) (x : Subtype p), ((g +ᵥ x : Subtype p) : X) = g +ᵥ (x : X)}
  {p' : Y → Prop} {q' : D' → Prop} {hpq' : ∀ h d, p' (c'.equiv (h, d)) ↔ q' d}
  [AddAction H (Subtype p')]
  {hvadd' : ∀ (g : H) (y : Subtype p'), ((g +ᵥ y : Subtype p') : Y) = g +ᵥ (y : Y)}

/-- **The extension by zero of a Bloch wave of an invariant subset is the Bloch wave of the
extension by zero**: at `c (h, d)`, both are `χ(h) v(d)` if `q d` and `0` otherwise. -/
theorem extendByZero_blochWave_subtype (χ : AddChar H k) (v : Subtype q → V) :
    ExtendByZero.linearMap k V (Subtype.val : Subtype p → X)
        (blochWave (c.subtype p q hpq hvadd) χ v) =
      blochWave c χ (ExtendByZero.linearMap k V (Subtype.val : Subtype q → D) v) := by
  funext x
  obtain ⟨⟨h, d⟩, rfl⟩ := c.equiv.surjective x
  simp only [ExtendByZero.linearMap_apply, blochWave_apply_equiv]
  by_cases hd : q d
  · have hx : c.equiv (h, d) = (((c.subtype p q hpq hvadd).equiv (h, ⟨d, hd⟩) : Subtype p) : X) :=
      rfl
    rw [hx, Subtype.val_injective.extend_apply, blochWave_apply_equiv]
    exact congrArg _ (Subtype.val_injective.extend_apply v 0 ⟨d, hd⟩).symm
  · rw [extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hd ((hpq h d).1 (hy ▸ y.2)),
      extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hd (hy ▸ y.2), Pi.zero_apply, Pi.zero_apply, smul_zero]

/-- **The fibre of an operator extended by zero from an invariant subset**: the fibre of
`T ∘ ext` in the chart of the subset is the fibre of `T` extended by zero from the subset of the
cell (`extendByZero_blochWave_subtype`). -/
theorem blochFibre_comp_extendByZero_subtype (χ : AddChar H k) (T : (X → V) →ₗ[k] (Y → W)) :
    blochFibre (c.subtype p q hpq hvadd) c' χ
        (T ∘ₗ ExtendByZero.linearMap k V (Subtype.val : Subtype p → X)) =
      blochFibre c c' χ T ∘ₗ ExtendByZero.linearMap k V (Subtype.val : Subtype q → D) :=
  LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, blochFibre_apply, extendByZero_blochWave_subtype]

/-- **The fibre of an operator restricted to an invariant subset**: the fibre of `T|_{p'}` in the
chart of the subset is the fibre of `T` restricted to the subset of the cell. -/
theorem blochFibre_funLeft_subtype_comp (χ : AddChar H k) (T : (X → V) →ₗ[k] (Y → W)) :
    blochFibre c (c'.subtype p' q' hpq' hvadd') χ
        (LinearMap.funLeft k W (Subtype.val : Subtype p' → Y) ∘ₗ T) =
      LinearMap.funLeft k W (Subtype.val : Subtype q' → D') ∘ₗ blochFibre c c' χ T :=
  rfl

/-- **The fibre of the compression of an operator to invariant subsets is the compression of its
fibre** to the subsets of the cells: `(T|_{p, p'})^(χ) = (T̂(χ))|_{q, q'}`
(`blochFibre_comp_extendByZero_subtype`, `blochFibre_funLeft_subtype_comp`). -/
theorem blochFibre_piCompress (χ : AddChar H k) (T : (X → V) →ₗ[k] (Y → W)) :
    blochFibre (c.subtype p q hpq hvadd) (c'.subtype p' q' hpq' hvadd') χ
        (LinearMap.piCompress k V W (Subtype.val : Subtype p → X)
          (Subtype.val : Subtype p' → Y) T) =
      LinearMap.piCompress k V W (Subtype.val : Subtype q → D) (Subtype.val : Subtype q' → D')
        (blochFibre c c' χ T) := by
  rw [LinearMap.piCompress_apply, blochFibre_funLeft_subtype_comp,
    blochFibre_comp_extendByZero_subtype]
  rfl

section map

variable {X' Y' : Type*} [AddAction H X'] [AddAction H Y']

/-- **The Bloch waves in a chart transported along an equivalence** are the Bloch waves of the
chart read along the inverse equivalence. -/
theorem blochWave_map (e : X ≃ X') (he : ∀ (g : H) (x : X), e (g +ᵥ x) = g +ᵥ e x)
    (χ : AddChar H k) (v : D → V) :
    blochWave (c.map e he) χ v = LinearMap.funLeft k V e.symm (blochWave c χ v) :=
  rfl

/-- **The restriction to the cell of a chart transported along an equivalence** is the restriction
to the cell of the chart, of the function read along the equivalence. -/
theorem blochRestrict_map (e : Y ≃ Y') (he : ∀ (g : H) (y : Y), e (g +ᵥ y) = g +ᵥ e y) :
    blochRestrict k (c'.map e he) =
      blochRestrict k c' ∘ₗ (LinearMap.funLeft k W e : (Y' → W) →ₗ[k] (Y → W)) :=
  rfl

/-- **The fibre in charts transported along equivalences** `e : X ≃ X'`, `e' : Y ≃ Y'`, which
intertwine the actions, of an operator `T` of the functions on `X'` is the fibre in the charts of
the operator `f ↦ (T (f ∘ e⁻¹)) ∘ e'` read back along them (`blochWave_map`,
`blochRestrict_map`). -/
theorem blochFibre_map (e : X ≃ X') (he : ∀ (g : H) (x : X), e (g +ᵥ x) = g +ᵥ e x)
    (e' : Y ≃ Y') (he' : ∀ (g : H) (y : Y), e' (g +ᵥ y) = g +ᵥ e' y) (χ : AddChar H k)
    (T : (X' → V) →ₗ[k] (Y' → W)) :
    blochFibre (c.map e he) (c'.map e' he') χ T =
      blochFibre c c' χ (LinearMap.funLeft k W e' ∘ₗ T ∘ₗ LinearMap.funLeft k V e.symm) :=
  LinearMap.ext fun v ↦ by
    rw [blochFibre_apply, blochFibre_apply, blochWave_map, blochRestrict_map]
    rfl

end map

end Representation
