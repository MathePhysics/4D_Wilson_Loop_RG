module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import CoreLean.WilsonLoop.Core.TorusSymbol

/-!
# Linear symbols evaluated at symbols

Supplement `S-sec:symbols` ("Symbols"): the symbols of the vertices of an operator at a field
with a symbol are its symbols evaluated at the symbol of the field.  If the values `L_a(q', q) u`
of linear maps on a finite-dimensional space `P` have the symbols `g(p', p) u` for every `u`
(`IsTorusSymbolOn`), and every coordinate `ℓ(f_a(q', q))` of a family of vectors of `P` has the
symbol `ℓ(φ(p', p))`, then `L_a(q', q) f_a(q', q)` has the symbol `g(p', p) φ(p', p)`: both are
sums over a basis of `P` of coordinates times values (`Basis.sum_repr`).  Reading `P` through its
coordinates needs no topology on `P`.

## Main statements

* `IsTorusSymbolOn.linearMap_apply`: a linear symbol evaluated at a symbol.
* `IsTorusSymbolOn.linearMap_apply₂`: a bilinear symbol evaluated at two symbols.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

namespace IsTorusSymbolOn

variable {ι : Type*} {α : Type*} {l : Filter α} {K : α → ℕ}
  {R : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
  {L' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop}
  {P M : Type*} [AddCommGroup P] [Module ℂ P] [Module.Finite ℂ P] [AddCommGroup M] [Module ℂ M]
  [TopologicalSpace M] [IsModuleTopology ℂ M]

/-- **A linear symbol evaluated at a symbol is a symbol**: if the values `L_a(q', q) u` of linear
maps have the symbols `g(p', p) u` for every `u` of a finite-dimensional space, and the
coordinates `ℓ(f_a(q', q))` of a family have the symbols `ℓ(φ(p', p))`, then `L_a(q', q) f_a(q', q)`
has the symbol `g(p', p) φ(p', p)`: both are sums over a basis of products of coordinates and
values (`Basis.sum_repr`). -/
theorem linearMap_apply {L : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → P →ₗ[ℂ] M}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → P →ₗ[ℂ] M}
    (hL : ∀ u, IsTorusSymbolOn l K R L' (fun a q' q ↦ L a q' q u) fun p' p ↦ g p' p u)
    {f : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → P}
    {φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → P}
    (hf : ∀ ℓ : Module.Dual ℂ P, IsTorusSymbolOn l K R L' (fun a q' q ↦ ℓ (f a q' q))
      fun p' p ↦ ℓ (φ p' p)) :
    IsTorusSymbolOn l K R L' (fun a q' q ↦ L a q' q (f a q' q)) fun p' p ↦ g p' p (φ p' p) := by
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd ℂ M
  let b := Module.finBasis ℂ P
  have hsum (T : P →ₗ[ℂ] M) (u : P) : T u = ∑ i, b.coord i u • T (b i) := by
    simp only [Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul]
  refine (IsTorusSymbolOn.sum Finset.univ fun i _ ↦
    (hf (b.coord i)).map₂ (hL (b i)) (φ := fun (c : ℂ) (m : M) ↦ c • m) continuous_smul).congr
    (fun a q' q ↦ (hsum _ _).symm) fun p' p ↦ (hsum _ _).symm

/-- **A bilinear symbol evaluated at two symbols is a symbol** (`linearMap_apply` in each
variable). -/
theorem linearMap_apply₂ {L : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → P →ₗ[ℂ] P →ₗ[ℂ] M}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → P →ₗ[ℂ] P →ₗ[ℂ] M}
    (hL : ∀ u u', IsTorusSymbolOn l K R L' (fun a q' q ↦ L a q' q u u') fun p' p ↦ g p' p u u')
    {f f' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → P}
    {φ φ' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → P}
    (hf : ∀ ℓ : Module.Dual ℂ P, IsTorusSymbolOn l K R L' (fun a q' q ↦ ℓ (f a q' q))
      fun p' p ↦ ℓ (φ p' p))
    (hf' : ∀ ℓ : Module.Dual ℂ P, IsTorusSymbolOn l K R L' (fun a q' q ↦ ℓ (f' a q' q))
      fun p' p ↦ ℓ (φ' p' p)) :
    IsTorusSymbolOn l K R L' (fun a q' q ↦ L a q' q (f a q' q) (f' a q' q))
      fun p' p ↦ g p' p (φ p' p) (φ' p' p) :=
  linearMap_apply (L := fun a q' q ↦ (L a q' q).flip (f' a q' q))
    (g := fun p' p ↦ (g p' p).flip (φ' p' p)) (fun u ↦ linearMap_apply (hL u) hf') hf

end IsTorusSymbolOn

end CoreLean.WilsonLoop
