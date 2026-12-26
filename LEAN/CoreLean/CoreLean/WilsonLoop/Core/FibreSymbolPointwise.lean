module

public import CoreLean.WilsonLoop.Core.FibreSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibrePointwise

/-!
# Fibre symbols of eventually equal families and of pointwise maps

A fibre symbol of a family of operators on tori (`HasFibreSymbol`) sees the family only eventually
along the filter (`HasFibreSymbol.congr`), and a map of the functions given pointwise by a linear
map, `LinearMap.compLeft`, has the constant symbol of the same pointwise map of the cell
(`HasFibreSymbol.compLeft`, from `Representation.blochFibre_compLeft`).

## Main statements

* `HasFibreSymbol.congr`: symbols of eventually equal families.
* `HasFibreSymbol.compLeft`: the symbol of a pointwise map.

## Implementation notes

These belong in `Core/FibreSymbol.lean`; they are kept in this small file to spare the rebuild of
the many modules that import it, until a batch rebuilds it anyway.

## References

Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop

section HasFibreSymbol

open Representation AddAction

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : ι → Type*} [∀ m, AddAction (Fin d → ZMod (K m)) (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}

/-- **Symbols only see the family eventually**: a family eventually equal to one with the fibre
symbol `s` has the fibre symbol `s`.  The families are dependent functions of `m`, so the
hypothesis is `∀ᶠ m in l, T m = T' m` rather than `T =ᶠ[l] T'`. -/
theorem HasFibreSymbol.congr {T T' : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hT : ∀ᶠ m in l, T m = T' m) : HasFibreSymbol l c c' T' s := by
  filter_upwards [h, hT] with m hm hTm q
  rw [← hTm, hm]

variable (l c) in
/-- **A pointwise map has the constant symbol of the same pointwise map of the cell**
(`Representation.blochFibre_compLeft`). -/
theorem HasFibreSymbol.compLeft (g : V →ₗ[ℂ] W) :
    HasFibreSymbol l c c (fun m ↦ LinearMap.compLeft g (X m)) fun _ ↦ LinearMap.compLeft g D :=
  .of_forall fun _ _ ↦ blochFibre_compLeft _ _ _

end HasFibreSymbol

end CoreLean.WilsonLoop
