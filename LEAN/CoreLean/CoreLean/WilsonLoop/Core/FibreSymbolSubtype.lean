module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreSubtype

/-!
# Fibre symbols of the compressions to invariant subsets

Supplement `S-sec:symbols`, "Symbols", reads the symbols of the operators on the bonds of the
lattices.  The forms of the steps act on the functions on a subset of the bonds (the bonds which
are not central, `𝖻^*`), invariant under the translations, whose membership is read on the cell
(`AddAction.FundamentalChart.subtype`).  The operator on the subset is the compression
`a ↦ (T (ext a))|_{𝖻^*}` of an operator `T` on all the bonds, with the extension by zero `ext`
(`Function.ExtendByZero.linearMap`), written `LinearMap.piCompress`; its fibres are the
compressions of the fibres (`Representation.blochFibre_piCompress`), so its symbol is the
compression of the symbol of `T` (`HasFibreSymbol.piCompress`).  The compression is linear, so the
compressed symbol is continuous and periodic with the symbol of `T` (`s.comp`, and
`LinearMap.continuous_of_finiteDimensional` composed with the symbol).

The same lattice is sometimes indexed by two sizes which are equal only propositionally; the
charts then differ by an equivalence of the sets (`AddAction.FundamentalChart.map`), and the
symbols in the transported charts are those of the operators read back along the equivalence
(`hasFibreSymbol_map_iff`, `Representation.blochFibre_map`).

## Main statements

* `HasFibreSymbol.comp_extendByZero_subtype`, `HasFibreSymbol.funLeft_subtype_comp`: the symbols of
  an operator extended by zero from, or restricted to, an invariant subset.
* `HasFibreSymbol.piCompress`: the symbol of the compression is the compression of the symbol.
* `hasFibreSymbol_map_iff`: the symbols in charts transported along equivalences of the sets are
  the symbols of the operators read back along them.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction Function

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : ι → Type*} [∀ m, AddAction (Fin d → ZMod (K m)) (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
  {p : ∀ m, X m → Prop} {q : D → Prop} {hpq : ∀ m h e, p m ((c m).equiv (h, e)) ↔ q e}
  [∀ m, AddAction (Fin d → ZMod (K m)) (Subtype (p m))]
  {hvadd : ∀ m (g : Fin d → ZMod (K m)) (x : Subtype (p m)),
    ((g +ᵥ x : Subtype (p m)) : X m) = g +ᵥ (x : X m)}
  {p' : ∀ m, Y m → Prop} {q' : D' → Prop} {hpq' : ∀ m h e, p' m ((c' m).equiv (h, e)) ↔ q' e}
  [∀ m, AddAction (Fin d → ZMod (K m)) (Subtype (p' m))]
  {hvadd' : ∀ m (g : Fin d → ZMod (K m)) (y : Subtype (p' m)),
    ((g +ᵥ y : Subtype (p' m)) : Y m) = g +ᵥ (y : Y m)}

/-- **The symbol of an operator extended by zero from an invariant subset**
(`Representation.blochFibre_comp_extendByZero_subtype`): if `T` has the symbol `s` in the charts
`c`, `c'`, then `T ∘ ext` on the subsets `p` read on the cells by `q` has the symbol `s ∘ ext`, in
the chart of the subsets. -/
theorem HasFibreSymbol.comp_extendByZero_subtype {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s) :
    HasFibreSymbol l (fun m ↦ (c m).subtype (p m) q (hpq m) (hvadd m)) c'
      (fun m ↦ T m ∘ₗ ExtendByZero.linearMap ℂ V (Subtype.val : Subtype (p m) → X m))
      fun k ↦ s k ∘ₗ ExtendByZero.linearMap ℂ V (Subtype.val : Subtype q → D) :=
  h.mono fun m hm k ↦ by rw [blochFibre_comp_extendByZero_subtype, hm]

/-- **The symbol of an operator restricted to an invariant subset**
(`Representation.blochFibre_funLeft_subtype_comp`): if `T` has the symbol `s` in the charts `c`,
`c'`, then `T|_{p'}` on the subsets `p'` read on the cells by `q'` has the symbol `s|_{q'}`, in the
chart of the subsets. -/
theorem HasFibreSymbol.funLeft_subtype_comp {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s) :
    HasFibreSymbol l c (fun m ↦ (c' m).subtype (p' m) q' (hpq' m) (hvadd' m))
      (fun m ↦ LinearMap.funLeft ℂ W (Subtype.val : Subtype (p' m) → Y m) ∘ₗ T m)
      fun k ↦ LinearMap.funLeft ℂ W (Subtype.val : Subtype q' → D') ∘ₗ s k :=
  h.mono fun m hm k ↦ by rw [blochFibre_funLeft_subtype_comp, hm]

/-- **The symbol of a compression to invariant subsets is the compression of the symbol**
(`Representation.blochFibre_piCompress`): if `T` has the symbol `s` in the charts `c`, `c'`, the
compressions `a ↦ (T (ext a))|_{p'}` to the subsets `p`, `p'` read on the cells by `q`, `q'` have
the symbol `s(p)` compressed to the subsets `q`, `q'` of the cells, in the charts of the
subsets. -/
theorem HasFibreSymbol.piCompress {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s) :
    HasFibreSymbol l (fun m ↦ (c m).subtype (p m) q (hpq m) (hvadd m))
      (fun m ↦ (c' m).subtype (p' m) q' (hpq' m) (hvadd' m))
      (fun m ↦ LinearMap.piCompress ℂ V W (Subtype.val : Subtype (p m) → X m)
        (Subtype.val : Subtype (p' m) → Y m) (T m))
      fun k ↦ LinearMap.piCompress ℂ V W (Subtype.val : Subtype q → D)
        (Subtype.val : Subtype q' → D') (s k) :=
  h.comp_extendByZero_subtype.funLeft_subtype_comp

/-- **The symbols in charts transported along equivalences of the sets**
(`Representation.blochFibre_map`): along equivalences `e m : X m ≃ X' m`, `e' m : Y m ≃ Y' m`
which intertwine the actions, an operator `T` of the functions on `X'` has the symbol `s` in the
transported charts if and only if `f ↦ (T (f ∘ e⁻¹)) ∘ e'` has the symbol `s` in the charts `c`,
`c'`. -/
theorem hasFibreSymbol_map_iff {X' Y' : ι → Type*} [∀ m, AddAction (Fin d → ZMod (K m)) (X' m)]
    [∀ m, AddAction (Fin d → ZMod (K m)) (Y' m)] (e : ∀ m, X m ≃ X' m)
    (he : ∀ m (g : Fin d → ZMod (K m)) (x : X m), e m (g +ᵥ x) = g +ᵥ e m x)
    (e' : ∀ m, Y m ≃ Y' m)
    (he' : ∀ m (g : Fin d → ZMod (K m)) (y : Y m), e' m (g +ᵥ y) = g +ᵥ e' m y)
    {T : ∀ m, (X' m → V) →ₗ[ℂ] (Y' m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} :
    HasFibreSymbol l (fun m ↦ (c m).map (e m) (he m)) (fun m ↦ (c' m).map (e' m) (he' m)) T s ↔
      HasFibreSymbol l c c' (fun m ↦ LinearMap.funLeft ℂ W (e' m) ∘ₗ T m ∘ₗ
        LinearMap.funLeft ℂ V (e m).symm) s := by
  simp only [HasFibreSymbol, blochFibre_map]

end CoreLean.WilsonLoop
