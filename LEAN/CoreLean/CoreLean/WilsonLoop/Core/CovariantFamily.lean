module

public import CoreLean.WilsonLoop.Core.TorusSymbolComap
public import CoreLean.WilsonLoop.Core.VertexCalculus

/-!
# Covariant families: the data of the calculus of the symbols outside the vertices

Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols` ("Symbols",
`S-eq:vertex-symbols`): the families `z ↦ A(z)` of the bare functional and of a step are built by
composition, inversion, transposition and the addition of constants, and the symbols of their
vertices follow along.  Each rule asks of its factors, besides the symbols of their vertices, that
the translations of their source and target are complexified, that the factors are covariant near
`0` under the translations of the fields and of class `C²` at `0`, and that their values at `0`
have fibre symbols.  A **covariant family** (`IsCovariantFamilyOn`) bundles these data, which
do not depend on how the vertices are read, and the rules for these data are proved here once.
The symbol at `0` is read on a reading `(R, L)` of the momenta (`IsTorusSymbolOn`): the families
of the one-loop integrands read it off the singular points (`IsCovariantFamilyAlong`, an
abbreviation), the families whose vertices are read on another reading of the singular shifts
(`HasBlochVertexSymbolsOn`) on that reading.
The vertex families, whose vertices are read at the plane waves of the fields of the tori
themselves (`IsVertexFamilyAlong`) or at the Bloch waves of the fields of a finer lattice
(`IsBlochVertexFamilyAlong`), are covariant families with the symbols of their vertices, and their
rules are those of the covariant families with the rules of the symbols of the vertices.

## Main definitions

* `IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀`: `A` is a covariant family along `l` with the
  symbol `f₀` at `0` on the reading `(R, L)`.
* `IsCovariantFamilyAlong l c c' e e' ζ ρ σ A f₀`: the same, with the symbol at `0` read off the
  singular points (`IsTorusSymbolAlong`).

## Main statements

* `IsCovariantFamilyOn.comp`: `z ↦ Γ(z) F(z)` has the symbol `g₀(p') f₀(p')` at `0`
  (`IsTorusSymbolOn.blochFibre_extendHom_comp_zero`).
* `IsCovariantFamilyOn.inverse`, `IsCovariantFamilyOn.ringInverse`: `z ↦ A(z)⁻¹`, given the
  symbol at `0` of the inverses.
* `IsCovariantFamilyOn.add_const`, `.add`, `.neg`, `.sub`, `.const_sub`: sums with constants
  commuting with the translations, sums, negatives and differences, with the sums of the symbols.
* `IsCovariantFamilyOn.zero`, `IsCovariantFamilyOn.const`, `IsCovariantFamilyOn.one`: the
  families constant in the fields; `IsCovariantFamilyOn.one_sub`: `z ↦ 1 - A(z)`.
* `IsCovariantFamilyOn.withSymbolZero`: another symbol at `0`;
  `IsCovariantFamilyOn.filter_mono`: along a finer filter; `IsCovariantFamilyOn.mono`: on a
  smaller reading; `IsCovariantFamilyOn.congr_of_eventuallyEq`: maps with the same germs at `0`.

The rules for transposes and real multiples are `IsCovariantFamilyOn.adjoint`
(`Core/VertexFamilyAdjoint.lean`) and `IsCovariantFamilyOn.const_smul`
(`Core/VertexFamilySMul.lean`).

## Implementation notes

The covariance and the smoothness are asked eventually along the filter only: the families of the
steps are those of tori of large side.  The rules of the symbols take their hypotheses on the
families eventually along `l` too, so they apply to the fields of the structure.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:bare-polarisation` (Step 2), `S-sec:symbols`
  ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Covariant families -/

section Def

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

/-- **A covariant family** (Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`,
"Symbols"): families `A_a(q)` of maps, indexed by the fields `z` of a representation `ζ` of the
translations, of the real fields of the tori `(ℤ/K_a)^4`, along a filter `l` on the indices `a`,
between representations `ρ`, `σ` of the translations complexified along `e`, `e'`, which are
eventually along `l` covariant near `0` under the translations of the fields and of class `C²` at
`0`, and whose values at `0` have the fibre symbol `f₀(p')` on the reading `(R, L)`.  These are the
data, besides the symbols of the vertices, of the rules for composites, inverses, transposes and
constants (`IsCovariantFamilyOn.comp`, `IsCovariantFamilyOn.inverse`,
`IsCovariantFamilyOn.adjoint`, `IsCovariantFamilyOn.add_const`). -/
structure IsCovariantFamilyOn (R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (L : ∀ a, Site (K a) → Site (K a) → Prop) (l : Filter α)
    (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a))
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a))
    (A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) : Prop where
  /-- The translations of the complex fields of the source complexify `ρ`. -/
  isComplexification_left :
    ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a))
  /-- The translations of the complex fields of the target complexify `σ`. -/
  isComplexification_right :
    ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a))
  /-- The family is eventually covariant near `0` under the translations of the fields. -/
  isCovariantNear : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0
  /-- The family is eventually of class `C²` at `0`. -/
  contDiffAt : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0
  /-- The fibres of the complex extensions of the values at `0` have the symbol `f₀`. -/
  symbol_zero : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
    ((e a).extendHom (e' a) (A a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ f₀ p'

/-- **A covariant family with its symbol at `0` read off the singular points**
(`IsCovariantFamilyOn` on the reading of `IsTorusSymbolAlong` with `S = {0}`): the symbol `f₀(p')`
is continuous where `p ≢ 0` and `p' ≢ 0` and read at the labels `q ≠ 0`, `q' ∉ ℤq`. -/
abbrev IsCovariantFamilyAlong (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a))
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a))
    (A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) : Prop :=
  IsCovariantFamilyOn (torusSymbolRegularSet {0}) (TorusSymbolRegularLabels K) l c c' e e' ζ ρ σ A
    f₀

end Def

/-! ### The rules for the symbol at `0`, sums and constants -/

section Sum

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop} {Y Y' V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A B : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {f₀ g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}

namespace IsCovariantFamilyOn

/-- **The symbol at `0` of a covariant family may be replaced by any symbol at `0` of the
family.** -/
theorem withSymbolZero (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (A a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ g₀ p') :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A g₀ :=
  { h with symbol_zero := hg₀ }

/-- **A covariant family along a filter is a covariant family along every finer filter**
(`IsTorusSymbolOn.filter_mono`). -/
theorem filter_mono (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀) {l' : Filter α}
    (hl : l' ≤ l) : IsCovariantFamilyOn R L l' c c' e e' ζ ρ σ A f₀ where
  isComplexification_left := h.isComplexification_left
  isComplexification_right := h.isComplexification_right
  isCovariantNear := h.isCovariantNear.filter_mono hl
  contDiffAt := h.contDiffAt.filter_mono hl
  symbol_zero := h.symbol_zero.filter_mono hl

/-- **A covariant family depends only on the germs at `0` of its maps**, eventually along `l`,
when the translations `ζ` of the fields are continuous at `0` (automatic on finite-dimensional
fields): the covariance near `0`, the class `C²` at `0` and the value at `0` are those of the germ
(`Representation.IsCovariantNear.congr_of_eventuallyEq`). -/
theorem congr_of_eventuallyEq (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    (hζ : ∀ᶠ a in l, ∀ g, ContinuousAt (ζ a g) 0)
    (hBA : ∀ᶠ a in l, ∀ q, B a q =ᶠ[nhds 0] A a q) :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ B f₀ where
  isComplexification_left := h.isComplexification_left
  isComplexification_right := h.isComplexification_right
  isCovariantNear := (h.isCovariantNear.and (hζ.and hBA)).mono fun _ ha q ↦
    (ha.1 q).congr_of_eventuallyEq ha.2.1 (ha.2.2 q)
  contDiffAt := (h.contDiffAt.and hBA).mono fun _ ha q ↦
    (ha.1 q).congr_of_eventuallyEq (ha.2 q)
  symbol_zero := h.symbol_zero.congr' (hBA.mono fun _ ha q' q _ ↦ by rw [(ha q).eq_of_nhds])
    fun _ _ ↦ rfl

/-- **A covariant family read on a reading is a covariant family on every smaller reading**: on a
smaller regular set `R' ⊆ R`, at the labels `L'` at which `L` holds
(`IsTorusSymbolOn.mono`). -/
theorem mono (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    {R' : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L' : ∀ a, Site (K a) → Site (K a) → Prop} (hR : R' ⊆ R)
    (hL : ∀ a q' q, L' a q' q → L a q' q) : IsCovariantFamilyOn R' L' l c c' e e' ζ ρ σ A f₀ :=
  { h with symbol_zero := h.symbol_zero.mono hR hL }

/-- **The zero family is a covariant family with the symbol `0`**, between representations of the
translations complexified along `e`, `e'`. -/
theorem zero (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a))) :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun _ _ _ ↦ 0) 0 where
  isComplexification_left := hρ
  isComplexification_right := hσ
  isCovariantNear := .of_forall fun _ _ _ ↦ .of_forall fun _ ↦ by
    rw [ContinuousLinearMap.toLinearMap_zero, map_zero]
  contDiffAt := .of_forall fun _ _ ↦ contDiffAt_const
  symbol_zero := (IsTorusSymbolOn.const l K R L 0).congr
    (fun _ _ _ ↦ by rw [ContinuousLinearMap.toLinearMap_zero, map_zero, blochFibre_zero])
    fun _ _ ↦ rfl

variable [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]

/-- **The rule for constants**: if `A` is a covariant family with the symbol `f₀` at `0` and the
maps `C_a(q)` commute with the translations and have the fibre symbol `c₀`, then `z ↦ A(z) + C`
is a covariant family with the symbol `f₀ + c₀` at `0`. -/
theorem add_const (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun a q z ↦ A a q z + C a q) (f₀ + c₀) where
  isComplexification_left := h.isComplexification_left
  isComplexification_right := h.isComplexification_right
  isCovariantNear := h.isCovariantNear.mono fun a ha q ↦ (ha q).add_const (hC a q)
  contDiffAt := h.contDiffAt.mono fun _ ha q ↦ (ha q).add contDiffAt_const
  symbol_zero := by
    have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
    refine (h.symbol_zero.add hc₀).congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl
    rw [ContinuousLinearMap.toLinearMap_add, map_add, blochFibre_add]

/-- **The rule for constants in the fields**: if the maps `C_a(q)` commute with the translations
and have the fibre symbol `c₀`, then `z ↦ C_a(q)` is a covariant family with the symbol `c₀` at
`0` (`IsCovariantFamilyOn.zero`, `IsCovariantFamilyOn.add_const`). -/
theorem const (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun a q (_ : Z a) ↦ C a q) c₀ := by
  simpa only [zero_add] using (zero (ζ := ζ) hρ hσ).add_const hC hc₀

/-- **The rule for sums**: if `A` and `B` are covariant families with the symbols `f₀` and `g₀`
at `0`, then `z ↦ A(z) + B(z)` is a covariant family with the symbol `f₀ + g₀` at `0`. -/
theorem add (hA : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    (hB : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ B g₀) :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun a q z ↦ A a q z + B a q z) (f₀ + g₀) :=
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { isComplexification_left := hA.isComplexification_left
    isComplexification_right := hA.isComplexification_right
    isCovariantNear := (hA.isCovariantNear.and hB.isCovariantNear).mono fun _ h q ↦
      (h.1 q).add (h.2 q)
    contDiffAt := (hA.contDiffAt.and hB.contDiffAt).mono fun _ h q ↦ (h.1 q).add (h.2 q)
    symbol_zero := (hA.symbol_zero.add hB.symbol_zero).congr (fun a q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_add, map_add, blochFibre_add]) fun _ _ ↦ rfl }

/-- **The rule for negatives**: if `A` is a covariant family with the symbol `f₀` at `0`, then
`z ↦ -A(z)` is a covariant family with the symbol `-f₀` at `0`. -/
theorem neg (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀) :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun a q z ↦ -A a q z) (-f₀) :=
  have := IsModuleTopology.continuousNeg ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { isComplexification_left := h.isComplexification_left
    isComplexification_right := h.isComplexification_right
    isCovariantNear := h.isCovariantNear.mono fun _ ha q ↦ (ha q).neg
    contDiffAt := h.contDiffAt.mono fun _ ha q ↦ (ha q).neg
    symbol_zero := h.symbol_zero.neg.congr (fun a q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_neg, map_neg, blochFibre_neg]) fun _ _ ↦ rfl }

/-- **The rule for differences** (`IsCovariantFamilyOn.add`, `IsCovariantFamilyOn.neg`). -/
theorem sub (hA : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    (hB : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ B g₀) :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun a q z ↦ A a q z - B a q z) (f₀ - g₀) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

/-- **The rule for a constant minus a family** (`IsCovariantFamilyOn.neg`,
`IsCovariantFamilyOn.add_const`). -/
theorem const_sub (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun a q z ↦ C a q - A a q z) (c₀ - f₀) := by
  simpa only [neg_add_eq_sub] using h.neg.add_const hC hc₀

end IsCovariantFamilyOn

end Sum

/-! ### The identity -/

section One

variable {D V' : Type*} [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop} {Y V Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)} {e : ∀ a, RealForm (V a) (Y a → V')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}

variable (R L) in
/-- **The identity has the fibre symbol `1`**, on every reading: the fibres of the complex
extension of the identity are the identities (`RealForm.extend_id`, `blochFibre_id`). -/
theorem isTorusSymbolOn_blochFibre_extendHom_one :
    IsTorusSymbolOn l K R L (fun a q' (_ : Site (K a)) ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extendHom (e a) ((1 : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a))) fun _ _ ↦ 1 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun a _ q' _ ↦ by
    simp only [ContinuousLinearMap.toLinearMap_one, RealForm.extendHom_self, Module.End.one_eq_id,
      RealForm.extend_id, blochFibre_id]

variable [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D → V'))]

namespace IsCovariantFamilyOn

/-- **The identity is a covariant family with the symbol `1` at `0`**
(`IsCovariantFamilyOn.const` with the identity, `isTorusSymbolOn_blochFibre_extendHom_one`):
the family `z ↦ 1` on a representation of the translations complexified along `e`. -/
theorem one (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a))) :
    IsCovariantFamilyOn R L l c c e e ζ ρ ρ (fun a _ (_ : Z a) ↦ (1 : V a →L[ℝ] V a)) 1 :=
  const hρ hρ (fun a _ ↦ by
      simpa only [ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id] using
        (ρ a).isIntertwiningMap_id)
    (isTorusSymbolOn_blochFibre_extendHom_one R L)

/-- **The rule for `1` minus a family of operators** (`IsCovariantFamilyOn.one`,
`IsCovariantFamilyOn.sub`): if `A` is a covariant family with the symbol `f₀` at `0`, then
`z ↦ 1 - A(z)` is a covariant family with the symbol `1 - f₀` at `0`. -/
theorem one_sub {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] V a}
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D → V')}
    (h : IsCovariantFamilyOn R L l c c e e ζ ρ ρ A f₀) :
    IsCovariantFamilyOn R L l c c e e ζ ρ ρ (fun a q z ↦ 1 - A a q z) (1 - f₀) :=
  (one h.isComplexification_left).sub h

end IsCovariantFamilyOn

end One

/-! ### The rule for composites -/

section Comp

variable {D D' D'' V' W' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))] [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop} {Y Y' Y'' V W U Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y'' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {e'' : ∀ a, RealForm (U a) (Y'' a → U')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {π : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (U a)}

/-- **The rule for composites** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `F` and
`Γ` are covariant families with the symbols `f₀` and `g₀` at `0`, then `z ↦ Γ(z) F(z)` is a
covariant family with the symbol `g₀(p') f₀(p')` at `0`
(`IsTorusSymbolOn.blochFibre_extendHom_comp_zero`). -/
theorem IsCovariantFamilyOn.comp [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U'] [Finite D']
    [Finite D''] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
    [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
    [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
    {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a}
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hΓ : IsCovariantFamilyOn R L l c' c'' e' e'' ζ σ π Γ g₀)
    (hF : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ F f₀) :
    IsCovariantFamilyOn R L l c c'' e e'' ζ ρ π (fun a q z ↦ (Γ a q z).comp (F a q z))
      fun p' ↦ g₀ p' ∘ₗ f₀ p' where
  isComplexification_left := hF.isComplexification_left
  isComplexification_right := hΓ.isComplexification_right
  isCovariantNear := (hΓ.isCovariantNear.and hF.isCovariantNear).mono fun _ h q ↦
    (h.1 q).comp (h.2 q)
  contDiffAt := (hΓ.contDiffAt.and hF.contDiffAt).mono fun _ h q ↦ (h.1 q).clm_comp (h.2 q)
  symbol_zero := IsTorusSymbolOn.blochFibre_extendHom_comp_zero hF.isComplexification_left
    hF.isComplexification_right hF.isCovariantNear hF.symbol_zero hΓ.symbol_zero

end Comp

/-! ### The rule for inverses -/

section Inverse

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop} {Y Y' V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}

namespace IsCovariantFamilyOn

/-- **The rule for inverses** (Supplement `S-prop:bare-polarisation`, Step 2): if `A` is a
covariant family, eventually invertible at `0`, and the fibres of the complex extensions of the
inverses at `0` have the symbol `g₀`, then `z ↦ A(z)⁻¹` is a covariant family with the symbol
`g₀` at `0`. -/
theorem inverse [∀ a, FiniteDimensional ℝ (V a)] [∀ a, FiniteDimensional ℝ (W a)]
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    (hA₀ : ∀ᶠ a in l, ∀ q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p') :
    IsCovariantFamilyOn R L l c' c e' e ζ σ ρ (fun a q z ↦ (A a q z).inverse) g₀ where
  isComplexification_left := h.isComplexification_right
  isComplexification_right := h.isComplexification_left
  isCovariantNear := h.isCovariantNear.mono fun _ ha q ↦ (ha q).inverse
  contDiffAt := (h.contDiffAt.and hA₀).mono fun _ h q ↦ (h.1 q).clm_inverse (h.2 q)
  symbol_zero := hg₀

/-- **The rule for inverses of families of operators** (`IsCovariantFamilyOn.inverse` for
`Ring.inverse`, `ContinuousLinearMap.ringInverse_eq_inverse`). -/
theorem ringInverse [∀ a, FiniteDimensional ℝ (V a)] {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] V a}
    {f₀ g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D → V')}
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    (h : IsCovariantFamilyOn R L l c c e e ζ ρ ρ A f₀)
    (hA₀ : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend ((Ring.inverse (A a q 0) : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a)))
      fun p' _ ↦ g₀ p') :
    IsCovariantFamilyOn R L l c c e e ζ ρ ρ (fun a q z ↦ Ring.inverse (A a q z)) g₀ := by
  simp only [ContinuousLinearMap.ringInverse_eq_inverse, ← RealForm.extendHom_self] at hg₀ ⊢
  exact h.inverse (hA₀.mono fun _ h q ↦ (h q).isInvertible) hg₀

end IsCovariantFamilyOn

end Inverse

end CoreLean.WilsonLoop
