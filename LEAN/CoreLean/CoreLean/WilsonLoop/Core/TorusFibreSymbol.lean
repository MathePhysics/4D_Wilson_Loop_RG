module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.TorusSymbol

/-!
# Symbols at every pair of labels of the tori

Supplement `S-sec:symbols` ("Symbols"): a symbol of a family `g_a(q', q)` of functions on the
labels of the tori `(ℤ/K_a)^ι` (`IsTorusSymbolAlong`) is asked to agree with `g` only at the
labels `q ≠ 0`, `q' ∉ ℤq`, off its singular points, where the one-loop integrands of
`S-lem:infinite-volume` are read.  The fibres of the operators of the levels at `U = 1`, and of
their vertices, are given on the large tori at **every** pair of labels by symbols continuous
everywhere: trigonometric polynomials for the local operators, and their composites, adjoints and
fibrewise inverses where the inverted symbol is invertible at every momentum.  The values of
these fibres at the labels `q = 0` or `q' ∈ ℤq` are needed: the second derivative of the
criticality map `F₂ = ΠJ` contains `DΠ(0)[ψ_{-q}u](DJ(0)ψ_q u')`, the fibre of a vertex at the
label `q' = q`.

This file names that reading: `M` is a **fibre symbol** of `g` (`IsTorusFibreSymbolAlong`) when it
is a symbol continuous everywhere and read at every pair of labels (`IsTorusSymbolOn` on `univ`,
at all the pairs), so that the calculus of `IsTorusSymbolOn` applies to it.  A fibre symbol is a
symbol with any singular points (`IsTorusFibreSymbolAlong.isTorusSymbolAlong`), its restriction
to the diagonal `q' = q` is a symbol with none (`IsTorusFibreSymbolAlong.isTorusSymbolAlong_diag`),
and the continuous periodic fibre symbols of operators (`HasFibreSymbol`) are fibre symbols in
either label, and, for the internal label, conversely (`HasFibreSymbol.isTorusFibreSymbolAlong`,
`IsTorusFibreSymbolAlong.hasFibreSymbol`).

## Main definitions

* `IsTorusFibreSymbolAlong l K g M`: `M` is a fibre symbol of the family `g` of functions on the
  pairs of labels of the tori `(ℤ/K_a)^ι`, eventually along `l`.

## Main statements

* `IsTorusFibreSymbolAlong.isTorusSymbolAlong`: a fibre symbol is a symbol.
* `IsTorusFibreSymbolAlong.const`, `IsTorusFibreSymbolAlong.map₂_shift`,
  `IsTorusFibreSymbolAlong.shift`, `IsTorusFibreSymbolAlong.diag`: the rules of `IsTorusSymbolOn`
  with their side conditions discharged.
* `IsTorusFibreSymbolAlong.isTorusSymbolAlong_diag`: its restriction to the diagonal is a symbol
  with no singular point.
* `HasFibreSymbol.isTorusFibreSymbolAlong`, `HasFibreSymbol.isTorusFibreSymbolAlong_external`,
  `IsTorusFibreSymbolAlong.hasFibreSymbol`: the fibre symbols of families of operators.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Function Representation AddAction
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} {E : Type*} [TopologicalSpace E] {α : Type*}

/-- **`M` is a fibre symbol of the family `g` of functions on the pairs of labels of the tori**
(Supplement `S-sec:symbols`, "Symbols"): for tori `(ℤ/K_a)^ι` indexed by `a` along the filter
`l`, `M(p', p)` is periodic modulo `2πℤ^ι` in both momenta, jointly continuous, and eventually
along `l` it is `g_a(q', q)` at the momenta `(p_{q'}, p_q)` (`torusMomentum`) of all the labels
`q`, `q'` of the torus `(ℤ/K_a)^ι`: the symbol `IsTorusSymbolOn` continuous on `univ` and read at
every pair of labels, whose calculus applies.

Unlike a symbol (`IsTorusSymbolAlong`), which is read only at the labels `q ≠ 0`, `q' ∉ ℤq` and is
continuous only off its singular points, a fibre symbol determines `g` at every pair of labels.
It is a symbol with any set of singular points (`isTorusSymbolAlong`). -/
abbrev IsTorusFibreSymbolAlong (l : Filter α) (K : α → ℕ)
    (g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop :=
  IsTorusSymbolOn l K Set.univ (fun _ _ _ ↦ True) g M

namespace IsTorusFibreSymbolAlong

variable {l : Filter α} {K : α → ℕ} {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
  {g' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → F}
  {M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- A fibre symbol is jointly continuous. -/
theorem continuous (h : IsTorusFibreSymbolAlong l K g M) : Continuous (uncurry M) :=
  continuousOn_univ.1 h.continuousOn

/-- **A fibre symbol is a symbol**, with any set of singular points: it is continuous everywhere,
and agrees with the family at all the labels, among them those a symbol is read at
(`IsTorusSymbolOn.mono`). -/
theorem isTorusSymbolAlong [Fintype ι] (h : IsTorusFibreSymbolAlong l K g M) (S : Finset ℤ) :
    IsTorusSymbolAlong l K S g M :=
  h.mono (Set.subset_univ _) fun _ _ _ _ ↦ trivial

variable (l K) in
/-- **A constant is a fibre symbol of the constant family** (`IsTorusSymbolOn.const`). -/
theorem const (x : E) :
    IsTorusFibreSymbolAlong l K (fun _ _ _ ↦ x) fun (_ _ : EuclideanSpace ℝ ι) ↦ x :=
  IsTorusSymbolOn.const l K _ _ x

/-- **Fibre symbols compose along a shift of the internal momentum**
(`IsTorusSymbolOn.map₂_shift`): `φ(M'(p' + kp, p), M(p', p))` is a fibre symbol of
`φ(g'_a(q' + kq, q), g_a(q', q))`, with no singular points to move. -/
theorem map₂_shift [Finite ι] [∀ a, NeZero (K a)] (h : IsTorusFibreSymbolAlong l K g M)
    (h' : IsTorusFibreSymbolAlong l K g' M') (k : ℤ) {φ : F → E → G}
    (hφ : Continuous (uncurry φ)) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ φ (g' a (q' + k • q) q) (g a q' q))
      fun p' p ↦ φ (M' (p' + k • p) p) (M p' p) :=
  IsTorusSymbolOn.map₂_shift h h' k hφ (.univ k)

/-- **A fibre symbol read at a shifted internal momentum** (`IsTorusSymbolOn.shift`):
`M(p' + kp, p)` is a fibre symbol of `g_a(q' + kq, q)`. -/
theorem shift [Finite ι] [∀ a, NeZero (K a)] (h : IsTorusFibreSymbolAlong l K g M) (k : ℤ) :
    IsTorusFibreSymbolAlong l K (fun a q' q ↦ g a (q' + k • q) q) fun p' p ↦ M (p' + k • p) p :=
  IsTorusSymbolOn.shift h k (.univ k)

/-- **The restriction of a fibre symbol to the diagonal** `q' = q` (`IsTorusSymbolOn.diag`):
`M(p, p)` is a fibre symbol of `g_a(q, q)`. -/
theorem diag (h : IsTorusFibreSymbolAlong l K g M) :
    IsTorusFibreSymbolAlong l K (fun a _ q ↦ g a q q) fun _ p ↦ M p p :=
  IsTorusSymbolOn.diag h (fun _ _ ↦ trivial) fun _ _ _ _ ↦ trivial

/-- **The restriction of a fibre symbol to the diagonal** `q' = q` is a symbol with no singular
point: `M(p, p)` is the symbol of `g_a(q, q)` (`diag`, `isTorusSymbolAlong`). -/
theorem isTorusSymbolAlong_diag [Fintype ι] (h : IsTorusFibreSymbolAlong l K g M) :
    IsTorusSymbolAlong l K ∅ (fun a _ q ↦ g a q q) fun _ p ↦ M p p :=
  h.diag.isTorusSymbolAlong ∅

end IsTorusFibreSymbolAlong

/-! ### The fibre symbols of families of operators -/

section HasFibreSymbol

variable {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] {X Y : α → Type*}
  [∀ a, AddAction (Fin d → ZMod (K a)) (X a)] [∀ a, AddAction (Fin d → ZMod (K a)) (Y a)]
  {c : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D (X a)}
  {c' : ∀ a, FundamentalChart (Fin d → ZMod (K a)) D' (Y a)}
  {T : ∀ a, (X a → V) →ₗ[ℂ] (Y a → W)} {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}

/-- **The fibre symbol of a family of operators, read at the internal label**: if the fibres of
`T_a` at the plane waves have the symbol `s` (`HasFibreSymbol`), continuous and periodic, then
`s(p')` is a fibre symbol of the fibres at the plane wave of the internal label `q'`. -/
theorem HasFibreSymbol.isTorusFibreSymbolAlong (h : HasFibreSymbol l c c' T s)
    (hs : Continuous s) (hsp : MomentumPeriodic s) :
    IsTorusFibreSymbolAlong l K (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p' where
  periodic_left ℓ hℓ p' _ := hsp.apply_add hℓ p'
  periodic_right _ _ _ _ := rfl
  continuousOn := (hs.comp continuous_fst).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h] with a ha _ q' _
    exact (ha q').symm

/-- **The fibre symbol of a family of operators, read at the external label**: if the fibres of
`T_a` at the plane waves have the symbol `s` (`HasFibreSymbol`), continuous and periodic, then
`s(p)` is a fibre symbol of the fibres at the plane wave of the external label `q`. -/
theorem HasFibreSymbol.isTorusFibreSymbolAlong_external (h : HasFibreSymbol l c c' T s)
    (hs : Continuous s) (hsp : MomentumPeriodic s) :
    IsTorusFibreSymbolAlong l K (fun a _ q ↦ blochFibre (c a) (c' a) (planeWave q) (T a))
      fun _ p ↦ s p where
  periodic_left _ _ _ _ := rfl
  periodic_right ℓ hℓ _ p := hsp.apply_add hℓ p
  continuousOn := (hs.comp continuous_snd).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h] with a ha q _ _
    exact (ha q).symm

/-- **A fibre symbol of the fibres of a family of operators is their symbol**: if `s(p')` is a
fibre symbol of the fibres of `T_a` at the plane wave of the internal label, then `s` is the
symbol of these fibres (`HasFibreSymbol`). -/
theorem IsTorusFibreSymbolAlong.hasFibreSymbol
    (h : IsTorusFibreSymbolAlong l K (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p') : HasFibreSymbol l c c' T s := by
  filter_upwards [h.eventually_apply_torusMomentum] with a ha q
  exact (ha 0 q trivial).symm

end HasFibreSymbol

end CoreLean.WilsonLoop
