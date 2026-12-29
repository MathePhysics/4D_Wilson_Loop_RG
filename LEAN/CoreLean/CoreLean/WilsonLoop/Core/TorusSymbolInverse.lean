module

public import CoreLean.WilsonLoop.Core.TorusSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# The symbol of the inverse of a family of operators on the tori

Supplement `S-sec:symbols`, "Symbols": "inverses, projections, and Schur complements are taken
fibrewise".  If `M` is a symbol of a family `g` with values in a monoid with zero
(`IsTorusSymbolAlong`), and `Ring.inverse` is continuous at the values of `M` at its regular
points, then `Ring.inverse ∘ M` is a symbol of `Ring.inverse ∘ g`
(`IsTorusSymbolAlong.ringInverse`): for the endomorphisms of a finite-dimensional space this is
the case where `M` is invertible (`IsTorusSymbolAlong.moduleEnd_ringInverse`).  For a family of
operators `T_a(q)` of the fields of the tori commuting with the translations and invertible, the
fibre of the inverse is the inverse of the fibre
(`Representation.IsIntertwiningMap.blochFibre_ringInverse`), so the symbol of the fibres of
`T_a(q)⁻¹` is the inverse of the symbol of the fibres of `T_a(q)`
(`IsTorusSymbolAlong.blochFibre_ringInverse`).

## Main statements

* `IsTorusSymbolAlong.congr_of_eventually`: a symbol reads the family only at the labels
  `q ≠ 0`, `q' ∉ ℤq` of the tori of large side.
* `IsTorusSymbolAlong.ringInverse`, `IsTorusSymbolAlong.moduleEnd_ringInverse`: the inverse of a
  symbol is a symbol of the inverses.
* `IsTorusSymbolAlong.blochFibre_ringInverse`: the symbol of the fibres of the inverses of
  invertible operators commuting with the translations.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Function Representation

namespace CoreLean.WilsonLoop

namespace IsTorusSymbolAlong

variable {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α} {K : α → ℕ} {S : Finset ℤ}

/-- **A symbol of a family is a symbol of every family with the same values at the labels
`q ≠ 0`, `q' ∉ ℤq` of the tori of large side**, the only values which a symbol reads. -/
theorem congr_of_eventually {E : Type*} [TopologicalSpace E]
    {g g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (h : IsTorusSymbolAlong l K S g M)
    (hg : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), q ≠ 0 → ∀ q' ∉ AddSubgroup.zmultiples q,
      g a q' q = g₁ a q' q) :
    IsTorusSymbolAlong l K S g₁ M :=
  IsTorusSymbolOn.congr' h (hg.mono fun _ ha q' q hq ↦ ha q hq.1 q' hq.2) fun _ _ ↦ rfl

section MonoidWithZero

variable {E : Type*} [TopologicalSpace E] [MonoidWithZero E]
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **The inverse of a symbol is a symbol of the inverses**, where `Ring.inverse` is continuous at
the values of the symbol at its regular points. -/
theorem ringInverse (h : IsTorusSymbolAlong l K S g M)
    (hM : ∀ x ∈ torusSymbolRegularSet S, ContinuousAt Ring.inverse (M x.1 x.2)) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ Ring.inverse (g a q' q))
      fun p' p ↦ Ring.inverse (M p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ]
  continuousOn := h.continuousOn.ringInverse hM
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a hK q q' hq
    rw [hK q q' hq]

end MonoidWithZero

variable {k : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k]

/-- **The inverse of an invertible symbol of endomorphisms is a symbol of the inverses**: the
inverse of the endomorphisms of a finite-dimensional space is continuous at the invertible ones
(`Module.End.continuousAt_ringInverse`). -/
theorem moduleEnd_ringInverse {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [TopologicalSpace (Module.End k W)] [IsModuleTopology k (Module.End k W)]
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Module.End k W}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Module.End k W}
    (h : IsTorusSymbolAlong l K S g M)
    (hM : ∀ x ∈ torusSymbolRegularSet S, IsUnit (M x.1 x.2)) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ Ring.inverse (g a q' q))
      fun p' p ↦ Ring.inverse (M p' p) :=
  h.ringInverse fun x hx ↦ Module.End.continuousAt_ringInverse (hM x hx)

/-- **The symbol of the fibres of the inverses** (Supplement `S-sec:symbols`, "Symbols": "inverses
… are taken fibrewise"): if the operators `T_a(q)` of the fields of the tori commute with the
translations and are eventually invertible, and their fibres at the plane waves have the symbol
`M`, invertible at its regular points, then the fibres of their inverses have the symbol `M⁻¹`
(`IsIntertwiningMap.blochFibre_ringInverse`). -/
theorem blochFibre_ringInverse {D W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k (D → W)] [TopologicalSpace (Module.End k (D → W))]
    [IsModuleTopology k (Module.End k (D → W))] {Y : α → Type*}
    [∀ a, AddAction (ι → ZMod (K a)) (Y a)]
    {c : ∀ a, AddAction.FundamentalChart (ι → ZMod (K a)) D (Y a)}
    {T : ∀ a, (ι → ZMod (K a)) → Module.End k (Y a → W)}
    (hT : ∀ a q, (translation k W (ι → ZMod (K a)) (Y a)).IsIntertwiningMap
      (translation k W (ι → ZMod (K a)) (Y a)) (T a q))
    (hU : ∀ᶠ a in l, ∀ q, IsUnit (T a q)) {χ : ∀ a, (ι → ZMod (K a)) → AddChar (ι → ZMod (K a)) k}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Module.End k (D → W)}
    (h : IsTorusSymbolAlong l K S (fun a q' q ↦ blochFibre (c a) (c a) (χ a q') (T a q)) M)
    (hM : ∀ x ∈ torusSymbolRegularSet S, IsUnit (M x.1 x.2)) :
    IsTorusSymbolAlong l K S
      (fun a q' q ↦ blochFibre (c a) (c a) (χ a q') (Ring.inverse (T a q)))
      fun p' p ↦ Ring.inverse (M p' p) := by
  have h' := h.moduleEnd_ringInverse hM
  refine ⟨h'.periodic_left, h'.periodic_right, h'.continuousOn, ?_⟩
  filter_upwards [h'.eventually_apply_torusMomentum, hU] with a hK hUa q q' hq
  rw [hK q q' hq, (hT a q).blochFibre_ringInverse (hUa q)]

end IsTorusSymbolAlong

end CoreLean.WilsonLoop
