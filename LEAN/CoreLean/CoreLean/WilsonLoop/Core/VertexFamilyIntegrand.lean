module

public import CoreLean.WilsonLoop.Core.VertexFamily
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# The one-loop integrand of a vertex family

Supplement `S-sec:symbols` ("Symbols": "inverses, projections, and Schur complements are taken
fibrewise") and `S-prop:top-level` (e): the one-loop integrand of a family of operators, with the
inverse of its value at `0` as the propagator, is read off the symbols of the family alone.  For a
vertex family `A` (`IsVertexFamilyAlong`) whose value at `0` has an invertible symbol `s.f₀(p')` at
the momenta `p' ≢ 0`, the fibres of the inverse of `A(0)` have the symbol `s.f₀(p')⁻¹`
(`IsTorusSymbolOn.blochFibre_extend_ringInverse`), and the one-loop integrand
`blochFibreIntegrand` has the symbol `oneLoopSymbol (s.f₀⁻¹) s.s₁ s.s₁' s.s₂`
(`IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`).  The integrands of the
split of the top level `S-eq:top-split` are of this form.

## Main statements

* `IsTorusSymbolOn.blochFibre_extend_ringInverse`: the fibres of the inverses of operators
  commuting with the translations, with invertible symbols, have the inverse symbols.
* `IsCovariantFamilyOn.isTorusSymbolOn_blochFibre_extend_ringInverse_zero`: so do the inverses
  at `0` of a covariant family; `IsVertexFamilyAlong.…` is the case of a vertex family.
* `IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand`: the one-loop integrand of a vertex
  family with a propagator commuting with the translations has the symbol of the trace formula.
* `IsVertexFamilyAlong.isTorusSymbolAlong_blochFibreIntegrand_ringInverse`: the same with the
  inverse of the value at `0` as propagator, whose symbol is the inverse of the symbol at `0`.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:top-level` (e).
-/

@[expose] public section

open Filter Representation

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The symbol of an inverse -/

section Inverse

variable {D V' : Type*} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y V : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddCommGroup (V a)]
  [∀ a, Module ℝ (V a)]

/-- **The symbol of the inverses of operators commuting with the translations is the inverse of
their symbol** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): if the
fibres of the complex extensions of `T_a(q)`, operators which, eventually along `l`, commute with
the translations and are invertible, have the symbol `f(p')`, invertible on the reading `R`, then
the fibres of the complex extensions of their inverses have the symbol `f(p')⁻¹`
(`IsIntertwiningMap.blochFibre_ringInverse`), continuous on `R` since the inverse is continuous at
the invertible endomorphisms (`ContinuousOn.moduleEnd_ringInverse`). -/
theorem IsTorusSymbolOn.blochFibre_extend_ringInverse
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {e : ∀ a, RealForm (V a) (Y a → V')}
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    {T : ∀ a, Site (K a) → Module.End ℝ (V a)}
    (hT : ∀ᶠ a in l, ∀ q, (ρ a).IsIntertwiningMap (ρ a) (T a q))
    (hU : ∀ᶠ a in l, ∀ q, IsUnit (T a q))
    {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L : ∀ a, Site (K a) → Site (K a) → Prop}
    {f : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    (hf : IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q') ((e a).extend (T a q)))
      fun p' _ ↦ f p')
    (hfu : ∀ x ∈ R, IsUnit (f x.1)) :
    IsTorusSymbolOn l K R L
      (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q') ((e a).extend (Ring.inverse (T a q))))
      fun p' _ ↦ Ring.inverse (f p') where
  periodic_left ℓ hℓ p' p := by rw [hf.periodic_left ℓ hℓ p' p]
  periodic_right _ _ _ _ := rfl
  continuousOn := ContinuousOn.moduleEnd_ringInverse
    (f := Function.uncurry fun p' (_ : EuclideanSpace ℝ (Fin 4)) ↦ f p') hf.continuousOn hfu
  eventually_apply_torusMomentum := by
    filter_upwards [hf.eventually_apply_torusMomentum, hT, hU] with a hfa hTa hUa q q' hqq'
    have hext : (e a).extend (Ring.inverse (T a q)) = Ring.inverse ((e a).extend (T a q)) := by
      obtain ⟨u, hu⟩ := hUa q
      rw [← hu, Ring.inverse_unit, ← RealForm.extendAlgHom_apply, ← RealForm.extendAlgHom_apply]
      exact (Ring.inverse_unit
        (Units.map ((e a).extendAlgHom : Module.End ℝ (V a) →* Module.End ℂ (Y a → V')) u)).symm
    have hUe : IsUnit ((e a).extend (T a q)) := by
      simpa only [RealForm.extendAlgHom_apply] using (hUa q).map (e a).extendAlgHom
    rw [hext, ((hρ a).isIntertwiningMap_extend (hTa q)).blochFibre_ringInverse hUe,
      ← hfa q q' hqq']

end Inverse

/-! ### The symbol of the inverse of a vertex family at `0` -/

section CovariantInverseZero

variable {D V' : Type*} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] V a}
  {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}
  {f₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}

/-- **The inverses at `0` of a covariant family have the inverse symbol** (Supplement
`S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): if the operators `A_a(q)` are
covariant with the symbol `f₀` at `0`, eventually invertible at `0`, and `f₀(p')` is invertible on
the reading `R`, then the fibres of the complex extensions of `A(0)⁻¹` have the symbol
`f₀(p')⁻¹`: `A(0)` commutes with the translations
(`Representation.IsCovariantNear.isIntertwiningMap_apply_zero`), so the fibres of its inverse are
the inverses of its fibres (`IsTorusSymbolOn.blochFibre_extend_ringInverse`). -/
theorem IsCovariantFamilyOn.isTorusSymbolOn_blochFibre_extend_ringInverse_zero
    (h : IsCovariantFamilyOn R L l c c e e ζ ρ ρ A f₀) (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    (hs : ∀ x ∈ R, IsUnit (f₀ x.1)) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend ((Ring.inverse (A a q 0) : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a)))
      fun p' _ ↦ Ring.inverse (f₀ p') := by
  have hf : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend (A a q 0 : V a →ₗ[ℝ] V a))) fun p' _ ↦ f₀ p' := by
    simpa only [RealForm.extendHom_self] using h.symbol_zero
  simp only [ContinuousLinearMap.coe_ringInverse]
  exact hf.blochFibre_extend_ringInverse c h.isComplexification_left
    (h.isCovariantNear.mono fun _ ha q ↦ (ha q).isIntertwiningMap_apply_zero)
    (hU.mono fun a ha q ↦ (ha q).map ContinuousLinearMap.toLinearMapRingHom) hs

end CovariantInverseZero

section InverseZero

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {s : VertexSymbols E D V' D V'}

namespace IsVertexFamilyAlong

/-- **The inverses at `0` of a vertex family have the inverse symbol** (Supplement
`S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"), the case of the fields of the bare
torus of `IsCovariantFamilyOn.isTorusSymbolOn_blochFibre_extend_ringInverse_zero`. -/
theorem isTorusSymbolAlong_blochFibre_extend_ringInverse_zero
    (h : IsVertexFamilyAlong l c c e e ρ ρ A s) (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    (hs : ∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) :
    IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend ((Ring.inverse (A a q 0) : V a →L[ℝ] V a) : V a →ₗ[ℝ] V a)))
      fun p' _ ↦ Ring.inverse (s.f₀ p') :=
  IsCovariantFamilyOn.isTorusSymbolOn_blochFibre_extend_ringInverse_zero
    h.toIsCovariantFamilyAlong hU fun x hx ↦
      hs x.1 (momentumDist_fst_pos_of_mem_torusSymbolRegularSet (by simp) hx)

end IsVertexFamilyAlong

end InverseZero

/-! ### The one-loop integrand of a vertex family -/

section Integrand

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, Finite (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, InnerProductSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
  {s : VertexSymbols E D V' D V'}

namespace IsVertexFamilyAlong

/-- **The one-loop integrand of a vertex family has the symbol of the trace formula** (Supplement
`S-sec:symbols`, "Symbols"; `isTorusSymbolAlong_blochFibreIntegrand`): if `A` is a vertex family
with the symbols `s` and the propagators `b_a(q)` commute with the translations and have the
fibre symbol `s₀`, then the one-loop integrand of `A` with the propagator `b` at the plane wave of
`q` has the symbol `oneLoopSymbol s₀ s.s₁ s.s₁' s.s₂`. -/
theorem isTorusSymbolAlong_blochFibreIntegrand (h : IsVertexFamilyAlong l c c e e ρ ρ A s)
    {b : ∀ a, Site (K a) → V a →L[ℝ] V a}
    (hb : ∀ᶠ a in l, ∀ q, (ρ a).IsIntertwiningMap (ρ a) (b a q : V a →ₗ[ℝ] V a))
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    (h₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦
      blochFibre (c a) (c a) (planeWave q') ((e a).extend (b a q : V a →ₗ[ℝ] V a)))
        fun p' _ ↦ s₀ p') :
    IsTorusSymbolAlong l K {-1, 0, 1} (fun a q' q ↦ blochFibreIntegrand
      (translation ℂ V' (Site (K a)) (Y a)) (e a) (b a q) (A a q) q (planeWave q'))
      (oneLoopSymbol s₀ s.s₁ s.s₁' s.s₂) :=
  CoreLean.WilsonLoop.isTorusSymbolAlong_blochFibreIntegrand c h.isComplexification_left
    h.isCovariantNear hb h₀ h.hasVertexSymbols

/-- **The one-loop integrand of a vertex family with the inverse of its value at `0` as the
propagator** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise";
`S-prop:top-level` (e)): if `A` is a vertex family with the symbols `s`, eventually invertible at
`0`, and the symbol `s.f₀(p')` of `A(0)` is invertible at `p' ≢ 0`, then the one-loop integrand of
`A` with the propagator `A(0)⁻¹` has the symbol `oneLoopSymbol (s.f₀⁻¹) s.s₁ s.s₁' s.s₂`: the
inverse `A(0)⁻¹` commutes with the translations, as `A(0)` does
(`Representation.IsCovariantNear.isIntertwiningMap_apply_zero`), and its fibres have the symbol
`s.f₀(p')⁻¹` (`IsTorusSymbolOn.blochFibre_extend_ringInverse`). -/
theorem isTorusSymbolAlong_blochFibreIntegrand_ringInverse
    (h : IsVertexFamilyAlong l c c e e ρ ρ A s) (hU : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    (hs : ∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) :
    IsTorusSymbolAlong l K {-1, 0, 1} (fun a q' q ↦ blochFibreIntegrand
      (translation ℂ V' (Site (K a)) (Y a)) (e a) (Ring.inverse (A a q 0)) (A a q) q
        (planeWave q'))
      (oneLoopSymbol (fun p' ↦ Ring.inverse (s.f₀ p')) s.s₁ s.s₁' s.s₂) :=
  h.isTorusSymbolAlong_blochFibreIntegrand (h.isCovariantNear.mono fun _ ha q ↦
    (ha q).isIntertwiningMap_apply_zero.ringInverse_continuousLinearMap)
    (h.isTorusSymbolAlong_blochFibre_extend_ringInverse_zero hU hs)

end IsVertexFamilyAlong

end Integrand

end CoreLean.WilsonLoop
