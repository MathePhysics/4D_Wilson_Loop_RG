module

public import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear

/-!
# Constants in the calculus of the Bloch vertex families

Supplement `S-sec:symbols` ("Symbols"): the operators of the levels are composites of families in
the fields with fixed operators, such as the gauge parameter `φ` and the lift `H` at `U = 1`.  A
family constant in the fields `z`, commuting with the translations and with the fibre symbol `c₀`,
is a Bloch vertex family with the symbols `BlochVertexSymbols.const c₀`: its vertices vanish
(`complexDerivMap_const`, `complexDeriv₂Map_const` in `Core/ComplexDerivLinear.lean`).  The
rules on the one-point cell are in `Core/VertexFamilyConst.lean`.

## Main statements

* `HasBlochVertexSymbolsOn.const`, `IsBlochVertexFamilyOn.zero`, `IsBlochVertexFamilyOn.const`: the
  constants, on every reading of the symbols.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The vertices at the Bloch waves of a family constant in the fields have the symbols `0`**
(`complexDerivMap_const`, `complexDeriv₂Map_const`). -/
theorem HasBlochVertexSymbolsOn.const (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasBlochVertexSymbolsOn R L l c c' cz e e' ez (fun a q _ ↦ C a q) 0 0 0 0 where
  vertex _ := (IsTorusSymbolOn.const _ _ _ _ 0).congr
    (fun _ _ _ ↦ by rw [complexDerivMap_const, LinearMap.zero_apply, blochFibre_zero])
    fun _ _ ↦ rfl
  vertex' _ := (IsTorusSymbolOn.const _ _ _ _ 0).congr
    (fun _ _ _ ↦ by rw [complexDerivMap_const, LinearMap.zero_apply, blochFibre_zero])
    fun _ _ ↦ rfl
  vertex₀ _ := (IsTorusSymbolOn.const _ _ _ _ 0).congr
    (fun _ _ _ ↦ by rw [complexDerivMap_const, LinearMap.zero_apply, blochFibre_zero])
    fun _ _ ↦ rfl
  vertex₂ _ _ := (IsTorusSymbolOn.const _ _ _ _ 0).congr
    (fun _ _ _ ↦ by rw [complexDeriv₂Map_const, LinearMap.zero_apply, LinearMap.zero_apply,
      blochFibre_zero]) fun _ _ ↦ rfl

namespace IsBlochVertexFamilyOn

/-- **The zero family is a Bloch vertex family with the symbols `0`.** -/
theorem zero (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a))) :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun _ _ _ ↦ 0) 0 where
  toIsCovariantFamilyOn := .zero hρ hσ
  isComplexification_field := hζ
  hasBlochVertexSymbols := HasBlochVertexSymbolsOn.const fun _ _ ↦ 0

variable [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]

/-- **The rule for families constant in the fields**: if the maps `C_a(q)` commute with the
translations and have the fibre symbol `c₀`, then `z ↦ C_a(q)` is a Bloch vertex family with the
symbols `const c₀`: the symbol `c₀` at `0` (`IsCovariantFamilyOn.const`), and no vertices
(`HasBlochVertexSymbolsOn.const`). -/
theorem const (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun a q _ ↦ C a q)
      (BlochVertexSymbols.const c₀) where
  toIsCovariantFamilyOn := .const hρ hσ hC hc₀
  isComplexification_field := hζ
  hasBlochVertexSymbols := HasBlochVertexSymbolsOn.const C

end IsBlochVertexFamilyOn

end CoreLean.WilsonLoop
