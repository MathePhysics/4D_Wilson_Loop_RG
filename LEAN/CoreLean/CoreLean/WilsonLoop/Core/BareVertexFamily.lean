module

public import CoreLean.WilsonLoop.Core.BareFamilyCovariance
public import CoreLean.WilsonLoop.Core.VertexFamily

/-!
# The vertex families of the bare torus

Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols` ("Symbols"): the families
`b ↦ A(e^{ib})` of the bare torus (`bareMapFamily`, `bareFamily`) of the maps `A` of the
configurations which are covariant under the translations (`IsTranslationCovariant`) are vertex
families (`IsVertexFamily`) as soon as they are of class `C²` at `0`, the fibres of `A(1)` have a
symbol and their vertices have symbols: the covariance near `0` is
`IsTranslationCovariant.isCovariantNear_bareMapFamily`, and the value at `0` is `A(1)`
(`bareMapFamily_zero`).

The spaces of the fields are inner product spaces, whose normed space structure is the one of the
families of the bare torus; stating the vertex families through these constructors fixes it once,
so that the rules of `IsVertexFamily` compose the families without unifying the instances.

## Main statements

* `isVertexFamily_bareMapFamily`, `isVertexFamily_bareFamily`: the families of covariant maps and
  operators of the configurations are vertex families.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
  {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  {Y Y' V W : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)] [∀ K : ℕ+, AddAction (Site K) (Y' K)]
  [∀ K, NormedAddCommGroup (V K)] [∀ K, InnerProductSpace ℝ (V K)] [∀ K, FiniteDimensional ℝ (V K)]
  [∀ K, NormedAddCommGroup (W K)] [∀ K, InnerProductSpace ℝ (W K)]
  {c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K)}
  {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}

/-- **The family of a covariant map of the configurations is a vertex family** (Supplement
`S-prop:bare-polarisation`, Step 2): if the maps `A_K(q)` of the configurations of the bare torus
are covariant under the translations, the families `b ↦ A_K(q)(e^{ib})` are of class `C²` at `0`,
the fibres of `A_K(q)(1)` have the symbol `s.f₀` and the vertices have the symbols `s.s₁`,
`s.s₁'`, `s.s₂`, then the families are a vertex family with the symbols `s`
(`IsTranslationCovariant.isCovariantNear_bareMapFamily`, `bareMapFamily_zero`). -/
theorem isVertexFamily_bareMapFamily [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
    {c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K)}
    {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')} {e' : ∀ K : ℕ+, RealForm (W K) (Y' K → W')}
    {σ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (W K)}
    {A : ∀ K : ℕ+, Site K → Config N K → V K →ₗ[ℝ] W K}
    {s : VertexSymbols (LieSpace hG) D V' D' W'}
    (hρ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    (hσ : ∀ K, (e' K).IsComplexification (σ K) (translation ℂ W' (Site K) (Y' K)))
    (hA : ∀ (K : ℕ+) q, IsTranslationCovariant (AddMonoidHom.id (Site K)) (ρ K) (σ K) (A K q))
    (hA₂ : ∀ K q, ContDiffAt ℝ 2 (bareMapFamily hG (A K q)) 0)
    (hf₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c' K) (planeWave q')
      ((e K).extendHom (e' K) (A K q 1))) fun p' _ ↦ s.f₀ p')
    (hv : HasVertexSymbols c c' e e' (fun K q ↦ bareMapFamily hG (A K q)) s.s₁ s.s₁' s.s₂) :
    IsVertexFamily c c' e e' ρ σ (fun K q ↦ bareMapFamily hG (A K q)) s where
  isComplexification_left := hρ
  isComplexification_right := hσ
  isCovariantNear := .of_forall fun K q ↦ (hA K q).isCovariantNear_bareMapFamily hG
  contDiffAt := .of_forall hA₂
  symbol_zero := hf₀.congr (fun K _ q ↦ by rw [bareMapFamily_zero]; rfl) fun _ _ ↦ rfl
  hasVertexSymbols := hv

/-- **The family of a covariant operator of the configurations is a vertex family**
(`isVertexFamily_bareMapFamily` for the operators, `bareFamily`). -/
theorem isVertexFamily_bareFamily [TopologicalSpace ((D → V') →ₗ[ℂ] (D → V'))]
    {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')}
    {A : ∀ K : ℕ+, Site K → Config N K → Module.End ℝ (V K)}
    {s : VertexSymbols (LieSpace hG) D V' D V'}
    (hρ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    (hA : ∀ (K : ℕ+) q, IsTranslationCovariant (AddMonoidHom.id (Site K)) (ρ K) (ρ K) (A K q))
    (hA₂ : ∀ K q, ContDiffAt ℝ 2 (bareFamily hG (A K q)) 0)
    (hf₀ : IsTorusSymbolOf {0} (fun K q' q ↦ blochFibre (c K) (c K) (planeWave q')
      ((e K).extend (A K q 1))) fun p' _ ↦ s.f₀ p')
    (hv : HasVertexSymbols c c e e (fun K q ↦ bareFamily hG (A K q)) s.s₁ s.s₁' s.s₂) :
    IsVertexFamily c c e e ρ ρ (fun K q ↦ bareFamily hG (A K q)) s :=
  isVertexFamily_bareMapFamily hG hρ hρ hA hA₂ (by simpa only [RealForm.extendHom_self]) hv

end CoreLean.WilsonLoop
