module

public import CoreLean.WilsonLoop.Core.VertexCalculusSmul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMapSMul
public import CoreLean.WilsonLoop.Core.VertexFamily

/-!
# Real multiples of covariant families and of vertex families

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: the operators of a step are linear
combinations with real coefficients of composites of local operators, such as the form
`Δ = ½(β + βᵀ)` with `β = (Q G₁ Q^*)⁻¹ - 𝖺 - 2 H₁ h C̃^{(2)} 𝐉 + 𝐆^{(2)}`.  A real multiple
`b ↦ r A(b)` of a family is covariant and of class `C²` with it, and its symbols are the complex
multiples `(r : ℂ) f₀`, `(r : ℂ) s₁`, … of those of `A`, the complex extension of `r A` being
`(r : ℂ) Ã`.  With the rules for sums (`IsCovariantFamilyOn.add`, `IsVertexFamilyAlong.add`)
these are the rules of the real linear combinations.

## Main statements

* `IsCovariantFamilyOn.const_smul`: the rule of the covariant families for real multiples
  (`Representation.IsCovariantNear.const_smul`, `RealForm.extendHom_real_smul`).
* `IsVertexFamilyAlong.const_smul`: the rule of the vertex families for real multiples, from that
  of the symbols of the vertices (`HasVertexSymbolsAlong.const_smul`, `Core.VertexCalculusSmul`).

The symbols of vertex families (`VertexSymbols`) form a complex vector space under the
componentwise operations.

## Implementation notes

The complex vector space of `VertexSymbols` belongs in `Core/VertexSymbols.lean`, next to its
additive group, where it would be transported along the private injection `toProd` of that file.
It is here, with an injection of its own, so that the many modules downstream of `VertexSymbols`
are not rebuilt; it is to be moved there with the next batched move.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Finset Representation

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Covariant families -/

section CovariantFamily

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  [ContinuousConstSMul ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' V W Z : α → Type*}
  {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
  {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}

/-- **The rule for real multiples**: if `A` is a covariant family with the symbol `f₀` at `0`,
then `z ↦ r A(z)` is a covariant family with the symbol `(r : ℂ) f₀` at `0`. -/
theorem IsCovariantFamilyOn.const_smul (h : IsCovariantFamilyOn R L l c c' e e' ζ ρ σ A f₀)
    (r : ℝ) :
    IsCovariantFamilyOn R L l c c' e e' ζ ρ σ (fun a q z ↦ r • A a q z) ((r : ℂ) • f₀) :=
  { isComplexification_left := h.isComplexification_left
    isComplexification_right := h.isComplexification_right
    isCovariantNear := h.isCovariantNear.mono fun _ ha q ↦ (ha q).const_smul r
    contDiffAt := h.contDiffAt.mono fun _ ha q ↦ (ha q).const_smul r
    symbol_zero := (h.symbol_zero.const_smul (r : ℂ)).congr (fun a q' q ↦ by
      rw [ContinuousLinearMap.toLinearMap_smul, RealForm.extendHom_real_smul, blochFibre_smul])
      fun _ _ ↦ rfl }

end CovariantFamily

/-! ### The symbols of vertex families form a complex vector space -/

namespace VertexSymbols

variable {E D V' D' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

instance : SMul ℂ (VertexSymbols E D V' D' W') :=
  ⟨fun z s ↦ ⟨z • s.f₀, z • s.s₁, z • s.s₁', z • s.s₂⟩⟩

variable (z : ℂ) (s : VertexSymbols E D V' D' W')

@[simp] theorem smul_f₀ : (z • s).f₀ = z • s.f₀ := rfl
@[simp] theorem smul_s₁ : (z • s).s₁ = z • s.s₁ := rfl
@[simp] theorem smul_s₁' : (z • s).s₁' = z • s.s₁' := rfl
@[simp] theorem smul_s₂ : (z • s).s₂ = z • s.s₂ := rfl

/-- The four symbols as a tuple, additively: the injection along which the complex vector space
structure is transported. -/
def toProdAddMonoidHom : VertexSymbols E D V' D' W' →+
    (EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
        (D → V') →ₗ[ℂ] (D' → W')) where
  toFun s := (s.f₀, s.s₁, s.s₁', s.s₂)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `toProdAddMonoidHom` is injective. -/
theorem toProdAddMonoidHom_injective :
    Function.Injective (toProdAddMonoidHom : VertexSymbols E D V' D' W' →+ _) := by
  rintro ⟨⟩ ⟨⟩ h
  simp_all [toProdAddMonoidHom]

/-- The symbols form a complex vector space under the componentwise operations. -/
instance : Module ℂ (VertexSymbols E D V' D' W') :=
  toProdAddMonoidHom_injective.module ℂ toProdAddMonoidHom fun _ _ ↦ rfl

end VertexSymbols

/-! ### Vertex families -/

section VertexFamily

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  [ContinuousConstSMul ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
  {s : VertexSymbols E D V' D' W'}

/-- **The rule for real multiples** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `A`
is a vertex family with the symbols `s`, then `b ↦ r A(b)` is a vertex family with the symbols
`(r : ℂ) s` (`IsCovariantFamilyOn.const_smul`, `HasVertexSymbolsAlong.const_smul`). -/
theorem IsVertexFamilyAlong.const_smul (h : IsVertexFamilyAlong l c c' e e' ρ σ A s) (r : ℝ) :
    IsVertexFamilyAlong l c c' e e' ρ σ (fun a q b ↦ r • A a q b) ((r : ℂ) • s) :=
  { toIsCovariantFamilyAlong := h.toIsCovariantFamilyAlong.const_smul r
    hasVertexSymbols := h.hasVertexSymbols.const_smul r }

end VertexFamily

end CoreLean.WilsonLoop
