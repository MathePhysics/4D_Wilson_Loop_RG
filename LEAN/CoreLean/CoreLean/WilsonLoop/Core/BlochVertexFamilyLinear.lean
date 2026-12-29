module

public import CoreLean.WilsonLoop.Core.BlochVertexFamily
public import CoreLean.WilsonLoop.Core.BlochVertexSymbolsOn
public import CoreLean.WilsonLoop.Core.ComplexDerivLinear
public import CoreLean.WilsonLoop.Core.VertexFamilySMul

/-!
# Real linear combinations of Bloch vertex families

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: the operators of a step are real
linear combinations of composites of local operators and of inverses, such as the form
`Δ^{(j)} = ½(β + βᵀ)` with `β = (Q G₁ Q^*)⁻¹ - 𝖺 - 2 H₁ h C̃^{(2)} 𝐉 + 𝐆^{(2)}`.  The derivatives at
the complex fields of a sum, a negative, a real multiple and a sum with a constant are the sums,
negatives and multiples of the derivatives (`complexDerivMap_add`, `complexDeriv₂Map_add`, …), so
the symbols of the vertices at the Bloch waves follow the same operations, on every reading of the
symbols (`HasBlochVertexSymbolsOn.add`, …, `Core/BlochVertexSymbolsOn.lean`), and with the rules of
the covariant families (`IsCovariantFamilyOn.add`, `IsCovariantFamilyOn.const_smul`, …)
these are the rules of the Bloch vertex families for real linear combinations.

## Main definitions

* The componentwise complex vector space of the symbols `BlochVertexSymbols`, and
  `BlochVertexSymbols.const c₀`, the symbols of a constant family.

## Main statements

* `IsBlochVertexFamilyOn.add`, `.neg`, `.sub`, `.const_smul`, `.add_const`, `.const_sub`: the
  rules of the Bloch vertex families.
* `BlochVertexSymbols.toVertexSymbols_add`, `…_neg`, `…_sub`, `…_smul`, `…_const`: on the one-point
  cell, compatibly with the symbols of the vertex families.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The symbols form a complex vector space -/

namespace BlochVertexSymbols

variable {Dz Z' D V' D' W' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

section Module

/-- The five symbols as a tuple, the injection along which the group structure is transported. -/
def toProd (s : BlochVertexSymbols Dz Z' D V' D' W') :
    (EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
        (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
        (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
        (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')) :=
  (s.f₀, s.g₁, s.g₁', s.g₁₀, s.g₂)

/-- `toProd` is injective. -/
theorem toProd_injective :
    Function.Injective (toProd : BlochVertexSymbols Dz Z' D V' D' W' → _) := by
  rintro ⟨⟩ ⟨⟩ h
  simp_all [toProd]

instance : Zero (BlochVertexSymbols Dz Z' D V' D' W') := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add (BlochVertexSymbols Dz Z' D V' D' W') :=
  ⟨fun s t ↦ ⟨s.f₀ + t.f₀, s.g₁ + t.g₁, s.g₁' + t.g₁', s.g₁₀ + t.g₁₀, s.g₂ + t.g₂⟩⟩
instance : Neg (BlochVertexSymbols Dz Z' D V' D' W') :=
  ⟨fun s ↦ ⟨-s.f₀, -s.g₁, -s.g₁', -s.g₁₀, -s.g₂⟩⟩
instance : Sub (BlochVertexSymbols Dz Z' D V' D' W') :=
  ⟨fun s t ↦ ⟨s.f₀ - t.f₀, s.g₁ - t.g₁, s.g₁' - t.g₁', s.g₁₀ - t.g₁₀, s.g₂ - t.g₂⟩⟩
instance : SMul ℕ (BlochVertexSymbols Dz Z' D V' D' W') :=
  ⟨fun n s ↦ ⟨n • s.f₀, n • s.g₁, n • s.g₁', n • s.g₁₀, n • s.g₂⟩⟩
instance : SMul ℤ (BlochVertexSymbols Dz Z' D V' D' W') :=
  ⟨fun n s ↦ ⟨n • s.f₀, n • s.g₁, n • s.g₁', n • s.g₁₀, n • s.g₂⟩⟩
instance : SMul ℂ (BlochVertexSymbols Dz Z' D V' D' W') :=
  ⟨fun z s ↦ ⟨z • s.f₀, z • s.g₁, z • s.g₁', z • s.g₁₀, z • s.g₂⟩⟩

/-- The symbols form an additive group under the componentwise operations. -/
instance : AddCommGroup (BlochVertexSymbols Dz Z' D V' D' W') :=
  toProd_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

variable (s t : BlochVertexSymbols Dz Z' D V' D' W') (z : ℂ)

@[simp] theorem zero_f₀ : (0 : BlochVertexSymbols Dz Z' D V' D' W').f₀ = 0 := rfl
@[simp] theorem zero_g₁ : (0 : BlochVertexSymbols Dz Z' D V' D' W').g₁ = 0 := rfl
@[simp] theorem zero_g₁' : (0 : BlochVertexSymbols Dz Z' D V' D' W').g₁' = 0 := rfl
@[simp] theorem zero_g₁₀ : (0 : BlochVertexSymbols Dz Z' D V' D' W').g₁₀ = 0 := rfl
@[simp] theorem zero_g₂ : (0 : BlochVertexSymbols Dz Z' D V' D' W').g₂ = 0 := rfl
@[simp] theorem add_f₀ : (s + t).f₀ = s.f₀ + t.f₀ := rfl
@[simp] theorem add_g₁ : (s + t).g₁ = s.g₁ + t.g₁ := rfl
@[simp] theorem add_g₁' : (s + t).g₁' = s.g₁' + t.g₁' := rfl
@[simp] theorem add_g₁₀ : (s + t).g₁₀ = s.g₁₀ + t.g₁₀ := rfl
@[simp] theorem add_g₂ : (s + t).g₂ = s.g₂ + t.g₂ := rfl
@[simp] theorem neg_f₀ : (-s).f₀ = -s.f₀ := rfl
@[simp] theorem neg_g₁ : (-s).g₁ = -s.g₁ := rfl
@[simp] theorem neg_g₁' : (-s).g₁' = -s.g₁' := rfl
@[simp] theorem neg_g₁₀ : (-s).g₁₀ = -s.g₁₀ := rfl
@[simp] theorem neg_g₂ : (-s).g₂ = -s.g₂ := rfl
@[simp] theorem sub_f₀ : (s - t).f₀ = s.f₀ - t.f₀ := rfl
@[simp] theorem sub_g₁ : (s - t).g₁ = s.g₁ - t.g₁ := rfl
@[simp] theorem sub_g₁' : (s - t).g₁' = s.g₁' - t.g₁' := rfl
@[simp] theorem sub_g₁₀ : (s - t).g₁₀ = s.g₁₀ - t.g₁₀ := rfl
@[simp] theorem sub_g₂ : (s - t).g₂ = s.g₂ - t.g₂ := rfl
@[simp] theorem smul_f₀ : (z • s).f₀ = z • s.f₀ := rfl
@[simp] theorem smul_g₁ : (z • s).g₁ = z • s.g₁ := rfl
@[simp] theorem smul_g₁' : (z • s).g₁' = z • s.g₁' := rfl
@[simp] theorem smul_g₁₀ : (z • s).g₁₀ = z • s.g₁₀ := rfl
@[simp] theorem smul_g₂ : (z • s).g₂ = z • s.g₂ := rfl

/-- The symbols form a complex vector space under the componentwise operations. -/
instance : Module ℂ (BlochVertexSymbols Dz Z' D V' D' W') :=
  toProd_injective.module ℂ { toFun := toProd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

end Module

/-- **The symbols of a constant family** with the symbol `c₀` at `0`: its vertices vanish. -/
def const (c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    BlochVertexSymbols Dz Z' D V' D' W' :=
  ⟨c₀, 0, 0, 0, 0⟩

section Const

variable (c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W'))

@[simp] theorem const_f₀ : (const c₀ : BlochVertexSymbols Dz Z' D V' D' W').f₀ = c₀ := rfl
@[simp] theorem const_g₁ : (const c₀ : BlochVertexSymbols Dz Z' D V' D' W').g₁ = 0 := rfl
@[simp] theorem const_g₁' : (const c₀ : BlochVertexSymbols Dz Z' D V' D' W').g₁' = 0 := rfl
@[simp] theorem const_g₁₀ : (const c₀ : BlochVertexSymbols Dz Z' D V' D' W').g₁₀ = 0 := rfl
@[simp] theorem const_g₂ : (const c₀ : BlochVertexSymbols Dz Z' D V' D' W').g₂ = 0 := rfl

end Const

@[simp]
theorem const_zero : (const 0 : BlochVertexSymbols Dz Z' D V' D' W') = 0 := rfl

theorem const_add (c₀ c₀' : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    (const (c₀ + c₀') : BlochVertexSymbols Dz Z' D V' D' W') = const c₀ + const c₀' := by
  ext <;> simp

/-! #### On the one-point cell -/

section OnePointCell

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℂ E']
  (eE : RealForm E E') (s t : BlochVertexSymbols (Fin 4 × Unit) E' D V' D' W') (z : ℂ)

/-- The symbols of a sum at the plane waves are the sums of the symbols at the plane waves. -/
@[simp]
theorem toVertexSymbols_add :
    (s + t).toVertexSymbols eE = s.toVertexSymbols eE + t.toVertexSymbols eE :=
  rfl

/-- The symbols of a negative at the plane waves are the negatives of the symbols. -/
@[simp]
theorem toVertexSymbols_neg : (-s).toVertexSymbols eE = -s.toVertexSymbols eE :=
  rfl

/-- The symbols of a difference at the plane waves are the differences of the symbols. -/
@[simp]
theorem toVertexSymbols_sub :
    (s - t).toVertexSymbols eE = s.toVertexSymbols eE - t.toVertexSymbols eE :=
  rfl

/-- The symbols of a multiple at the plane waves are the multiples of the symbols. -/
@[simp]
theorem toVertexSymbols_smul : (z • s).toVertexSymbols eE = z • s.toVertexSymbols eE :=
  rfl

/-- The symbols of a constant family at the plane waves are those of the constant family. -/
@[simp]
theorem toVertexSymbols_const (c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    (const c₀ : BlochVertexSymbols (Fin 4 × Unit) E' D V' D' W').toVertexSymbols eE =
      VertexSymbols.const c₀ :=
  rfl

end OnePointCell

end BlochVertexSymbols

/-! ### The rules of the Bloch vertex families for linear combinations -/

section Family

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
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
  {A B : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s t : BlochVertexSymbols Dz Z' D V' D' W'}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

namespace IsBlochVertexFamilyOn

/-- **The rule for sums** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `A` and `B` are
Bloch vertex families with the symbols `s` and `t`, then `z ↦ A(z) + B(z)` is a Bloch vertex
family with the symbols `s + t` (`IsCovariantFamilyOn.add`,
`HasBlochVertexSymbolsOn.add`). -/
theorem add (hA : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    (hB : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ B t) :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun a q z ↦ A a q z + B a q z) (s + t) :=
  have := IsModuleTopology.toContinuousAdd ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { toIsCovariantFamilyOn := hA.toIsCovariantFamilyOn.add hB.toIsCovariantFamilyOn
    isComplexification_field := hA.isComplexification_field
    hasBlochVertexSymbols :=
      hA.hasBlochVertexSymbols.add hA.contDiffAt hB.contDiffAt hB.hasBlochVertexSymbols }

/-- **The rule for negatives**: if `A` is a Bloch vertex family with the symbols `s`, then
`z ↦ -A(z)` is a Bloch vertex family with the symbols `-s`. -/
theorem neg (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s) :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun a q z ↦ -A a q z) (-s) :=
  have := IsModuleTopology.continuousNeg ℂ ((D → V') →ₗ[ℂ] (D' → W'))
  { toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.neg
    isComplexification_field := h.isComplexification_field
    hasBlochVertexSymbols := h.hasBlochVertexSymbols.neg }

/-- **The rule for differences** (`IsBlochVertexFamilyOn.add`, `IsBlochVertexFamilyOn.neg`):
if `A` and `B` are Bloch vertex families with the symbols `s` and `t`, then `z ↦ A(z) - B(z)` is a
Bloch vertex family with the symbols `s - t`. -/
theorem sub (hA : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    (hB : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ B t) :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun a q z ↦ A a q z - B a q z) (s - t) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

omit [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **The rule for real multiples** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): if `A` is
a Bloch vertex family with the symbols `s`, then `z ↦ r A(z)` is a Bloch vertex family with the
symbols `(r : ℂ) s` (`IsCovariantFamilyOn.const_smul`,
`HasBlochVertexSymbolsOn.const_smul`). -/
theorem const_smul [ContinuousConstSMul ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
    (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s) (r : ℝ) :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun a q z ↦ r • A a q z) ((r : ℂ) • s) where
  toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.const_smul r
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := h.hasBlochVertexSymbols.const_smul r

/-- **The rule for constants**: if `A` is a Bloch vertex family with the symbols `s` and the maps
`C_a(q)` commute with the translations and have the fibre symbol `c₀`, then `z ↦ A(z) + C` is a
Bloch vertex family with the symbols `s + const c₀`: the symbol `s.f₀(p') + c₀(p')` at `0`
(`IsCovariantFamilyOn.add_const`) and the same symbols of the vertices
(`HasBlochVertexSymbolsOn.add_const`). -/
theorem add_const (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun a q z ↦ A a q z + C a q)
      (s + BlochVertexSymbols.const c₀) where
  toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.add_const hC hc₀
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := by
    simpa only [BlochVertexSymbols.add_g₁, BlochVertexSymbols.add_g₁',
      BlochVertexSymbols.add_g₁₀, BlochVertexSymbols.add_g₂, BlochVertexSymbols.const_g₁,
      BlochVertexSymbols.const_g₁', BlochVertexSymbols.const_g₁₀, BlochVertexSymbols.const_g₂,
      add_zero] using h.hasBlochVertexSymbols.add_const C

/-- **The rule for a constant minus a family** (`IsBlochVertexFamilyOn.neg`,
`IsBlochVertexFamilyOn.add_const`): `z ↦ C - A(z)` has the symbols `const c₀ - s`. -/
theorem const_sub (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    {C : ∀ a, Site (K a) → V a →L[ℝ] W a}
    (hC : ∀ a q, (ρ a).IsIntertwiningMap (σ a) (C a q : V a →ₗ[ℝ] W a))
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (C a q : V a →ₗ[ℝ] W a))) fun p' _ ↦ c₀ p') :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ (fun a q z ↦ C a q - A a q z)
      (BlochVertexSymbols.const c₀ - s) := by
  simpa only [neg_add_eq_sub] using h.neg.add_const hC hc₀

end IsBlochVertexFamilyOn

end Family

end CoreLean.WilsonLoop
