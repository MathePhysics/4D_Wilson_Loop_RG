module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The symbols of a family of maps and of its vertices

Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols") and `S-prop:bare-polarisation`,
Step 2: a family `b ↦ A(b)` of maps of the fields of the tori has, on the momenta, a symbol
`f₀(p')` at `b = 0` and the symbols `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of its vertices of
first order at the plane waves and at the conjugate plane waves and of second order
(`HasVertexSymbols`).  The families of the bare functional are built from those of `D`, `Dᵀ` and
`𝐇` by sums, composites, inverses and constants, and the four symbols of the result are given by
the same operations on the symbols of the factors.  This file bundles the four symbols
(`VertexSymbols`) and defines these operations on them, so that the symbols of a composite family
are a small term, `τ.comp σ`, whose components are read off by `simp`.

## Main definitions

* `VertexSymbols E D V' D' W'`: the symbol at `0` and the three symbols of the vertices, from the
  functions `D → V'` on the cell `D` to the functions `D' → W'` on the cell `D'`, the vertices
  being indexed by the field values in `E`; an additive group under the componentwise
  operations.
* `VertexSymbols.const c₀`: the symbols of a constant family, with the symbol `c₀` at `0`.
* `VertexSymbols.comp τ σ`: the symbols of the composite, by the Leibniz rules with the factors
  at their quasi-momenta (Supplement `S-eq:vertex-symbols`).
* `VertexSymbols.inverse σ g₀`: the symbols of the inverse, given its symbol `g₀` at `0`.
* `VertexSymbols.withSymbolZero σ g₀`, `VertexSymbols.withVertexSymbols σ t₁ t₁' t₂`: the
  symbols with the symbol at `0`, or the symbols of the vertices, replaced.

## Implementation notes

The rules that families with these symbols obey are `IsVertexFamilyAlong.comp`,
`IsVertexFamilyAlong.add`, `IsVertexFamilyAlong.add_const`, `IsVertexFamilyAlong.inverse`, …
(`Core/VertexFamily.lean`).  Bundling the symbols keeps the statements of nested composites small:
written out as functions, the symbols of a composite repeat those of the factors, and nested
composites grow exponentially.

A named composite of symbols is read through its projection lemmas (`foo_f₀`, `foo_s₁`, …), which
rewrite it one level down, to the operations on its factors; these lemmas are proved by `rw`, not
by `rfl`, so that `simp` uses them as rewrites and never leaves the kernel a definitional
unfolding of a large composite to check.

## References

* Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`
  (Step 2).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Function

/-- **The symbols of a family of maps and of its vertices** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`, "Symbols"): the symbol `f₀(p')` of the family at `b = 0` and the symbols
`s₁(p', p)_{νX}`, `s₁'(p', p)_{μX}`, `s₂(p', p)_{μνX}` of its vertices of first order at the plane
waves and at the conjugate plane waves and of second order, as functions of the momenta `p'` of
the fibre and `p` of the plane wave, maps from the functions `D → V'` on the cell `D` to the
functions `D' → W'` on the cell `D'` (`HasVertexSymbols`, `IsVertexFamily`).

The cells are written as function types, as in `HasVertexSymbols`, so that the instances on them
are those of `V'` and `W'` wherever the symbols are formed. -/
@[ext]
structure VertexSymbols (E D V' D' W' : Type*) [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
    [Module ℂ W'] where
  /-- The symbol of the family at `b = 0`. -/
  f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices of first order at the plane waves, from `p'` to `p' + p`. -/
  s₁ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices of first order at the conjugate plane waves, from `p'` to
  `p' - p`. -/
  s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices of second order. -/
  s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-! ### The additive group -/

section AddCommGroup

/-- The four symbols as a tuple, the injection along which the group structure is transported. -/
def toProd (s : VertexSymbols E D V' D' W') :
    (EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → (D → V') →ₗ[ℂ] (D' → W')) ×
      (EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
        (D → V') →ₗ[ℂ] (D' → W')) :=
  (s.f₀, s.s₁, s.s₁', s.s₂)

/-- `toProd` is injective. -/
theorem toProd_injective : Injective (toProd : VertexSymbols E D V' D' W' → _) := by
  rintro ⟨⟩ ⟨⟩ h
  simp_all [toProd]

instance : Zero (VertexSymbols E D V' D' W') := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (VertexSymbols E D V' D' W') := ⟨fun s t ↦ ⟨s.f₀ + t.f₀, s.s₁ + t.s₁, s.s₁' + t.s₁',
  s.s₂ + t.s₂⟩⟩
instance : Neg (VertexSymbols E D V' D' W') := ⟨fun s ↦ ⟨-s.f₀, -s.s₁, -s.s₁', -s.s₂⟩⟩
instance : Sub (VertexSymbols E D V' D' W') := ⟨fun s t ↦ ⟨s.f₀ - t.f₀, s.s₁ - t.s₁, s.s₁' - t.s₁',
  s.s₂ - t.s₂⟩⟩
instance : SMul ℕ (VertexSymbols E D V' D' W') :=
  ⟨fun n s ↦ ⟨n • s.f₀, n • s.s₁, n • s.s₁', n • s.s₂⟩⟩
instance : SMul ℤ (VertexSymbols E D V' D' W') :=
  ⟨fun n s ↦ ⟨n • s.f₀, n • s.s₁, n • s.s₁', n • s.s₂⟩⟩

/-- The symbols form an additive group under the componentwise operations. -/
instance : AddCommGroup (VertexSymbols E D V' D' W') :=
  toProd_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

variable (s t : VertexSymbols E D V' D' W')

@[simp] theorem zero_f₀ : (0 : VertexSymbols E D V' D' W').f₀ = 0 := rfl
@[simp] theorem zero_s₁ : (0 : VertexSymbols E D V' D' W').s₁ = 0 := rfl
@[simp] theorem zero_s₁' : (0 : VertexSymbols E D V' D' W').s₁' = 0 := rfl
@[simp] theorem zero_s₂ : (0 : VertexSymbols E D V' D' W').s₂ = 0 := rfl
@[simp] theorem add_f₀ : (s + t).f₀ = s.f₀ + t.f₀ := rfl
@[simp] theorem add_s₁ : (s + t).s₁ = s.s₁ + t.s₁ := rfl
@[simp] theorem add_s₁' : (s + t).s₁' = s.s₁' + t.s₁' := rfl
@[simp] theorem add_s₂ : (s + t).s₂ = s.s₂ + t.s₂ := rfl
@[simp] theorem neg_f₀ : (-s).f₀ = -s.f₀ := rfl
@[simp] theorem neg_s₁ : (-s).s₁ = -s.s₁ := rfl
@[simp] theorem neg_s₁' : (-s).s₁' = -s.s₁' := rfl
@[simp] theorem neg_s₂ : (-s).s₂ = -s.s₂ := rfl
@[simp] theorem sub_f₀ : (s - t).f₀ = s.f₀ - t.f₀ := rfl
@[simp] theorem sub_s₁ : (s - t).s₁ = s.s₁ - t.s₁ := rfl
@[simp] theorem sub_s₁' : (s - t).s₁' = s.s₁' - t.s₁' := rfl
@[simp] theorem sub_s₂ : (s - t).s₂ = s.s₂ - t.s₂ := rfl

end AddCommGroup

/-! ### Constants, composites and inverses -/

/-- **The symbols of a constant family** with the symbol `c₀` at `0`: its vertices vanish. -/
def const (c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    VertexSymbols E D V' D' W' :=
  ⟨c₀, 0, 0, 0⟩

section Const

variable (c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W'))

@[simp] theorem const_f₀ : (const c₀ : VertexSymbols E D V' D' W').f₀ = c₀ := rfl
@[simp] theorem const_s₁ : (const c₀ : VertexSymbols E D V' D' W').s₁ = 0 := rfl
@[simp] theorem const_s₁' : (const c₀ : VertexSymbols E D V' D' W').s₁' = 0 := rfl
@[simp] theorem const_s₂ : (const c₀ : VertexSymbols E D V' D' W').s₂ = 0 := rfl

end Const

@[simp]
theorem const_zero : (const 0 : VertexSymbols E D V' D' W') = 0 := rfl

theorem const_add (c₀ c₀' : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    (const (c₀ + c₀') : VertexSymbols E D V' D' W') = const c₀ + const c₀' := by
  ext <;> simp

/-- **The symbols of a composite** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): the
symbols of `b ↦ Γ(b) F(b)` from those `τ` of `Γ` and `σ` of `F`, by the Leibniz rules with each
factor at its quasi-momentum (`HasVertexSymbolsAlong.comp`):
* `g₀(p') f₀(p')` at `0`;
* `t₁(p', p) f₀(p') + g₀(p' + p) s₁(p', p)` at the plane waves;
* `t₁'(p', p) f₀(p') + g₀(p' - p) s₁'(p', p)` at the conjugate plane waves;
* `t₂(p', p) f₀(p') + t₁'(p' + p, p) s₁(p', p) + t₁(p' - p, p) s₁'(p', p) + g₀(p') s₂(p', p)`
  for the vertices of second order. -/
@[simps]
def comp (τ : VertexSymbols E D' W' D'' U') (σ : VertexSymbols E D V' D' W') :
    VertexSymbols E D V' D'' U' where
  f₀ p' := τ.f₀ p' ∘ₗ σ.f₀ p'
  s₁ p' p ν X := τ.s₁ p' p ν X ∘ₗ σ.f₀ p' + τ.f₀ (p' + p) ∘ₗ σ.s₁ p' p ν X
  s₁' p' p μ X := τ.s₁' p' p μ X ∘ₗ σ.f₀ p' + τ.f₀ (p' - p) ∘ₗ σ.s₁' p' p μ X
  s₂ p' p μ ν X := τ.s₂ p' p μ ν X ∘ₗ σ.f₀ p' + τ.s₁' (p' + p) p μ X ∘ₗ σ.s₁ p' p ν X +
    τ.s₁ (p' - p) p ν X ∘ₗ σ.s₁' p' p μ X + τ.f₀ p' ∘ₗ σ.s₂ p' p μ ν X

/-- **The symbols of an inverse** (Supplement `S-prop:bare-polarisation`, Step 2): the symbols
of `b ↦ A(b)⁻¹` from those `σ` of `A` and the symbol `g₀` of the inverse at `0`, by the expansion
of the inverse (`HasVertexSymbolsAlong.inverse`):
* `-g₀(p' + p) s₁(p', p) g₀(p')` at the plane waves;
* `-g₀(p' - p) s₁'(p', p) g₀(p')` at the conjugate plane waves;
* `g₀ s₁' g₀ s₁ g₀ + g₀ s₁ g₀ s₁' g₀ - g₀ s₂ g₀`, with the internal lines at `p' ± p`, for the
  vertices of second order. -/
@[simps]
def inverse (σ : VertexSymbols E D V' D' W')
    (g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')) :
    VertexSymbols E D' W' D V' where
  f₀ := g₀
  s₁ p' p ν X := -(g₀ (p' + p) ∘ₗ σ.s₁ p' p ν X ∘ₗ g₀ p')
  s₁' p' p μ X := -(g₀ (p' - p) ∘ₗ σ.s₁' p' p μ X ∘ₗ g₀ p')
  s₂ p' p μ ν X := g₀ p' ∘ₗ σ.s₁' (p' + p) p μ X ∘ₗ g₀ (p' + p) ∘ₗ σ.s₁ p' p ν X ∘ₗ g₀ p' +
    g₀ p' ∘ₗ σ.s₁ (p' - p) p ν X ∘ₗ g₀ (p' - p) ∘ₗ σ.s₁' p' p μ X ∘ₗ g₀ p' -
    g₀ p' ∘ₗ σ.s₂ p' p μ ν X ∘ₗ g₀ p'

/-- The symbols with the symbol at `0` replaced by `g₀`, the vertices kept: the form in which a
symbol at `0` read off the factors is replaced by a simpler one, equal to it off the singular
points (`IsVertexFamilyAlong.congr_symbol_zero`). -/
@[simps -fullyApplied]
def withSymbolZero (σ : VertexSymbols E D V' D' W')
    (g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    VertexSymbols E D V' D' W' :=
  { σ with f₀ := g₀ }

/-- The symbols with the symbols of the vertices replaced by `t₁`, `t₁'`, `t₂`, the symbol at `0`
kept: the twin of `withSymbolZero`, for symbols of the vertices given in another form
(`IsVertexFamilyAlong.withVertexSymbols`). -/
@[simps -fullyApplied]
def withVertexSymbols (σ : VertexSymbols E D V' D' W')
    (t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W'))
    (t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')) :
    VertexSymbols E D V' D' W' :=
  { σ with s₁ := t₁, s₁' := t₁', s₂ := t₂ }

@[simp]
theorem withVertexSymbols_self (σ : VertexSymbols E D V' D' W') :
    σ.withVertexSymbols σ.s₁ σ.s₁' σ.s₂ = σ :=
  rfl

@[simp]
theorem withSymbolZero_self (σ : VertexSymbols E D V' D' W') : σ.withSymbolZero σ.f₀ = σ := rfl

theorem comp_const_const (c₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U'))
    (c₀' : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    (const c₀ : VertexSymbols E D' W' D'' U').comp (const c₀') =
      const fun p' ↦ c₀ p' ∘ₗ c₀' p' := by
  ext <;> simp

end VertexSymbols

end CoreLean.WilsonLoop
