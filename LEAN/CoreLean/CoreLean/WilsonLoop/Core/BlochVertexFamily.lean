module

public import CoreLean.WilsonLoop.Core.BlochVertexAdjoint
public import CoreLean.WilsonLoop.Core.BlochVertexComap

/-!
# Bloch vertex families: the calculus of the symbols of the vertices at the Bloch waves

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: the operators of a step, such as
`Γ = C^* Δ C`, are composites and transposes of families `z ↦ A(z)` of maps of the `ℓ²` fields of
the coarse lattice indexed by a field `z` of a finer lattice, and the symbols of their vertices at
the Bloch waves follow along.  Each rule needs, besides the symbols of the vertices of the factors
(`HasBlochVertexSymbolsOn`), that the factors be covariant near `0` under the translations, of
class `C²` at `0`, and that their values at `0` have fibre symbols (`IsCovariantFamilyOn`, whose
rules are proved once in `Core/CovariantFamily.lean`).  A **Bloch vertex family**
(`IsBlochVertexFamilyOn`, on a reading of the singular shifts; `IsBlochVertexFamilyAlong` off the
singular points) extends these data by the symbols of the vertices at the Bloch waves, with the
five symbols bundled as `BlochVertexSymbols`, so that the rules are dot calls whose symbols are
the operations of `BlochVertexSymbols`, as `IsVertexFamilyAlong` does for the families of the
fields of the coarse lattice itself:

* `IsBlochVertexFamilyOn.comp`: `z ↦ Γ(z) F(z)` has the symbols `t.comp s`
  (`HasBlochVertexSymbolsOn.comp`, `IsCovariantFamilyOn.comp`);
* `IsBlochVertexFamilyOn.inverse`: `z ↦ A(z)⁻¹` has the symbols `s.inverse g₀`, `g₀` the fibre
  symbol of the inverse at `0` (`HasBlochVertexSymbolsOn.inverse`);
* `IsBlochVertexFamilyOn.adjoint`: `z ↦ A(z)ᵀ` has the symbols `s.adjoint eZ e₀ e₀'`
  (`HasBlochVertexSymbolsOn.adjoint`, `IsCovariantFamilyOn.adjoint`).

The covariance and the smoothness are asked eventually along the filter only: the families of the
steps are those of tori of large side.

On the bonds of the torus of the translations with the one-point cell of each direction, the
plane waves are Bloch waves, and a Bloch vertex family is a vertex family with the symbols read at
the values `e_ν ⊗ X` on the cell (`IsBlochVertexFamilyAlong.isVertexFamilyAlong`), compatibly with
the operations of the symbols.

## Main definitions

* `BlochVertexSymbols`: the symbol at `0` and the four symbols of the vertices at the Bloch waves,
  with `BlochVertexSymbols.comp`, `BlochVertexSymbols.inverse`, `BlochVertexSymbols.adjoint` and
  `BlochVertexSymbols.withSymbolZero`.
* `BlochVertexSymbols.toVertexSymbols eE`: on the one-point cell, the symbols at the plane waves.
* `IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s`: `A` is a Bloch vertex family along `l`
  on the reading `R`, `L` of the singular shifts, a covariant family (`IsCovariantFamilyOn`) with
  the symbols `s` of its vertices (`HasBlochVertexSymbolsOn`).
* `IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s`: the reading off the singular points;
  `IsBlochFibreFamilyAlong`: the reading everywhere, at every pair of labels.

## Main statements

* `IsBlochVertexFamilyOn.comp`, `IsBlochVertexFamilyAlong.comp`, `IsBlochFibreFamilyAlong.comp`:
  the rule for composites.
* `IsBlochVertexFamilyOn.inverse`, `IsBlochVertexFamilyAlong.inverse`: the rule for inverses.
* `IsBlochVertexFamilyOn.adjoint`, `IsBlochVertexFamilyAlong.adjoint`,
  `IsBlochFibreFamilyAlong.adjoint`: the rule for transposes.
* `IsBlochVertexFamilyOn.withSymbolZero`, `IsBlochVertexFamilyOn.filter_mono`,
  `IsBlochVertexFamilyOn.mono`: the symbol at `0` may be replaced by any other, the filter by a
  finer one and the reading by a smaller one.
* `IsBlochVertexFamilyAlong.isVertexFamilyAlong`: on the one-point cell a Bloch vertex family is a
  vertex family; `BlochVertexSymbols.toVertexSymbols_comp`, `…_inverse`, `…_adjoint`,
  `…_withSymbolZero`: compatibly with the operations of the symbols.

## Implementation notes

The symbols are bundled, as for `IsVertexFamilyAlong`: the symbols of a composite written out
repeat those of its factors.  The rules are proved on every reading of the singular shifts
(`IsShiftReading`); those off the singular points and at every pair of labels are their cases at
`isShiftReading_torusSymbolRegularSet` and `isShiftReading_univ`, stated so that dot calls on
`IsBlochVertexFamilyAlong` and `IsBlochFibreFamilyAlong` need no reading.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The symbols -/

/-- **The symbols of a Bloch vertex family** (Supplement `S-eq:vertex-symbols`): the fibre
symbol `f₀(p')` of the value at `0`, and the symbols of the vertices at the Bloch waves with the
values `u` on the cell (`HasBlochVertexSymbolsOn`): `g₁(p', p) u` at those of `q`,
`g₁'(p', p) u` at those of `-q`, `g₁₀(p') u` at those of `0`, and `g₂(p', p) u u'` for the
second derivative at those of `-q` and `q`. -/
@[ext]
structure BlochVertexSymbols (Dz Z' D V' D' W' : Type*) [AddCommGroup Z'] [Module ℂ Z']
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] where
  /-- The fibre symbol of the family at `z = 0`. -/
  f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices at the Bloch waves of `q`. -/
  g₁ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices at the Bloch waves of `-q`. -/
  g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices at the Bloch waves of `0`. -/
  g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')
  /-- The symbols of the vertices of second order at the Bloch waves of `-q` and `q`. -/
  g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')

namespace BlochVertexSymbols

variable {Dz Z' D V' D' W' D'' U' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-- **The symbols of a composite** (Supplement `S-eq:vertex-symbols`): the symbols of
`z ↦ Γ(z) F(z)` from those `t` of `Γ` and `s` of `F`, by the Leibniz rules with each factor at
its quasi-momentum (`HasBlochVertexSymbolsOn.comp`):
* `g₀(p') f₀(p')` at `0`;
* `t₁(p', p) u f₀(p') + g₀(p' + p) s₁(p', p) u` at the Bloch waves of `q`;
* `t₁'(p', p) u f₀(p') + g₀(p' - p) s₁'(p', p) u` at those of `-q`;
* `t₁₀(p') u f₀(p') + g₀(p') s₁₀(p') u` at those of `0`;
* `t₂(p', p) u u' f₀(p') + t₁'(p' + p, p) u s₁(p', p) u' + t₁(p' - p, p) u' s₁'(p', p) u +
  g₀(p') s₂(p', p) u u'` for the vertices of second order. -/
@[simps]
def comp (t : BlochVertexSymbols Dz Z' D' W' D'' U') (s : BlochVertexSymbols Dz Z' D V' D' W') :
    BlochVertexSymbols Dz Z' D V' D'' U' where
  f₀ p' := t.f₀ p' ∘ₗ s.f₀ p'
  g₁ p' p := LinearMap.lcomp ℂ _ (s.f₀ p') ∘ₗ t.g₁ p' p +
    LinearMap.llcomp ℂ _ _ _ (t.f₀ (p' + p)) ∘ₗ s.g₁ p' p
  g₁' p' p := LinearMap.lcomp ℂ _ (s.f₀ p') ∘ₗ t.g₁' p' p +
    LinearMap.llcomp ℂ _ _ _ (t.f₀ (p' - p)) ∘ₗ s.g₁' p' p
  g₁₀ p' := LinearMap.lcomp ℂ _ (s.f₀ p') ∘ₗ t.g₁₀ p' +
    LinearMap.llcomp ℂ _ _ _ (t.f₀ p') ∘ₗ s.g₁₀ p'
  g₂ p' p := (t.g₂ p' p).compr₂ (LinearMap.lcomp ℂ _ (s.f₀ p')) +
    (LinearMap.llcomp ℂ _ _ _).compl₁₂ (t.g₁' (p' + p) p) (s.g₁ p' p) +
    ((LinearMap.llcomp ℂ _ _ _).compl₁₂ (t.g₁ (p' - p) p) (s.g₁' p' p)).flip +
    (s.g₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (t.f₀ p'))

/-- **The symbols of the inverses** (`HasBlochVertexSymbolsOn.inverse`): the symbols of
`z ↦ A(z)⁻¹` from those `s` of `A` and the fibre symbol `g₀` of the inverse at `0`, by the
expansion of the inverse with each factor at its quasi-momentum:
* `g₀(p')` at `0`;
* `-g₀(p' + p) s₁(p', p) u g₀(p')` at the Bloch waves of `q`;
* `-g₀(p' - p) s₁'(p', p) u g₀(p')` at those of `-q`;
* `-g₀(p') s₁₀(p') u g₀(p')` at those of `0`;
* `g₀(p') s₁'(p' + p, p) u g₀(p' + p) s₁(p', p) u' g₀(p') +
  g₀(p') s₁(p' - p, p) u' g₀(p' - p) s₁'(p', p) u g₀(p') - g₀(p') s₂(p', p) u u' g₀(p')` for the
  vertices of second order. -/
@[simps]
def inverse (g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V'))
    (s : BlochVertexSymbols Dz Z' D V' D' W') : BlochVertexSymbols Dz Z' D' W' D V' where
  f₀ := g₀
  g₁ p' p := -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s.g₁ p' p)
  g₁' p' p := -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
    s.g₁' p' p)
  g₁₀ p' := -(LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s.g₁₀ p')
  g₂ p' p := (LinearMap.llcomp ℂ _ _ _).compl₁₂
      (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s.g₁' (p' + p) p)
      (LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s.g₁ p' p) +
    ((LinearMap.llcomp ℂ _ _ _).compl₁₂
      (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s.g₁ (p' - p) p)
      (LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s.g₁' p' p)).flip -
    (s.g₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p'))

/-- The symbols with the symbol at `0` replaced by `g₀`, the vertices kept
(`IsBlochVertexFamilyOn.withSymbolZero`; `VertexSymbols.withSymbolZero`). -/
@[simps -fullyApplied]
def withSymbolZero (s : BlochVertexSymbols Dz Z' D V' D' W')
    (g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    BlochVertexSymbols Dz Z' D V' D' W' :=
  { s with f₀ := g₀ }

@[simp]
theorem withSymbolZero_self (s : BlochVertexSymbols Dz Z' D V' D' W') :
    s.withSymbolZero s.f₀ = s :=
  rfl

variable {Z₀ E₀ E₀' V₀ W₀ : Type*} [AddCommGroup Z₀] [Module ℝ Z₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀'] [AddCommGroup V₀]
  [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [Fintype D] [Fintype D']

/-- **The symbols of the transposes** (`HasBlochVertexSymbolsOn.adjoint`): the symbols of
`z ↦ A(z)ᵀ` from those `s` of `A`, with `T^*` the adjoint for the extended inner products of the
cells (`RealForm.adjoint`) and `ū` the conjugate of the values on the cell along `eZ`
(`RealForm.conjAdjoint`, `RealForm.conjAdjoint₂`):
* `f₀(p')^*` at `0`;
* `u ↦ g₁'(p' + p, p)(ū)^*` at the Bloch waves of `q`;
* `u ↦ g₁(p' - p, p)(ū)^*` at those of `-q`;
* `u ↦ g₁₀(p')(ū)^*` at those of `0`;
* `(u, u') ↦ g₂(p', p)(ū', ū)^*` for the vertices of second order. -/
@[simps]
def adjoint (eZ : RealForm Z₀ Z') (e₀ : RealForm E₀ V₀) (e₀' : RealForm E₀' W₀)
    (s : BlochVertexSymbols Dz Z' D V₀ D' W₀) : BlochVertexSymbols Dz Z' D' W₀ D V₀ where
  f₀ p' := (RealForm.piLp (fun _ : D ↦ e₀) 2).adjoint (RealForm.piLp (fun _ : D' ↦ e₀') 2)
    (s.f₀ p')
  g₁ p' p := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₁' (p' + p) p)
  g₁' p' p := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₁ (p' - p) p)
  g₁₀ p' := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₁₀ p')
  g₂ p' p := (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint₂ (RealForm.piLp (fun _ : D ↦ e₀) 2)
    (RealForm.piLp (fun _ : D' ↦ e₀') 2) (s.g₂ p' p).flip

end BlochVertexSymbols

/-! ### Bloch vertex families -/

section Def

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

/-- **A Bloch vertex family on a reading of the singular shifts** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`): families `A_a(q)` of maps, indexed by the fields `z` of a finer
lattice, of the real fields of the tori `(ℤ/K_a)^4`, along a filter `l` on the indices `a`, between
representations `ρ`, `σ` of the translations complexified along `e`, `e'`, the translations `ζ` of
the fields `z` complexified along `ez`, which are eventually along `l` covariant near `0` under the
translations and of class `C²` at `0`, whose values at `0` have the fibre symbol `s.f₀(p')` on the
reading `R {0}` (`IsCovariantFamilyOn`), and whose vertices at the Bloch waves have the symbols
`s.g₁`, `s.g₁'`, `s.g₁₀`, `s.g₂` on the readings `R` of their singular shifts
(`HasBlochVertexSymbolsOn`), with the condition `L` on the labels.  These are the data of the
rules for composites, inverses and transposes (`IsBlochVertexFamilyOn.comp`,
`IsBlochVertexFamilyOn.inverse`, `IsBlochVertexFamilyOn.adjoint`). -/
structure IsBlochVertexFamilyOn
    (R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (L : ∀ a, Site (K a) → Site (K a) → Prop) (l : Filter α)
    (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ez : ∀ a, RealForm (Z a) (Yz a → Z'))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a))
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a))
    (A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a) (s : BlochVertexSymbols Dz Z' D V' D' W') : Prop
    extends toIsCovariantFamilyOn : IsCovariantFamilyOn (R {0}) L l c c' e e' ζ ρ σ A s.f₀ where
  /-- The translations of the complex fields `z` complexify `ζ`. -/
  isComplexification_field :
    ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a))
  /-- The vertices at the Bloch waves have the symbols `s.g₁`, `s.g₁'`, `s.g₁₀`, `s.g₂`. -/
  hasBlochVertexSymbols : HasBlochVertexSymbolsOn R L l c c' cz e e' ez A s.g₁ s.g₁' s.g₁₀ s.g₂

/-- **A Bloch vertex family** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): a
Bloch vertex family on the reading off the singular points (`IsBlochVertexFamilyOn` on
`torusSymbolRegularSet` and `TorusSymbolRegularLabels`): its values at `0` have the fibre symbol
`s.f₀(p')` off the cosets `ℤψ_q` (`IsCovariantFamilyAlong`), and its vertices at the Bloch waves
have the symbols `s.g₁`, `s.g₁'`, `s.g₁₀`, `s.g₂` (`HasBlochVertexSymbolsAlong`). -/
abbrev IsBlochVertexFamilyAlong (l : Filter α) (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ez : ∀ a, RealForm (Z a) (Yz a → Z'))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a))
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a))
    (A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a) (s : BlochVertexSymbols Dz Z' D V' D' W') : Prop :=
  IsBlochVertexFamilyOn torusSymbolRegularSet (TorusSymbolRegularLabels K) l c c' cz e e' ez ζ ρ σ
    A s

/-- **A Bloch vertex family with symbols at every pair of labels** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`): `IsBlochVertexFamilyOn` read everywhere, with continuous symbols
(`HasBlochVertexFibresAlong`).  The local operators are such families, and by the rules so are the
operators formed from them by composites, transposes and inverses, if the inverted symbols are
invertible at every momentum, `p' ≡ 0` included.  The continuity at `p' ≡ 0` is for a fixed cell: no
bound is uniform in the number of the steps. -/
abbrev IsBlochFibreFamilyAlong (l : Filter α)
    (c : ∀ a, FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a))
    (cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ez : ∀ a, RealForm (Z a) (Yz a → Z'))
    (ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a))
    (ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a))
    (σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a))
    (A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a) (s : BlochVertexSymbols Dz Z' D V' D' W') : Prop :=
  IsBlochVertexFamilyOn (fun _ ↦ Set.univ) (fun _ _ _ ↦ True) l c c' cz e e' ez ζ ρ σ A s

end Def

/-! ### The symbol at `0`, the filter and the reading -/

section Basic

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
  {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

namespace IsBlochVertexFamilyOn

/-- **The symbol at `0` of a Bloch vertex family may be replaced by any symbol at `0` of the
family** (`IsCovariantFamilyOn.withSymbolZero`). -/
theorem withSymbolZero (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (A a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ g₀ p') :
    IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A (s.withSymbolZero g₀) where
  toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.withSymbolZero hg₀
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := h.hasBlochVertexSymbols

/-- **A Bloch vertex family along a filter is a Bloch vertex family along every finer filter**
(`IsCovariantFamilyOn.filter_mono`, `HasBlochVertexSymbolsOn.filter_mono`). -/
theorem filter_mono (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s) {l' : Filter α}
    (hl : l' ≤ l) : IsBlochVertexFamilyOn R L l' c c' cz e e' ez ζ ρ σ A s where
  toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.filter_mono hl
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := h.hasBlochVertexSymbols.filter_mono hl

/-- **A Bloch vertex family on a reading is one on every smaller reading**
(`IsTorusSymbolOn.mono`, `HasBlochVertexSymbolsOn.mono`). -/
theorem mono (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    {R' : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L' : ∀ a, Site (K a) → Site (K a) → Prop} (hR : ∀ S, R' S ⊆ R S)
    (hL : ∀ a q' q, L' a q' q → L a q' q) :
    IsBlochVertexFamilyOn R' L' l c c' cz e e' ez ζ ρ σ A s where
  toIsCovariantFamilyOn :=
    { h.toIsCovariantFamilyOn with symbol_zero := h.symbol_zero.mono (hR _) hL }
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := h.hasBlochVertexSymbols.mono hR hL

end IsBlochVertexFamilyOn

/-- **The values at `0` of a Bloch vertex family are a covariant family** off the singular points:
`IsBlochVertexFamilyOn.toIsCovariantFamilyOn` read as `IsCovariantFamilyAlong`, so that dot notation
reaches the `IsCovariantFamilyAlong` API. -/
theorem IsBlochVertexFamilyAlong.toIsCovariantFamilyAlong
    (h : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s) :
    IsCovariantFamilyAlong l c c' e e' ζ ρ σ A s.f₀ :=
  h.toIsCovariantFamilyOn

/-- **A family with symbols at every pair of labels is a Bloch vertex family**, with the singular
points of the one-loop integrands (`IsBlochVertexFamilyOn.mono`). -/
theorem IsBlochFibreFamilyAlong.isBlochVertexFamilyAlong
    (h : IsBlochFibreFamilyAlong l c c' cz e e' ez ζ ρ σ A s) :
    IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s :=
  h.mono (fun _ ↦ Set.subset_univ _) fun _ _ _ _ ↦ trivial

end Basic

/-! ### The rule for composites -/

section Comp

variable {D D' D'' Dz V' W' U' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup Z'] [Module ℂ Z']
  [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U'] [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' Yz V W U Z : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {e'' : ∀ a, RealForm (U a) (Y'' a → U')} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
  {π : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (U a)}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The rule for composites** (Supplement `S-eq:vertex-symbols`, `S-sec:symbols`): on a reading
of the singular shifts (`IsShiftReading`), if `F` and `Γ` are Bloch vertex families with the
symbols `s` and `t`, then `z ↦ Γ(z) F(z)` is a Bloch vertex family with the symbols `t.comp s`: the
symbol `g₀(p') f₀(p')` at `0` (`IsCovariantFamilyOn.comp`) and the symbols of the Leibniz rules for
its vertices (`HasBlochVertexSymbolsOn.comp`). -/
theorem IsBlochVertexFamilyOn.comp (hR : IsShiftReading K R L)
    {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a}
    {s : BlochVertexSymbols Dz Z' D V' D' W'} {t : BlochVertexSymbols Dz Z' D' W' D'' U'}
    (hΓ : IsBlochVertexFamilyOn R L l c' c'' cz e' e'' ez ζ σ π Γ t)
    (hF : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ F s) :
    IsBlochVertexFamilyOn R L l c c'' cz e e'' ez ζ ρ π (fun a q z ↦ (Γ a q z).comp (F a q z))
      (t.comp s) where
  toIsCovariantFamilyOn := hΓ.toIsCovariantFamilyOn.comp hF.toIsCovariantFamilyOn
  isComplexification_field := hF.isComplexification_field
  hasBlochVertexSymbols := HasBlochVertexSymbolsOn.comp (hvF := hF.hasBlochVertexSymbols) hR
    hF.isComplexification_field hF.isComplexification_left hF.isComplexification_right
    hF.isCovariantNear hF.contDiffAt hΓ.contDiffAt hF.symbol_zero hΓ.symbol_zero
    hΓ.hasBlochVertexSymbols

/-- **The rule for composites** off the singular points (`IsBlochVertexFamilyOn.comp`). -/
theorem IsBlochVertexFamilyAlong.comp {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    {t : BlochVertexSymbols Dz Z' D' W' D'' U'}
    (hΓ : IsBlochVertexFamilyAlong l c' c'' cz e' e'' ez ζ σ π Γ t)
    (hF : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ F s) :
    IsBlochVertexFamilyAlong l c c'' cz e e'' ez ζ ρ π (fun a q z ↦ (Γ a q z).comp (F a q z))
      (t.comp s) :=
  IsBlochVertexFamilyOn.comp (isShiftReading_torusSymbolRegularSet K) hΓ hF

/-- **The rule for composites** at every pair of labels (`IsBlochVertexFamilyOn.comp`). -/
theorem IsBlochFibreFamilyAlong.comp {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    {t : BlochVertexSymbols Dz Z' D' W' D'' U'}
    (hΓ : IsBlochFibreFamilyAlong l c' c'' cz e' e'' ez ζ σ π Γ t)
    (hF : IsBlochFibreFamilyAlong l c c' cz e e' ez ζ ρ σ F s) :
    IsBlochFibreFamilyAlong l c c'' cz e e'' ez ζ ρ π (fun a q z ↦ (Γ a q z).comp (F a q z))
      (t.comp s) :=
  IsBlochVertexFamilyOn.comp (isShiftReading_univ K) hΓ hF

end Comp

/-! ### The rule for inverses -/

section Inverse

variable {D D' Dz V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  [Finite D] [Finite D']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Yz V W Z : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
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

/-- **The rule for inverses** (Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`,
"Symbols"): on a reading of the singular shifts (`IsShiftReading`), if `A` is a Bloch vertex family
with the symbols `s`, eventually invertible at `0`, and the fibres of the complex extensions of the
inverses at `0` have the symbol `g₀`, then `z ↦ A(z)⁻¹` is a Bloch vertex family with the symbols
`s.inverse g₀` (`HasBlochVertexSymbolsOn.inverse`).  This is `IsVertexFamilyAlong.inverse` for
the families of the fields of a finer lattice. -/
theorem IsBlochVertexFamilyOn.inverse (hR : IsShiftReading K R L)
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    (hA₀ : ∀ᶠ a in l, ∀ q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolOn l K (R {0}) L (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p') :
    IsBlochVertexFamilyOn R L l c' c cz e' e ez ζ σ ρ (fun a q z ↦ (A a q z).inverse)
      (s.inverse g₀) where
  toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.inverse hA₀ hg₀
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := HasBlochVertexSymbolsOn.inverse (hv := h.hasBlochVertexSymbols) hR
    h.isComplexification_field h.isComplexification_left h.isComplexification_right
    h.isCovariantNear h.contDiffAt hA₀ hg₀

/-- **The rule for inverses** off the singular points (`IsBlochVertexFamilyOn.inverse`). -/
theorem IsBlochVertexFamilyAlong.inverse {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s)
    (hA₀ : ∀ᶠ a in l, ∀ q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p') :
    IsBlochVertexFamilyAlong l c' c cz e' e ez ζ σ ρ (fun a q z ↦ (A a q z).inverse)
      (s.inverse g₀) :=
  IsBlochVertexFamilyOn.inverse (isShiftReading_torusSymbolRegularSet K) h hA₀ hg₀

end Inverse

/-! ### The rule for transposes -/

section Adjoint

variable {D D' Dz E₀ E₀' Z₀ V₀ W₀ Z' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup Z'] [Module ℂ Z']
  [TopologicalSpace ((D → V₀) →ₗ[ℂ] (D' → W₀))] [IsModuleTopology ℂ ((D → V₀) →ₗ[ℂ] (D' → W₀))]
  [TopologicalSpace ((D' → W₀) →ₗ[ℂ] (D → V₀))] [IsModuleTopology ℂ ((D' → W₀) →ₗ[ℂ] (D → V₀))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz : α → Type*}
  [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Yz a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' W₀} {eZ : RealForm Z₀ Z'}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Yz a → Z₀)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The rule for transposes** (implicit in Supplement `S-sec:symbols`, "Symbols", and
`S-eq:vertex-symbols`): on a reading of the singular shifts (`IsShiftReading`), if `A` is a Bloch
vertex family of maps of the `ℓ²` fields of the tori with the symbols `s`, between representations
complexified to the translations (hence unitary,
`RealForm.IsComplexification.isUnitary_of_translation`), then its transposes `z ↦ A(z)ᵀ` are a
Bloch vertex family with the symbols `s.adjoint eZ e₀ e₀'`: the symbol `f₀(p')^*` at `0`
(`IsCovariantFamilyOn.adjoint`) and the adjoints of the symbols of the vertices at the
conjugate values (`HasBlochVertexSymbolsOn.adjoint`). -/
theorem IsBlochVertexFamilyOn.adjoint (hR : IsShiftReading K R L)
    {A : ∀ a, Site (K a) → (Yz a → Z₀) →
      (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
    {s : BlochVertexSymbols Dz Z' D V₀ D' W₀}
    (h : IsBlochVertexFamilyOn R L l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ ρ σ A s) :
    IsBlochVertexFamilyOn R L l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ σ ρ (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z)) (s.adjoint eZ e₀ e₀') where
  toIsCovariantFamilyOn := h.toIsCovariantFamilyOn.adjoint
  isComplexification_field := h.isComplexification_field
  hasBlochVertexSymbols := HasBlochVertexSymbolsOn.adjoint (h := h.hasBlochVertexSymbols) hR
    h.isComplexification_field h.isComplexification_left h.isComplexification_right
    h.isCovariantNear h.contDiffAt

/-- **The rule for transposes** off the singular points (`IsBlochVertexFamilyOn.adjoint`). -/
theorem IsBlochVertexFamilyAlong.adjoint
    {A : ∀ a, Site (K a) → (Yz a → Z₀) →
      (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
    {s : BlochVertexSymbols Dz Z' D V₀ D' W₀}
    (h : IsBlochVertexFamilyAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ ρ σ A s) :
    IsBlochVertexFamilyAlong l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ σ ρ (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z)) (s.adjoint eZ e₀ e₀') :=
  IsBlochVertexFamilyOn.adjoint (isShiftReading_torusSymbolRegularSet K) h

/-- **The rule for transposes** at every pair of labels (`IsBlochVertexFamilyOn.adjoint`). -/
theorem IsBlochFibreFamilyAlong.adjoint
    {A : ∀ a, Site (K a) → (Yz a → Z₀) →
      (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}
    {s : BlochVertexSymbols Dz Z' D V₀ D' W₀}
    (h : IsBlochFibreFamilyAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ ρ σ A s) :
    IsBlochFibreFamilyAlong l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      ζ σ ρ (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z)) (s.adjoint eZ e₀ e₀') :=
  IsBlochVertexFamilyOn.adjoint (isShiftReading_univ K) h

end Adjoint

/-! ### Bloch vertex families on the one-point cell are vertex families

On the bonds of the torus of the translations, with the one-point cell of each direction (the
chart `(FundamentalChart.self _).prodSnd (Fin 4)`), the plane waves are the Bloch waves with the
values `e_ν ⊗ X` on the cell, so a Bloch vertex family there is a vertex family. -/

section OnePointCell

/-- **The values `e_ν ⊗ X` of the plane waves on the one-point cell are real**: their conjugate
along the real form is themselves (`RealForm.conjₛₗ_incl`). -/
theorem _root_.RealForm.pi_conjₛₗ_planeWaveCell {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℂ E'] (eE : RealForm E E') (ν : Fin 4) (X : E) :
    (RealForm.pi fun _ : Fin 4 × Unit ↦ eE).conjₛₗ (planeWaveCell eE ν X) =
      planeWaveCell eE ν X := by
  funext d
  rw [RealForm.pi_conjₛₗ_apply, planeWaveCell, LinearMap.map_smulₛₗ, RealForm.conjₛₗ_incl]
  congr 1
  rcases eq_or_ne d.1 ν with h | h
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

namespace BlochVertexSymbols

variable {E E' D V' D' W' D'' U' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
  [Module ℂ E'] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U']
  [Module ℂ U'] (eE : RealForm E E')

/-- **The symbols at the plane waves of the bonds of the torus of the translations** (Supplement
`S-eq:vertex-symbols`): on the one-point cell of each direction, the plane wave `e_ν ψ_q ⊗ X` is
the Bloch wave of `ψ_q` with the values `e_ν ⊗ X` (`planeWaveCell`), so the symbols of the
vertices at the Bloch waves read at these values are the symbols of the vertices at the plane
waves (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong`). -/
@[simps]
def toVertexSymbols (s : BlochVertexSymbols (Fin 4 × Unit) E' D V' D' W') :
    VertexSymbols E D V' D' W' where
  f₀ := s.f₀
  s₁ p' p ν X := s.g₁ p' p (planeWaveCell eE ν X)
  s₁' p' p μ X := s.g₁' p' p (planeWaveCell eE μ X)
  s₂ p' p μ ν X := s.g₂ p' p (planeWaveCell eE μ X) (planeWaveCell eE ν X)

/-- The symbols of a composite at the plane waves are those of the composite of the symbols at
the plane waves (`BlochVertexSymbols.comp`, `VertexSymbols.comp`). -/
theorem toVertexSymbols_comp (t : BlochVertexSymbols (Fin 4 × Unit) E' D' W' D'' U')
    (s : BlochVertexSymbols (Fin 4 × Unit) E' D V' D' W') :
    (t.comp s).toVertexSymbols eE = (t.toVertexSymbols eE).comp (s.toVertexSymbols eE) :=
  rfl

/-- The symbols of an inverse at the plane waves are those of the inverse of the symbols at the
plane waves (`BlochVertexSymbols.inverse`, `VertexSymbols.inverse`). -/
theorem toVertexSymbols_inverse (g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V'))
    (s : BlochVertexSymbols (Fin 4 × Unit) E' D V' D' W') :
    (s.inverse g₀).toVertexSymbols eE = (s.toVertexSymbols eE).inverse g₀ :=
  rfl

/-- The symbols of the transposes at the plane waves are the transposes of the symbols at the
plane waves (`BlochVertexSymbols.adjoint`, `VertexSymbols.adjoint`): the values `e_ν ⊗ X` are
real (`RealForm.pi_conjₛₗ_planeWaveCell`). -/
theorem toVertexSymbols_adjoint {E₀ E₀' V₀ W₀ : Type*} [Fintype D] [Fintype D']
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀] (e₀ : RealForm E₀ V₀)
    (e₀' : RealForm E₀' W₀) (s : BlochVertexSymbols (Fin 4 × Unit) E' D V₀ D' W₀) :
    (s.adjoint eE e₀ e₀').toVertexSymbols eE = (s.toVertexSymbols eE).adjoint e₀ e₀' := by
  ext1 <;> funext <;>
    simp only [toVertexSymbols, adjoint, VertexSymbols.adjoint, RealForm.conjAdjoint_apply,
      RealForm.conjAdjoint₂_apply, LinearMap.flip_apply, RealForm.pi_conjₛₗ_planeWaveCell]

/-- The symbols at the plane waves with the symbol at `0` replaced are those with the symbol at
`0` replaced (`BlochVertexSymbols.withSymbolZero`, `VertexSymbols.withSymbolZero`). -/
@[simp]
theorem toVertexSymbols_withSymbolZero (s : BlochVertexSymbols (Fin 4 × Unit) E' D V' D' W')
    (g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')) :
    (s.withSymbolZero g₀).toVertexSymbols eE = (s.toVertexSymbols eE).withSymbolZero g₀ :=
  rfl

end BlochVertexSymbols

variable {D D' E E' V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' V W : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}

/-- **A Bloch vertex family on the one-point cell is a vertex family**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): on the product chart of the bonds
`(μ, x)` with the one-point cell of each direction and the translations of the bond fields, the
covariant family is the same and the symbols of the vertices at the plane waves are those at the
Bloch waves read at the values `e_ν ⊗ X` on the cell (`BlochVertexSymbols.toVertexSymbols`,
`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong`). -/
theorem IsBlochVertexFamilyAlong.isVertexFamilyAlong {eE : RealForm E E'}
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {s : BlochVertexSymbols (Fin 4 × Unit) E' D V' D' W'}
    (h : IsBlochVertexFamilyAlong l c c'
      (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) e e'
      (fun a ↦ RealForm.pi fun _ : Fin 4 × Site (K a) ↦ eE)
      (fun a ↦ translation ℝ E (Site (K a)) (Fin 4 × Site (K a))) ρ σ A s) :
    IsVertexFamilyAlong l c c' e e' ρ σ A (s.toVertexSymbols eE) where
  toIsCovariantFamilyAlong := h.toIsCovariantFamilyOn
  hasVertexSymbols := HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong eE h.hasBlochVertexSymbols

end OnePointCell

end CoreLean.WilsonLoop
