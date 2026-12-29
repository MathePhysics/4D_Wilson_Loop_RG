module

public import CoreLean.WilsonLoop.Core.BlochVertexSymbolsOn

/-!
# The fibre symbols of the vertices of composites, inverses and transposes

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-prop:bare-polarisation`,
Step 2.  The fibres of the vertices at the Bloch waves of the local operators have fibre symbols,
continuous everywhere and read at every pair of labels (`HasBlochVertexFibresAlong`); so have
those of their composites, of their inverses where the inverted fibre symbol is defined at every
momentum, and of their transposes.  The symbols are those of the rules for the symbols of the
vertices (`HasBlochVertexSymbolsAlong.comp`, `HasBlochVertexSymbolsAlong.inverse`,
`HasBlochVertexSymbolsAlong.adjoint`, with the operations `BlochVertexSymbols.comp`, `.inverse`,
`.adjoint`): both are the rules on a reading of the singular shifts
(`HasBlochVertexSymbolsOn.comp`, `.inverse`, `.adjoint`, `.neg`, `.add_const`, `.const_sub`,
`Core/BlochVertexSymbolsOn.lean`), here on the reading everywhere, at every pair of labels
(`isShiftReading_univ`).

These are the rules by which the projection `Π(X) = 1 - Q(X)ᵀ(Q(X)Q(X)ᵀ)⁻¹Q(X)` of the criticality
map inherits fibre symbols from the average `Q(X)`, whose fibre at the labels `q' ∈ ℤq` enters
the cross terms `DΠ(0)[a](DJ(0)b)` of the second derivative of the criticality map.

## Main statements

* `HasBlochVertexFibresAlong.comp`: the fibre symbols of the vertices of a composite.
* `HasBlochVertexFibresAlong.inverse`: the fibre symbols of the vertices of the inverses.
* `HasBlochVertexFibresAlong.adjoint`: the fibre symbols of the vertices of the transposes.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:bare-polarisation`.
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Composites -/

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

/-- **The fibre symbols of the vertices of a composite** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`): if the vertices at the Bloch waves of `F` and `Γ` have the fibre symbols `s`
and `t` (`HasBlochVertexFibresAlong`), their values at `0` the fibre symbols `f₀(p')` and
`g₀(p')`, `F` is covariant near `0` under the translations and both are of class `C²` at `0`,
then the vertices of `z ↦ Γ(z) F(z)` have the fibre symbols of the Leibniz rules, those of
`HasBlochVertexSymbolsAlong.comp`, at every pair of labels
(`IsTorusSymbolOn.blochFibre_complexDerivMap_comp`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_comp`). -/
theorem HasBlochVertexFibresAlong.comp
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a}
    (hF : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (F a q) 0)
    (hF₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0)
    (hΓ₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (Γ a q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      ((e' a).extendHom (e'' a) (Γ a q 0 : W a →ₗ[ℝ] U a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D' → W') →ₗ[ℂ] (D'' → U')}
    (hvF : HasBlochVertexFibresAlong l c c' cz e e' ez F s₁ s₁' s₁₀ s₂)
    (hvΓ : HasBlochVertexFibresAlong l c' c'' cz e' e'' ez Γ t₁ t₁' t₁₀ t₂) :
    HasBlochVertexFibresAlong l c c'' cz e e'' ez (fun a q z ↦ (Γ a q z).comp (F a q z))
      (fun p' p ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁ p' p +
        LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ s₁ p' p)
      (fun p' p ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁' p' p +
        LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ s₁' p' p)
      (fun p' ↦ LinearMap.lcomp ℂ _ (f₀ p') ∘ₗ t₁₀ p' +
        LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁₀ p')
      (fun p' p ↦ (t₂ p' p).compr₂ (LinearMap.lcomp ℂ _ (f₀ p')) +
        (LinearMap.llcomp ℂ _ _ _).compl₁₂ (t₁' (p' + p) p) (s₁ p' p) +
        ((LinearMap.llcomp ℂ _ _ _).compl₁₂ (t₁ (p' - p) p) (s₁' p' p)).flip +
        (s₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p'))) :=
  HasBlochVertexSymbolsOn.comp (hvF := hvF) (isShiftReading_univ K) hζ hρ hσ hF hF₂ hΓ₂ hf₀
      hg₀ hvΓ

end Comp

/-! ### Inverses -/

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

/-- **The fibre symbols of the vertices of the inverses** (Supplement `S-prop:bare-polarisation`,
Step 2; `S-sec:symbols`, "Symbols"): if the vertices at the Bloch waves of `A` have the fibre
symbols `s` (`HasBlochVertexFibresAlong`), `A` is covariant near `0` under the translations and of
class `C²` at `0` with `A_a(q)(0)` invertible, and the inverses at `0` have the fibre symbol
`g₀(p')` at every label, then the vertices of `z ↦ A(z)⁻¹` have the fibre symbols of the expansion
of the inverse, those of `HasBlochVertexSymbolsAlong.inverse`, at every pair of labels
(`IsTorusSymbolOn.blochFibre_complexDerivMap_inverse`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_inverse`).  For the inverses of local operators,
`g₀(p')` is the inverse of their fibre symbol, which must be invertible at every momentum. -/
theorem HasBlochVertexFibresAlong.inverse
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    (hA : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    (hA₀ : ∀ᶠ a in l, ∀ q, (A a q 0).IsInvertible)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg₀ : IsTorusFibreSymbolAlong l K (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      ((e' a).extendHom (e a) ((A a q 0).inverse : W a →ₗ[ℝ] V a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hv : HasBlochVertexFibresAlong l c c' cz e e' ez A s₁ s₁' s₁₀ s₂) :
    HasBlochVertexFibresAlong l c' c cz e' e ez (fun a q z ↦ (A a q z).inverse)
      (fun p' p ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s₁ p' p))
      (fun p' p ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
        s₁' p' p))
      (fun p' ↦ -(LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s₁₀ p'))
      (fun p' p ↦ (LinearMap.llcomp ℂ _ _ _).compl₁₂
          (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁' (p' + p) p)
          (LinearMap.llcomp ℂ _ _ _ (g₀ (p' + p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ s₁ p' p) +
        ((LinearMap.llcomp ℂ _ _ _).compl₁₂
          (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ s₁ (p' - p) p)
          (LinearMap.llcomp ℂ _ _ _ (g₀ (p' - p)) ∘ₗ LinearMap.lcomp ℂ _ (g₀ p') ∘ₗ
            s₁' p' p)).flip -
        (s₂ p' p).compr₂ (LinearMap.llcomp ℂ _ _ _ (g₀ p') ∘ₗ LinearMap.lcomp ℂ _ (g₀ p'))) :=
  HasBlochVertexSymbolsOn.inverse (hv := hv) (isShiftReading_univ K) hζ hρ hσ hA hA₂ hA₀ hg₀

end Inverse

/-! ### Transposes -/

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
  {A : ∀ a, Site (K a) → (Yz a → Z₀) →
    (PiLp 2 fun _ : Y a ↦ E₀) →L[ℝ] (PiLp 2 fun _ : Y' a ↦ E₀')}

/-- **The fibre symbols of the vertices of the transposes** (implicit in Supplement
`S-sec:symbols`, "Symbols", and `S-eq:vertex-symbols`): if the family `A` of maps of the `ℓ²`
fields of the tori, between representations complexified to the translations, is covariant near
`0` and of class `C²` there, and its vertices at the Bloch waves have the fibre symbols `g₁`,
`g₁'`, `g₁₀`, `g₂`, then the vertices of its transposes `z ↦ A(z)ᵀ` have the fibre symbols of
`HasBlochVertexSymbolsAlong.adjoint`, at every pair of labels
(`IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint`): the conjugate of a Bloch wave of `ψ_q` is
the Bloch wave of `ψ_{-q}` (`RealForm.pi_conjₛₗ_blochWave_planeWave`). -/
theorem HasBlochVertexFibresAlong.adjoint
    (hζ : ∀ a, (RealForm.pi fun _ : Yz a ↦ eZ).IsComplexification (ζ a)
      (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ W₀ (Site (K a)) (Y' a)))
    (hA : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (A a q) 0)
    (hA₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (A a q) 0)
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V₀) →ₗ[ℂ] (D' → W₀)}
    (h : HasBlochVertexFibresAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) A
      g₁ g₁' g₁₀ g₂) :
    HasBlochVertexFibresAlong l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ)
      (fun a q z ↦ ContinuousLinearMap.adjoint (A a q z))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁' (p' + p) p))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁ (p' - p) p))
      (fun p' ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₁₀ p'))
      (fun p' p ↦ (RealForm.pi fun _ : Dz ↦ eZ).conjAdjoint₂ (RealForm.piLp (fun _ : D ↦ e₀) 2)
        (RealForm.piLp (fun _ : D' ↦ e₀') 2) (g₂ p' p).flip) :=
  HasBlochVertexSymbolsOn.adjoint (h := h) (isShiftReading_univ K) hζ hρ hσ hA hA₂

end Adjoint

end CoreLean.WilsonLoop
