module

public import CoreLean.WilsonLoop.Core.ComplexDerivCalculus
public import CoreLean.WilsonLoop.Core.TorusSymbolBlochFibre
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The calculus of the vertices of families of maps

Supplement `S-eq:vertex-symbols` and `S-sec:symbols`, "Symbols": the vertices `V¹`, `V²` of the
operators of the cosets are the first and second derivatives along `b ↦ e^{ib}` of products of
local operators, such as `D_Uᵀ D_U`.  This file computes the vertices of a composite
`b ↦ Γ(b) F(b)` of two families of maps from those of the factors, by the Leibniz rule, and the
symbols of its vertices from the symbols of those of the factors and of the factors at `b = 0`.

At the complex fields, the vertex of first order of the composite is
`(ΓF)~₁[w] = Γ̃₁[w] F̃(0) + Γ̃(0) F̃₁[w]` (`complexVertex_comp`), and that of second order is
`(ΓF)~₂[w, w'] = Γ̃₂[w, w'] F̃(0) + Γ̃₁[w] F̃₁[w'] + Γ̃₁[w'] F̃₁[w] + Γ̃(0) F̃₂[w, w']`
(`complexVertex₂_comp`): the vertices are the derivatives at the complex fields
`b ↦ w(b) X` (`complexVertex_eq_complexDerivMap`), so these are the Leibniz rules
`complexDerivMap_comp`, `complexDeriv₂Map_comp` (`Core/ComplexDerivCalculus.lean`).  A constant
added to a family does not change its vertices (`complexVertex_add_const`).

When the families are covariant under the translations, the vertex at a plane wave of `ψ` moves
the quasi-momenta by `ψ` (`isTwistedIntertwiningMap_complexVertex`, from
`isTwistedIntertwiningMap_complexDerivMap`), so the fibre of a product of
vertices is a product of fibres at shifted quasi-momenta
(`Representation.IsTwistedIntertwiningMap.blochFibre_comp`), and the symbols of the products are
products of symbols at shifted momenta (`IsTorusSymbolAlong.blochFibre_comp`).  The fibres of the
terms of the Leibniz rules and of the expansion of the inverse are the sums of these products
(`Representation.blochFibre_add`, `Representation.blochFibre_sub`), so their symbols are the sums
of the products of the symbols (`IsTorusSymbolAlong.blochFibre_leibniz`,
`IsTorusSymbolAlong.blochFibre_leibniz₂`, `IsTorusSymbolAlong.blochFibre_inverse`,
`IsTorusSymbolAlong.blochFibre_inverse₂`).  These rules hold for every reading of the symbols
(`IsTorusSymbolOn.blochFibre_comp`, …, `Core/TorusSymbolBlochFibre.lean`); here they are read
with the singular points of the one-loop integrands, which move with the shifts.  They are what
`HasVertexSymbolsAlong.inverse` (`Core/VertexInverse.lean`) and `HasBlochVertexSymbolsAlong.comp`,
`HasBlochVertexSymbolsAlong.inverse` (`Core/BlochVertexCalculus.lean`) use.  Together:

* `HasVertexSymbolsAlong.comp`: if the vertices of `F` and `Γ` have symbols
  (`HasVertexSymbolsAlong`, along a filter on the indices of the tori) and the fibres of `F̃(0)`,
  `Γ̃(0)` have the symbols `f₀(p')`, `g₀(p')`, then the vertices of `ΓF` have the symbols
  `t₁(p', p) f₀(p') + g₀(p' + p) s₁(p', p)`, and so on, with the internal lines of the composite
  at the shifted momenta;
* `HasVertexSymbolsAlong.add_const`: a constant added to the family keeps the symbols.

## Main statements

* `complexVertex_comp`, `complexVertex₂_comp`: the Leibniz rules for the vertices.
* `complexVertex_add_const`, `complexVertex₂_add_const`: constants have no vertices.
* `isTwistedIntertwiningMap_complexVertex`, `isTwistedIntertwiningMap_complexVertex₂`: the vertices
  of a covariant family at plane waves shift the quasi-momenta.
* `HasFibreSymbol.isTorusSymbolAlong`: a periodic fibre symbol is a symbol on the labels of the
  tori.
* `IsTorusSymbolAlong.blochFibre_comp`, `IsTorusSymbolAlong.blochFibre_comp_of_isIntertwiningMap`:
  the symbol of the fibres of a composite.
* `IsTorusSymbolAlong.blochFibre_leibniz`, `IsTorusSymbolAlong.blochFibre_leibniz₂`: the symbols of
  the fibres of the terms of the Leibniz rules.
* `IsTorusSymbolAlong.blochFibre_inverse`, `IsTorusSymbolAlong.blochFibre_inverse₂`: the symbols of
  the fibres of the terms of the expansion of the inverse.
* `isTwistedIntertwiningMap_complexVertex_planeWaveField`,
  `isTwistedIntertwiningMap_complexVertex_star_planeWaveField`,
  `isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField`,
  `isTwistedIntertwiningMap_extendHom_zero`: the shifts of the vertices at the plane waves.
* `IsTorusSymbolOn.blochFibre_extendHom_comp_zero`: the symbol of a composite at `0`.
* `HasVertexSymbolsAlong.comp`, `HasVertexSymbolsAlong.add_const`.

## References

* Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols"), `S-prop:bare-polarisation`.
-/

@[expose] public section

open Filter Finset Function Representation
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The Leibniz rules for the vertices -/

section Leibniz

variable {β E V W U V₁ W₁ U₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup U₁] [Module ℂ U₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) (e'' : RealForm U U₁)
  {F : (β → E) → V →L[ℝ] W} {Γ : (β → E) → W →L[ℝ] U}

/-- **The Leibniz rule for the vertices of first order** (Supplement `S-eq:vertex-symbols`): the
vertex of the composite `b ↦ Γ(b) F(b)` at the complex field `w ⊗ X` is
`Γ̃₁[w] F̃(0) + Γ̃(0) F̃₁[w]`. -/
theorem complexVertex_comp (hΓ : DifferentiableAt ℝ Γ 0) (hF : DifferentiableAt ℝ F 0) (X : E)
    (w : β → ℂ) :
    complexVertex e e'' (fun b ↦ (Γ b).comp (F b)) X w =
      complexVertex e' e'' Γ X w ∘ₗ e.extendHom e' (F 0 : V →ₗ[ℝ] W) +
        e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U) ∘ₗ complexVertex e e' F X w := by
  simp only [complexVertex_eq_complexDerivMap _ _ (Complexification.realForm E)]
  exact complexDerivMap_comp _ e e' e'' hΓ hF _

/-- **The Leibniz rule for the vertices of second order** (Supplement `S-eq:vertex-symbols`): the
vertex of the composite `b ↦ Γ(b) F(b)` at the complex fields `w ⊗ X`, `w' ⊗ X` is
`Γ̃₂[w, w'] F̃(0) + Γ̃₁[w] F̃₁[w'] + Γ̃₁[w'] F̃₁[w] + Γ̃(0) F̃₂[w, w']`. -/
theorem complexVertex₂_comp (hΓ : ContDiffAt ℝ 2 Γ 0) (hF : ContDiffAt ℝ 2 F 0) (X : E)
    (w w' : β → ℂ) :
    complexVertex₂ e e'' (fun b ↦ (Γ b).comp (F b)) X w w' =
      complexVertex₂ e' e'' Γ X w w' ∘ₗ e.extendHom e' (F 0 : V →ₗ[ℝ] W) +
        complexVertex e' e'' Γ X w ∘ₗ complexVertex e e' F X w' +
        complexVertex e' e'' Γ X w' ∘ₗ complexVertex e e' F X w +
        e'.extendHom e'' (Γ 0 : W →ₗ[ℝ] U) ∘ₗ complexVertex₂ e e' F X w w' := by
  simp only [complexVertex_eq_complexDerivMap _ _ (Complexification.realForm E),
    complexVertex₂_eq_complexDeriv₂Map _ _ (Complexification.realForm E)]
  exact complexDeriv₂Map_comp _ e e' e'' hΓ hF _ _

/-- **A constant has no vertex of first order**: `b ↦ F(b) + C` has the vertices of `F`. -/
@[simp]
theorem complexVertex_add_const (C : V →L[ℝ] W) (X : E) (w : β → ℂ) :
    complexVertex e e' (fun b ↦ F b + C) X w = complexVertex e e' F X w := by
  simp only [complexVertex, fderiv_add_const]

/-- **A constant has no vertex of second order**: `b ↦ F(b) + C` has the vertices of `F`. -/
@[simp]
theorem complexVertex₂_add_const (C : V →L[ℝ] W) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' (fun b ↦ F b + C) X w w' = complexVertex₂ e e' F X w w' := by
  have : fderiv ℝ (fun b ↦ F b + C) = fderiv ℝ F := funext fun _ ↦ fderiv_add_const C
  simp only [complexVertex₂, this]

end Leibniz

/-! ### The vertices of covariant families shift the quasi-momenta -/

section Twisted

variable {H β E V W V₁ W₁ : Type*} [AddCommGroup H] [AddAction H β] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ρ₁ : Representation ℂ (Multiplicative H) V₁} {σ₁ : Representation ℂ (Multiplicative H) W₁}
  {e : RealForm V V₁} {e' : RealForm W W₁} {A : (β → E) → V →L[ℝ] W}

omit [Fintype β] [DecidableEq β] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The extension of a covariant family at `0` commutes with the translations**: if
`G(ζ_g z) = σ(g) G(z) ρ(g)⁻¹` near `0`, the complex extension of `G(0)` intertwines the
complexifications. -/
theorem isIntertwiningMap_extendHom_of_covariant {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {ζ : Representation ℝ (Multiplicative H) Z} {G : Z → V →L[ℝ] W}
    (he : e.IsComplexification ρ ρ₁) (he' : e'.IsComplexification σ σ₁)
    (hG : ζ.IsCovariantNear ρ σ G 0) :
    ρ₁.IsIntertwiningMap σ₁ (e.extendHom e' (G 0 : V →ₗ[ℝ] W)) :=
  he.isIntertwiningMap_extendHom he' hG.isIntertwiningMap_apply_zero

/-- **The vertex of first order of a covariant family at a plane wave of `ψ` shifts the
quasi-momenta by `ψ`**: if `A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` near `0` and `w` is in the isotypic
component of `ψ`, then `Ã₁[w ⊗ X]` is `ψ`-twisted for the complexifications: it is the derivative
at the complex field `w ⊗ X` (`complexVertex_eq_complexDerivMap`,
`isTwistedIntertwiningMap_complexDerivMap`). -/
theorem isTwistedIntertwiningMap_complexVertex (he : e.IsComplexification ρ ρ₁)
    (he' : e'.IsComplexification σ σ₁)
    (hA : (translation ℝ E H β).IsCovariantNear ρ σ A 0)
    (X : E) {ψ : AddChar H ℂ} {w : β → ℂ} (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ) :
    ρ₁.IsTwistedIntertwiningMap σ₁ ψ (complexVertex e e' A X w) := by
  rw [complexVertex_eq_complexDerivMap e e' (Complexification.realForm E)]
  exact isTwistedIntertwiningMap_complexDerivMap (ζ := translation ℝ E H β)
    (ζ₁ := translation ℂ (Complexification E) H β)
    (RealForm.isComplexification_translation H β _) he he' hA
    (smul_const_mem_isotypic_translation hw _)

/-- **The vertex of second order of a covariant family at plane waves of `ψ` and `ψ'` shifts the
quasi-momenta by `ψ + ψ'`** (`complexVertex₂_eq_complexDeriv₂Map`,
`isTwistedIntertwiningMap_complexDeriv₂Map`). -/
theorem isTwistedIntertwiningMap_complexVertex₂ (he : e.IsComplexification ρ ρ₁)
    (he' : e'.IsComplexification σ σ₁)
    (hA : (translation ℝ E H β).IsCovariantNear ρ σ A 0)
    (X : E) {ψ ψ' : AddChar H ℂ} {w w' : β → ℂ} (hw : w ∈ (translation ℂ ℂ H β).isotypic ψ)
    (hw' : w' ∈ (translation ℂ ℂ H β).isotypic ψ') :
    ρ₁.IsTwistedIntertwiningMap σ₁ (ψ + ψ') (complexVertex₂ e e' A X w w') := by
  rw [complexVertex₂_eq_complexDeriv₂Map e e' (Complexification.realForm E)]
  exact isTwistedIntertwiningMap_complexDeriv₂Map (ζ := translation ℝ E H β)
    (ζ₁ := translation ℂ (Complexification E) H β)
    (RealForm.isComplexification_translation H β _) he he' hA
    (smul_const_mem_isotypic_translation hw _) (smul_const_mem_isotypic_translation hw' _)

end Twisted

/-! ### The symbols of composites -/

section Symbols

/-- The plane wave of a multiple of a label is the multiple of the plane wave. -/
theorem planeWave_zsmul {d N : ℕ} [NeZero N] (k : ℤ) (q : Fin d → ZMod N) :
    planeWave (k • q) = k • planeWave q :=
  map_zsmul planeWaveAddEquiv k q

variable {D D' D'' V' W' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
  [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, AddAction.FundamentalChart (Site (K a)) D'' (Y'' a)}

omit [FiniteDimensional ℂ W'] [Finite D'] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] in
/-- **A fibre symbol is a symbol on the labels of the tori**: if the fibres of the operators `T_a`
at the plane waves are `s` at the momenta of the labels (`HasFibreSymbol`), with `s` periodic and
continuous off `p ≡ 0`, then `s(p')` is the symbol of their fibres at the plane waves of `q'`,
regular off `p' ≡ 0`.  These are the factors at `b = 0` of the families, which commute with the
translations. -/
theorem HasFibreSymbol.isTorusSymbolAlong {T : ∀ a, (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {s : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (h : HasFibreSymbol l c c' T s)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, s (p + ℓ) = s p)
    (hcont : ContinuousOn s {p | 0 < momentumDist p}) :
    IsTorusSymbolAlong l K {0} (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q') (T a))
      fun p' _ ↦ s p' := by
  refine ⟨fun ℓ hℓ p' _ ↦ hper ℓ hℓ p', fun _ _ _ _ ↦ rfl,
    hcont.comp continuous_fst.continuousOn fun x hx ↦ by simpa using hx.2 0 (by simp), ?_⟩
  filter_upwards [h] with a hK q q' _
  exact (hK q').symm

/-- **A map commuting with the translations shifts the quasi-momenta by `ψ_{0 q} = 0`**, the
form of the shifts of `IsTorusSymbolAlong.blochFibre_comp`. -/
theorem _root_.Representation.IsIntertwiningMap.isTwistedIntertwiningMap_planeWave_zero_zsmul
    {K : ℕ} [NeZero K] {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] {ρ : Representation ℂ (Multiplicative (Site K)) M}
    {σ : Representation ℂ (Multiplicative (Site K)) N} {T : M →ₗ[ℂ] N}
    (hT : ρ.IsIntertwiningMap σ T) (q : Site K) :
    ρ.IsTwistedIntertwiningMap σ (planeWave ((0 : ℤ) • q)) T := by
  rw [planeWave_zsmul, zero_zsmul]
  exact hT.isTwistedIntertwiningMap

/-- **The symbol of the fibres of a composite** (Supplement `S-sec:symbols`, "Symbols": the
internal lines are at the shifted quasi-momenta).  If the maps `T_a(q)` shift the quasi-momenta
by `k ψ_q` and the fibres of `T` and `T'` at the plane waves have the symbols `M`, `M'`, then the
fibres of `T' T` have the symbol `M'(p' + k p, p) M(p', p)`, regular off the singular points of
`M` and the shifted singular points of `M'`.  The shifts need only hold eventually along `l`,
as the symbols only read the tori eventually along `l`.  The same holds for the hypotheses of the
rules below. -/
theorem IsTorusSymbolAlong.blochFibre_comp {S S' : Finset ℤ} (k : ℤ)
    {T : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {T' : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hT : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (T a q))
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {M' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (h : IsTorusSymbolAlong l K S (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (T a q)) M)
    (h' : IsTorusSymbolAlong l K S' (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q') (T' a q))
      M') :
    IsTorusSymbolAlong l K (S ∪ S'.image (· + k))
      (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q') (T' a q ∘ₗ T a q))
      fun p' p ↦ M' (p' + k • p) p ∘ₗ M p' p :=
  IsTorusSymbolOn.blochFibre_comp k hT (h.mono Finset.subset_union_left) h'
    (.torusSymbolRegularSet Finset.subset_union_right)

/-- **The symbol of the fibres of a composite whose first factor commutes with the
translations**: if the fibres of `T` and `T'` at the plane waves have the symbols `M`, `M'`, then
the fibres of `T' T` have the symbol `M'(p', p) M(p', p)`, regular off the singular points of both
(`Representation.IsIntertwiningMap.blochFibre_comp`; `IsTorusSymbolAlong.blochFibre_comp` with
the shift `0`). -/
theorem IsTorusSymbolAlong.blochFibre_comp_of_isIntertwiningMap {S S' : Finset ℤ}
    {T : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {T' : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hT : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (T a q))
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {M' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (h : IsTorusSymbolAlong l K S (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (T a q)) M)
    (h' : IsTorusSymbolAlong l K S' (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q') (T' a q))
      M') :
    IsTorusSymbolAlong l K (S ∪ S')
      (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q') (T' a q ∘ₗ T a q))
      fun p' p ↦ M' p' p ∘ₗ M p' p :=
  IsTorusSymbolOn.blochFibre_comp_of_isIntertwiningMap hT (h.mono Finset.subset_union_left)
    (h'.mono Finset.subset_union_right)

/-- **The symbol of the fibres of the terms of first order of the Leibniz rule** (Supplement
`S-sec:symbols`, "Symbols": the internal lines are at the shifted quasi-momenta): if `F₀_a(q)`
keeps the quasi-momenta and `F₁_a(q)` shifts them by `k ψ_q`, and the fibres at the plane waves of
`F₀`, `Γ₀`, `F₁`, `Γ₁` have the symbols `f₀(p')`, `g₀(p')`, `s(p', p)`, `t(p', p)`, then the
fibres of `Γ₁ F₀ + Γ₀ F₁` have the symbol `t(p', p) f₀(p') + g₀(p' + k p) s(p', p)`
(`IsTorusSymbolOn.blochFibre_leibniz`), regular off the singular points of the
factors, shifted for `g₀`, which lie in `T`.  Here `F₀` commutes with the translations. -/
theorem IsTorusSymbolAlong.blochFibre_leibniz {S S' T : Finset ℤ} (k : ℤ)
    (hT : {0} ∪ S' ⊆ T) (hT' : S ∪ {k} ⊆ T)
    {F₀ F₁ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {Γ₀ Γ₁ : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hF₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (F₀ a q))
    (hF₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (F₁ a q))
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {t : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₀ a q)) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₀ a q)) fun p' _ ↦ g₀ p')
    (hs : IsTorusSymbolAlong l K S (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (F₁ a q))
      s)
    (ht : IsTorusSymbolAlong l K S' (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁ a q)) t) :
    IsTorusSymbolAlong l K T (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (Γ₁ a q ∘ₗ F₀ a q + Γ₀ a q ∘ₗ F₁ a q))
      fun p' p ↦ t p' p ∘ₗ f₀ p' + g₀ (p' + k • p) ∘ₗ s p' p :=
  IsTorusSymbolOn.blochFibre_leibniz (f₀ := fun p' _ ↦ f₀ p') (g₀ := fun p' _ ↦ g₀ p') k hF₀ hF₁
    (hf₀.mono (Finset.union_subset_iff.1 hT).1) hg₀ (hs.mono (Finset.union_subset_iff.1 hT').1)
    (ht.mono (Finset.union_subset_iff.1 hT).2)
    (.torusSymbolRegularSet (by simpa using (Finset.union_subset_iff.1 hT').2))

/-- **The symbol of the fibres of the terms of second order of the Leibniz rule** (Supplement
`S-sec:symbols`, "Symbols"): if `F₀_a(q)` keeps the quasi-momenta and `F₁`, `F₁'`, `F₂` shift them
by `k ψ_q`, `k' ψ_q`, `k₂ ψ_q`, then the fibres of `Γ₂ F₀ + Γ₁' F₁ + Γ₁ F₁' + Γ₀ F₂` have the
symbol `t₂(p', p) f₀(p') + t₁'(p' + k p, p) s₁(p', p) + t₁(p' + k' p, p) s₁'(p', p) +
g₀(p' + k₂ p) s₂(p', p)` (`IsTorusSymbolOn.blochFibre_leibniz₂`). -/
theorem IsTorusSymbolAlong.blochFibre_leibniz₂ {S₁ S₁' S₂ S₁t S₁t' S₂t T : Finset ℤ}
    (k k' k₂ : ℤ) (hT₁ : {0} ∪ S₂t ⊆ T) (hT₂ : S₁ ∪ S₁t'.image (· + k) ⊆ T)
    (hT₃ : S₁' ∪ S₁t.image (· + k') ⊆ T) (hT₄ : S₂ ∪ {k₂} ⊆ T)
    {F₀ F₁ F₁' F₂ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    {Γ₀ Γ₁ Γ₁' Γ₂ : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y'' a → U')}
    (hF₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (F₀ a q))
    (hF₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (F₁ a q))
    (hF₁' : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k' • q)) (F₁' a q))
    (hF₂ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k₂ • q)) (F₂ a q))
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    {s₁ s₁' s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' t₂ :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₀ a q)) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₀ a q)) fun p' _ ↦ g₀ p')
    (hs₁ : IsTorusSymbolAlong l K S₁ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁ a q)) s₁)
    (hs₁' : IsTorusSymbolAlong l K S₁' (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₁' a q)) s₁')
    (hs₂ : IsTorusSymbolAlong l K S₂ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (F₂ a q)) s₂)
    (ht₁ : IsTorusSymbolAlong l K S₁t (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁ a q)) t₁)
    (ht₁' : IsTorusSymbolAlong l K S₁t' (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₁' a q)) t₁')
    (ht₂ : IsTorusSymbolAlong l K S₂t (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      (Γ₂ a q)) t₂) :
    IsTorusSymbolAlong l K T (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      (Γ₂ a q ∘ₗ F₀ a q + Γ₁' a q ∘ₗ F₁ a q + Γ₁ a q ∘ₗ F₁' a q + Γ₀ a q ∘ₗ F₂ a q))
      fun p' p ↦ t₂ p' p ∘ₗ f₀ p' + t₁' (p' + k • p) p ∘ₗ s₁ p' p +
        t₁ (p' + k' • p) p ∘ₗ s₁' p' p + g₀ (p' + k₂ • p) ∘ₗ s₂ p' p :=
  IsTorusSymbolOn.blochFibre_leibniz₂ (f₀ := fun p' _ ↦ f₀ p') (g₀ := fun p' _ ↦ g₀ p') k k' k₂
    hF₀ hF₁ hF₁' hF₂ (hf₀.mono (Finset.union_subset_iff.1 hT₁).1)
    (hs₁.mono (Finset.union_subset_iff.1 hT₂).1) (hs₁'.mono (Finset.union_subset_iff.1 hT₃).1)
    (hs₂.mono (Finset.union_subset_iff.1 hT₄).1) (ht₂.mono (Finset.union_subset_iff.1 hT₁).2)
    ht₁' ht₁ hg₀ (.torusSymbolRegularSet (Finset.union_subset_iff.1 hT₂).2)
    (.torusSymbolRegularSet (Finset.union_subset_iff.1 hT₃).2)
    (.torusSymbolRegularSet (by simpa using (Finset.union_subset_iff.1 hT₄).2))

end Symbols

/-! ### The symbols of the terms of the expansion of the inverse -/

section InverseSymbols

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] [Finite D] [Finite D']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {B₀ : ∀ a, Site (K a) → (Y' a → W') →ₗ[ℂ] (Y a → V')}
  {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}

/-- **The symbol of the fibres of the term of first order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes
with the translations and `T_a(q)` shifts the quasi-momenta by `k ψ_q`, and the fibres at the
plane waves of `B₀` and `T` have the symbols `g₀(p')` and `s(p', p)`, then the fibres of
`-B₀ T B₀` have the symbol `-g₀(p' + k p) s(p', p) g₀(p')`
(`IsTorusSymbolOn.blochFibre_inverse`), regular off the singular points
of `s` and the internal lines at `p' ≡ 0, -k p`, which lie in `T`. -/
theorem IsTorusSymbolAlong.blochFibre_inverse {S T : Finset ℤ} (k : ℤ) (hT : {0, k} ∪ S ⊆ T)
    {T₁ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ W' (Site (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Site (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) fun p' _ ↦ g₀ p')
    (hs : IsTorusSymbolAlong l K S (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q') (T₁ a q))
      s) :
    IsTorusSymbolAlong l K T (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (-(B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q))) fun p' p ↦ -(g₀ (p' + k • p) ∘ₗ s p' p ∘ₗ g₀ p') :=
  IsTorusSymbolOn.blochFibre_inverse (g₀ := fun p' _ ↦ g₀ p') k hB₀ hT₁
    (hg₀.mono fun j hj ↦ hT (by simp_all)) (hs.mono fun j hj ↦ hT (by simp_all)) hg₀
    (.torusSymbolRegularSet fun j hj ↦ hT (by simp_all))

/-- **The symbol of the fibres of the terms of second order of the expansion of the inverse**
(Supplement `S-prop:bare-polarisation`, Step 2; `S-sec:symbols`, "Symbols"): if `B₀_a(q)` commutes
with the translations and `T₁`, `T₁'`, `T₂` shift the quasi-momenta by `k ψ_q`, `k' ψ_q`,
`k₂ ψ_q`, with fibre symbols `g₀`, `s₁`, `s₁'`, `s₂`, then the fibres of
`B₀ T₁' B₀ T₁ B₀ + B₀ T₁ B₀ T₁' B₀ - B₀ T₂ B₀` have the symbol
`g₀(p' + k p + k' p) s₁'(p' + k p, p) g₀(p' + k p) s₁(p', p) g₀(p') +
g₀(p' + k' p + k p) s₁(p' + k' p, p) g₀(p' + k' p) s₁'(p', p) g₀(p') -
g₀(p' + k₂ p) s₂(p', p) g₀(p')` (`IsTorusSymbolOn.blochFibre_inverse₂`), each
factor at its quasi-momentum. -/
theorem IsTorusSymbolAlong.blochFibre_inverse₂ {S₁ S₁' S₂ T : Finset ℤ} (k k' k₂ : ℤ)
    (hT : {0, k, k', k + k', k' + k, k₂} ∪ S₁ ∪ S₁' ∪ S₂ ∪ S₁'.image (· + k) ∪
      S₁.image (· + k') ⊆ T)
    {T₁ T₁' T₂ : ∀ a, Site (K a) → (Y a → V') →ₗ[ℂ] (Y' a → W')}
    (hB₀ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ W' (Site (K a)) (Y' a)).IsIntertwiningMap
        (translation ℂ V' (Site (K a)) (Y a)) (B₀ a q))
    (hT₁ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k • q)) (T₁ a q))
    (hT₁' : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k' • q)) (T₁' a q))
    (hT₂ : ∀ᶠ a in l, ∀ q : Site (K a),
      (translation ℂ V' (Site (K a)) (Y a)).IsTwistedIntertwiningMap
        (translation ℂ W' (Site (K a)) (Y' a)) (planeWave (k₂ • q)) (T₂ a q))
    {s₁ s₁' s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q)) fun p' _ ↦ g₀ p')
    (hs₁ : IsTorusSymbolAlong l K S₁ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁ a q)) s₁)
    (hs₁' : IsTorusSymbolAlong l K S₁' (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₁' a q)) s₁')
    (hs₂ : IsTorusSymbolAlong l K S₂ (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      (T₂ a q)) s₂) :
    IsTorusSymbolAlong l K T (fun a q' q ↦ blochFibre (c' a) (c a) (planeWave q')
      (B₀ a q ∘ₗ T₁' a q ∘ₗ B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q +
        B₀ a q ∘ₗ T₁ a q ∘ₗ B₀ a q ∘ₗ T₁' a q ∘ₗ B₀ a q - B₀ a q ∘ₗ T₂ a q ∘ₗ B₀ a q))
      fun p' p ↦
        g₀ (p' + k • p + k' • p) ∘ₗ s₁' (p' + k • p) p ∘ₗ g₀ (p' + k • p) ∘ₗ s₁ p' p ∘ₗ g₀ p' +
          g₀ (p' + k' • p + k • p) ∘ₗ s₁ (p' + k' • p) p ∘ₗ g₀ (p' + k' • p) ∘ₗ s₁' p' p ∘ₗ
            g₀ p' -
          g₀ (p' + k₂ • p) ∘ₗ s₂ p' p ∘ₗ g₀ p' :=
  IsTorusSymbolOn.blochFibre_inverse₂ (g₀ := fun p' _ ↦ g₀ p') k k' k₂ hB₀ hT₁ hT₁' hT₂
    (hg₀.mono fun j hj ↦ hT (by simp_all)) (hs₁.mono fun j hj ↦ hT (by simp_all))
    (hs₁'.mono fun j hj ↦ hT (by simp_all)) (hs₂.mono fun j hj ↦ hT (by simp_all)) hg₀ hs₁ hs₁'
    (fun _ _ ↦ .torusSymbolRegularSet fun j hj ↦ hT (by aesop))
    (.torusSymbolRegularSet fun j hj ↦ hT (Finset.mem_union_right _ hj))
    (.torusSymbolRegularSet fun j hj ↦ hT (Finset.mem_union_left _ (Finset.mem_union_right _ hj)))

end InverseSymbols

/-! ### The vertices at the plane waves shift the quasi-momenta

The forms `ψ_{k q}` of the shifts are those of `IsTorusSymbolAlong.blochFibre_comp`. -/

section PlaneWave

variable {K : ℕ} [NeZero K] {E V W V' W' Y Y' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddAction (Site K) Y]
  [AddAction (Site K) Y'] {ρ : Representation ℝ (Multiplicative (Site K)) V}
  {σ : Representation ℝ (Multiplicative (Site K)) W} {e : RealForm V (Y → V')}
  {e' : RealForm W (Y' → W')} {A : (Fin 4 × Site K → E) → V →L[ℝ] W}

/-- **The vertex of first order at the plane wave of `q` shifts the quasi-momenta by `ψ_q`**
(`isTwistedIntertwiningMap_complexVertex`). -/
theorem isTwistedIntertwiningMap_complexVertex_planeWaveField
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ A 0) (q : Site K)
    (ν : Fin 4) (X : E) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((1 : ℤ) • q)) (complexVertex e e' A X (planeWaveField q (Pi.single ν 1))) := by
  rw [one_zsmul]
  exact isTwistedIntertwiningMap_complexVertex he he' hA X (planeWaveField_mem_isotypic q _)

/-- **The vertex of first order at the conjugate plane wave of `q` shifts the quasi-momenta by
`-ψ_q`** (`isTwistedIntertwiningMap_complexVertex`). -/
theorem isTwistedIntertwiningMap_complexVertex_star_planeWaveField
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ A 0) (q : Site K)
    (μ : Fin 4) (X : E) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((-1 : ℤ) • q))
      (complexVertex e e' A X (star (planeWaveField q (Pi.single μ 1)))) := by
  rw [planeWave_zsmul, neg_one_zsmul]
  exact isTwistedIntertwiningMap_complexVertex he he' hA X (star_planeWaveField_mem_isotypic q _)

/-- **The vertex of second order at the conjugate plane wave and the plane wave of `q` keeps the
quasi-momenta** (`isTwistedIntertwiningMap_complexVertex₂`). -/
theorem isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hA : (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear ρ σ A 0) (q : Site K)
    (μ ν : Fin 4) (X : E) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((0 : ℤ) • q)) (complexVertex₂ e e' A X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1))) := by
  rw [planeWave_zsmul, zero_zsmul]
  simpa only [neg_add_cancel] using isTwistedIntertwiningMap_complexVertex₂ he he' hA X
    (star_planeWaveField_mem_isotypic q _) (planeWaveField_mem_isotypic q _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] in
/-- **The extension of a covariant family at `0` keeps the quasi-momenta**
(`isIntertwiningMap_extendHom_of_covariant`). -/
theorem isTwistedIntertwiningMap_extendHom_zero {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {ζ : Representation ℝ (Multiplicative (Site K)) Z} {G : Z → V →L[ℝ] W}
    (he : e.IsComplexification ρ (translation ℂ V' (Site K) Y))
    (he' : e'.IsComplexification σ (translation ℂ W' (Site K) Y'))
    (hG : ζ.IsCovariantNear ρ σ G 0) (q : Site K) :
    (translation ℂ V' (Site K) Y).IsTwistedIntertwiningMap (translation ℂ W' (Site K) Y')
      (planeWave ((0 : ℤ) • q)) (e.extendHom e' (G 0 : V →ₗ[ℝ] W)) :=
  (isIntertwiningMap_extendHom_of_covariant he he' hG).isTwistedIntertwiningMap_planeWave_zero_zsmul
    q

end PlaneWave

/-! ### The symbols of the vertices of composites -/

section HasVertexSymbols

variable {D D' D'' E V' W' U' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']
  [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U'] [Finite D'] [Finite D'']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [TopologicalSpace ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [IsModuleTopology ℂ ((D' → W') →ₗ[ℂ] (D'' → U'))]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D'' → U'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D'' → U'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' V W U : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, FiniteDimensional ℝ (W a)]
  [∀ a, NormedAddCommGroup (U a)] [∀ a, NormedSpace ℝ (U a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, AddAction.FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {e'' : ∀ a, RealForm (U a) (Y'' a → U')}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ W'] [Finite D']
  [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, FiniteDimensional ℝ (W a)] in
/-- **A constant added to a family keeps the symbols of its vertices.** -/
theorem HasVertexSymbolsAlong.add_const
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (h : HasVertexSymbolsAlong l c c' e e' A s₁ s₁' s₂) (C : ∀ a, Site (K a) → V a →L[ℝ] W a) :
    HasVertexSymbolsAlong l c c' e e' (fun a q b ↦ A a q b + C a q) s₁ s₁' s₂ where
  vertex ν X := by simpa only [complexVertex_add_const] using h.vertex ν X
  vertex' μ X := by simpa only [complexVertex_add_const] using h.vertex' μ X
  vertex₂ μ ν X := by simpa only [complexVertex₂_add_const] using h.vertex₂ μ ν X

omit [FiniteDimensional ℝ E] [∀ a, FiniteDimensional ℝ (V a)] [∀ a, FiniteDimensional ℝ (W a)] in
/-- **The symbol of a composite at `0`**, on any reading `(R, L)`: if `F_a(q)` is covariant near
`0` and the extensions of `F_a(q)(0)` and `Γ_a(q)(0)` have the fibre symbols `f₀(p')` and `g₀(p')`
there, then that of `Γ_a(q)(0) F_a(q)(0)` has the fibre symbol `g₀(p') f₀(p')`
(`IsTorusSymbolOn.blochFibre_comp_of_isIntertwiningMap`).  The families may be families of
maps of any field `z` with a representation `ζ` of the translations, such as the fields of a finer
lattice. -/
theorem IsTorusSymbolOn.blochFibre_extendHom_comp_zero {Z : α → Type*}
    {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L : ∀ a, Site (K a) → Site (K a) → Prop}
    [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {F : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {Γ : ∀ a, Site (K a) → Z a → W a →L[ℝ] U a}
    (hF : ∀ᶠ a in l, ∀ q, (ζ a).IsCovariantNear (ρ a) (σ a) (F a q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      ((e' a).extendHom (e'' a) (Γ a q 0 : W a →ₗ[ℝ] U a))) fun p' _ ↦ g₀ p') :
    IsTorusSymbolOn l K R L (fun a q' q ↦ blochFibre (c a) (c'' a) (planeWave q')
      ((e a).extendHom (e'' a) ((Γ a q 0).comp (F a q 0) : V a →ₗ[ℝ] U a)))
      fun p' _ ↦ g₀ p' ∘ₗ f₀ p' :=
  (blochFibre_comp_of_isIntertwiningMap
    (hF.mono fun a ha q ↦ isIntertwiningMap_extendHom_of_covariant (hρ a) (hσ a) (ha q)) hf₀
      hg₀).congr
    (fun a _ _ ↦ by rw [ContinuousLinearMap.toLinearMap_comp, RealForm.extendHom_comp _ (e' a)])
    fun _ _ ↦ rfl

/-- **The symbols of the vertices of a composite** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`): let `F_a(q)` and `Γ_a(q)` be families of maps, twice differentiable at `0`,
whose vertices have the symbols `s` and `t` (`HasVertexSymbolsAlong`) and whose values at `0`
have the fibre symbols `f₀(p')` and `g₀(p')`, the first family covariant near `0` under the
translations (so that its vertices shift the quasi-momenta by the characters of their fields).  Then
the vertices of `b ↦ Γ(b) F(b)` have the symbols given by the Leibniz rules
(`complexVertex_comp`, `complexVertex₂_comp`) with each factor at its quasi-momentum:
* `t₁(p', p) f₀(p') + g₀(p' + p) s₁(p', p)` at the plane waves;
* `t₁'(p', p) f₀(p') + g₀(p' - p) s₁'(p', p)` at the conjugate plane waves;
* `t₂(p', p) f₀(p') + t₁'(p' + p, p) s₁(p', p) + t₁(p' - p, p) s₁'(p', p) + g₀(p') s₂(p', p)`
  for the vertices of second order.

The hypotheses on the families need only hold eventually along `l`. -/
theorem HasVertexSymbolsAlong.comp
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hσ : ∀ a, (e' a).IsComplexification (σ a) (translation ℂ W' (Site (K a)) (Y' a)))
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {Γ : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → W a →L[ℝ] U a}
    (hF : ∀ᶠ a in l, ∀ q,
      (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsCovariantNear (ρ a) (σ a) (F a q) 0)
    (hF₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (F a q) 0)
    (hΓ₂ : ∀ᶠ a in l, ∀ q, ContDiffAt ℝ 2 (Γ a q) 0)
    {f₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')}
    (hf₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (F a q 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ f₀ p')
    (hg₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c' a) (c'' a) (planeWave q')
      ((e' a).extendHom (e'' a) (Γ a q 0 : W a →ₗ[ℝ] U a))) fun p' _ ↦ g₀ p')
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D' → W') →ₗ[ℂ] (D'' → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D' → W') →ₗ[ℂ] (D'' → U')}
    (hvF : HasVertexSymbolsAlong l c c' e e' F s₁ s₁' s₂)
    (hvΓ : HasVertexSymbolsAlong l c' c'' e' e'' Γ t₁ t₁' t₂) :
    HasVertexSymbolsAlong l c c'' e e'' (fun a q b ↦ (Γ a q b).comp (F a q b))
      (fun p' p ν X ↦ t₁ p' p ν X ∘ₗ f₀ p' + g₀ (p' + p) ∘ₗ s₁ p' p ν X)
      (fun p' p μ X ↦ t₁' p' p μ X ∘ₗ f₀ p' + g₀ (p' - p) ∘ₗ s₁' p' p μ X)
      (fun p' p μ ν X ↦ t₂ p' p μ ν X ∘ₗ f₀ p' + t₁' (p' + p) p μ X ∘ₗ s₁ p' p ν X +
        t₁ (p' - p) p ν X ∘ₗ s₁' p' p μ X + g₀ p' ∘ₗ s₂ p' p μ ν X) := by
  obtain ⟨hs₁, hs₁', hs₂⟩ := hvF
  obtain ⟨ht₁, ht₁', ht₂⟩ := hvΓ
  -- the factor at `0` commutes with the translations, and the vertices shift the quasi-momenta
  -- by the characters of their coefficients
  have hF₀' := hF.mono fun a ha q ↦ isIntertwiningMap_extendHom_of_covariant (hρ a) (hσ a) (ha q)
  have hF₁ (ν X) := hF.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexVertex_planeWaveField (hρ a) (hσ a) (ha q) q ν X
  have hF₁' (μ X) := hF.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexVertex_star_planeWaveField (hρ a) (hσ a) (ha q) q μ X
  have hF₂' (μ ν X) := hF.mono fun a ha q ↦
    isTwistedIntertwiningMap_complexVertex₂_star_planeWaveField (hρ a) (hσ a) (ha q) q μ ν X
  -- the Leibniz rules, each factor at its quasi-momentum, on the indices where the factors are
  -- of class `C²`
  have hd := hF₂.and hΓ₂
  refine ⟨fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · refine (IsTorusSymbolAlong.blochFibre_leibniz 1 (by decide) (by decide) hF₀' (hF₁ ν X) hf₀
      hg₀ (hs₁ ν X) (ht₁ ν X)).congr' (hd.mono fun a ha q' q ↦ ?_) fun p' p ↦ by rw [one_smul]
    rw [complexVertex_comp (e a) (e' a) (e'' a) ((ha.2 q).differentiableAt (by simp))
      ((ha.1 q).differentiableAt (by simp))]
  · refine (IsTorusSymbolAlong.blochFibre_leibniz (-1) (by decide) (by decide) hF₀' (hF₁' μ X)
      hf₀ hg₀ (hs₁' μ X) (ht₁' μ X)).congr' (hd.mono fun a ha q' q ↦ ?_) fun p' p ↦ by
        rw [neg_one_smul, sub_eq_add_neg]
    rw [complexVertex_comp (e a) (e' a) (e'' a) ((ha.2 q).differentiableAt (by simp))
      ((ha.1 q).differentiableAt (by simp))]
  · refine (IsTorusSymbolAlong.blochFibre_leibniz₂ 1 (-1) 0 (by decide) (by decide) (by decide)
      (by decide) hF₀' (hF₁ ν X) (hF₁' μ X) (hF₂' μ ν X) hf₀ hg₀ (hs₁ ν X) (hs₁' μ X)
      (hs₂ μ ν X) (ht₁ ν X) (ht₁' μ X) (ht₂ μ ν X)).congr' (hd.mono fun a ha q' q ↦ ?_)
      fun p' p ↦ by rw [one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg]
    rw [complexVertex₂_comp (e a) (e' a) (e'' a) (ha.2 q) (ha.1 q)]

end HasVertexSymbols

end CoreLean.WilsonLoop
