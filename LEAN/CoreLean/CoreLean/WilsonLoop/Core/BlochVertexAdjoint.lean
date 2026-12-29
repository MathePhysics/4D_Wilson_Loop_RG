module

public import CoreLean.WilsonLoop.Core.BlochVertexCalculus
public import CoreLean.WilsonLoop.Core.TaylorFibreSymbol
public import CoreLean.WilsonLoop.Core.VertexSymbolOnAdjoint

/-!
# The vertices at the Bloch waves of the transposes of families

Implicit in Supplement `S-sec:symbols` ("Symbols"), which uses the symbols of transposes such as
`C^*` and `Q^*` in `Γ = C^* Δ C`, and in `S-eq:vertex-symbols`: if the vertices at the Bloch
waves of a family `z ↦ A(z)` of maps of the real `ℓ²` fields of the tori have symbols
(`HasBlochVertexSymbolsAlong`), so have those of the transposes `z ↦ A(z)ᵀ`, and their symbols are
the adjoints of those of `A` at the conjugate cell values, read at shifted momenta.

The derivative of `Aᵀ` at a complex field `z` is the adjoint of that of `A` at `z̄`
(`complexDerivMap_adjoint`, `complexDeriv₂Map_adjoint`); the conjugate of the Bloch wave of `ψ_q`
with the values `u` on the cell is the Bloch wave of `ψ_{-q}` with the values `ū`
(`RealForm.pi_conjₛₗ_blochWave_planeWave`), and the fibre of the adjoint of a map which shifts
the quasi-momenta is the adjoint of the fibre at the shifted momentum
(`blochFibre_adjoint_of_isTwistedIntertwiningMap`).  So, with `T^*` the adjoint for the extended
inner products of the cells (`RealForm.adjoint`),

* `g₁(Aᵀ)(p', p) u = g₁'(A)(p' + p, p)(ū)^*`;
* `g₁'(Aᵀ)(p', p) u = g₁(A)(p' - p, p)(ū)^*`;
* `g₁₀(Aᵀ)(p') u = g₁₀(A)(p')(ū)^*`;
* `g₂(Aᵀ)(p', p) u u' = g₂(A)(p', p)(ū', ū)^*`, the second derivative being symmetric
  (`complexDeriv₂Map_comm`)

(`RealForm.conjAdjoint`, `RealForm.conjAdjoint₂`).  This is the rule on every reading of the
singular shifts (`HasBlochVertexSymbolsOn.adjoint`), read off the singular points.

On the product chart of the bonds of the torus of the translations, with the one-point cell of
each direction, the plane waves `e_ν ψ_q ⊗ X` are Bloch waves
(`smul_incl_planeWaveField_eq_blochWave`), so symbols at the Bloch waves give symbols of the
vertices (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong`).

## Main statements

* `HasBlochVertexSymbolsAlong.adjoint`: **the adjoint rule at the Bloch waves**.
* `HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong`: the symbols at the Bloch waves of the
  product chart are symbols of the vertices.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The adjoint rule -/

section Rule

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

/-- **The adjoint rule at the Bloch waves** (implicit in Supplement `S-sec:symbols`, "Symbols",
and `S-eq:vertex-symbols`): if the family `A` of maps of the `ℓ²` fields of the tori, between
representations of the translations complexified on the fields with values in `V₀`, `W₀` (hence
unitary, `RealForm.IsComplexification.isUnitary_of_translation`),
is covariant near `0` under the translations of the fields `z` and of class `C²` there, and its
vertices at the Bloch waves have the symbols `g₁`, `g₁'`, `g₁₀`, `g₂`, then the vertices at the
Bloch waves of its transposes `z ↦ A(z)ᵀ` have the symbols `u ↦ g₁'(p' + p, p)(ū)^*`,
`u ↦ g₁(p' - p, p)(ū)^*`, `u ↦ g₁₀(p')(ū)^*` and `(u, u') ↦ g₂(p', p)(ū', ū)^*`
(`RealForm.conjAdjoint`, `RealForm.conjAdjoint₂`): the derivative of `Aᵀ` at a field is the
adjoint of that of `A` at the conjugate field (`complexDerivMap_adjoint`,
`complexDeriv₂Map_adjoint`, `complexDeriv₂Map_comm`), a Bloch wave of the opposite
quasi-momentum (`RealForm.pi_conjₛₗ_blochWave_planeWave`), which shifts the quasi-momenta the
other way, and its fibre is the adjoint of the fibre at the shifted momentum
(`blochFibre_adjoint_of_isTwistedIntertwiningMap`; for every reading,
`IsTorusSymbolOn.blochFibre_complexDerivMap_adjoint`,
`IsTorusSymbolOn.blochFibre_complexDeriv₂Map_adjoint`).  This is `HasVertexSymbolsAlong.adjoint`
for the families of the fields of a finer lattice.

The hypotheses on the families need only hold eventually along `l`. -/
theorem HasBlochVertexSymbolsAlong.adjoint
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
    (h : HasBlochVertexSymbolsAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (fun a ↦ RealForm.pi fun _ : Yz a ↦ eZ) A
      g₁ g₁' g₁₀ g₂) :
    HasBlochVertexSymbolsAlong l c' c cz (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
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
  HasBlochVertexSymbolsOn.adjoint (h := h)
      (isShiftReading_torusSymbolRegularSet K) hζ hρ hσ hA hA₂

end Rule

/-! ### The vertices on the one-point cell -/

section OnePointCell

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

/-- **The symbols at the Bloch waves on the one-point cell are symbols of the vertices**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): on the product chart of the bonds
`(μ, x)` of the torus of the translations, with the one-point cell of each direction, the plane wave
`e_ν ψ_q ⊗ X` is the Bloch wave of `ψ_q` with the values `e_ν ⊗ X` on the cell
(`smul_incl_planeWaveField_eq_blochWave`, `planeWaveCell`) and its conjugate is that of `ψ_{-q}`,
so the vertices of a family with symbols at the Bloch waves have the symbols `g₁`, `g₁'`, `g₂` at
these values (`complexVertex_eq_complexDerivMap`, `complexVertex₂_eq_complexDeriv₂Map`). -/
theorem HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong (eE : RealForm E E')
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × Unit → E') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × Unit → E') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × Unit → E') →ₗ[ℂ] (Fin 4 × Unit → E') →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (h : HasBlochVertexSymbolsAlong l c c'
      (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) e e'
      (fun a ↦ RealForm.pi fun _ : Fin 4 × Site (K a) ↦ eE) A g₁ g₁' g₁₀ g₂) :
    HasVertexSymbolsAlong l c c' e e' A (fun p' p ν X ↦ g₁ p' p (planeWaveCell eE ν X))
      (fun p' p μ X ↦ g₁' p' p (planeWaveCell eE μ X))
      fun p' p μ ν X ↦ g₂ p' p (planeWaveCell eE μ X) (planeWaveCell eE ν X) where
  vertex ν X := (h.vertex (planeWaveCell eE ν X)).congr (fun a q' q ↦ by
    rw [complexVertex_eq_complexDerivMap _ _ eE, smul_incl_planeWaveField_eq_blochWave])
    fun _ _ ↦ rfl
  vertex' μ X := (h.vertex' (planeWaveCell eE μ X)).congr (fun a q' q ↦ by
    rw [complexVertex_eq_complexDerivMap _ _ eE, star_planeWaveField, ← Pi.single_star, star_one,
      smul_incl_planeWaveField_eq_blochWave]) fun _ _ ↦ rfl
  vertex₂ μ ν X := (h.vertex₂ (planeWaveCell eE μ X) (planeWaveCell eE ν X)).congr
    (fun a q' q ↦ by
      rw [complexVertex₂_eq_complexDeriv₂Map _ _ eE, star_planeWaveField, ← Pi.single_star,
        star_one, smul_incl_planeWaveField_eq_blochWave, smul_incl_planeWaveField_eq_blochWave])
    fun _ _ ↦ rfl

end OnePointCell

end CoreLean.WilsonLoop
