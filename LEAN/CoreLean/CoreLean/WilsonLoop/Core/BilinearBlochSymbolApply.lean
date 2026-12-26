module

public import CoreLean.WilsonLoop.Core.BilinearBlochSymbol
public import CoreLean.WilsonLoop.Core.ComplexFDerivApply
public import CoreLean.WilsonLoop.Core.VertexCalculus

/-!
# The bilinear symbol of the second derivative of `z ↦ A(z) J(z)`

Supplement `S-sec:symbols` ("Symbols", "Contraction and duality"), `S-lem:top-taylor` (i): the maps
of the background field are products of a family of operators `A(z)` and a vector `J(z)` which both
depend on the field `z`, such as the projected current `Π(X) J(X)`.  Where `J(0) = 0`, the complex
second derivative of the product at `0` is

`Ã(0) J̃₂[z, z'] + Ã₁[z] J̃₁[z'] + Ã₁[z'] J̃₁[z]`

(`complexFDeriv₂_clm_apply_eq_complexDerivMap`).  At the Bloch waves `z = ψ_{-q} u`, `z' = ψ_q u'`
the vector `J̃₁[ψ_q u']` is a Bloch wave of `q`, and the vertex `Ã₁[ψ_{-q} u]` carries it to the
quasi-momentum `0`.  So the fibre of the vertex is read at the plane wave of `q` itself, at the
labels `q' = q`, which the one-loop integrands exclude; the symbols of the fibres at every pair
of labels (`HasBlochVertexFibresAlong`) give it there, by restriction to the diagonal.

## Main statements

* `complexFDeriv₂_clm_apply_eq_complexDerivMap`: the second derivative of the product through the
  vertices of `A`.
* `HasBlochSymbol₂On.of_compl₂`: the bilinear symbol of `(z, z') ↦ T[z] (S z')`.
* `HasBlochSymbol₂On.clm_apply`: **the bilinear symbol of the second derivative of
  `z ↦ A(z) J(z)`** at a zero of `J`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i),
  `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Function Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

section Deriv

variable {Z V W Vz V' W' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Vz] [Module ℂ Vz] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] (ez : RealForm Z Vz) (ev : RealForm V V') (ew : RealForm W W')

/-- **The complex second derivative of `z ↦ A(z) J(z)` at a zero of `J`, through the vertices of
`A`**: `Ã(0) J̃₂[z, z'] + Ã₁[z] J̃₁[z'] + Ã₁[z'] J̃₁[z]`
(`complexFDeriv₂_clm_apply_of_apply_eq_zero`; both sides are complex bilinear and agree on the
real fields, `RealForm.ext_incl`). -/
theorem complexFDeriv₂_clm_apply_eq_complexDerivMap {A : Z → V →L[ℝ] W} {J : Z → V}
    (hA : ContDiffAt ℝ 2 A 0) (hJ : ContDiffAt ℝ 2 J 0) (hJ₀ : J 0 = 0) :
    complexFDeriv₂ ez ew (fun z ↦ A z (J z)) =
      (complexFDeriv₂ ez ev J).compr₂ (ev.extendHom ew (A 0 : V →ₗ[ℝ] W)) +
        ((complexDerivMap ez ev ew A).compl₂ (ez.extendHom ev (fderiv ℝ J 0 : Z →ₗ[ℝ] V)) +
          ((complexDerivMap ez ev ew A).compl₂
            (ez.extendHom ev (fderiv ℝ J 0 : Z →ₗ[ℝ] V))).flip) := by
  rw [complexFDeriv₂_clm_apply_of_apply_eq_zero ez ew ev hA hJ hJ₀]
  congr 1
  refine ez.ext_incl fun a ↦ ez.ext_incl fun b ↦ ?_
  simp

end Deriv

namespace HasBlochSymbol₂On

variable {D Dz Dw V' W' Z' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [FiniteDimensional ℂ V']
  [FiniteDimensional ℂ W'] [Finite D] [Finite Dw]
  [TopologicalSpace ((D → V') →ₗ[ℂ] (Dw → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (Dw → W'))]
  [TopologicalSpace ((Dz → Z') →ₗ[ℂ] (D → V'))] [IsModuleTopology ℂ ((Dz → Z') →ₗ[ℂ] (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Yz Yw : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, AddAction (Site (K a)) (Yw a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cw : ∀ a, FundamentalChart (Site (K a)) Dw (Yw a)}
  {R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {L : ∀ a, Site (K a) → Site (K a) → Prop}

/-- **The bilinear symbol of `(z, z') ↦ T_a[z] (S_a z')`** (Supplement `S-sec:symbols`,
"Symbols"): if `S_a` commutes with the translations and its fibres have the symbol `s(p)`, and the
fibres of `T_a[ψ_{-q} u]` at the plane wave of `q`, which carry the Bloch waves of `q` to the
quasi-momentum `0`, have the symbol `t(p) u`, then the values at the Bloch waves of `-q` and `q`
have the symbol `t(p)[u] (s(p) u')`: `S_a ψ_q u'` is the Bloch wave of the values
`Ŝ_a(ψ_q) u'` (`IsIntertwiningMap.apply_blochWave`). -/
theorem of_compl₂ {T : ∀ a, (Yz a → Z') →ₗ[ℂ] (Y a → V') →ₗ[ℂ] (Yw a → W')}
    {S : ∀ a, (Yz a → Z') →ₗ[ℂ] (Y a → V')}
    {t : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (Dw → W')}
    {s : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V')}
    (hT : ∀ u, IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (c a) (cw a) (planeWave q)
      (T a (blochWave (cz a) (planeWave (-q)) u))) fun _ p ↦ t p u)
    (hSi : ∀ᶠ a in l, (translation ℂ Z' (Site (K a)) (Yz a)).IsIntertwiningMap
      (translation ℂ V' (Site (K a)) (Y a)) (S a))
    (hS : IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (cz a) (c a) (planeWave q) (S a))
      fun _ p ↦ s p) :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ (T a).compl₂ (S a)) fun p ↦ (t p).compl₂ (s p) := by
  intro u u' ℓ
  let : TopologicalSpace ((Dz → Z') →ₗ[ℂ] (Dw → W')) := moduleTopology ℂ _
  have : IsModuleTopology ℂ ((Dz → Z') →ₗ[ℂ] (Dw → W')) := ⟨rfl⟩
  refine (IsTorusSymbolOn.map ((hT u).map₂ hS LinearMap.continuous_uncurry_comp)
    (φ := ℓ ∘ₗ LinearMap.applyₗ u')
    (IsModuleTopology.continuous_of_linearMap (ℓ ∘ₗ LinearMap.applyₗ u'))).congr' ?_ fun _ _ ↦ rfl
  filter_upwards [hSi] with a ha _ q _
  exact congrArg ℓ (LinearMap.congr_fun (ha.blochFibre_comp (c := cz a) (c' := c a)
    (c'' := cw a) (χ := planeWave q) (T a (blochWave (cz a) (planeWave (-q)) u))) u').symm

section Apply

variable {Z V W : α → Type*} [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, FiniteDimensional ℝ (V a)] [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {ev : ∀ a, RealForm (V a) (Y a → V')}
  {ew : ∀ a, RealForm (W a) (Yw a → W')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}

/-- **The bilinear symbol of the second derivative of `z ↦ A(z) J(z)` at a zero of `J`**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)).  Let `J_a` be equivariant under
the translations near `0`, `J_a(0) = 0`, with the symbols `j₁(p)` of `J̃₁` and `j₂(p)` of `J̃₂` at
the Bloch waves, and let the vertices of the family of operators `A_a`, at the Bloch waves of `-q`,
have at the plane waves of `q` the symbols `t(p)`, and `A_a(0)` the fibre `a₀` at the trivial
character.  Then the second derivative of `A_a J_a` has the symbol

`(u, u') ↦ a₀ j₂(p)[u, u'] + t(p)[u] j₁(p) u' + t(-p)[u'] j₁(-p) u`

(`complexFDeriv₂_clm_apply_eq_complexDerivMap`, `compr₂`, `of_compl₂`, `flip`). -/
theorem clm_apply [IsNegReading K R L] {A : ∀ a, Z a → V a →L[ℝ] W a} {J : ∀ a, Z a → V a}
    (hζ : ∀ a, (ez a).IsComplexification (ζ a) (translation ℂ Z' (Site (K a)) (Yz a)))
    (hρ : ∀ a, (ev a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hA : ∀ᶠ a in l, ContDiffAt ℝ 2 (A a) 0) (hJ : ∀ᶠ a in l, ContDiffAt ℝ 2 (J a) 0)
    (hJ₀ : ∀ᶠ a in l, J a 0 = 0) (hJe : ∀ᶠ a in l, (ζ a).IsEquivariantNear (ρ a) (J a) 0)
    {a₀ : (D → V') →ₗ[ℂ] (Dw → W')}
    (hA₀ : ∀ᶠ a in l, blochFibre (c a) (cw a) (planeWave 0)
      ((ev a).extendHom (ew a) (A a 0 : V a →ₗ[ℝ] W a)) = a₀)
    {t : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V') →ₗ[ℂ] (Dw → W')}
    (hA₁ : ∀ u, IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (c a) (cw a) (planeWave q)
      (complexDerivMap (ez a) (ev a) (ew a) (A a) (blochWave (cz a) (planeWave (-q)) u)))
      fun _ p ↦ t p u)
    {j₁ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (D → V')}
    (hJ₁ : IsTorusSymbolOn l K R L (fun a _ q ↦ blochFibre (cz a) (c a) (planeWave q)
      ((ez a).extendHom (ev a) (fderiv ℝ (J a) 0 : Z a →ₗ[ℝ] V a))) fun _ p ↦ j₁ p)
    {j₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (D → V')}
    (hJ₂ : HasBlochSymbol₂On l cz c R L (fun a ↦ complexFDeriv₂ (ez a) (ev a) (J a)) j₂) :
    HasBlochSymbol₂On l cz cw R L (fun a ↦ complexFDeriv₂ (ez a) (ew a) fun z ↦ A a z (J a z))
      fun p ↦ (j₂ p).compr₂ a₀ + ((t p).compl₂ (j₁ p) + ((t (-p)).compl₂ (j₁ (-p))).flip) := by
  have hJi : ∀ᶠ a in l, (translation ℂ Z' (Site (K a)) (Yz a)).IsIntertwiningMap
      (translation ℂ V' (Site (K a)) (Y a))
      ((ez a).extendHom (ev a) (fderiv ℝ (J a) 0 : Z a →ₗ[ℝ] V a)) := by
    filter_upwards [hJe] with a ha
    exact (hζ a).isIntertwiningMap_extendHom (hρ a) ⟨fun g x ↦ by simpa using ha.fderiv_apply g x⟩
  have h := of_compl₂ hA₁ hJi hJ₁
  refine ((hJ₂.compr₂ (hJe.mono fun a ha ↦ isIntertwiningMap_complexFDeriv₂ (hζ a) (hρ a) ha)
    hA₀).add (h.add h.flip)).congr' ?_ fun _ ↦ rfl
  filter_upwards [hA, hJ, hJ₀] with a h₁ h₂ h₃
  exact complexFDeriv₂_clm_apply_eq_complexDerivMap _ _ _ h₁ h₂ h₃

end Apply

end HasBlochSymbol₂On

end CoreLean.WilsonLoop
