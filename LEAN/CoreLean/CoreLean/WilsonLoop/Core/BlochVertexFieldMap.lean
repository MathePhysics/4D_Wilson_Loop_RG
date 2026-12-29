module

public import CoreLean.WilsonLoop.Core.BilinearBlochSymbol
public import CoreLean.WilsonLoop.Core.BlochVertexFamily

/-!
# Bloch vertex families along a map of the fields

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:top-taylor` (i): the operators
of a step depend on the fields of a lattice through maps `Φ` which are not linear, such as the
current `J(V)` and the field `H(V)ᵀ J(V)`.  If `z ↦ A(z)` is a Bloch vertex family
(`IsBlochVertexFamilyOn`), and `Φ` commutes with the translations near `0`, `Φ(0) = 0`, with the
fibre symbol `t(p)` of its derivative at `0` and the bilinear symbol `t₂(p)` of its second
derivative at the Bloch waves of `-q` and `q` (`HasBlochSymbol₂On`), then `y ↦ A(Φ(y))` is a
Bloch vertex family.

By the chain rule its vertex of second order is `Ã₂[Φ̃₁ y, Φ̃₁ y'] + Ã₁[Φ̃₂[y, y']]`.  At the Bloch
waves of `-q` and `q` the field `Φ̃₂[y, y']` is a Bloch wave of `0`, so the second term is read by
the vertex `g₁₀` of `A` at the Bloch waves of `0`, at every pair of labels where that vertex has
its symbol.

## Main definitions

* `BlochVertexSymbols.compFieldMap`: the symbols of `y ↦ A(Φ(y))`.

## Main statements

* `complexDerivMap_comp_fieldMap`, `complexDeriv₂Map_comp_fieldMap`: the derivatives of
  `y ↦ G(Φ(y))` at the complex fields.
* `IsBlochVertexFamilyOn.comp_fieldMap`, `IsBlochVertexFamilyAlong.comp_fieldMap`: **the Bloch
  vertex family `y ↦ A(Φ(y))`**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter AddAction Representation LinearMap
open scoped Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

section Deriv

variable {V W Z Z₁ V₁ W₁ Vz Vz₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup Vz] [Module ℂ Vz] [AddCommGroup Vz₁] [Module ℂ Vz₁]
  (ez : RealForm Z Vz) (ez₁ : RealForm Z₁ Vz₁) (e : RealForm V V₁) (e' : RealForm W W₁)

/-- **The derivative of `y ↦ G(Φ(y))` at the complex fields**, `Φ(0) = 0`, is that of `G` at
`Φ̃₁ y`. -/
theorem complexDerivMap_comp_fieldMap {G : Z → V →L[ℝ] W} {Φ : Z₁ → Z}
    (hG : DifferentiableAt ℝ G 0) (hΦ : DifferentiableAt ℝ Φ 0) (hΦ₀ : Φ 0 = 0) (y : Vz₁) :
    complexDerivMap ez₁ e e' (fun z ↦ G (Φ z)) y =
      complexDerivMap ez e e' G (ez₁.extendHom ez (fderiv ℝ Φ 0 : Z₁ →ₗ[ℝ] Z) y) := by
  suffices h : complexDerivMap ez₁ e e' (fun z ↦ G (Φ z)) =
      complexDerivMap ez e e' G ∘ₗ ez₁.extendHom ez (fderiv ℝ Φ 0 : Z₁ →ₗ[ℝ] Z) from
    LinearMap.congr_fun h y
  refine ez₁.ext_incl fun z ↦ ?_
  have h : fderiv ℝ (fun z ↦ G (Φ z)) 0 = (fderiv ℝ G 0).comp (fderiv ℝ Φ 0) := by
    rw [show (fun z ↦ G (Φ z)) = G ∘ Φ from rfl, fderiv_comp 0 (by rwa [hΦ₀]) hΦ, hΦ₀]
  rw [complexDerivMap_incl, LinearMap.comp_apply, RealForm.extendHom_incl, complexDerivMap_incl, h]
  rfl

/-- **The second derivative of `y ↦ G(Φ(y))` at the complex fields**, `Φ(0) = 0`:
`G̃₂[Φ̃₁ y, Φ̃₁ y'] + G̃₁[Φ̃₂[y, y']]` (`fderiv_fderiv_comp_apply`). -/
theorem complexDeriv₂Map_comp_fieldMap {G : Z → V →L[ℝ] W} {Φ : Z₁ → Z} (hG : ContDiffAt ℝ 2 G 0)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hΦ₀ : Φ 0 = 0) (y y' : Vz₁) :
    complexDeriv₂Map ez₁ e e' (fun z ↦ G (Φ z)) y y' =
      complexDeriv₂Map ez e e' G (ez₁.extendHom ez (fderiv ℝ Φ 0 : Z₁ →ₗ[ℝ] Z) y)
          (ez₁.extendHom ez (fderiv ℝ Φ 0 : Z₁ →ₗ[ℝ] Z) y') +
        complexDerivMap ez e e' G (complexFDeriv₂ ez₁ ez Φ y y') := by
  suffices h : complexDeriv₂Map ez₁ e e' (fun z ↦ G (Φ z)) =
      (complexDeriv₂Map ez e e' G).compl₁₂ (ez₁.extendHom ez (fderiv ℝ Φ 0 : Z₁ →ₗ[ℝ] Z))
          (ez₁.extendHom ez (fderiv ℝ Φ 0 : Z₁ →ₗ[ℝ] Z)) +
        (complexFDeriv₂ ez₁ ez Φ).compr₂ (complexDerivMap ez e e' G) from
    LinearMap.congr_fun (LinearMap.congr_fun h y) y'
  refine ez₁.ext_incl fun z ↦ ez₁.ext_incl fun z' ↦ ?_
  have h := fderiv_fderiv_comp_apply (𝕜 := ℝ) (f := G) (g := Φ) (x := 0) (by rwa [hΦ₀]) hΦ z z'
  rw [hΦ₀] at h
  rw [complexDeriv₂Map_incl_incl, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, RealForm.extendHom_incl,
    RealForm.extendHom_incl, complexDeriv₂Map_incl_incl, complexFDeriv₂_incl_incl,
    complexDerivMap_incl]
  exact (congrArg (fun S : V →L[ℝ] W ↦ e.extendHom e' (S : V →ₗ[ℝ] W)) h).trans
    (map_add (e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ) _ _)

end Deriv

namespace BlochVertexSymbols

variable {Dz Dz₁ Z' Z₁' D V' D' W' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup Z₁']
  [Module ℂ Z₁'] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

/-- **The symbols of `y ↦ A(Φ(y))`** (Supplement `S-eq:vertex-symbols`, `S-lem:top-taylor` (i)) from
those `s` of `z ↦ A(z)`, the fibre symbol `t` of the derivative of `Φ` at `0` and the bilinear
symbol `t₂` of its second derivative:
* `f₀(p')` at `0`;
* `g₁(p', p) t(p) u` at the Bloch waves of `q`, `g₁'(p', p) t(-p) u` at those of `-q`,
  `g₁₀(p') t(0) u` at those of `0`;
* `g₂(p', p)[t(-p) u, t(p) u'] + g₁₀(p')(t₂(p)[u, u'])` for the vertices of second order. -/
@[simps]
def compFieldMap (s : BlochVertexSymbols Dz Z' D V' D' W')
    (t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z'))
    (t₂ : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')) :
    BlochVertexSymbols Dz₁ Z₁' D V' D' W' where
  f₀ := s.f₀
  g₁ p' p := s.g₁ p' p ∘ₗ t p
  g₁' p' p := s.g₁' p' p ∘ₗ t (-p)
  g₁₀ p' := s.g₁₀ p' ∘ₗ t 0
  g₂ p' p := (s.g₂ p' p).compl₁₂ (t (-p)) (t p) + (t₂ p).compr₂ (s.g₁₀ p')

end BlochVertexSymbols

variable {D D' Dz Dz₁ V' W' Z' Z₁' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup Z₁'] [Module ℂ Z₁']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [IsModuleTopology ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  [Finite Dz] [Module.Finite ℂ Z']
  [TopologicalSpace ((Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z'))]
  [IsModuleTopology ℂ ((Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz Yz₁ V W Z Z₁ : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, AddAction (Site (K a)) (Yz₁ a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, NormedAddCommGroup (Z₁ a)] [∀ a, NormedSpace ℝ (Z₁ a)]
  [∀ a, FiniteDimensional ℝ (Z₁ a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cz₁ : ∀ a, FundamentalChart (Site (K a)) Dz₁ (Yz₁ a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
  {ez : ∀ a, RealForm (Z a) (Yz a → Z')} {ez₁ : ∀ a, RealForm (Z₁ a) (Yz₁ a → Z₁')}
  {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
  {ζ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z₁ a)}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}

/-- **A Bloch vertex family along a map of the fields, on a reading** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`, `S-lem:top-taylor` (i)): if `z ↦ A(z)` is a Bloch vertex family
with the symbols `s`, and the maps `Φ_a` of the fields, `Φ_a(0) = 0`, are eventually equivariant
near `0` and of class `C²` at `0`, with the fibre symbol `t` of the derivatives, periodic, and
continuous on the reading of the external momentum, and the bilinear symbol `t₂` of the second
derivatives at the Bloch waves of `-q` and `q`, then `y ↦ A(Φ(y))` is a Bloch vertex family with the
symbols `s.compFieldMap t t₂`. -/
theorem IsBlochVertexFamilyOn.comp_fieldMap
    {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {L : ∀ a, Site (K a) → Site (K a) → Prop} [IsNegReading K (R ∅) L]
    (hR : IsShiftReading K R L)
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyOn R L l c c' cz e e' ez ζ ρ σ A s)
    (hζ₁ : ∀ a, (ez₁ a).IsComplexification (ζ₁ a) (translation ℂ Z₁' (Site (K a)) (Yz₁ a)))
    {Φ : ∀ a, Z₁ a → Z a} (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    (hΦ : ∀ᶠ a in l, (ζ₁ a).IsEquivariantNear (ζ a) (Φ a) 0)
    (hΦd : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0)
    {t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    (ht : HasFibreSymbol l cz₁ cz
      (fun a ↦ (ez₁ a).extendHom (ez a) (fderiv ℝ (Φ a) 0 : Z₁ a →ₗ[ℝ] Z a)) t)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, t (p + ℓ) = t p)
    (hcont : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ t x.2) (R ∅))
    {t₂ : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    (ht₂ : HasBlochSymbol₂On l cz₁ cz (R ∅) L
      (fun a ↦ complexFDeriv₂ (ez₁ a) (ez a) (Φ a)) t₂) :
    IsBlochVertexFamilyOn R L l c c' cz₁ e e' ez₁ ζ₁ ρ σ (fun a q z ↦ A a q (Φ a z))
      (s.compFieldMap t t₂) := by
  have : ContinuousAdd ((D → V') →ₗ[ℂ] (D' → W')) := IsModuleTopology.toContinuousAdd ℂ _
  have hC := h.isComplexification_field
  -- the derivative takes a Bloch wave of `q` to that of the values `t(p_q) u`
  have hwave : ∀ᶠ a in l, ∀ (χ : AddChar (Site (K a)) ℂ) (u : Dz₁ → Z₁'),
      (ez₁ a).extendHom (ez a) (fderiv ℝ (Φ a) 0 : Z₁ a →ₗ[ℝ] Z a) (blochWave (cz₁ a) χ u) =
        blochWave (cz a) χ (blochFibre (cz₁ a) (cz a) χ
          ((ez₁ a).extendHom (ez a) (fderiv ℝ (Φ a) 0 : Z₁ a →ₗ[ℝ] Z a)) u) := by
    filter_upwards [hΦ] with a ha χ u
    exact ((hζ₁ a).isIntertwiningMap_extendHom (hC a)
      ⟨fun g x ↦ by simpa using ha.fderiv_apply g x⟩).apply_blochWave u
  -- the second derivative takes the Bloch waves of `-q` and `q` to a Bloch wave of `0`
  have hwave₂ : ∀ᶠ a in l, ∀ (q : Site (K a)) (u u' : Dz₁ → Z₁'),
      complexFDeriv₂ (ez₁ a) (ez a) (Φ a) (blochWave (cz₁ a) (planeWave (-q)) u)
          (blochWave (cz₁ a) (planeWave q) u') =
        blochWave (cz a) (planeWave 0) (blochRestrict ℂ (cz a) (complexFDeriv₂ (ez₁ a) (ez a) (Φ a)
          (blochWave (cz₁ a) (planeWave (-q)) u) (blochWave (cz₁ a) (planeWave q) u'))) := by
    filter_upwards [hΦ] with a ha q u u'
    have hmem := (isIntertwiningMap_complexFDeriv₂ (hζ₁ a) (hC a) ha).apply_apply_mem_isotypic
      (blochWave_mem_isotypic (cz₁ a) (planeWave (-q)) u)
      (blochWave_mem_isotypic (cz₁ a) (planeWave q) u')
    rw [planeWave_neg, neg_add_cancel, ← planeWave_zero_eq_zero (n := K a), ← planeWave_neg]
      at hmem
    exact (blochWave_blochRestrict (cz a) _ hmem).symm
  have hsym : IsTorusSymbolOn l K (R ∅) L _ _ := ht.isTorusSymbolOn_external hper hcont
  have hcoord (u : Dz₁ → Z₁') (ℓ : Module.Dual ℂ (Dz → Z')) :
      Continuous fun S : (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z') ↦ ℓ (S u) :=
    IsModuleTopology.continuous_of_linearMap (ℓ ∘ₗ LinearMap.applyₗ u)
  have h₁ (S : Finset ℤ) (u : Dz₁ → Z₁') (ℓ : Module.Dual ℂ (Dz → Z')) :=
    (hsym.map (hcoord u ℓ)).mono (L' := L) (hR.anti (Finset.empty_subset S)) fun _ _ _ ↦ id
  have h₁' (S : Finset ℤ) (u : Dz₁ → Z₁') (ℓ : Module.Dual ℂ (Dz → Z')) :=
    (hsym.comp_neg.map (hcoord u ℓ)).mono (L' := L) (hR.anti (Finset.empty_subset S))
      fun _ _ _ ↦ id
  have hd := h.contDiffAt
  have hv := h.hasBlochVertexSymbols
  have hd₁ := hΦd.mono fun a ha ↦ ha.differentiableAt two_ne_zero
  refine ⟨⟨h.isComplexification_left, h.isComplexification_right, ?_, ?_, ?_⟩, hζ₁, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.isCovariantNear, hΦ, hΦ₀, hd₁] with a ha hΦ hΦ₀ hΦd q g
    have hc : Tendsto (Φ a) (𝓝 0) (𝓝 0) := by simpa [hΦ₀] using hΦd.continuousAt.tendsto
    filter_upwards [hc.eventually (ha q g), hΦ g] with x hx hg
    rw [← hx, hg]
  · filter_upwards [hd, hΦd, hΦ₀] with a ha hΦd hΦ₀ q
    exact ContDiffAt.comp 0 (by rw [hΦ₀]; exact ha q) hΦd
  · exact h.symbol_zero.congr' (by filter_upwards [hΦ₀] with a ha _ _ _ using by rw [ha])
      fun _ _ ↦ rfl
  · intro u
    refine (IsTorusSymbolOn.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)
        (complexDerivMap (ez a) (e a) (e' a) (A a q))) hv.vertex (h₁ _ u)).congr' ?_
      fun _ _ ↦ rfl
    filter_upwards [hd, hd₁, hΦ₀, hwave] with a ha hΦd hΦ₀ hw q' q _
    rw [blochFibreWaveₗ_apply, complexDerivMap_comp_fieldMap (ez a) (ez₁ a) _ _
      ((ha q).differentiableAt two_ne_zero) hΦd hΦ₀, hw]
  · intro u
    refine (IsTorusSymbolOn.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave (-q))
        (complexDerivMap (ez a) (e a) (e' a) (A a q))) hv.vertex' (h₁' _ u)).congr' ?_
      fun _ _ ↦ rfl
    filter_upwards [hd, hd₁, hΦ₀, hwave] with a ha hΦd hΦ₀ hw q' q _
    rw [blochFibreWaveₗ_apply, complexDerivMap_comp_fieldMap (ez a) (ez₁ a) _ _
      ((ha q).differentiableAt two_ne_zero) hΦd hΦ₀, hw]
  · intro u
    refine (hv.vertex₀ (t 0 u)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hd, hd₁, hΦ₀, hwave, ht] with a ha hΦd hΦ₀ hw hta q' q _
    rw [complexDerivMap_comp_fieldMap (ez a) (ez₁ a) _ _
      ((ha q).differentiableAt two_ne_zero) hΦd hΦ₀, hw, hta 0, torusMomentum_zero]
  · intro u u'
    refine ((IsTorusSymbolOn.linearMap_apply₂
      (L := fun a q' q ↦ (blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)) ∘ₗ
        (complexDeriv₂Map (ez a) (e a) (e' a) (A a q)) ∘ₗ blochWave (cz a) (planeWave (-q)))
      hv.vertex₂ (h₁' _ u) (h₁ _ u')).add (IsTorusSymbolOn.linearMap_apply
        (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave 0)
          (complexDerivMap (ez a) (e a) (e' a) (A a q)))
        (fun v ↦ (hv.vertex₀ v).mono (L' := L) (hR.anti (by simp)) fun _ _ _ ↦ id) fun ℓ ↦
          (ht₂ u u' ℓ).mono (hR.anti (Finset.empty_subset _)) fun _ _ _ ↦ id)).congr' ?_
        fun _ _ ↦ rfl
    filter_upwards [hd, hΦd, hΦ₀, hwave, hwave₂] with a ha hΦd hΦ₀ hw hw₂ q' q _
    simp only [LinearMap.comp_apply, blochFibreWaveₗ_apply]
    rw [complexDeriv₂Map_comp_fieldMap (ez a) (ez₁ a) _ _ (ha q) hΦd hΦ₀, hw, hw,
      blochFibre_add]
    exact congrArg (fun v ↦ _ + blochFibre (c a) (c' a) (planeWave q')
      (complexDerivMap (ez a) (e a) (e' a) (A a q) v)) (hw₂ q u u').symm

/-- `IsBlochVertexFamilyOn.comp_fieldMap` off the singular points of the vertices: the fibre symbol
of the derivatives is continuous at `p ≢ 0`. -/
theorem IsBlochVertexFamilyAlong.comp_fieldMap {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s)
    (hζ₁ : ∀ a, (ez₁ a).IsComplexification (ζ₁ a) (translation ℂ Z₁' (Site (K a)) (Yz₁ a)))
    {Φ : ∀ a, Z₁ a → Z a} (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    (hΦ : ∀ᶠ a in l, (ζ₁ a).IsEquivariantNear (ζ a) (Φ a) 0)
    (hΦd : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0)
    {t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    (ht : HasFibreSymbol l cz₁ cz
      (fun a ↦ (ez₁ a).extendHom (ez a) (fderiv ℝ (Φ a) 0 : Z₁ a →ₗ[ℝ] Z a)) t)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, t (p + ℓ) = t p)
    (hcont : ContinuousOn t {p | 0 < momentumDist p})
    {t₂ : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    (ht₂ : HasBlochSymbol₂Along l cz₁ cz (fun a ↦ complexFDeriv₂ (ez₁ a) (ez a) (Φ a)) t₂) :
    IsBlochVertexFamilyAlong l c c' cz₁ e e' ez₁ ζ₁ ρ σ (fun a q z ↦ A a q (Φ a z))
      (s.compFieldMap t t₂) :=
  IsBlochVertexFamilyOn.comp_fieldMap (isShiftReading_torusSymbolRegularSet K) h hζ₁ hΦ₀ hΦ hΦd ht
    hper (hcont.comp continuous_snd.continuousOn fun _ hx ↦ hx.1) ht₂

end CoreLean.WilsonLoop
