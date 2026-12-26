module

public import CoreLean.WilsonLoop.Core.BlochVertexFamily
public import CoreLean.WilsonLoop.Core.TaylorFibreSymbol

/-!
# Bloch vertex families along a linear map of the fields

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: the operators of a step depend on
the fields of the unit lattice through fields `z` of finer lattices, and the current among them
through linear maps such as `B ↦ Q^T B` and `c ↦ H^T c`, which commute with the translations and
have fibre symbols `t(p)`.  If `z ↦ A(z)` is a Bloch vertex family (`IsBlochVertexFamilyAlong`),
so is `y ↦ A(T y)` for such a map `T`: a Bloch wave of `q` with the values `u` on the cell is
mapped to that with the values `t(p_q) u`, and the symbols of the vertices are read there
(`BlochVertexSymbols.compField`).

## Main definitions

* `BlochVertexSymbols.compField`: the symbols of `y ↦ A(T y)`.

## Main statements

* `complexDerivMap_comp_clm`, `complexDeriv₂Map_comp_clm`: the derivatives of `y ↦ G(T y)`.
* `IsBlochVertexFamilyAlong.comp_field`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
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

/-- **The derivative of `y ↦ G(T y)` at the complex fields** is that of `G` at `T̃ y`. -/
theorem complexDerivMap_comp_clm {G : Z → V →L[ℝ] W} (hG : DifferentiableAt ℝ G 0)
    (T : Z₁ →L[ℝ] Z) (y : Vz₁) :
    complexDerivMap ez₁ e e' (fun z ↦ G (T z)) y =
      complexDerivMap ez e e' G (ez₁.extendHom ez (T : Z₁ →ₗ[ℝ] Z) y) := by
  suffices h : complexDerivMap ez₁ e e' (fun z ↦ G (T z)) =
      complexDerivMap ez e e' G ∘ₗ ez₁.extendHom ez (T : Z₁ →ₗ[ℝ] Z) from
    LinearMap.congr_fun h y
  refine ez₁.ext_incl fun z ↦ ?_
  have h : fderiv ℝ (fun z ↦ G (T z)) 0 = (fderiv ℝ G 0).comp T := by
    have := fderiv_comp (𝕜 := ℝ) (0 : Z₁) (g := G) (f := T) (by simpa using hG)
      T.differentiableAt
    simpa [Function.comp_def] using this
  rw [complexDerivMap_incl, LinearMap.comp_apply, RealForm.extendHom_incl, complexDerivMap_incl, h]
  rfl

/-- **The second derivative of `y ↦ G(T y)` at the complex fields** is that of `G` at `T̃ y`,
`T̃ y'`: the second derivative of a linear map vanishes. -/
theorem complexDeriv₂Map_comp_clm {G : Z → V →L[ℝ] W} (hG : ContDiffAt ℝ 2 G 0)
    (T : Z₁ →L[ℝ] Z) (y y' : Vz₁) :
    complexDeriv₂Map ez₁ e e' (fun z ↦ G (T z)) y y' =
      complexDeriv₂Map ez e e' G (ez₁.extendHom ez (T : Z₁ →ₗ[ℝ] Z) y)
        (ez₁.extendHom ez (T : Z₁ →ₗ[ℝ] Z) y') := by
  suffices h : complexDeriv₂Map ez₁ e e' (fun z ↦ G (T z)) =
      (complexDeriv₂Map ez e e' G).compl₁₂ (ez₁.extendHom ez (T : Z₁ →ₗ[ℝ] Z))
        (ez₁.extendHom ez (T : Z₁ →ₗ[ℝ] Z)) from
    LinearMap.congr_fun (LinearMap.congr_fun h y) y'
  refine ez₁.ext_incl fun z ↦ ez₁.ext_incl fun z' ↦ ?_
  have h := fderiv_fderiv_comp_apply (𝕜 := ℝ) (f := G) (g := T) (x := 0) (by simpa using hG)
    T.contDiff.contDiffAt z z'
  have h₀ : fderiv ℝ (fderiv ℝ T) 0 = 0 := by
    have : fderiv ℝ T = fun _ ↦ T := funext fun _ ↦ T.fderiv
    rw [this, fderiv_fun_const, Pi.zero_apply]
  rw [map_zero, h₀, T.fderiv] at h
  simp only [_root_.zero_apply, map_zero, add_zero] at h
  rw [complexDeriv₂Map_incl_incl, LinearMap.compl₁₂_apply, RealForm.extendHom_incl,
    RealForm.extendHom_incl, complexDeriv₂Map_incl_incl]
  exact congrArg (fun S : V →L[ℝ] W ↦ e.extendHom e' (S : V →ₗ[ℝ] W)) h

end Deriv

namespace BlochVertexSymbols

variable {Dz Dz₁ Z' Z₁' D V' D' W' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup Z₁']
  [Module ℂ Z₁'] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

/-- **The symbols of `y ↦ A(T y)`** (Supplement `S-sec:symbols`, "Symbols",
`S-eq:vertex-symbols`) from those `s` of `z ↦ A(z)` and the fibre symbol `t` of the linear map
`T` of the fields: the vertices at the Bloch wave of `±q` with the values `u` on the cell are read
at the values `t(±p) u`, and those at a Bloch wave of `0` at `t(0) u`. -/
@[simps]
def compField (s : BlochVertexSymbols Dz Z' D V' D' W')
    (t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')) :
    BlochVertexSymbols Dz₁ Z₁' D V' D' W' where
  f₀ := s.f₀
  g₁ p' p := s.g₁ p' p ∘ₗ t p
  g₁' p' p := s.g₁' p' p ∘ₗ t (-p)
  g₁₀ p' := s.g₁₀ p' ∘ₗ t 0
  g₂ p' p := (s.g₂ p' p).compl₁₂ (t (-p)) (t p)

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
  [∀ a, NormedAddCommGroup (Z₁ a)] [∀ a, NormedSpace ℝ (Z₁ a)]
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

/-- **A Bloch vertex family along a linear map of the fields** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`): if `z ↦ A(z)` is a Bloch vertex family with the symbols `s`,
and the linear maps `T_a` of the fields commute with the translations and have the fibre symbol
`t`, periodic, and continuous at `p ≢ 0`, then `y ↦ A(T y)` is one with the symbols
`s.compField t`. -/
theorem IsBlochVertexFamilyAlong.comp_field {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s)
    (hζ₁ : ∀ a, (ez₁ a).IsComplexification (ζ₁ a) (translation ℂ Z₁' (Site (K a)) (Yz₁ a)))
    {T : ∀ a, Z₁ a →L[ℝ] Z a}
    (hT : ∀ a, (ζ₁ a).IsIntertwiningMap (ζ a) (T a : Z₁ a →ₗ[ℝ] Z a))
    {t : EuclideanSpace ℝ (Fin 4) → (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z')}
    (ht : HasFibreSymbol l cz₁ cz
      (fun a ↦ (ez₁ a).extendHom (ez a) (T a : Z₁ a →ₗ[ℝ] Z a)) t)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, t (p + ℓ) = t p)
    (hcont : ContinuousOn t {p | 0 < momentumDist p}) :
    IsBlochVertexFamilyAlong l c c' cz₁ e e' ez₁ ζ₁ ρ σ (fun a q z ↦ A a q (T a z))
      (s.compField t) := by
  -- a Bloch wave of `q` goes to that of the values `t(p_q) u`
  have hwave (a) (χ : AddChar (Site (K a)) ℂ) (u : Dz₁ → Z₁') :
      (ez₁ a).extendHom (ez a) (T a : Z₁ a →ₗ[ℝ] Z a) (blochWave (cz₁ a) χ u) =
        blochWave (cz a) χ (blochFibre (cz₁ a) (cz a) χ
          ((ez₁ a).extendHom (ez a) (T a : Z₁ a →ₗ[ℝ] Z a)) u) :=
    ((hζ₁ a).isIntertwiningMap_extendHom (h.isComplexification_field a) (hT a)).apply_blochWave u
  have hsym := ht.isTorusSymbolAlong_external hper hcont
  have hcoord (u : Dz₁ → Z₁') (ℓ : Module.Dual ℂ (Dz → Z')) :
      Continuous fun S : (Dz₁ → Z₁') →ₗ[ℂ] (Dz → Z') ↦ ℓ (S u) :=
    IsModuleTopology.continuous_of_linearMap (ℓ ∘ₗ LinearMap.applyₗ u)
  have h₁ (u : Dz₁ → Z₁') (ℓ : Module.Dual ℂ (Dz → Z')) := hsym.map (hcoord u ℓ)
  have h₁' (u : Dz₁ → Z₁') (ℓ : Module.Dual ℂ (Dz → Z')) := hsym.comp_neg.map (hcoord u ℓ)
  have hd := h.contDiffAt
  have hv := h.hasBlochVertexSymbols
  refine ⟨⟨h.isComplexification_left, h.isComplexification_right, ?_, ?_, ?_⟩, hζ₁, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.isCovariantNear] with a ha q g
    have hc : Tendsto (T a) (𝓝 0) (𝓝 0) := by
      simpa using (T a).continuous.tendsto 0
    filter_upwards [hc.eventually (ha q g)] with x hx
    rw [← hx]
    exact congrArg (fun z ↦ (A a q z : V a →ₗ[ℝ] W a)) ((hT a).isIntertwining g x)
  · filter_upwards [hd] with a ha q
    exact ContDiffAt.comp 0 (by simpa using ha q) (T a).contDiff.contDiffAt
  · simpa using h.symbol_zero
  · intro u
    refine (IsTorusSymbolOn.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)
        (complexDerivMap (ez a) (e a) (e' a) (A a q))) hv.vertex
      fun ℓ ↦ (h₁ u ℓ).mono (Finset.empty_subset _)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hd] with a ha q' q _
    rw [blochFibreWaveₗ_apply, complexDerivMap_comp_clm (ez a) (ez₁ a) _ _
      ((ha q).differentiableAt (by norm_num)), hwave]
  · intro u
    refine (IsTorusSymbolOn.linearMap_apply
      (L := fun a q' q ↦ blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave (-q))
        (complexDerivMap (ez a) (e a) (e' a) (A a q))) hv.vertex'
      fun ℓ ↦ (h₁' u ℓ).mono
        (torusSymbolRegularSet_anti (Finset.empty_subset _)) fun _ _ _ ↦ id).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hd] with a ha q' q _
    rw [blochFibreWaveₗ_apply, complexDerivMap_comp_clm (ez a) (ez₁ a) _ _
      ((ha q).differentiableAt (by norm_num)), hwave]
  · intro u
    refine (hv.vertex₀ (t 0 u)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hd, ht] with a ha hta q' q _
    rw [complexDerivMap_comp_clm (ez a) (ez₁ a) _ _ ((ha q).differentiableAt (by norm_num)),
      hwave, hta 0, torusMomentum_zero]
  · intro u u'
    refine (IsTorusSymbolOn.linearMap_apply₂
      (L := fun a q' q ↦ (blochFibreWaveₗ (c a) (c' a) (cz a) (planeWave q') (planeWave q)) ∘ₗ
        (complexDeriv₂Map (ez a) (e a) (e' a) (A a q)) ∘ₗ blochWave (cz a) (planeWave (-q)))
      hv.vertex₂ (fun ℓ ↦ (h₁' u ℓ).mono
        (torusSymbolRegularSet_anti (Finset.empty_subset _)) fun _ _ _ ↦ id)
      fun ℓ ↦ (h₁ u' ℓ).mono (Finset.empty_subset _)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hd] with a ha q' q _
    simp only [LinearMap.comp_apply, blochFibreWaveₗ_apply]
    rw [complexDeriv₂Map_comp_clm (ez a) (ez₁ a) _ _ (ha q), hwave, hwave]

end CoreLean.WilsonLoop
