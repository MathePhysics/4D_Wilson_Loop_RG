module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.TaylorFibreSymbol
public import CoreLean.WilsonLoop.Core.TaylorSymbolEquation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The Taylor symbols of a composite, of both orders

Supplement `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols": composites are taken fibrewise).  Let
`Ψ_a = F_a ∘ Φ_a` near `0`, `Φ_a(0) = 0`, where the Taylor coefficients of the maps `Φ_a` of the
fields have the symbols `φ₁`, `φ₁'`, `φ₂` (`HasTaylorSymbolsAlong`), the derivatives `DF_a(0)~` have
the fibre symbol `s(p)` (`HasFibreSymbol`) and the second derivatives `D²F_a(0)~` the bilinear
symbol `f₂(p)` (`HasBlochSymbol₂Along`).  Then the values on a cell of the Taylor coefficients of
`Ψ_a` have the symbols

`s(p) φ₁(p)`, `s(-p) φ₁'(p)`, `s(0) φ₂(p) + f₂(p)[φ₁'(p), φ₁(p)]`

(`HasTaylorSymbolsAlong.hasTaylorCellSymbolsAlong_comp`).  The second order is
`HasTaylorSymbolsAlong.isTorusSymbolAlong_comp`.

## Main statements

* `HasTaylorSymbols₁Along.hasTaylorCellSymbols₁Along_comp`,
  `HasTaylorSymbolsAlong.hasTaylorCellSymbolsAlong_comp`: the symbols of a composite.
* `HasTaylorCellSymbolsAlong.clm_comp`: the coefficients read through another real form of the
  same complex fields have the same symbols.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open AddAction Filter Function Representation
open scoped Topology LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Two real forms of the same complex fields -/

section RealFormChange

variable {β E Z Z' Vz : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z'] [AddCommGroup Vz] [Module ℂ Vz] (ez : RealForm Z Vz) (ez' : RealForm Z' Vz)
  {g : Z →L[ℝ] Z'} {Φ : (β → E) → Z}

/-- **The coefficient of first order read through another real form**: if `g : Z → Z'` is
compatible with the inclusions of two real forms in the same complex space, `g ∘ Φ` has the
coefficient of first order of `Φ`. -/
theorem complexFieldDeriv_clm_comp (hg : ∀ z, ez'.incl (g z) = ez.incl z)
    (hΦ : DifferentiableAt ℝ Φ 0) (X : E) (w : β → ℂ) :
    complexFieldDeriv ez' (fun b ↦ g (Φ b)) X w = complexFieldDeriv ez Φ X w := by
  have h : fderiv ℝ (fun b ↦ g (Φ b)) 0 = g ∘L fderiv ℝ Φ 0 :=
    (g.hasFDerivAt.comp 0 hΦ.hasFDerivAt).fderiv
  simp only [complexFieldDeriv_apply, h, ContinuousLinearMap.comp_apply, hg]

/-- **The coefficient of second order read through another real form**
(`complexFieldDeriv_clm_comp`). -/
theorem complexFieldDeriv₂_clm_comp (hg : ∀ z, ez'.incl (g z) = ez.incl z)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (X : E) (w w' : β → ℂ) :
    complexFieldDeriv₂ ez' (fun b ↦ g (Φ b)) X w w' = complexFieldDeriv₂ ez Φ X w w' := by
  simp only [complexFieldDeriv₂_apply, g.fderiv_fderiv_comp_left_apply hΦ, hg]

end RealFormChange

section Symbols

attribute [local instance] AddAction.prodSnd

variable {Dz Dw E Z' W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup Z']
  [Module ℂ Z'] [AddCommGroup W'] [Module ℂ W']
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Yz Yw Z W W₁ : α → Type*}
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, AddAction (Site (K a)) (Yw a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (W₁ a)] [∀ a, NormedSpace ℝ (W₁ a)]
  {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cw : ∀ a, FundamentalChart (Site (K a)) Dw (Yw a)} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ew : ∀ a, RealForm (W a) (Yw a → W')} {ew₁ : ∀ a, RealForm (W₁ a) (Yw a → W')}
  {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a} {F : ∀ a, Z a → W a}
  {Ψ : ∀ a, (Fin 4 × Site (K a) → E) → W a}

/-- **The symbols of the coefficients read through another real form** of the same complex fields
are the same (`complexFieldDeriv_clm_comp`, `complexFieldDeriv₂_clm_comp`): the `ℓ²` fields and the
plain fields, in particular. -/
theorem HasTaylorCellSymbolsAlong.clm_comp
    {ψ₁ ψ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dw → W'}
    {ψ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dw → W'}
    (h : HasTaylorCellSymbolsAlong l cw ew Ψ ψ₁ ψ₁' ψ₂) {g : ∀ a, W a →L[ℝ] W₁ a}
    (hg : ∀ a z, (ew₁ a).incl (g a z) = (ew a).incl z) (hΨ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Ψ a) 0) :
    HasTaylorCellSymbolsAlong l cw ew₁ (fun a b ↦ g a (Ψ a b)) ψ₁ ψ₁' ψ₂ where
  symbol₁ ν X ℓ := (h.symbol₁ ν X ℓ).congr' (hΨ.mono fun a ha _ _ ↦ by
    rw [complexFieldDeriv_clm_comp _ _ (hg a) (ha.differentiableAt two_ne_zero)]) fun _ _ ↦ rfl
  symbol₁' μ X ℓ := (h.symbol₁' μ X ℓ).congr' (hΨ.mono fun a ha _ _ ↦ by
    rw [complexFieldDeriv_clm_comp _ _ (hg a) (ha.differentiableAt two_ne_zero)]) fun _ _ ↦ rfl
  symbol₂ μ ν X ℓ := (h.symbol₂ μ ν X ℓ).congr' (hΨ.mono fun a ha _ _ ↦ by
    rw [complexFieldDeriv₂_clm_comp _ _ (hg a) ha]) fun _ _ ↦ rfl

/-! ### The symbols of a composite -/

variable [Finite Dz] [Module.Finite ℂ Z']
  {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
  {s : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dw → W')}

/-- **The symbols of first order of a composite** (Supplement `S-lem:top-taylor` (i),
`S-sec:symbols`, "Symbols"): if `Ψ_a = F_a ∘ Φ_a` near `0`, `Φ_a(0) = 0`, both differentiable at
`0`, the coefficients of first order of `Φ` are Bloch waves with the symbols `φ₁`, `φ₁'`
(`HasTaylorSymbols₁Along`), and the derivatives `DF_a(0)~` have the continuous periodic fibre symbol
`s`, then the values on a cell of the coefficients of first order of `Ψ` have the symbols
`s(p) φ₁(p)` and `s(-p) φ₁'(p)`, the conjugate plane wave being that of `-q`
(`complexFieldDeriv_comp`, `IsTorusSymbolOn.linearMap_apply`, `IsTorusSymbolAlong.comp_neg`). -/
theorem HasTaylorSymbols₁Along.hasTaylorCellSymbols₁Along_comp
    (hΦ : HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁')
    (hΨ : ∀ᶠ a in l, Ψ a =ᶠ[𝓝 0] fun b ↦ F a (Φ a b))
    (hF : ∀ᶠ a in l, DifferentiableAt ℝ (F a) 0) (hΦ₁ : ∀ᶠ a in l, DifferentiableAt ℝ (Φ a) 0)
    (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    (hs : HasFibreSymbol l cz cw
      (fun a ↦ (ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) s)
    (hsc : Continuous s) (hsp : MomentumPeriodic s) :
    HasTaylorCellSymbols₁Along l cw ew Ψ (fun p ν X ↦ s p (φ₁ p ν X))
      fun p μ X ↦ s (-p) (φ₁' p μ X) := by
  have hT := hs.isTorusSymbolAlong_external hsp hsc.continuousOn
  -- a coordinate of a value of the fibres
  have hv (u : Dz → Z') (ℓ : Module.Dual ℂ (Dw → W')) :
      Continuous fun T : (Dz → Z') →ₗ[ℂ] (Dw → W') ↦ ℓ (T u) :=
    IsModuleTopology.continuous_of_linearMap (ℓ ∘ₗ LinearMap.applyₗ u)
  constructor
  · intro ν X ℓ
    refine (IsTorusSymbolOn.linearMap_apply (L := fun a _ q ↦ ℓ ∘ₗ blochFibre (cz a) (cw a)
      (planeWave q) ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)))
      (g := fun _ p ↦ ℓ ∘ₗ s p)
      (fun u ↦ hT.map (hv u ℓ)) (hΦ.symbol₁ ν X)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hΦ.mem_isotypic, hΨ, hF, hΦ₁, hΦ₀] with a hiso hΨa hFa hΦa hΦ₀a q' q _
    rw [complexFieldDeriv_comp (ez a) (ew a) hΨa hFa hΦa hΦ₀a, LinearMap.comp_apply,
      blochFibre_apply, blochWave_blochRestrict _ _ (hiso q ν X)]
  · intro μ X ℓ
    refine (IsTorusSymbolOn.linearMap_apply (L := fun a _ q ↦ ℓ ∘ₗ blochFibre (cz a) (cw a)
      (planeWave (-q)) ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)))
      (g := fun _ p ↦ ℓ ∘ₗ s (-p))
      (fun u ↦ hT.comp_neg.map (hv u ℓ)) (hΦ.symbol₁' μ X)).congr' ?_ fun _ _ ↦ rfl
    filter_upwards [hΦ.mem_isotypic', hΨ, hF, hΦ₁, hΦ₀] with a hiso hΨa hFa hΦa hΦ₀a q' q _
    rw [complexFieldDeriv_comp (ez a) (ew a) hΨa hFa hΦa hΦ₀a, LinearMap.comp_apply,
      blochFibre_apply, blochWave_blochRestrict _ _ (hiso q μ X)]

/-- **The Taylor symbols of a composite** (Supplement `S-lem:top-taylor` (i), `S-sec:symbols`,
"Symbols"): if `Ψ_a = F_a ∘ Φ_a` near `0`, `Φ_a(0) = 0`, both of class `C²` at `0`, the Taylor
coefficients of `Φ` have the symbols `φ₁`, `φ₁'`, `φ₂` (`HasTaylorSymbolsAlong`), the derivatives
`DF_a(0)~` have the continuous periodic fibre symbol `s` and the second derivatives the bilinear
symbol `f₂` (`HasBlochSymbol₂Along`), then the values on a cell of the Taylor coefficients of `Ψ`
have the symbols `s(p) φ₁(p)`, `s(-p) φ₁'(p)` and `s(0) φ₂(p) + f₂(p)[φ₁'(p), φ₁(p)]`
(`HasTaylorSymbols₁Along.hasTaylorCellSymbols₁Along_comp`,
`HasTaylorSymbolsAlong.isTorusSymbolAlong_comp`). -/
theorem HasTaylorSymbolsAlong.hasTaylorCellSymbolsAlong_comp
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z'}
    (hΦ : HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂)
    (hΨ : ∀ᶠ a in l, Ψ a =ᶠ[𝓝 0] fun b ↦ F a (Φ a b)) (hF : ∀ᶠ a in l, ContDiffAt ℝ 2 (F a) 0)
    (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    (hs : HasFibreSymbol l cz cw
      (fun a ↦ (ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) s)
    (hsc : Continuous s) (hsp : MomentumPeriodic s)
    {f₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (hf₂ : HasBlochSymbol₂Along l cz cw (fun a ↦ complexFDeriv₂ (ez a) (ew a) (F a)) f₂) :
    HasTaylorCellSymbolsAlong l cw ew Ψ (fun p ν X ↦ s p (φ₁ p ν X))
      (fun p μ X ↦ s (-p) (φ₁' p μ X))
      fun p μ ν X ↦ s 0 (φ₂ p μ ν X) + f₂ p (φ₁' p μ X) (φ₁ p ν X) where
  toHasTaylorCellSymbols₁Along := hΦ.toHasTaylorSymbols₁Along.hasTaylorCellSymbols₁Along_comp hΨ
    (hF.mono fun _ h ↦ h.differentiableAt two_ne_zero)
    (hΦ₂.mono fun _ h ↦ h.differentiableAt two_ne_zero) hΦ₀ hs hsc hsp
  symbol₂ := hΦ.isTorusSymbolAlong_comp hΨ hF hΦ₂ hΦ₀ hs.eventually_blochFibre_zero hf₂

end Symbols

end CoreLean.WilsonLoop
