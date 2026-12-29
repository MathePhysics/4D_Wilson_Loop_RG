module

public import CoreLean.WilsonLoop.Core.BondLocalMapComp
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique

/-!
# The fibre symbols of the first derivatives of bond-local maps

Supplement `S-sec:symbols` ("Symbols": the maps are local, with coefficients which are functions of
the configuration near the site), `S-lem:top-taylor` (i).  A bond-local map
`F(b)(y, d') = C_{d'}(b(κ_j, ι(y) + w_j))_j` (`IsDecimatedBondLocalMap`) with coefficients
differentiable at `0` has the derivative

`DF(0)[h](y, d') = DC_{d'}(0)[(h(κ_j, ι(y) + w_j))_j]`,

and so has its extension to the complex fields.  On the Bloch waves of `q`, read on the cells of a
coarser lattice through charts affine in integer coordinates, `DF(0)~` is on the large tori the
trigonometric polynomial

`f₁(p) u (b') = DC_{π'(b')}(0)~[S(p) u (b')]`,

`S(p)` the values of the Bloch wave at the slots (`stencilSlots`).  This is the first order next to
the bilinear symbol `f₂` of the second derivative (`bondMapSymbol₂`, `Core/BondLocalMap.lean`).

## Main definitions

* `bondMapContract₁ eE e₀' π' C`: the extended derivatives of the coefficients at the values on the
  slots.
* `bondMapSymbol₁ eE e₀' π' C S p`: the symbol, with the reading `S` of the slots.

## Main statements

* `IsDecimatedBondLocalMap.ofLp_fderiv_apply`, `IsDecimatedBondLocalMap.extendHom_fderiv_apply`:
  the derivative at `0` of a bond-local map, and its extension to the complex fields.
* `continuous_bondMapSymbol₁`, `momentumPeriodic_bondMapSymbol₁`: the symbol is continuous and
  periodic.
* `hasFibreSymbol_extendHom_fderiv_of_isDecimatedBondLocalMap`: the derivatives of a family of
  bond-local maps have the fibre symbol `bondMapSymbol₁` (`HasFibreSymbol`);
  `BondLocalMapStencil.hasFibreSymbol_of_isStencilOf`, for maps with one regular stencil.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
-/

@[expose] public section

open AddAction Filter Function Representation
open scoped Topology LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The derivative of a bond-local map -/

namespace IsDecimatedBondLocalMap

variable {D' J E E' W₀ W' : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup E'] [Module ℂ E'] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W']
  [Module ℂ W'] {n n' : ℕ} [NeZero n] {Y' : Type*} [Finite Y'] [AddAction (Site n') Y']
  {c' : FundamentalChart (Site n') D' Y'} {ι : Site n' → Site n} {κ : J → Fin 4}
  {w : J → Fin 4 → ℤ} {C : D' → (J → E) → W₀} {F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y' ↦ W₀)}

/-- **The derivative of a bond-local map at `0` is the derivative of its coefficients at the
slots**: `DF(0)[h](y, d') = DC_{d'}(0)[(h(κ_j, ι(y) + w_j))_j]`. -/
theorem ofLp_fderiv_apply (hF : IsDecimatedBondLocalMap c' ι κ w C F)
    (hC : ∀ d', ContDiffAt ℝ 1 (C d') 0) (h : Fin 4 × Site n → E) (y : Site n') (d' : D') :
    (fderiv ℝ F 0 h).ofLp (c'.equiv (y, d')) =
      fderiv ℝ (C d') 0 (bondSlots κ w (ι y) h) := by
  have := Fintype.ofFinite Y'
  set L := bondSlots (E := E) κ w (ι y)
  set P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Y' ↦ W₀) (c'.equiv (y, d'))
  have hF₁ : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    ((hF.contDiffAt hC).differentiableAt one_ne_zero).hasFDerivAt
  have hC₁ : HasFDerivAt (C d') (fderiv ℝ (C d') 0) (L 0) := by
    rw [map_zero]
    exact ((hC d').differentiableAt one_ne_zero).hasFDerivAt
  have h₂ : HasFDerivAt (fun b ↦ C d' (L b)) (P ∘L fderiv ℝ F 0) 0 :=
    (P.hasFDerivAt.comp 0 hF₁).congr_of_eventuallyEq (.of_forall fun b ↦ (hF b y d').symm)
  exact DFunLike.congr_fun (h₂.unique (hC₁.comp 0 L.hasFDerivAt)) h

/-- **The extended derivative of a bond-local map at `0`** at a complex field `Z` is the extended
derivative of its coefficients at the values of `Z` on the slots,
`DF(0)~[Z](y, d') = DC_{d'}(0)~[(Z(κ_j, ι(y) + w_j))_j]` (`ofLp_fderiv_apply`; both sides are
complex linear and agree on the real fields, `RealForm.ext_incl`). -/
theorem extendHom_fderiv_apply (hF : IsDecimatedBondLocalMap c' ι κ w C F)
    (hC : ∀ d', ContDiffAt ℝ 1 (C d') 0) (eE : RealForm E E') (e₀' : RealForm W₀ W')
    (Z : Fin 4 × Site n → E') (y : Site n') (d' : D') :
    (RealForm.pi fun _ : Fin 4 × Site n ↦ eE).extendHom (RealForm.piLp (fun _ : Y' ↦ e₀') 2)
        (fderiv ℝ F 0 : (Fin 4 × Site n → E) →ₗ[ℝ] PiLp 2 fun _ : Y' ↦ W₀) Z (c'.equiv (y, d')) =
      (RealForm.pi fun _ : J ↦ eE).extendHom e₀' (fderiv ℝ (C d') 0 : (J → E) →ₗ[ℝ] W₀)
        (slotValues κ w (ι y) Z) := by
  have h : LinearMap.proj (c'.equiv (y, d')) ∘ₗ
      (RealForm.pi fun _ : Fin 4 × Site n ↦ eE).extendHom (RealForm.piLp (fun _ : Y' ↦ e₀') 2)
        (fderiv ℝ F 0 : (Fin 4 × Site n → E) →ₗ[ℝ] PiLp 2 fun _ : Y' ↦ W₀) =
      (RealForm.pi fun _ : J ↦ eE).extendHom e₀' (fderiv ℝ (C d') 0 : (J → E) →ₗ[ℝ] W₀) ∘ₗ
        slotValues κ w (ι y) :=
    RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, RealForm.extendHom_incl, slotValues_incl,
        RealForm.extendHom_incl, LinearMap.coe_proj, Function.eval, RealForm.piLp_incl_apply]
      exact congrArg e₀'.incl (hF.ofLp_fderiv_apply hC z y d')
  exact LinearMap.congr_fun h Z

end IsDecimatedBondLocalMap

/-! ### The symbol -/

section Symbol

variable {Dz Dc' D' J E E' W₀ W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup E'] [Module ℂ E'] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W']
  [Module ℂ W'] (eE : RealForm E E') (e₀' : RealForm W₀ W') (π' : Dc' → D')
  (C : D' → (J → E) → W₀)

/-- **The extended derivatives of the coefficients of a bond-local map at `0`**: the values `Z` on
the slots give `b' ↦ DC_{π'(b')}(0)~[Z(b')]`. -/
def bondMapContract₁ : (Dc' → J → E') →ₗ[ℂ] (Dc' → W') :=
  LinearMap.pi fun b' ↦ (RealForm.pi fun _ : J ↦ eE).extendHom e₀'
    (fderiv ℝ (C (π' b')) 0 : (J → E) →ₗ[ℝ] W₀) ∘ₗ LinearMap.proj b'

@[simp]
theorem bondMapContract₁_apply (Z : Dc' → J → E') (b' : Dc') :
    bondMapContract₁ eE e₀' π' C Z b' = (RealForm.pi fun _ : J ↦ eE).extendHom e₀'
      (fderiv ℝ (C (π' b')) 0 : (J → E) →ₗ[ℝ] W₀) (Z b') :=
  rfl

variable (S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E'))

/-- **The symbol of the derivative of a bond-local map** at the Bloch waves of `q`, with the
reading `S(p)` of the values of the Bloch waves at the slots:
`f₁(p) u (b') = DC_{π'(b')}(0)~[S(p) u (b')]`. -/
def bondMapSymbol₁ (p : EuclideanSpace ℝ (Fin 4)) : (Dz → E') →ₗ[ℂ] (Dc' → W') :=
  bondMapContract₁ eE e₀' π' C ∘ₗ S p

@[simp]
theorem bondMapSymbol₁_apply (p : EuclideanSpace ℝ (Fin 4)) (u : Dz → E') :
    bondMapSymbol₁ eE e₀' π' C S p u = bondMapContract₁ eE e₀' π' C (S p u) :=
  rfl

/-- **The symbol of first order is periodic** when the reading of the slots is. -/
theorem momentumPeriodic_bondMapSymbol₁ (hS : MomentumPeriodic S) :
    MomentumPeriodic (bondMapSymbol₁ eE e₀' π' C S) := fun ℓ hℓ p ↦ by
  rw [bondMapSymbol₁, hS ℓ hℓ p, bondMapSymbol₁]

/-- **The symbol of first order is continuous** when the reading of the slots is, a linear image of
it. -/
theorem continuous_bondMapSymbol₁ [Finite Dz] [Finite Dc'] [FiniteDimensional ℂ E']
    [FiniteDimensional ℂ W'] (hS : Continuous S) :
    Continuous (bondMapSymbol₁ eE e₀' π' C S) :=
  (IsModuleTopology.continuous_of_linearMap
    (LinearMap.llcomp ℂ (Dz → E') _ _ (bondMapContract₁ eE e₀' π' C))).comp hS

end Symbol

/-! ### The fibres of the derivatives -/

section Main

attribute [local instance] AddAction.prodSnd

variable {α : Type*} {l : Filter α} {K N N' : α → ℕ} [∀ a, NeZero (K a)] [∀ a, NeZero (N a)]
  {Dc' D' Dz J E E' W₀ W' : Type*} [Fintype Dz] [Fintype J] [Finite Dc']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W'] [Module ℂ W'] {Y' : α → Type*}
  [∀ a, Finite (Y' a)] [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (N' a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Site (N a))]

/-- **The derivatives of bond-local maps have fibre symbols** (Supplement `S-sec:symbols`,
"Symbols", `S-lem:top-taylor` (i)): on the tori `(ℤ/N_a)^4` of the bonds, `N_a = s_z K_a`,
`K_a → ∞`, let `F_a` be, eventually along `l`, bond-local maps with fixed slots and coefficients
of class `C¹` at `0` (`IsDecimatedBondLocalMap`) in the fine chart `c'f` of the target torus
`(ℤ/N'_a)^4`, read on the bonds through decimations `ι_a` which map the residue of `z ∈ ℤ⁴` to that
of `L z`, and let the charts `c'`, `cz` of the translations of the coarse tori on the values and on
the bonds be affine over the fine charts (`FundamentalChart.IsAffineIntOver`).  Then on the large
tori the fibres of `DF_a(0)~` at the plane waves are `bondMapSymbol₁` at the momentum of the label,
with the values of the Bloch waves at the slots `(κ_j, L o'(b') + w_j)` (`stencilSlots`).  The
hypotheses are those of `hasBlochFibreSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`, the
second order. -/
theorem hasFibreSymbol_extendHom_fderiv_of_isDecimatedBondLocalMap (hK : Tendsto K l atTop)
    {sz s' L : ℕ} (hN : ∀ a, sz * K a = N a)
    {c'f : ∀ a, FundamentalChart (Site (N' a)) D' (Y' a)}
    {c' : ∀ a, FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Fin 4 × Site (N a))}
    {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → D'} {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hc' : ∀ a, (c' a).IsAffineIntOver (c'f a) s' o' π')
    (hcz : ∀ a, (cz a).IsAffineIntOver
      ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)) sz oz πz)
    {ι : ∀ a, Site (N' a) → Site (N a)}
    (hι : ∀ᶠ a in l, ∀ z : Fin 4 → ℤ,
      ι a (fun μ ↦ (z μ : ZMod (N' a))) = fun μ ↦ ((L * z μ : ℤ) : ZMod (N a)))
    {κ : J → Fin 4} {w : J → Fin 4 → ℤ} {C : D' → (J → E) → W₀}
    (hC : ∀ d', ContDiffAt ℝ 1 (C d') 0)
    {F : ∀ a, (Fin 4 × Site (N a) → E) → PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hF : ∀ᶠ a in l, IsDecimatedBondLocalMap (c'f a) (ι a) κ w C (F a))
    (eE : RealForm E E') (e₀' : RealForm W₀ W') :
    HasFibreSymbol l cz c'
      (fun a ↦ (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE).extendHom
        (RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
        (fderiv ℝ (F a) 0 : (Fin 4 × Site (N a) → E) →ₗ[ℝ] PiLp 2 fun _ : Y' a ↦ W₀))
      (bondMapSymbol₁ eE e₀' π' C (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w)) := by
  filter_upwards [eventually_forall_two_mul_abs_lt hK hN fun x : Dc' × J × Dz × Fin 4 ↦
      L * o' x.1 x.2.2.2 + w x.2.1 x.2.2.2 - oz x.2.2.1 x.2.2.2, hF, hι] with a h hFa hιa q
  refine LinearMap.ext fun u ↦ funext fun b' ↦ ?_
  rw [blochFibre_apply, blochRestrict_apply, (hc' a).equiv_zero, hFa.extendHom_fderiv_apply hC, hιa,
    (hcz a).slotValues_blochWave_planeWave (hN a) (fun b' μ ↦ L * o' b' μ) κ w
      fun b' j b μ ↦ h (b', j, b, μ)]
  rfl

end Main

/-! ### Maps with one regular stencil -/

namespace BondLocalMapStencil

attribute [local instance] AddAction.prodSnd

variable {α : Type*} {l : Filter α} {K N N' : α → ℕ} [∀ a, NeZero (K a)] [∀ a, NeZero (N a)]
  [∀ a, NeZero (N' a)] {Dc' Dz E E' W₀ W' : Type*} [Fintype Dz] [Finite Dc']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W'] [Module ℂ W']
  [∀ a, AddAction (Site (K a)) (Site (N a))] [∀ a, AddAction (Site (K a)) (Site (N' a))]

/-- **The derivatives of maps with one regular stencil have its symbol as fibre symbol**
(Supplement `S-sec:symbols`, "Symbols", `S-lem:top-taylor` (i)): if on the tori `(ℤ/N_a)^4` of the
bonds, `N_a = s_z K_a`, `K_a → ∞`, the maps `F_a` have, eventually along `l`, one stencil `σ` of
class `C¹` at `0`, decimated by `L` (`IsStencilOf`), and the charts `c'`, `cz` of the translations
of the coarse tori on the bonds are affine over the charts of the bonds of the tori, then the
extended derivatives `DF_a(0)~` have the fibre symbol `bondMapSymbol₁` of the stencil
(`hasFibreSymbol_extendHom_fderiv_of_isDecimatedBondLocalMap`).  The first order next to
`hasBlochFibreSymbol₂Along_of_isStencilOf`. -/
theorem hasFibreSymbol_of_isStencilOf {σ : BondLocalMapStencil (Fin 4 × Unit) E W₀}
    (hσ : σ.IsRegular 1) (hK : Tendsto K l atTop) {sz s' L : ℕ} (hN : ∀ a, sz * K a = N a)
    {c' : ∀ a, FundamentalChart (Site (K a)) Dc' (Fin 4 × Site (N' a))}
    {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Fin 4 × Site (N a))}
    {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → Fin 4 × Unit} {oz : Dz → Fin 4 → ℤ}
    {πz : Dz → Fin 4 × Unit}
    (hc' : ∀ a, (c' a).IsAffineIntOver
      ((AddAction.FundamentalChart.self (Site (N' a))).prodSnd (Fin 4)) s' o' π')
    (hcz : ∀ a, (cz a).IsAffineIntOver
      ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)) sz oz πz)
    {F : ∀ a, (Fin 4 × Site (N a) → E) → PiLp 2 (fun _ : Fin 4 × Site (N' a) ↦ W₀)}
    (hF : ∀ᶠ a in l, σ.IsStencilOf L (F a)) (eE : RealForm E E') (e₀' : RealForm W₀ W') :
    HasFibreSymbol l cz c'
      (fun a ↦ (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site (N' a) ↦ e₀') 2)
        (fderiv ℝ (F a) 0 : (Fin 4 × Site (N a) → E) →ₗ[ℝ] PiLp 2 fun _ : Fin 4 × Site (N' a) ↦ W₀))
      (bondMapSymbol₁ eE e₀' π' σ.C (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) σ.κ σ.w)) := by
  obtain ⟨ι, hι⟩ := σ.exists_isDecimatedBondLocalMap L F
  exact hasFibreSymbol_extendHom_fderiv_of_isDecimatedBondLocalMap hK hN hc' hcz
    (hF.mono fun a h ↦ (hι a h).1.apply_intCast (hι a h).2.1) hσ.contDiffAt
    (hF.mono fun a h ↦ (hι a h).2.2) eE e₀'

end BondLocalMapStencil

end CoreLean.WilsonLoop
