module

public import CoreLean.WilsonLoop.Core.BilinearBlochSymbol
public import CoreLean.WilsonLoop.Core.StencilBlochVertices

/-!
# Bond-local maps and the bilinear symbols of their second derivatives

Supplement `S-sec:symbols` ("Symbols": the maps are local, with coefficients which are functions of
the configuration near the site), `S-lem:top-taylor` (i).  The maps of the fields whose second
derivatives enter the equations of the logarithm `Φ` of the configuration in the Landau gauge (the
gradient of the action, the logarithm of the relative average, the Landau gauge
`D(e^{iz})ᵀ z`) are **bond-local maps**: their value at the point `(y, d')` is a fixed function
`C_{d'}` of the field `b` on finitely many bonds near `y`,

`F(b)(y, d') = C_{d'}(b(κ_1, ι(y) + w_1), …, b(κ_J, ι(y) + w_J))`,

read at the image `ι(y)` of `y` under a decimation `ι` from the torus of the values to that of the
bonds (`IsDecimatedBondLocalMap`): `ι = id` for the maps of the fine lattice, `ι(y) = L y` for the
average to a coarse lattice.  This is the vector-valued analogue of the decimated bond-local
stencils (`IsBondLocalStencil`, Core/BondStencilVertices.lean): `F(b)` is the stencil `A(b)` of
multiplication by `C_{d'}(…)` applied to the constant field `1`.

The second derivative of `F` at `0`, extended to the complex fields, is read on the cells of a
coarser lattice `(ℤ/K)^4` whose translations act through charts affine in integer coordinates
(`FundamentalChart.IsAffineIntOver`), as the charts of the tower of the chain are.  At the Bloch
waves of `-q` and `q` with the values `u`, `u'` on the cell it is a Bloch wave of `0` whose values
on the cell are, on the large tori,

`f₂(p)[u, u'](b') = C̃²_{π'(b')}[S(-p) u (b'), S(p) u' (b')]`,

`C̃²` the complex second derivative of the coefficient at `0` (`complexFDeriv₂`) and `S(p)` the
values of the Bloch wave of momentum `p` at the slots (`stencilSlots`): a trigonometric polynomial
in `p`, the same on all the large tori (`bondMapSymbol₂`,
`hasBlochFibreSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).

## Main definitions

* `IsDecimatedBondLocalMap c' ι κ w C F`: the map `F` reads the field `b` at the slots
  `(κ_j, ι(y) + w_j)` through the coefficients `C_{d'}`.
* `bondMapContract₂ eE e₀' π' C`: the contraction of the second derivatives of the coefficients at
  the values on the slots.
* `bondMapSymbol₂ eE e₀' π' C S p`: the bilinear symbol, with the reading `S` of the slots.

## Main statements

* `IsDecimatedBondLocalMap.contDiffAt`, `IsDecimatedBondLocalMap.ofLp_fderiv_fderiv_apply`,
  `IsDecimatedBondLocalMap.complexFDeriv₂_apply`: a bond-local map with coefficients of class `C²`
  is of class `C²`, and its (complex) second derivative at `0` is that of its coefficients at the
  slots.
* `continuous_bondMapSymbol₂_apply`, `bondMapSymbol₂_add_of_mem_cubicLattice`: the symbol is
  continuous and periodic.
* `eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂`: on the large tori the values on the
  cell of the second derivative at the Bloch waves are the symbol, the values of the Bloch waves
  at the slots being phases times their values on the cell
  (`FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_neg`,
  `FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave`).
* `hasBlochFibreSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`: the second derivatives of a
  family of bond-local maps have the bilinear symbol `bondMapSymbol₂` (`HasBlochFibreSymbol₂Along`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i),
  `S-eq:vertex-symbols`.
-/

@[expose] public section

open AddAction Filter Function Representation
open scoped Topology LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Bond-local maps -/

section Def

variable {D' J E W₀ : Type*} [NormedAddCommGroup W₀] {n n' : ℕ} {Y' : Type*}
  [AddAction (Site n') Y']

/-- **A decimated bond-local map** (Supplement `S-sec:symbols`, "Symbols": the maps are local,
functions of the configuration near the site): a map `F` from the fields `b` on the bonds of a
torus `(ℤ/n)^4` to the fields `Y' → W₀` of a torus `(ℤ/n')^4` which on the fundamental chart `c'`
reads `F(b)(y, d') = C_{d'}(b(κ_j, ι(y) + w_j))_j`: the coefficients `C_{d'}` of the field `b` at
the slots `(κ_j, x + w_j)`, the bonds of direction `κ_j` at the offsets `w_j`, read at the image
`x = ι(y)` of `y` under a decimation `ι`.  It is the vector-valued analogue of
`IsBondLocalStencil`. -/
def IsDecimatedBondLocalMap (c' : FundamentalChart (Site n') D' Y') (ι : Site n' → Site n)
    (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (C : D' → (J → E) → W₀)
    (F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y' ↦ W₀)) : Prop :=
  ∀ b y d', (F b).ofLp (c'.equiv (y, d')) = C d' fun j ↦ b (κ j, ι y + fun i ↦ (w j i : ZMod n))

end Def

/-! ### The second derivatives of a bond-local map -/

namespace IsDecimatedBondLocalMap

variable {D' J E E' W₀ W' : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup E'] [Module ℂ E'] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W']
  [Module ℂ W'] {n n' : ℕ} [NeZero n] {Y' : Type*} [Fintype Y'] [AddAction (Site n') Y']
  {c' : FundamentalChart (Site n') D' Y'} {ι : Site n' → Site n} {κ : J → Fin 4}
  {w : J → Fin 4 → ℤ} {C : D' → (J → E) → W₀} {F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y' ↦ W₀)}

/-- **A bond-local map with coefficients of class `Cᵏ` at `0` is of class `Cᵏ` at `0`**: its
values at the points are the coefficients at the slots (`contDiffAt_piLp`). -/
theorem contDiffAt {k : WithTop ℕ∞} (hF : IsDecimatedBondLocalMap c' ι κ w C F)
    (hC : ∀ d', ContDiffAt ℝ k (C d') 0) : ContDiffAt ℝ k F 0 := by
  rw [contDiffAt_piLp]
  intro y'
  obtain ⟨⟨y, d'⟩, rfl⟩ := c'.equiv.surjective y'
  have h := hC d'
  rw [← map_zero (bondSlots (E := E) κ w (ι y))] at h
  have h' : ContDiffAt ℝ k (fun b ↦ C d' (bondSlots κ w (ι y) b)) 0 :=
    h.comp 0 (bondSlots (E := E) κ w (ι y)).contDiff.contDiffAt
  exact h'.congr_of_eventuallyEq (.of_forall fun b ↦ hF b y d')

-- `Fintype Y'` enters the statement only through the `Prop`-valued instances behind the norm of
-- `PiLp 2 _` (the linter's `Finite` does not elaborate).
set_option linter.unusedFintypeInType false in
/-- **The second derivative of a bond-local map at `0` is the second derivative of its
coefficients at the slots**: `D²F(0)[h, h'](y, d') = D²C_{d'}(0)[(h(κ_j, ι(y) + w_j))_j,
(h'(κ_j, ι(y) + w_j))_j]`. -/
theorem ofLp_fderiv_fderiv_apply (hF : IsDecimatedBondLocalMap c' ι κ w C F)
    (hC : ∀ d', ContDiffAt ℝ 2 (C d') 0) (h h' : Fin 4 × Site n → E) (y : Site n') (d' : D') :
    (fderiv ℝ (fderiv ℝ F) 0 h h').ofLp (c'.equiv (y, d')) =
      fderiv ℝ (fderiv ℝ (C d')) 0 (bondSlots κ w (ι y) h) (bondSlots κ w (ι y) h') := by
  set L := bondSlots (E := E) κ w (ι y)
  set P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Y' ↦ W₀) (c'.equiv (y, d'))
  have h₀ : ContDiffAt ℝ 2 (C d') (L 0) := by
    rw [map_zero]
    exact hC d'
  have h₂ : (fun b ↦ P (F b)) = fun b ↦ C d' (L b) := funext fun b ↦ hF b y d'
  calc (fderiv ℝ (fderiv ℝ F) 0 h h').ofLp (c'.equiv (y, d'))
      = P (fderiv ℝ (fderiv ℝ F) 0 h h') := rfl
    _ = fderiv ℝ (fderiv ℝ fun b ↦ P (F b)) 0 h h' :=
      (P.fderiv_fderiv_comp_left_apply (hF.contDiffAt hC) h h').symm
    _ = fderiv ℝ (fderiv ℝ fun b ↦ C d' (L b)) 0 h h' := by rw [h₂]
    _ = fderiv ℝ (fderiv ℝ (C d')) 0 (L h) (L h') := by
      rw [L.fderiv_fderiv_comp_right_apply h₀, map_zero]

/-- **The complex second derivative of a bond-local map at `0`** at complex fields `Z`, `Z'` is
the complex second derivative of its coefficients at the values of `Z` and `Z'` on the slots,
`F̃₂[Z, Z'](y, d') = C̃²_{d'}[(Z(κ_j, ι(y) + w_j))_j, (Z'(κ_j, ι(y) + w_j))_j]`
(`ofLp_fderiv_fderiv_apply`; both sides are complex bilinear and agree on the real fields,
`RealForm.ext_incl`). -/
theorem complexFDeriv₂_apply (hF : IsDecimatedBondLocalMap c' ι κ w C F)
    (hC : ∀ d', ContDiffAt ℝ 2 (C d') 0) (eE : RealForm E E') (e₀' : RealForm W₀ W')
    (Z Z' : Fin 4 × Site n → E') (y : Site n') (d' : D') :
    complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) (RealForm.piLp (fun _ : Y' ↦ e₀') 2)
        F Z Z' (c'.equiv (y, d')) =
      complexFDeriv₂ (RealForm.pi fun _ : J ↦ eE) e₀' (C d') (slotValues κ w (ι y) Z)
        (slotValues κ w (ι y) Z') := by
  have h : (complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site n ↦ eE)
      (RealForm.piLp (fun _ : Y' ↦ e₀') 2) F).compr₂ (LinearMap.proj (c'.equiv (y, d'))) =
      (complexFDeriv₂ (RealForm.pi fun _ : J ↦ eE) e₀' (C d')).compl₁₂ (slotValues κ w (ι y))
        (slotValues κ w (ι y)) :=
    RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z ↦
      RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z' ↦ by
        rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, complexFDeriv₂_incl_incl,
          LinearMap.coe_proj, Function.eval, RealForm.piLp_incl_apply, slotValues_incl,
          slotValues_incl, complexFDeriv₂_incl_incl, hF.ofLp_fderiv_fderiv_apply hC]
  exact LinearMap.congr_fun (LinearMap.congr_fun h Z) Z'

end IsDecimatedBondLocalMap

/-! ### The bilinear symbol -/

section Symbol

variable {Dz Dc' D' J E E' W₀ W' : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup E'] [Module ℂ E'] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W']
  [Module ℂ W'] (eE : RealForm E E') (e₀' : RealForm W₀ W') (π' : Dc' → D')
  (C : D' → (J → E) → W₀)

/-- **The contraction of the second derivatives of the coefficients of a bond-local map**: the
values `Z`, `Z'` on the slots give `b' ↦ C̃²_{π'(b')}[Z(b'), Z'(b')]`, `C̃²` the complex second
derivative at `0` (`complexFDeriv₂`). -/
def bondMapContract₂ : (Dc' → J → E') →ₗ[ℂ] (Dc' → J → E') →ₗ[ℂ] (Dc' → W') :=
  LinearMap.mk₂ ℂ (fun Z Z' b' ↦ complexFDeriv₂ (RealForm.pi fun _ : J ↦ eE) e₀' (C (π' b'))
      (Z b') (Z' b'))
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)
    (fun _ _ _ ↦ funext fun _ ↦ by simp)

@[simp]
theorem bondMapContract₂_apply (Z Z' : Dc' → J → E') (b' : Dc') :
    bondMapContract₂ eE e₀' π' C Z Z' b' =
      complexFDeriv₂ (RealForm.pi fun _ : J ↦ eE) e₀' (C (π' b')) (Z b') (Z' b') :=
  rfl

variable (S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E'))

/-- **The bilinear symbol of the second derivative of a bond-local map** at the Bloch waves of
`-q` and `q`, with the reading `S(p)` of the values of the Bloch waves at the slots:
`f₂(p)[u, u'](b') = C̃²_{π'(b')}[S(-p) u (b'), S(p) u' (b')]`.  For a map read on the cells of a
coarse lattice the reading is `stencilSlots`
(`eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂`). -/
def bondMapSymbol₂ (p : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dz → E') →ₗ[ℂ] (Dc' → W') :=
  (bondMapContract₂ eE e₀' π' C).compl₁₂ (S (-p)) (S p)

theorem bondMapSymbol₂_apply (p : EuclideanSpace ℝ (Fin 4)) (u u' : Dz → E') :
    bondMapSymbol₂ eE e₀' π' C S p u u' = bondMapContract₂ eE e₀' π' C (S (-p) u) (S p u') :=
  rfl

/-- **The bilinear symbol is periodic** when the reading of the slots is. -/
theorem bondMapSymbol₂_add_of_mem_cubicLattice
    (hS : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, S (p + ℓ) = S p)
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi)
    (p : EuclideanSpace ℝ (Fin 4)) :
    bondMapSymbol₂ eE e₀' π' C S (p + ℓ) = bondMapSymbol₂ eE e₀' π' C S p := by
  simp only [bondMapSymbol₂, neg_add, hS _ (neg_mem hℓ), hS _ hℓ]

/-- **The bilinear symbol is continuous** when the reading of the slots is: its coordinates are
bilinear in the two readings, which take their values in a finite-dimensional space. -/
theorem continuous_bondMapSymbol₂_apply [Finite Dz] [Finite Dc']
    [FiniteDimensional ℂ E'] (hS : Continuous S) (u u' : Dz → E')
    (ℓ : Module.Dual ℂ (Dc' → W')) :
    Continuous fun p ↦ ℓ (bondMapSymbol₂ eE e₀' π' C S p u u') := by
  have h := IsModuleTopology.continuous_bilinear_of_finite_left
    (((bondMapContract₂ eE e₀' π' C).compl₁₂ (LinearMap.applyₗ u)
      (LinearMap.applyₗ u')).compr₂ ℓ)
  refine (h.comp ((hS.comp continuous_neg).prodMk hS)).congr fun p ↦ ?_
  simp only [comp_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.applyₗ_apply_apply, bondMapSymbol₂_apply]

end Symbol

/-! ### The bilinear symbols of the second derivatives -/

section Main

attribute [local instance] AddAction.prodSnd

variable {α : Type*} {l : Filter α} {K N N' : α → ℕ} [∀ a, NeZero (K a)] [∀ a, NeZero (N a)]
  {Dc' D' Dz J E E' W₀ W' : Type*} [Fintype Dz] [Fintype J] [Finite Dc']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E']
  [Module ℂ E'] [FiniteDimensional ℂ E'] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup W'] [Module ℂ W'] {Y' : α → Type*} [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (N' a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Site (N a))]

omit [FiniteDimensional ℂ E'] in
/-- **The second derivative of a bond-local map at the Bloch waves, read on a cell** (Supplement
`S-sec:symbols`, "Symbols"): on the tori `(ℤ/N_a)^4` of the bonds, `N_a = s_z K_a`,
`K_a → ∞`, let `F_a` be, eventually along `l`, bond-local maps with fixed slots and coefficients
of class `C²` at `0` (`IsDecimatedBondLocalMap`) in the fine chart `c'f` of the target torus
`(ℤ/N'_a)^4`, read on the bonds through decimations `ι_a` which map, eventually along `l`, the
residue of `z ∈ ℤ⁴` to that of `L z`, and let the charts `c'`, `cz` of the translations of the
coarse tori on the values and on the bonds be affine over the fine charts
(`FundamentalChart.IsAffineIntOver`).  Then on the
large tori the values on the cell of `F̃₂[ψ_{-q} u, ψ_q u']` are `bondMapSymbol₂` at the momentum
of `q`, with the values of the Bloch waves at the slots `(κ_j, L o'(b') + w_j)` (`stencilSlots`):
the value at the point `(o'(b'), π'(b'))` of the fine chart is the second derivative of the
coefficient at the values of the Bloch waves on the slots
(`IsDecimatedBondLocalMap.complexFDeriv₂_apply`), and on the large tori these are the values of
the Bloch waves on the cell times phases
(`FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_neg`,
`FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave`). -/
theorem eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂ (hK : Tendsto K l atTop)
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
    (hC : ∀ d', ContDiffAt ℝ 2 (C d') 0)
    {F : ∀ a, (Fin 4 × Site (N a) → E) → PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hF : ∀ᶠ a in l, IsDecimatedBondLocalMap (c'f a) (ι a) κ w C (F a))
    (eE : RealForm E E') (e₀' : RealForm W₀ W') :
    ∀ᶠ a in l, ∀ (q : Site (K a)) (u u' : Dz → E'),
      blochRestrict ℂ (c' a) (complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
        (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (F a) (blochWave (cz a) (planeWave (-q)) u)
          (blochWave (cz a) (planeWave q) u')) =
        bondMapSymbol₂ eE e₀' π' C (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w)
          (torusMomentum q) u u' := by
  filter_upwards [eventually_forall_two_mul_abs_lt hK hN fun x : Dc' × J × Dz × Fin 4 ↦
      L * o' x.1 x.2.2.2 + w x.2.1 x.2.2.2 - oz x.2.2.1 x.2.2.2, hF, hι] with a h hFa hιa q u u'
  funext b'
  have hz : ∀ b' j b μ, 2 * |L * o' b' μ + w j μ - oz b μ| < N a :=
    fun b' j b μ ↦ h (b', j, b, μ)
  rw [blochRestrict_apply, (hc' a).equiv_zero, IsDecimatedBondLocalMap.complexFDeriv₂_apply hFa hC,
    hιa, (hcz a).slotValues_blochWave_planeWave_neg (hN a) (fun b' μ ↦ L * o' b' μ) κ w hz,
    (hcz a).slotValues_blochWave_planeWave (hN a) (fun b' μ ↦ L * o' b' μ) κ w hz,
    bondMapSymbol₂_apply, bondMapContract₂_apply]

/-- **The second derivatives of bond-local maps have bilinear symbols** (Supplement
`S-sec:symbols`, "Symbols", `S-lem:top-taylor` (i)): under the hypotheses of
`eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂`, the complex second derivatives at `0`
of a family of decimated bond-local maps have the bilinear symbol `bondMapSymbol₂` at the Bloch
waves of `-q` and `q` (`HasBlochFibreSymbol₂Along`), a continuous periodic trigonometric polynomial
(`continuous_bondMapSymbol₂_apply`, `bondMapSymbol₂_add_of_mem_cubicLattice`). -/
theorem hasBlochFibreSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap (hK : Tendsto K l atTop)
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
    (hC : ∀ d', ContDiffAt ℝ 2 (C d') 0)
    {F : ∀ a, (Fin 4 × Site (N a) → E) → PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hF : ∀ᶠ a in l, IsDecimatedBondLocalMap (c'f a) (ι a) κ w C (F a))
    (eE : RealForm E E') (e₀' : RealForm W₀ W') :
    HasBlochFibreSymbol₂Along l cz c'
      (fun a ↦ complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
        (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (F a))
      (bondMapSymbol₂ eE e₀' π' C (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w)) :=
  HasBlochSymbol₂On.of_eventually_eq l cz c'
    (eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂ hK hN hc' hcz hι hC hF eE e₀')
    (fun _ hℓ p ↦ bondMapSymbol₂_add_of_mem_cubicLattice eE e₀' π' C _
      (fun _ hℓ' p ↦ stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ p hℓ') hℓ p)
    fun u u' ℓ ↦ (continuous_bondMapSymbol₂_apply eE e₀' π' C _
      (continuous_stencilSlots sz (oz := oz) (πz := πz) (o' := fun b' μ ↦ L * o' b' μ) κ w) u u'
        ℓ).comp_continuousOn continuous_snd.continuousOn

end Main

end CoreLean.WilsonLoop
