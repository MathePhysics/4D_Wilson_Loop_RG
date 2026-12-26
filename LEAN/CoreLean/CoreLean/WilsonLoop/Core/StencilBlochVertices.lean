module

public import CoreLean.WilsonLoop.Core.BlochVertexFibres
public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.FibreSymbol
public import CoreLean.WilsonLoop.Core.VertexChainRule
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The vertices of bond-local stencils at the Bloch waves of a coarser lattice

Supplement `S-sec:symbols` ("Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol"), `S-eq:vertex-symbols`: the
operators `G(z)` of a field `z` of a fine lattice `(ℤ/N)^4` which are bond-local stencils in `z`
(`IsBondLocalStencil`) are read on the cells of a coarser lattice `(ℤ/K)^4`, `N = sK`, whose
translations act on the fine lattice through charts affine in integer coordinates,
`(h, b) ↦ (s h̃ + o(b), π(b))` (`FundamentalChart.IsAffineIntOver`), as the charts of the tower of
the chain are.  The vertices of `G` at the Bloch waves of the coarse lattice
(`HasBlochVertexSymbolsAlong`) then have symbols which are trigonometric polynomials, the same on
all the large tori (`hasStencilBlochVertexSymbolsAlong_of_isBondLocalStencil`).  The same holds for
decimated stencils (`IsDecimatedBondLocalStencil`), whose output is read on a coarser torus
`(ℤ/N')^4` and which read their input fields at the points `ι₀ y` of a torus `(ℤ/N₀)^4` and the
field `z` at the points `ι y` of `(ℤ/N)^4`, `ι₀` and `ι` being multiplications by integers `L₀`
and `L` in integer coordinates: the symbols are those of the stencil with the cell offsets `o'` of
the output chart replaced by `L₀ • o'` in the shifts and by `L • o'` in the slots
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`), as for a block average read on
the coarse lattice (`ι₀ = ι`), or for the map of the central bonds, which reads its input on the
coarse lattice itself (`ι₀ = id`, with a chart affine over itself,
`FundamentalChart.isAffineIntOver_refl`).

A Bloch wave of the coarse lattice is read at a fine point of integer coordinates `z` through the
decomposition `z = s k + o(b)` of the point into a coarse translation `k ∈ ℤ^4` and a point `b` of
the cell (`FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`): on the large tori its value
is `χ(k) u(b)`, and at the plane wave of `εq` it is `e^{iεp·k} u(b)` (`blochValue`,
`FundamentalChart.IsAffineIntOver.blochWave_planeWave_zsmul_apply_intCast`).  The vertices of `G`
at a complex field `Z` are the stencil of the vertices of its coefficients at the values of `Z` on
the slots (`IsDecimatedBondLocalStencil.complexDerivMap_apply`,
`IsDecimatedBondLocalStencil.complexDeriv₂Map_apply`), so their fibres at the plane wave of
`q'`, at the Bloch waves of `q`, are sums of the vertices of the coefficients with the phases
`e^{ip'·k'}` of the shifts and `e^{ip·k}` of the slots (`stencilBlochSymbol`,
`stencilBlochSymbol₂`).

## Main definitions

* `blochValue s o π z d₀ p`: the value at `(z, d₀)` of the Bloch wave of momentum `p`, as a
  function of its values on the cell.
* `slotValues`, `bondSlots`: the values of a complex or real field on the bonds at the slots of a
  site.
* `stencilReading`, `stencilSlots`: the values of the Bloch waves at the shifts and at the slots
  of a stencil.
* `stencilBlochSymbol`, `stencilBlochSymbol₂`: the symbols of the vertices of a bond-local stencil
  at the Bloch waves, given the readings of the Bloch waves at its shifts and at its slots.
* `HasStencilBlochVertexSymbolsAlong`: the vertices of a family at the Bloch waves have these
  symbols, for given readings.

## Main statements

* `FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`,
  `FundamentalChart.IsAffineIntOver.blochWave_planeWave_zsmul_apply_intCast`: the Bloch waves at
  the points of integer coordinates.
* `FundamentalChart.IsAffineIntOver.blochWave_planeWave_apply_add`,
  `FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_zsmul`: at the shifts and at the
  slots; `FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave`,
  `FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_neg`: at the slots, at `q` and
  at `-q`.
* `IsDecimatedBondLocalStencil.complexDerivMap_apply`,
  `IsDecimatedBondLocalStencil.complexDeriv₂Map_apply`: the vertices of a decimated bond-local
  stencil at complex fields.
* `eventually_blochFibre_complexDerivMap_eq_stencilBlochSymbol`,
  `eventually_blochFibre_complexDeriv₂Map_eq_stencilBlochSymbol₂`: on the large tori the fibres of
  the vertices of a decimated bond-local stencil at the Bloch waves are the symbols at every label
  and every plane wave.
* `hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil`: **the vertices of a decimated
  bond-local stencil at the Bloch waves of a coarser lattice have fibre symbols**, at every pair of
  labels.
* `hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`: **the vertices of a decimated
  bond-local stencil at the Bloch waves of a coarser lattice have symbols**;
  `hasStencilBlochVertexSymbolsAlong_of_isBondLocalStencil` is the undecimated case.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Function Representation
open scoped Topology LinearMap.ModuleTopology

noncomputable section

/-! ### The Bloch waves at the points of integer coordinates -/

namespace AddAction.FundamentalChart

variable {d K N : ℕ} {Dc D Y : Type*} [AddAction (Fin d → ZMod K) Y]
  [AddAction (Fin d → ZMod N) Y] {cc : FundamentalChart (Fin d → ZMod K) Dc Y}
  {cf : FundamentalChart (Fin d → ZMod N) D Y} {s : ℕ} {o : Dc → Fin d → ℤ} {π : Dc → D}

/-- **A Bloch wave at a point of integer coordinates**: on a torus larger than twice the distances
`|z_μ - o(b)_μ|` of the point `z` from the offsets, the Bloch wave of `χ` with the values `u` on the
cell is, at the fine point `cf(z, d₀)`, `χ(k) u(b)` for the decomposition `z = s k + o(b)`,
`π(b) = d₀`: the sum over the points `b` of the cell with `π(b) = d₀` and `s ∣ z - o(b)` has this
one term. -/
theorem IsAffineIntOver.blochWave_apply_intCast [Fintype Dc] [DecidableEq D] [NeZero N]
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (hc : cc.IsAffineIntOver cf s o π)
    (hN : s * K = N) (χ : AddChar (Fin d → ZMod K) k) (u : Dc → V) (z : Fin d → ℤ) (d₀ : D)
    (hz : ∀ b μ, 2 * |z μ - o b μ| < N) :
    blochWave cc χ u (cf.equiv ((fun μ ↦ (z μ : ZMod N)), d₀)) =
      ∑ b, if π b = d₀ ∧ ∀ μ, (s : ℤ) ∣ z μ - o b μ then
        χ (fun μ ↦ (((z μ - o b μ) / s : ℤ) : ZMod K)) • u b else 0 := by
  have : NeZero K := ⟨fun h ↦ NeZero.ne N (by rw [← hN, h, mul_zero])⟩
  obtain ⟨⟨h₀, b₀⟩, he⟩ := cc.equiv.surjective (cf.equiv ((fun μ ↦ (z μ : ZMod N)), d₀))
  have he' := he
  rw [hc] at he'
  obtain ⟨hz₀, hπ⟩ := Prod.ext_iff.1 (cf.equiv.injective he')
  have hs : (s : ℤ) ≠ 0 := by
    rintro h
    exact NeZero.ne N (by rw [← hN, show s = 0 by exact_mod_cast h, zero_mul])
  -- the decomposition is an equality of integers on the large tori
  have hz' : ∀ μ, z μ = s * (h₀ μ).valMinAbs + o b₀ μ := fun μ ↦ by
    refine ((ZMod.intCast_eq_intCast_iff_of_abs_sub_lt ?_).1 (congrFun hz₀ μ)).symm
    have h1 := neg_abs_le (z μ - o b₀ μ)
    have h1' := le_abs_self (z μ - o b₀ μ)
    have h2 := abs_le.1 (show |(h₀ μ).valMinAbs| ≤ ((K / 2 : ℕ) : ℤ) by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (h₀ μ))
    have h3 : 2 * ((K / 2 : ℕ) : ℤ) ≤ K := by exact_mod_cast Nat.mul_div_le K 2
    have h4 := hz b₀ μ
    have h5 : (s : ℤ) * K = N := by exact_mod_cast hN
    have hs0 : (0 : ℤ) ≤ s := by positivity
    rw [abs_lt]
    constructor <;> nlinarith
  rw [← he, blochWave_apply_equiv, Finset.sum_eq_single_of_mem b₀ (Finset.mem_univ _)
    fun b _ hb ↦ ite_eq_right fun hb' ↦ hb ?_, ite_eq_left ⟨hπ, fun μ ↦ ⟨(h₀ μ).valMinAbs, by
      rw [hz' μ]; ring⟩⟩]
  · congr 1
    exact congrArg χ (funext fun μ ↦ by
      rw [hz' μ, add_sub_cancel_right, Int.mul_ediv_cancel_left _ hs, ZMod.coe_valMinAbs])
  · have h := (hc.equiv_intCast hN (fun μ ↦ (z μ - o b μ) / s) b).trans (by
      rw [show (fun μ ↦ ((s * ((z μ - o b μ) / s) + o b μ : ℤ) : ZMod N)) =
          fun μ ↦ (z μ : ZMod N) from funext fun μ ↦ by
        rw [Int.mul_ediv_cancel' (hb'.2 μ), sub_add_cancel], hb'.1])
    exact (Prod.ext_iff.1 (cc.equiv.injective (h.trans he.symm))).2

omit [AddAction (Fin d → ZMod N) Y] in
/-- **A chart is affine over itself**, with the scale `1`, the offsets `0` and the identity of the
cell: the fields of a lattice read in its own chart. -/
theorem isAffineIntOver_refl [NeZero K] (cc : FundamentalChart (Fin d → ZMod K) Dc Y) :
    cc.IsAffineIntOver cc 1 (fun _ _ ↦ 0) id := fun h b ↦ by
  simp only [add_zero, id, Nat.cast_one, one_mul, ZMod.coe_valMinAbs]

end AddAction.FundamentalChart

namespace CoreLean.WilsonLoop

/-! ### The values of the Bloch waves at the points of integer coordinates -/

section Value

variable {d : ℕ} {Dc D V : Type*} [Fintype Dc] [DecidableEq D] [AddCommGroup V] [Module ℂ V]
  (s : ℕ) (o : Dc → Fin d → ℤ) (π : Dc → D)

/-- **The value of a Bloch wave of momentum `p` at the fine point `(z, d₀)`, as a function of its
values on the cell**: `u ↦ Σ_b c_b u(b)`, `c_b = e^{ip·k}` if `z = s k + o(b)` and `π(b) = d₀`,
`c_b = 0` otherwise (`FundamentalChart.IsAffineIntOver.blochWave_planeWave_zsmul_apply_intCast`).
-/
def blochValue (z : Fin d → ℤ) (d₀ : D) (p : EuclideanSpace ℝ (Fin d)) : (Dc → V) →ₗ[ℂ] V :=
  ∑ b, (if π b = d₀ ∧ ∀ μ, (s : ℤ) ∣ z μ - o b μ then intPhase p (fun μ ↦ (z μ - o b μ) / s)
    else 0) • LinearMap.proj b

theorem blochValue_apply (z : Fin d → ℤ) (d₀ : D) (p : EuclideanSpace ℝ (Fin d)) (u : Dc → V) :
    blochValue s o π z d₀ p u = ∑ b, (if π b = d₀ ∧ ∀ μ, (s : ℤ) ∣ z μ - o b μ then
      intPhase p (fun μ ↦ (z μ - o b μ) / s) else 0) • u b := by
  simp only [blochValue, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval]

theorem continuous_blochValue [TopologicalSpace ((Dc → V) →ₗ[ℂ] V)]
    [ContinuousAdd ((Dc → V) →ₗ[ℂ] V)] [ContinuousSMul ℂ ((Dc → V) →ₗ[ℂ] V)] (z : Fin d → ℤ)
    (d₀ : D) : Continuous (blochValue (V := V) s o π z d₀) :=
  continuous_finsetSum _ fun _ _ ↦
    (Continuous.if_const _ (continuous_intPhase _) continuous_const).smul
      continuous_const

theorem blochValue_add_of_mem_cubicLattice (z : Fin d → ℤ) (d₀ : D)
    (p : EuclideanSpace ℝ (Fin d)) {ℓ : EuclideanSpace ℝ (Fin d)}
    (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin d) Real.pi) :
    blochValue (V := V) s o π z d₀ (p + ℓ) = blochValue s o π z d₀ p := by
  simp only [blochValue, intPhase_add_of_mem_cubicLattice _ hℓ]

end Value

/-- **A Bloch wave of the plane wave of `εq` at a point of integer coordinates**: on a torus larger
than twice the distances of the point from the offsets, its value at `cf(z, d₀)` is `blochValue`
at the momentum `εp`, `p` that of `q` (`FundamentalChart.IsAffineIntOver.blochWave_apply_intCast`,
`planeWave_intCast_eq_exp_torusMomentum`). -/
theorem _root_.AddAction.FundamentalChart.IsAffineIntOver.blochWave_planeWave_zsmul_apply_intCast
    {d K N : ℕ} [NeZero K] [NeZero N] {Dc D Y V : Type*} [Fintype Dc] [DecidableEq D]
    [AddAction (Fin d → ZMod K) Y] [AddAction (Fin d → ZMod N) Y] [AddCommGroup V] [Module ℂ V]
    {cc : AddAction.FundamentalChart (Fin d → ZMod K) Dc Y}
    {cf : AddAction.FundamentalChart (Fin d → ZMod N) D Y} {s : ℕ} {o : Dc → Fin d → ℤ}
    {π : Dc → D} (hc : cc.IsAffineIntOver cf s o π) (hN : s * K = N) (ε : ℤ)
    (q : Fin d → ZMod K) (u : Dc → V) (z : Fin d → ℤ) (d₀ : D)
    (hz : ∀ b μ, 2 * |z μ - o b μ| < N) :
    blochWave cc (planeWave (ε • q)) u (cf.equiv ((fun μ ↦ (z μ : ZMod N)), d₀)) =
      blochValue s o π z d₀ (ε • torusMomentum q) u := by
  rw [hc.blochWave_apply_intCast hN _ u z d₀ hz, blochValue_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · rw [intPhase_zsmul, intPhase_def, ← planeWave_intCast_eq_exp_torusMomentum]
    congr 1
    simp only [planeWave_apply, dotProduct, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul,
      Pi.mul_apply, Pi.intCast_apply, Int.cast_id]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  · rw [zero_smul]

/-! ### The vertices of a bond-local stencil at complex fields -/

section Vertices

variable {D D' J P E E' V₀ W₀ V' W' : Type*} [Fintype D] [Fintype J] [Fintype P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] {n₀ n n' : ℕ} [NeZero n] {Y Y' : Type*} [AddAction (Site n₀) Y]
  [Fintype Y] [Fintype Y'] {c : AddAction.FundamentalChart (Site n₀) D Y}
  {v : P → Fin 4 → ℤ} {κ : J → Fin 4}
  {w : J → Fin 4 → ℤ} {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}
  {A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)}
  (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')

/-- The values of a field on the bonds at the slots `(κ_j, x + w_j)` of the site `x`, a complex
linear map. -/
def slotValues (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n) :
    (Fin 4 × Site n → E') →ₗ[ℂ] (J → E') :=
  LinearMap.funLeft ℂ E' fun j ↦ (κ j, x + fun i ↦ (w j i : ZMod n))

omit [Fintype J] [NeZero n] in
@[simp]
theorem slotValues_apply (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n)
    (Z : Fin 4 × Site n → E') (j : J) :
    slotValues κ w x Z j = Z (κ j, x + fun i ↦ (w j i : ZMod n)) :=
  rfl

/-- The values of a real field on the bonds at the slots `(κ_j, x + w_j)` of the site `x`, a
continuous linear map; `slotValues` is its complex extension (`slotValues_incl`). -/
def bondSlots (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n) :
    (Fin 4 × Site n → E) →L[ℝ] (J → E) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (κ j, x + fun i ↦ (w j i : ZMod n))

omit [Fintype J] [NeZero n] in
@[simp]
theorem bondSlots_apply (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n)
    (b : Fin 4 × Site n → E) (j : J) :
    bondSlots κ w x b j = b (κ j, x + fun i ↦ (w j i : ZMod n)) :=
  rfl

omit [Fintype J] [NeZero n] in
/-- The values at the slots of the complex extension of a real field are the complex extensions
of its values at the slots. -/
theorem slotValues_incl (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (x : Site n)
    (b : Fin 4 × Site n → E) :
    slotValues κ w x ((RealForm.pi fun _ : Fin 4 × Site n ↦ eE).incl b) =
      (RealForm.pi fun _ : J ↦ eE).incl (bondSlots κ w x b) :=
  rfl

variable [AddAction (Site n') Y'] {c' : AddAction.FundamentalChart (Site n') D' Y'}
  {ι₀ : Site n' → Site n₀} {ι : Site n' → Site n}

/-- **The vertex of first order of a decimated bond-local stencil at a complex field** `Z`: the
decimated stencil whose coefficients are the vertices `C̃¹_{r d' d}` of the coefficients at the
values of `Z` on the slots,
`(G̃₁[Z] g)(y, d') = Σ_r Σ_d C̃¹_{r d' d}[(Z(κ_j, ι(y) + w_j))_j] g(ι₀(y) + v_r, d)`
(`IsDecimatedBondLocalStencil.ofLp_fderiv_apply`; both sides are complex linear in `Z` and agree
on the real fields, `RealForm.ext_incl`). -/
theorem IsDecimatedBondLocalStencil.complexDerivMap_apply
    (hA : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0) (Z : Fin 4 × Site n → E') (g : Y → V')
    (y : Site n') (d' : D') :
    complexDerivMap (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A Z g (c'.equiv (y, d')) =
      ∑ r, ∑ d, complexDerivMap (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)
        (slotValues κ w (ι y) Z) (g (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))) := by
  let T : (Fin 4 × Site n → E') →ₗ[ℂ] W' := LinearMap.proj (c'.equiv (y, d')) ∘ₗ
    (complexDerivMap (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
      (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A).flip g
  let T' : (Fin 4 × Site n → E') →ₗ[ℂ] W' := ∑ r, ∑ d,
    (complexDerivMap (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)).flip
      (g (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))) ∘ₗ slotValues κ w (ι y)
  have h : T = T' := RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z ↦ by
    simp only [T, T', LinearMap.comp_apply, LinearMap.flip_apply, complexDerivMap_incl,
      LinearMap.coe_proj, Function.eval, LinearMap.sum_apply]
    rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀'
      (fun k : P × D ↦ c.equiv (ι₀ y + fun i ↦ (v k.1 i : ZMod n₀), k.2))
      (fun k ↦ (fderiv ℝ (C k.1 d' k.2) 0
        (fun j ↦ z (κ j, ι y + fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀))
      (fun a ↦ by
        rw [ContinuousLinearMap.coe_coe, hA.ofLp_fderiv_apply hC, Fintype.sum_prod_type]
        rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [slotValues_incl, complexDerivMap_incl]
    rfl
  simpa [T, T'] using LinearMap.congr_fun h Z

/-- **The vertex of second order of a decimated bond-local stencil at complex fields** `Z`, `Z'`:
the decimated stencil of the vertices of second order of the coefficients at the values of `Z` and
`Z'` on the slots (`IsDecimatedBondLocalStencil.ofLp_fderiv_fderiv_apply`). -/
theorem IsDecimatedBondLocalStencil.complexDeriv₂Map_apply
    (hA : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A)
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) (Z Z' : Fin 4 × Site n → E') (g : Y → V')
    (y : Site n') (d' : D') :
    complexDeriv₂Map (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) (RealForm.piLp (fun _ : Y ↦ e₀) 2)
        (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A Z Z' g (c'.equiv (y, d')) =
      ∑ r, ∑ d, complexDeriv₂Map (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)
        (slotValues κ w (ι y) Z) (slotValues κ w (ι y) Z')
        (g (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))) := by
  let T : (Fin 4 × Site n → E') →ₗ[ℂ] (Fin 4 × Site n → E') →ₗ[ℂ] W' :=
    (complexDeriv₂Map (RealForm.pi fun _ : Fin 4 × Site n ↦ eE)
      (RealForm.piLp (fun _ : Y ↦ e₀) 2) (RealForm.piLp (fun _ : Y' ↦ e₀') 2) A).compr₂
      (LinearMap.proj (c'.equiv (y, d')) ∘ₗ LinearMap.applyₗ g)
  let T' : (Fin 4 × Site n → E') →ₗ[ℂ] (Fin 4 × Site n → E') →ₗ[ℂ] W' := ∑ r, ∑ d,
    ((complexDeriv₂Map (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r d' d)).compr₂
      (LinearMap.applyₗ (g (c.equiv (ι₀ y + fun i ↦ (v r i : ZMod n₀), d))))).compl₁₂
      (slotValues κ w (ι y)) (slotValues κ w (ι y))
  have h : T = T' := RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z ↦
    RealForm.ext_incl (RealForm.pi fun _ : Fin 4 × Site n ↦ eE) fun z' ↦ by
      simp only [T, T', LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        complexDeriv₂Map_incl_incl, LinearMap.coe_proj, Function.eval, LinearMap.sum_apply,
        LinearMap.compl₁₂_apply]
      rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀'
        (fun k : P × D ↦ c.equiv (ι₀ y + fun i ↦ (v k.1 i : ZMod n₀), k.2))
        (fun k ↦ (fderiv ℝ (fderiv ℝ (C k.1 d' k.2)) 0
          (fun j ↦ z (κ j, ι y + fun i ↦ (w j i : ZMod n)))
          (fun j ↦ z' (κ j, ι y + fun i ↦ (w j i : ZMod n))) : V₀ →ₗ[ℝ] W₀))
        (fun a ↦ by
          rw [ContinuousLinearMap.coe_coe, hA.ofLp_fderiv_fderiv_apply hC, Fintype.sum_prod_type]
          rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [slotValues_incl, slotValues_incl, complexDeriv₂Map_incl_incl]
      rfl
  have := LinearMap.congr_fun (LinearMap.congr_fun h Z) Z'
  simpa [T, T'] using this

end Vertices

/-! ### The symbols -/

section Symbols

variable {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype Dc] [Fintype Dz] [Fintype D]
  [Fintype P] [Fintype J] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] (s : ℕ)

/-- **The values of a Bloch wave at the shifts of a stencil, as a symbol**: at the momentum `p'`,
the values on the cells `Dc` (offsets `o`, components `π`) read at the points `o'(b') + v_r` of the
component `d` (`blochValue`). -/
def stencilReading (o : Dc → Fin 4 → ℤ) (π : Dc → D) (o' : Dc' → Fin 4 → ℤ) (v : P → Fin 4 → ℤ)
    (p' : EuclideanSpace ℝ (Fin 4)) : (Dc → V') →ₗ[ℂ] (P × D × Dc' → V') :=
  LinearMap.pi fun x ↦ blochValue s o π (o' x.2.2 + v x.1) x.2.1 p'

/-- **The values of a Bloch wave on the bonds at the slots of a stencil, as a symbol**: at the
momentum `p`, the values on the cells `Dz` of the bonds read at the slots `(κ_j, o'(b') + w_j)`
(`blochValue`). -/
def stencilSlots (oz : Dz → Fin 4 → ℤ) (πz : Dz → Fin 4 × Unit) (o' : Dc' → Fin 4 → ℤ)
    (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dc' → J → E') :=
  LinearMap.pi fun b' ↦ LinearMap.pi fun j ↦ blochValue s oz πz (o' b' + w j) (κ j, ()) p

variable (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')

/-- **The contraction of the vertices of the coefficients of a stencil**: the values `Z̃` at the
slots and `X` at the shifts give `b' ↦ Σ_r Σ_d C̃¹_{r π'(b') d}[Z̃(b')] X(r, d, b')`. -/
def stencilContract (π' : Dc' → D') (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀) :
    (Dc' → J → E') →ₗ[ℂ] (P × D × Dc' → V') →ₗ[ℂ] (Dc' → W') :=
  LinearMap.mk₂ ℂ (fun Z X b' ↦ ∑ r, ∑ d, complexDerivMap (RealForm.pi fun _ : J ↦ eE) e₀ e₀'
      (C r (π' b') d) (Z b') (X (r, d, b')))
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])

/-- **The contraction of the vertices of second order of the coefficients of a stencil.** -/
def stencilContract₂ (π' : Dc' → D') (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀) :
    (Dc' → J → E') →ₗ[ℂ] (Dc' → J → E') →ₗ[ℂ] (P × D × Dc' → V') →ₗ[ℂ] (Dc' → W') :=
  LinearMap.mk₂ ℂ (fun Z Z' ↦ LinearMap.pi fun b' ↦ ∑ r, ∑ d,
      complexDeriv₂Map (RealForm.pi fun _ : J ↦ eE) e₀ e₀' (C r (π' b') d) (Z b') (Z' b') ∘ₗ
        LinearMap.proj (r, d, b'))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Finset.smul_sum])

variable (π' : Dc' → D') (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)
  (R : EuclideanSpace ℝ (Fin 4) → (Dc → V') →ₗ[ℂ] (P × D × Dc' → V'))
  (S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E'))

/-- **The symbol of the vertices of first order of a bond-local stencil at the Bloch waves of
`εq`**, with the values `R(p')` of the Bloch waves of the fields at the shifts and `S(p)` of those
of the bonds at the slots: `u ↦ (X ↦ (b' ↦ Σ_r Σ_d C̃¹_{r π'(b') d}[Z̃_u(b')] X̃(r, d, b')))`, with
`Z̃_u = S(εp) u` and `X̃ = R(p') X`.  For a stencil read on the cells of a coarse lattice the
readings are `stencilReading` and `stencilSlots`
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`). -/
def stencilBlochSymbol (ε : ℤ) (p' p : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dc → V') →ₗ[ℂ] (Dc' → W') :=
  (LinearMap.lcomp ℂ (Dc' → W') (R p') ∘ₗ stencilContract eE e₀ e₀' π' C) ∘ₗ S (ε • p)

/-- **The symbol of the vertices of second order of a bond-local stencil at the Bloch waves of
`-q` and `q`**, with the readings `R` at the shifts and `S` at the slots. -/
def stencilBlochSymbol₂ (p' p : EuclideanSpace ℝ (Fin 4)) :
    (Dz → E') →ₗ[ℂ] (Dz → E') →ₗ[ℂ] (Dc → V') →ₗ[ℂ] (Dc' → W') :=
  ((stencilContract₂ eE e₀ e₀' π' C).compl₁₂ (S (-p)) (S p)).compr₂
    (LinearMap.lcomp ℂ (Dc' → W') (R p'))

end Symbols

/-! ### The symbols are periodic trigonometric polynomials -/

section SymbolProps

variable {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype Dc] [Finite Dc'] [Fintype Dz]
  [Fintype D] [Fintype P] [Fintype J] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ W'] (s : ℕ) (eE : RealForm E E')
  (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') (o : Dc → Fin 4 → ℤ) (π : Dc → D)
  (o' : Dc' → Fin 4 → ℤ) (π' : Dc' → D') (oz : Dz → Fin 4 → ℤ) (πz : Dz → Fin 4 × Unit)
  (v : P → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ) (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)
  {R : EuclideanSpace ℝ (Fin 4) → (Dc → V') →ₗ[ℂ] (P × D × Dc' → V')}
  {S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E')}

omit [Fintype D] [Fintype P] [FiniteDimensional ℂ V'] in
theorem continuous_stencilReading [Finite D] [Finite P] :
    Continuous (stencilReading (V' := V') s o π o' v) :=
  (IsModuleTopology.continuous_of_linearMap (LinearEquiv.linearMapPi ℂ).toLinearMap).comp
    (continuous_pi fun _ ↦ continuous_blochValue s o π _ _)

omit [Fintype J] [FiniteDimensional ℂ E'] in
theorem continuous_stencilSlots [Finite J] :
    Continuous (stencilSlots (E' := E') s oz πz o' κ w) :=
  (IsModuleTopology.continuous_of_linearMap (LinearEquiv.linearMapPi ℂ).toLinearMap).comp
    (continuous_pi fun _ ↦
      (IsModuleTopology.continuous_of_linearMap (LinearEquiv.linearMapPi ℂ).toLinearMap).comp
        (continuous_pi fun _ ↦ continuous_blochValue s oz πz _ _))

omit [Finite Dc'] [Fintype D] [Fintype P] [FiniteDimensional ℂ V'] in
theorem stencilReading_add_of_mem_cubicLattice (p' : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    stencilReading (V' := V') s o π o' v (p' + ℓ) = stencilReading s o π o' v p' := by
  simp only [stencilReading, blochValue_add_of_mem_cubicLattice _ _ _ _ _ _ hℓ]

omit [Finite Dc'] [Fintype J] [FiniteDimensional ℂ E'] in
theorem stencilSlots_add_of_mem_cubicLattice (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    stencilSlots (E' := E') s oz πz o' κ w (p + ℓ) = stencilSlots s oz πz o' κ w p := by
  simp only [stencilSlots, blochValue_add_of_mem_cubicLattice _ _ _ _ _ _ hℓ]

omit [Fintype Dc] [Fintype Dz] [DecidableEq D] [FiniteDimensional ℂ E'] in
/-- **The symbol of the vertices of first order is continuous** in both momenta where the
readings are (they are trigonometric polynomials, `continuous_stencilReading`,
`continuous_stencilSlots`). -/
theorem continuous_stencilBlochSymbol_apply (hR : Continuous R) (hS : Continuous S) (ε : ℤ)
    (u : Dz → E') :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      stencilBlochSymbol eE e₀ e₀' π' C R S ε x.1 x.2 u :=
  Continuous.linearMap_comp
    ((IsModuleTopology.continuous_of_linearMap
      (stencilContract eE e₀ e₀' π' C ∘ₗ LinearMap.applyₗ u)).comp
      (hS.comp ((continuous_const_smul ε).comp continuous_snd)))
    (hR.comp continuous_fst)

omit [Fintype Dc] [Fintype Dz] [DecidableEq D] in
/-- **The symbol of the vertices of second order is continuous** in both momenta where the
readings are. -/
theorem continuous_stencilBlochSymbol₂_apply [Finite Dz] (hR : Continuous R) (hS : Continuous S)
    (u u' : Dz → E') :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      stencilBlochSymbol₂ eE e₀ e₀' π' C R S x.1 x.2 u u' :=
  Continuous.linearMap_comp
    ((IsModuleTopology.continuous_bilinear_of_finite_left
      ((stencilContract₂ eE e₀ e₀' π' C).compl₁₂ (LinearMap.applyₗ u)
        (LinearMap.applyₗ u'))).comp
      (((hS.comp continuous_neg).comp continuous_snd).prodMk (hS.comp continuous_snd)))
    (hR.comp continuous_fst)

end SymbolProps

/-! ### The Bloch waves at the shifts and at the slots of a stencil -/

section Readings

attribute [local instance] AddAction.prodSnd

variable {K N : ℕ} [NeZero K] [NeZero N] {D Dc Dc' Dz J P E' V' Y : Type*} [Fintype Dc]
  [Fintype Dz] [DecidableEq D] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup V'] [Module ℂ V']
  [AddAction (Site K) Y] [AddAction (Site N) Y] {s : ℕ}

/-- **The Bloch wave of a plane wave at the shifts of a stencil**: on a torus larger than twice the
distances of the shifted points `o'(b') + v_r` from the offsets `o(b)`, the Bloch wave of the
plane wave of `q'` with the values `X` on the cell, at the shifted points, is `stencilReading` at
the momentum of `q'`. -/
theorem _root_.AddAction.FundamentalChart.IsAffineIntOver.blochWave_planeWave_apply_add
    {cc : AddAction.FundamentalChart (Site K) Dc Y} {cf : AddAction.FundamentalChart (Site N) D Y}
    {o : Dc → Fin 4 → ℤ} {π : Dc → D} (hc : cc.IsAffineIntOver cf s o π) (hN : s * K = N)
    (o' : Dc' → Fin 4 → ℤ) (v : P → Fin 4 → ℤ)
    (hz : ∀ b' r b μ, 2 * |o' b' μ + v r μ - o b μ| < N) (q' : Site K) (X : Dc → V') (b' : Dc')
    (r : P) (d : D) :
    blochWave cc (planeWave q') X (cf.equiv ((fun μ ↦ ((o' b' μ : ℤ) : ZMod N)) +
        fun i ↦ ((v r i : ℤ) : ZMod N), d)) =
      stencilReading s o π o' v (torusMomentum q') X (r, d, b') := by
  have h := hc.blochWave_planeWave_zsmul_apply_intCast hN 1 q' X (o' b' + v r) d (hz b' r)
  rw [one_smul, one_smul] at h
  rw [show ((fun μ ↦ ((o' b' μ : ℤ) : ZMod N)) + fun i ↦ ((v r i : ℤ) : ZMod N)) =
    fun μ ↦ ((o' b' + v r) μ : ZMod N) from funext fun μ ↦ by
      simp only [Pi.add_apply, Int.cast_add]]
  exact h

/-- **The Bloch wave of a plane wave on the bonds at the slots of a stencil**: on a torus larger
than twice the distances of the slots `o'(b') + w_j` from the offsets `oz(b)`, the values at the
slots of the Bloch wave of the plane wave of `εq` with the values `u` on the cell are
`stencilSlots` at the momentum `εp`, `p` that of `q`. -/
theorem _root_.AddAction.FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_zsmul
    [AddAction (Site K) (Site N)] {cz : AddAction.FundamentalChart (Site K) Dz (Fin 4 × Site N)}
    {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hcz : cz.IsAffineIntOver ((AddAction.FundamentalChart.self (Site N)).prodSnd (Fin 4)) s oz πz)
    (hN : s * K = N) (o' : Dc' → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ)
    (hz : ∀ b' j b μ, 2 * |o' b' μ + w j μ - oz b μ| < N) (ε : ℤ) (q : Site K) (u : Dz → E')
    (b' : Dc') :
    slotValues κ w (fun μ ↦ ((o' b' μ : ℤ) : ZMod N)) (blochWave cz (planeWave (ε • q)) u) =
      stencilSlots s oz πz o' κ w (ε • torusMomentum q) u b' := by
  funext j
  have h := hcz.blochWave_planeWave_zsmul_apply_intCast hN ε q u (o' b' + w j) (κ j, ())
    (hz b' j)
  rw [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply] at h
  rw [slotValues_apply, show ((fun μ ↦ ((o' b' μ : ℤ) : ZMod N)) + fun i ↦ ((w j i : ℤ) : ZMod N)) =
    fun μ ↦ ((o' b' + w j) μ : ZMod N) from funext fun μ ↦ by
      simp only [Pi.add_apply, Int.cast_add]]
  exact h

/-- **The Bloch wave of the plane wave of `q` on the bonds at the slots of a stencil** is
`stencilSlots` at the momentum `p` of `q`
(`FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_zsmul` at `ε = 1`). -/
theorem _root_.AddAction.FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave
    [AddAction (Site K) (Site N)] {cz : AddAction.FundamentalChart (Site K) Dz (Fin 4 × Site N)}
    {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hcz : cz.IsAffineIntOver ((AddAction.FundamentalChart.self (Site N)).prodSnd (Fin 4)) s oz πz)
    (hN : s * K = N) (o' : Dc' → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ)
    (hz : ∀ b' j b μ, 2 * |o' b' μ + w j μ - oz b μ| < N) (q : Site K) (u : Dz → E')
    (b' : Dc') :
    slotValues κ w (fun μ ↦ ((o' b' μ : ℤ) : ZMod N)) (blochWave cz (planeWave q) u) =
      stencilSlots s oz πz o' κ w (torusMomentum q) u b' := by
  simpa only [one_smul] using hcz.slotValues_blochWave_planeWave_zsmul hN o' κ w hz 1 q u b'

/-- **The Bloch wave of the plane wave of `-q` on the bonds at the slots of a stencil** is
`stencilSlots` at the momentum `-p`, `p` that of `q`
(`FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_zsmul` at `ε = -1`). -/
theorem _root_.AddAction.FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_neg
    [AddAction (Site K) (Site N)] {cz : AddAction.FundamentalChart (Site K) Dz (Fin 4 × Site N)}
    {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hcz : cz.IsAffineIntOver ((AddAction.FundamentalChart.self (Site N)).prodSnd (Fin 4)) s oz πz)
    (hN : s * K = N) (o' : Dc' → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ)
    (hz : ∀ b' j b μ, 2 * |o' b' μ + w j μ - oz b μ| < N) (q : Site K) (u : Dz → E')
    (b' : Dc') :
    slotValues κ w (fun μ ↦ ((o' b' μ : ℤ) : ZMod N)) (blochWave cz (planeWave (-q)) u) =
      stencilSlots s oz πz o' κ w (-torusMomentum q) u b' := by
  simpa only [neg_one_zsmul] using hcz.slotValues_blochWave_planeWave_zsmul hN o' κ w hz (-1) q u b'

end Readings

/-! ### The vertices of a decimated bond-local stencil at the Bloch waves -/

section StencilSymbols

variable {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype D] [Fintype J] [Fintype P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  {Y Y' Yz V W Z : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Yz a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  [TopologicalSpace ((Dc → V') →ₗ[ℂ] (Dc' → W'))]

/-- **The vertices of a family at the Bloch waves have the symbols of a bond-local stencil**
along `l`, with the coefficients `C`, the components `π'` of the target cell, the readings `R` of
the Bloch waves of the fields at the shifts and `S` of those of the bonds at the slots: the
vertices have the symbols `stencilBlochSymbol` at the Bloch waves of `q`, `-q` and `0`, and
`stencilBlochSymbol₂`, at every pair of labels (`HasBlochVertexFibresAlong`,
`hasStencilBlochVertexSymbolsAlong_iff`).
The readings are given once, so that statements read compactly. -/
def HasStencilBlochVertexSymbolsAlong (l : Filter α)
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc (Y a))
    (c' : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc' (Y' a))
    (cz : ∀ a, AddAction.FundamentalChart (Site (K a)) Dz (Yz a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (ez : ∀ a, RealForm (Z a) (Yz a → E')) (G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a)
    (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') (π' : Dc' → D')
    (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)
    (R : EuclideanSpace ℝ (Fin 4) → (Dc → V') →ₗ[ℂ] (P × D × Dc' → V'))
    (S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E')) : Prop :=
  HasBlochVertexFibresAlong l c c' cz e e' ez G (stencilBlochSymbol eE e₀ e₀' π' C R S 1)
    (stencilBlochSymbol eE e₀ e₀' π' C R S (-1))
    (fun p' ↦ stencilBlochSymbol eE e₀ e₀' π' C R S 0 p' 0) (stencilBlochSymbol₂ eE e₀ e₀' π' C R S)

theorem hasStencilBlochVertexSymbolsAlong_iff {l : Filter α}
    {c : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc (Y a)}
    {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, AddAction.FundamentalChart (Site (K a)) Dz (Yz a)}
    {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
    {ez : ∀ a, RealForm (Z a) (Yz a → E')} {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {eE : RealForm E E'} {e₀ : RealForm V₀ V'} {e₀' : RealForm W₀ W'} {π' : Dc' → D'}
    {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}
    {R : EuclideanSpace ℝ (Fin 4) → (Dc → V') →ₗ[ℂ] (P × D × Dc' → V')}
    {S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E')} :
    HasStencilBlochVertexSymbolsAlong l c c' cz e e' ez G eE e₀ e₀' π' C R S ↔
      HasBlochVertexFibresAlong l c c' cz e e' ez G (stencilBlochSymbol eE e₀ e₀' π' C R S 1)
        (stencilBlochSymbol eE e₀ e₀' π' C R S (-1))
        (fun p' ↦ stencilBlochSymbol eE e₀ e₀' π' C R S 0 p' 0)
        (stencilBlochSymbol₂ eE e₀ e₀' π' C R S) :=
  Iff.rfl

alias ⟨HasStencilBlochVertexSymbolsAlong.hasBlochVertexFibresAlong, _⟩ :=
  hasStencilBlochVertexSymbolsAlong_iff

/-- The symbols of a stencil off the singular points of the vertices
(`HasBlochVertexFibresAlong.toHasBlochVertexSymbolsAlong`). -/
theorem HasStencilBlochVertexSymbolsAlong.hasBlochVertexSymbolsAlong {l : Filter α}
    {c : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc (Y a)}
    {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, AddAction.FundamentalChart (Site (K a)) Dz (Yz a)}
    {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
    {ez : ∀ a, RealForm (Z a) (Yz a → E')} {G : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a}
    {eE : RealForm E E'} {e₀ : RealForm V₀ V'} {e₀' : RealForm W₀ W'} {π' : Dc' → D'}
    {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}
    {R : EuclideanSpace ℝ (Fin 4) → (Dc → V') →ₗ[ℂ] (P × D × Dc' → V')}
    {S : EuclideanSpace ℝ (Fin 4) → (Dz → E') →ₗ[ℂ] (Dc' → J → E')}
    (h : HasStencilBlochVertexSymbolsAlong l c c' cz e e' ez G eE e₀ e₀' π' C R S) :
    HasBlochVertexSymbolsAlong l c c' cz e e' ez G (stencilBlochSymbol eE e₀ e₀' π' C R S 1)
      (stencilBlochSymbol eE e₀ e₀' π' C R S (-1))
      (fun p' ↦ stencilBlochSymbol eE e₀ e₀' π' C R S 0 p' 0)
      (stencilBlochSymbol₂ eE e₀ e₀' π' C R S) :=
  h.hasBlochVertexFibresAlong.toHasBlochVertexSymbolsAlong

end StencilSymbols

section Main

attribute [local instance] AddAction.prodSnd

variable {α : Type*} {l : Filter α} {K N N' : α → ℕ} [∀ a, NeZero (K a)] [∀ a, NeZero (N a)]
  {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype D] [DecidableEq D]
  [Fintype Dc] [Finite Dc'] [Fintype Dz] [Fintype J] [Fintype P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ W'] {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Site (N a))]

omit [∀ a, NeZero (K a)] in
/-- **Eventually along `l` the tori are larger than twice given integers**: if `K_a → ∞` and
`M_a = t K_a`, then eventually `2 |z_i| < M_a` for the finitely many integers `z_i`. -/
theorem eventually_forall_two_mul_abs_lt {ι : Type*} [Finite ι] {M : α → ℕ} [∀ a, NeZero (M a)]
    {t : ℕ} (hK : Tendsto K l atTop) (hM : ∀ a, t * K a = M a) (z : ι → ℤ) :
    ∀ᶠ a in l, ∀ i, 2 * |z i| < M a := by
  have hM' : Tendsto M l atTop := tendsto_atTop_mono (fun a ↦ by
    rw [← hM a]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun h ↦ NeZero.ne (M a) (by
      rw [← hM a, h, zero_mul]))) hK
  exact eventually_all.2 fun _ ↦
    (tendsto_natCast_atTop_atTop.comp hM').eventually_gt_atTop _

/-! ### The vertices of decimated bond-local stencils -/

section Decimated

/- The setting of the decimated bond-local stencils: on the tori `(ℤ/N₀_a)^4` of the fields,
`N₀_a = s K_a`, and `(ℤ/N_a)^4` of the bonds, `N_a = s_z K_a`, `K_a → ∞` along `l`, the charts
`c`, `c'`, `cz` of the coarse tori are affine over the fine charts, and the decimations `ι₀_a`,
`ι_a` map, eventually along `l`, the residue of `z ∈ ℤ⁴` to those of `L₀ z` and `L z`. -/
variable {N₀ : α → ℕ} [∀ a, NeZero (N₀ a)] [∀ a, AddAction (Site (N₀ a)) (Y a)]
  [∀ a, AddAction (Site (N' a)) (Y' a)] (hK : Tendsto K l atTop) {s sz s' L₀ L : ℕ}
  (hN₀ : ∀ a, s * K a = N₀ a) (hN : ∀ a, sz * K a = N a)
  {cf : ∀ a, AddAction.FundamentalChart (Site (N₀ a)) D (Y a)}
  {c'f : ∀ a, AddAction.FundamentalChart (Site (N' a)) D' (Y' a)}
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc' (Y' a)}
  {cz : ∀ a, AddAction.FundamentalChart (Site (K a)) Dz (Fin 4 × Site (N a))}
  {o : Dc → Fin 4 → ℤ} {π : Dc → D} {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → D'}
  {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
  (hc : ∀ a, (c a).IsAffineIntOver (cf a) s o π)
  (hc' : ∀ a, (c' a).IsAffineIntOver (c'f a) s' o' π')
  (hcz : ∀ a, (cz a).IsAffineIntOver
    ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)) sz oz πz)
  {ι₀ : ∀ a, Site (N' a) → Site (N₀ a)} {ι : ∀ a, Site (N' a) → Site (N a)}
  (hι₀ : ∀ᶠ a in l, ∀ z : Fin 4 → ℤ,
    ι₀ a (fun μ ↦ (z μ : ZMod (N' a))) = fun μ ↦ ((L₀ * z μ : ℤ) : ZMod (N₀ a)))
  (hι : ∀ᶠ a in l, ∀ z : Fin 4 → ℤ,
    ι a (fun μ ↦ (z μ : ZMod (N' a))) = fun μ ↦ ((L * z μ : ℤ) : ZMod (N a)))
  {v : P → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
  {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀}

include hK hN₀ hN hc hc' hcz hι₀ hι

omit [FiniteDimensional ℂ E'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] in
/-- **The fibres of the vertices of first order of a decimated bond-local stencil at the Bloch
waves** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): in the setting of
`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`, eventually along `l`, at every
label `q` (`0` included), at the Bloch waves of `εq`, and at every plane wave `q'` (on the lattice
`ℤq` included), the fibre of the vertex is `stencilBlochSymbol` at the momenta of `q'` and `q`:
the vertex is the decimated stencil of the vertices of the coefficients at the values of the
Bloch wave on the slots (`IsDecimatedBondLocalStencil.complexDerivMap_apply`), which are phases
times values on the cell on the large tori
(`FundamentalChart.IsAffineIntOver.slotValues_blochWave_planeWave_zsmul`,
`FundamentalChart.IsAffineIntOver.blochWave_planeWave_apply_add`). -/
theorem eventually_blochFibre_complexDerivMap_eq_stencilBlochSymbol
    (hC : ∀ r d' d, ContDiffAt ℝ 1 (C r d' d) 0)
    {G : ∀ a, Site (K a) → (Fin 4 × Site (N a) → E) →
      PiLp 2 (fun _ : Y a ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hG : ∀ᶠ a in l, ∀ q,
      IsDecimatedBondLocalStencil (cf a) (c'f a) (ι₀ a) (ι a) v κ w C (G a q))
    (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    ∀ᶠ a in l, ∀ (ε : ℤ) (q q' : Site (K a)) (u : Dz → E'),
      blochFibre (c a) (c' a) (planeWave q')
        (complexDerivMap (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
          (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (G a q)
          (blochWave (cz a) (planeWave (ε • q)) u)) =
        stencilBlochSymbol eE e₀ e₀' π' C (stencilReading s o π (fun b' μ ↦ L₀ * o' b' μ) v)
          (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w) ε (torusMomentum q')
          (torusMomentum q) u := by
  filter_upwards [eventually_forall_two_mul_abs_lt hK hN₀ fun x : Dc' × P × Dc × Fin 4 ↦
      L₀ * o' x.1 x.2.2.2 + v x.2.1 x.2.2.2 - o x.2.2.1 x.2.2.2,
    eventually_forall_two_mul_abs_lt hK hN fun x : Dc' × J × Dz × Fin 4 ↦
      L * o' x.1 x.2.2.2 + w x.2.1 x.2.2.2 - oz x.2.2.1 x.2.2.2, hG, hι₀, hι]
    with a h₀ h hGa hι₀a hιa ε q q' u
  refine LinearMap.ext fun X ↦ funext fun b' ↦ ?_
  rw [blochFibre_apply, blochRestrict_apply, (hc' a).equiv_zero,
    IsDecimatedBondLocalStencil.complexDerivMap_apply eE e₀ e₀' (hGa q) hC, hι₀a, hιa,
    (hcz a).slotValues_blochWave_planeWave_zsmul (hN a) (fun b' μ ↦ L * o' b' μ) κ w
      (fun b' j b μ ↦ h (b', j, b, μ)) ε q u b']
  simp only [stencilBlochSymbol, LinearMap.comp_apply, LinearMap.lcomp_apply,
    stencilContract, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [(hc a).blochWave_planeWave_apply_add (hN₀ a) (fun b' μ ↦ L₀ * o' b' μ) v
    (fun b' r b μ ↦ h₀ (b', r, b, μ))]

omit [FiniteDimensional ℂ E'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W'] in
/-- **The fibres of the vertices of second order of a decimated bond-local stencil at the Bloch
waves** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): in the setting of
`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`, eventually along `l`, at every
label `q` and every plane wave `q'`, the fibre of the vertex of second order at the Bloch waves of
`-q` and `q` is `stencilBlochSymbol₂` at the momenta of `q'` and `q`
(`IsDecimatedBondLocalStencil.complexDeriv₂Map_apply`). -/
theorem eventually_blochFibre_complexDeriv₂Map_eq_stencilBlochSymbol₂
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0)
    {G : ∀ a, Site (K a) → (Fin 4 × Site (N a) → E) →
      PiLp 2 (fun _ : Y a ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hG : ∀ᶠ a in l, ∀ q,
      IsDecimatedBondLocalStencil (cf a) (c'f a) (ι₀ a) (ι a) v κ w C (G a q))
    (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    ∀ᶠ a in l, ∀ (q q' : Site (K a)) (u u' : Dz → E'),
      blochFibre (c a) (c' a) (planeWave q')
        (complexDeriv₂Map (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
          (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (G a q)
          (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')) =
        stencilBlochSymbol₂ eE e₀ e₀' π' C (stencilReading s o π (fun b' μ ↦ L₀ * o' b' μ) v)
          (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w) (torusMomentum q')
          (torusMomentum q) u u' := by
  filter_upwards [eventually_forall_two_mul_abs_lt hK hN₀ fun x : Dc' × P × Dc × Fin 4 ↦
      L₀ * o' x.1 x.2.2.2 + v x.2.1 x.2.2.2 - o x.2.2.1 x.2.2.2,
    eventually_forall_two_mul_abs_lt hK hN fun x : Dc' × J × Dz × Fin 4 ↦
      L * o' x.1 x.2.2.2 + w x.2.1 x.2.2.2 - oz x.2.2.1 x.2.2.2, hG, hι₀, hι]
    with a h₀ h hGa hι₀a hιa q q' u u'
  refine LinearMap.ext fun X ↦ funext fun b' ↦ ?_
  have hz : ∀ b' j b μ, 2 * |L * o' b' μ + w j μ - oz b μ| < N a :=
    fun b' j b μ ↦ h (b', j, b, μ)
  rw [blochFibre_apply, blochRestrict_apply, (hc' a).equiv_zero,
    IsDecimatedBondLocalStencil.complexDeriv₂Map_apply eE e₀ e₀' (hGa q) hC, hι₀a, hιa,
    (hcz a).slotValues_blochWave_planeWave_neg (hN a) (fun b' μ ↦ L * o' b' μ) κ w hz,
    (hcz a).slotValues_blochWave_planeWave (hN a) (fun b' μ ↦ L * o' b' μ) κ w hz]
  simp only [stencilBlochSymbol₂, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.lcomp_apply, LinearMap.comp_apply, stencilContract₂, LinearMap.mk₂_apply,
    LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.coe_proj, Function.eval]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [(hc a).blochWave_planeWave_apply_add (hN₀ a) (fun b' μ ↦ L₀ * o' b' μ) v
    (fun b' r b μ ↦ h₀ (b', r, b, μ))]

/-- **The vertices of a decimated bond-local stencil at the Bloch waves of a coarser lattice have
fibre symbols** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): in the setting of
`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`, the fibres of the vertices of
`G` at the Bloch waves are, at every pair of labels (`q = 0` and `q' ∈ ℤq` included), the values of
the symbols `stencilBlochSymbol` and `stencilBlochSymbol₂` of the stencil, continuous everywhere
(`HasBlochVertexFibresAlong`): the vertices are the decimated stencils of the vertices of the
coefficients at the values of the Bloch waves on the slots, at every label and every plane wave
(`eventually_blochFibre_complexDerivMap_eq_stencilBlochSymbol`,
`eventually_blochFibre_complexDeriv₂Map_eq_stencilBlochSymbol₂`). -/
theorem hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0)
    {G : ∀ a, Site (K a) → (Fin 4 × Site (N a) → E) →
      PiLp 2 (fun _ : Y a ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hG : ∀ᶠ a in l, ∀ q,
      IsDecimatedBondLocalStencil (cf a) (c'f a) (ι₀ a) (ι a) v κ w C (G a q))
    (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    HasBlochVertexFibresAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE) G
      (stencilBlochSymbol eE e₀ e₀' π' C (stencilReading s o π (fun b' μ ↦ L₀ * o' b' μ) v)
        (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w) 1)
      (stencilBlochSymbol eE e₀ e₀' π' C (stencilReading s o π (fun b' μ ↦ L₀ * o' b' μ) v)
        (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w) (-1))
      (fun p' ↦ stencilBlochSymbol eE e₀ e₀' π' C
        (stencilReading s o π (fun b' μ ↦ L₀ * o' b' μ) v)
        (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w) 0 p' 0)
      (stencilBlochSymbol₂ eE e₀ e₀' π' C (stencilReading s o π (fun b' μ ↦ L₀ * o' b' μ) v)
        (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w)) := by
  set R := stencilReading (V' := V') s o π (fun b' μ ↦ L₀ * o' b' μ) v
  set S := stencilSlots (E' := E') sz oz πz (fun b' μ ↦ L * o' b' μ) κ w
  have hR : Continuous R := continuous_stencilReading s o π _ v
  have hS : Continuous S := continuous_stencilSlots sz _ oz πz κ w
  have h₁ := eventually_blochFibre_complexDerivMap_eq_stencilBlochSymbol hK hN₀ hN hc hc' hcz hι₀ hι
    (fun r d' d ↦ (hC r d' d).of_le (by norm_num)) hG eE e₀ e₀'
  have h₂ := eventually_blochFibre_complexDeriv₂Map_eq_stencilBlochSymbol₂ hK hN₀ hN hc hc' hcz hι₀
    hι hC hG eE e₀ e₀'
  -- the vertices of first order
  have first (ε : ℤ) (u : Dz → E') : IsTorusFibreSymbolAlong l K
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
        (complexDerivMap (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
          (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (G a q)
          (blochWave (cz a) (planeWave (ε • q)) u)))
      fun p' p ↦ stencilBlochSymbol eE e₀ e₀' π' C R S ε p' p u :=
    { periodic_left := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol, R, stencilReading_add_of_mem_cubicLattice _ _ _ _ _ _ hℓ]
      periodic_right := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol, S, smul_add,
          stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ _ (zsmul_mem hℓ ε)]
      continuousOn := (continuous_stencilBlochSymbol_apply eE e₀ e₀' π' C hR hS ε u).continuousOn
      eventually_apply_torusMomentum := by
        filter_upwards [h₁] with a ha q q' _
        exact (ha ε q q' u).symm }
  -- the vertices of second order
  have second (u u' : Dz → E') : IsTorusFibreSymbolAlong l K
      (fun a q' q ↦ blochFibre (c a) (c' a) (planeWave q')
        (complexDeriv₂Map (RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE)
          (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (RealForm.piLp (fun _ : Y' a ↦ e₀') 2) (G a q)
          (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u')))
      fun p' p ↦ stencilBlochSymbol₂ eE e₀ e₀' π' C R S p' p u u' :=
    { periodic_left := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol₂, R, stencilReading_add_of_mem_cubicLattice _ _ _ _ _ _ hℓ]
      periodic_right := fun ℓ hℓ p' p ↦ by
        simp only [stencilBlochSymbol₂, S, neg_add,
          stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ _ (neg_mem hℓ),
          stencilSlots_add_of_mem_cubicLattice _ _ _ _ _ _ _ hℓ]
      continuousOn := (continuous_stencilBlochSymbol₂_apply eE e₀ e₀' π' C hR hS u
        u').continuousOn
      eventually_apply_torusMomentum := by
        filter_upwards [h₂] with a ha q q' _
        exact (ha q q' u u').symm }
  exact
    { vertex := fun u ↦ (first 1 u).congr (fun a q' q ↦ by rw [one_smul]) fun _ _ ↦ rfl
      vertex' := fun u ↦ (first (-1) u).congr (fun a q' q ↦ by rw [neg_one_zsmul]) fun _ _ ↦ rfl
      vertex₀ := fun u ↦ (first 0 u).congr (fun a q' q ↦ by rw [zero_smul])
        fun p' p ↦ by simp only [stencilBlochSymbol, zero_smul]
      vertex₂ := second }

/-- **The vertices of a decimated bond-local stencil at the Bloch waves of a coarser lattice have
symbols** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): on the tori
`(ℤ/N₀_a)^4` of the fields, `N₀_a = s K_a`, and `(ℤ/N_a)^4` of the bonds, `N_a = s_z K_a`,
`K_a → ∞` along `l`, let the families `G_a(q)` of operators of a field `z` on the bonds be,
eventually along `l`, decimated bond-local stencils in `z` with fixed shifts, slots and
coefficients (`IsDecimatedBondLocalStencil`) in the fine charts `cf` of the source and `c'f` of
the target, the target torus `(ℤ/N'_a)^4` read on that of the fields and on that of the bonds
through decimations `ι₀_a`, `ι_a` which map the residue of `z ∈ ℤ⁴` to those of `L₀ z` and `L z`;
and let the charts `c`, `c'`, `cz` of the translations of the coarse tori on the fields and on the
bonds be affine over the fine charts (`FundamentalChart.IsAffineIntOver`).  Then, eventually
along `l`, the vertices of `G` at the Bloch waves have the symbols `stencilBlochSymbol` and
`stencilBlochSymbol₂` of the stencil, with the fields read at the decimated offsets `L₀ o'` of
the target cell (`stencilReading`) and the bonds at the decimated offsets `L o'`
(`stencilSlots`), continuous trigonometric polynomials, the same on all the large tori
(`HasBlochVertexFibresAlong`): the vertices are the decimated stencils of the vertices of the
coefficients at the values of the Bloch waves on the slots, at every label and every plane wave
(`eventually_blochFibre_complexDerivMap_eq_stencilBlochSymbol`,
`eventually_blochFibre_complexDeriv₂Map_eq_stencilBlochSymbol₂`), with no singular point
(`hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil`).  Only the base cell of the target is
read, so its scale `s'` is free. -/
theorem hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0)
    {G : ∀ a, Site (K a) → (Fin 4 × Site (N a) → E) →
      PiLp 2 (fun _ : Y a ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hG : ∀ᶠ a in l, ∀ q,
      IsDecimatedBondLocalStencil (cf a) (c'f a) (ι₀ a) (ι a) v κ w C (G a q))
    (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    HasStencilBlochVertexSymbolsAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE) G eE e₀ e₀' π' C
      (stencilReading s o π (fun b' μ ↦ L₀ * o' b' μ) v)
      (stencilSlots sz oz πz (fun b' μ ↦ L * o' b' μ) κ w) :=
  hasBlochVertexFibresAlong_of_isDecimatedBondLocalStencil hK hN₀ hN hc hc' hcz hι₀ hι hC hG eE e₀
    e₀'

end Decimated

/-- **The vertices of a bond-local stencil at the Bloch waves of a coarser lattice have
symbols** (Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): the case without
decimation of `hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil` (`ι₀ = ι = id`,
`L₀ = L = 1`): eventually along `l` bond-local stencils, the families `G_a(q)` have at the Bloch
waves vertices with the symbols `stencilBlochSymbol` (at the Bloch waves of `q`, `-q` and `0`) and
`stencilBlochSymbol₂` of the readings `stencilReading` and `stencilSlots`, continuous
trigonometric polynomials, the same on all the large tori (`HasBlochVertexFibresAlong`). -/
theorem hasStencilBlochVertexSymbolsAlong_of_isBondLocalStencil [∀ a, AddAction (Site (N a)) (Y a)]
    [∀ a, AddAction (Site (N a)) (Y' a)] (hK : Tendsto K l atTop) {s : ℕ}
    (hN : ∀ a, s * K a = N a) {cf : ∀ a, AddAction.FundamentalChart (Site (N a)) D (Y a)}
    {c'f : ∀ a, AddAction.FundamentalChart (Site (N a)) D' (Y' a)}
    {c : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc (Y a)}
    {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) Dc' (Y' a)}
    {cz : ∀ a, AddAction.FundamentalChart (Site (K a)) Dz (Fin 4 × Site (N a))}
    {o : Dc → Fin 4 → ℤ} {π : Dc → D} {o' : Dc' → Fin 4 → ℤ} {π' : Dc' → D'}
    {oz : Dz → Fin 4 → ℤ} {πz : Dz → Fin 4 × Unit}
    (hc : ∀ a, (c a).IsAffineIntOver (cf a) s o π)
    (hc' : ∀ a, (c' a).IsAffineIntOver (c'f a) s o' π')
    (hcz : ∀ a, (cz a).IsAffineIntOver
      ((AddAction.FundamentalChart.self (Site (N a))).prodSnd (Fin 4)) s oz πz)
    {v : P → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
    {C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀} (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0)
    {G : ∀ a, Site (K a) → (Fin 4 × Site (N a) → E) →
      PiLp 2 (fun _ : Y a ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' a ↦ W₀)}
    (hG : ∀ᶠ a in l, ∀ q, IsBondLocalStencil (cf a) (c'f a) v κ w C (G a q))
    (eE : RealForm E E')
    (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    HasStencilBlochVertexSymbolsAlong l c c' cz (fun a ↦ RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (fun a ↦ RealForm.piLp (fun _ : Y' a ↦ e₀') 2)
      (fun a ↦ RealForm.pi fun _ : Fin 4 × Site (N a) ↦ eE) G eE e₀ e₀' π' C
      (stencilReading s o π o' v) (stencilSlots s oz πz o' κ w) := by
  have h := hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil (L₀ := 1) (L := 1) hK
    hN hN hc hc' hcz (ι₀ := fun _ ↦ id) (ι := fun _ ↦ id)
    (.of_forall fun _ _ ↦ by simp) (.of_forall fun _ _ ↦ by simp)
    hC hG eE e₀ e₀'
  rwa [show (fun b' μ ↦ ((1 : ℕ) : ℤ) * o' b' μ) = o' by simp] at h

end Main

end CoreLean.WilsonLoop
