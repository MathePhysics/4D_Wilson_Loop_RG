module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeContDiff
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.VertexSymbolsZeroMomentum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MemSubmodule
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PiApply

/-!
# Bond-local stencils at constant fields

Supplement `S-prop:bare-polarisation`, Step 2 ("the identity `𝐇 D = 𝒩_U(J)`") and
`S-eq:vertex-symbols`.  At a constant field `b(μ, x) = β_μ` a bond-local stencil
(`IsBondLocalStencil`) has the coefficients `C_{r d' d}(β ∘ κ)`, which do not depend on the site:
it commutes with the translations and maps the Bloch waves of a character of momentum `p'` to
Bloch waves, through its **symbol at the constant field**
`σ(β)(p') = Σ_r e^{ip'·v_r} C̃_r(β ∘ κ)` (`bondStencilSymbolAt`,
`IsBondLocalStencil.extendHom_apply_blochWave_const`).  The vertices of the family at the plane
waves of momentum `p = 0` are the derivatives of `β ↦ σ(β)(p')` at `β = 0`
(`bondStencilVertexSymbol_zero_right`, `bondStencilVertexSymbol₂_zero_right`).

Hence an identity `A(b) B(b) = 0` between two families of bond-local stencils, at the constant
fields of a subspace `L` and on every torus, gives identities between their vertex symbols at
`p = 0`:

* on every torus the symbols compose to `0` at the momenta of its plane waves, which are dense,
  so `σ_A(β)(p') σ_B(β)(p') = 0` for every `p'`
  (`bondStencilSymbolAt_comp_eq_zero_of_forall_torus`);
* this composite is the symbol of the products of the coefficients (`realStencilSymbol_comp`), a
  smooth function of `β` with values in the kernel of the linear map `realStencilSymbolₗ`, closed
  as a subspace of a finite-dimensional space; so its derivatives along `L` lie in the kernel too
  (`fderiv_apply_mem_of_forall_add_smul_mem`), and these are the Leibniz rules of the vertices:
  `A₁(p', 0) B₀(p') + A₀(p') B₁(p', 0) = 0` and the rule of second order
  (`bondStencilVertexSymbol_comp_add_comp_eq_zero`,
  `bondStencilVertexSymbol₂_comp_add_comp_eq_zero`).

This is how the gauge covariance `𝐇(U) D_U = 𝒩_U(J(U))` (`hessianDefect_current`) at the flat
constant configurations, where `J(U) = 0`, gives the symbols of `𝐇 D` at zero external momentum.

## Main definitions

* `realStencilSymbol e₀ e₀' v Γ p'`: the symbol `Σ_r e^{ip'·v_r} Γ̃_r` of a stencil with real
  coefficients `Γ`, complexified through the real forms; `realStencilSymbolₗ` as a real linear
  map of the coefficients.
* `bondStencilSymbolAt e₀ e₀' v κ C β p'`: the symbol of a bond-local stencil at the constant
  field `β`.

## Main statements

* `realStencilSymbol_comp`: the symbols of stencils compose as the stencils.
* `realStencilSymbol_fderiv_comp_add_comp_fderiv_eq_zero`,
  `realStencilSymbol_fderiv_fderiv_comp_add_eq_zero`: the Leibniz rules of composites of symbols
  which vanish along a subspace.
* `WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div`: continuous symbols which agree at the
  momenta `2πm/K` of the plane waves of all the tori agree.
* `bondStencilVertexSymbol_zero_right`, `bondStencilVertexSymbol₂_zero_right`: the vertex symbols
  at `p = 0` are the derivatives of the symbols at the constant fields.
* `bondStencilVertexSymbol_comp_add_comp_eq_zero`,
  `bondStencilVertexSymbol₂_comp_add_comp_eq_zero`: the Leibniz rules of the vertices of `A B` at
  `p = 0` vanish along a subspace on which the symbols of `A B` vanish.
* `VertexSymbols.vanishesAtZeroMomentum_comp_of_bondStencil`: the same for vertex symbols given at
  `p = 0` by those of the stencils, in the calculus of `VertexSymbols`.
* `IsBondLocalStencil.extendHom_apply_blochWave_const`: at a constant field a bond-local stencil
  maps the Bloch waves of a character to Bloch waves, through its symbol at the field.
* `bondStencilSymbolAt_comp_eq_zero_of_forall_torus`: `A(β) B(β) = 0` on every torus gives
  `σ_A(β)(p') σ_B(β)(p') = 0`.
* `bondStencilSymbolAt_eq_of_hasFibreSymbol`: the symbol at a constant field is the fibre symbol
  of the stencils at that field.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols`, `S-sec:symbols`
  ("Symbols").
-/

@[expose] public section

open AddAction Filter Function Representation
open scoped Topology Real ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

variable {D D' D'' J P Q E V₀ W₀ U₀ V' W' U' : Type*} [Fintype D] [Fintype P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']
  (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') (e₀'' : RealForm U₀ U')

/-! ### The symbols of stencils with real coefficients -/

section RealStencil

variable (v : P → Fin 4 → ℤ)

/-- **The symbol of a stencil with real coefficients** `Γ_{r d' d} : V₀ → W₀` and integer shifts
`v_r`: `p' ↦ Σ_r e^{ip'·v_r} Γ̃_r`, the cell operator with the kernel of the complex extensions
`Γ̃_{r d' d}` (`RealForm.extendHom`).  It is the symbol of a bond-local stencil at a constant field
(`bondStencilSymbolAt`), and that of its vertices at `p = 0`
(`bondStencilVertexSymbol_zero_right`). -/
def realStencilSymbol (Γ : P → D' → D → V₀ →L[ℝ] W₀) (p' : EuclideanSpace ℝ (Fin 4)) :
    (D → V') →ₗ[ℂ] (D' → W') :=
  ∑ r, Complex.exp (Complex.I * ∑ i, (p' i * v r i : ℝ)) • cellOperator fun d' d ↦
    e₀.extendHom e₀' (Γ r d' d : V₀ →ₗ[ℝ] W₀)

theorem realStencilSymbol_apply (Γ : P → D' → D → V₀ →L[ℝ] W₀) (p' : EuclideanSpace ℝ (Fin 4))
    (u : D → V') (d' : D') :
    realStencilSymbol e₀ e₀' v Γ p' u d' = ∑ r, Complex.exp (Complex.I * ∑ i, (p' i * v r i : ℝ)) •
      ∑ d, e₀.extendHom e₀' (Γ r d' d : V₀ →ₗ[ℝ] W₀) (u d) := by
  simp [realStencilSymbol, Finset.sum_apply]

/-- `realStencilSymbol` at the momentum `p'`, as a real linear map of the coefficients. -/
def realStencilSymbolₗ (p' : EuclideanSpace ℝ (Fin 4)) :
    (P → D' → D → V₀ →L[ℝ] W₀) →ₗ[ℝ] (D → V') →ₗ[ℂ] (D' → W') where
  toFun Γ := realStencilSymbol e₀ e₀' v Γ p'
  map_add' Γ Γ' := LinearMap.ext fun u ↦ funext fun d' ↦ by
    simp only [realStencilSymbol_apply, Pi.add_apply, ContinuousLinearMap.toLinearMap_add,
      map_add, LinearMap.add_apply, Finset.sum_add_distrib, smul_add]
  map_smul' c Γ := LinearMap.ext fun u ↦ funext fun d' ↦ by
    simp only [realStencilSymbol_apply, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul,
      map_smul, LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ smul_comm _ _ _

@[simp]
theorem realStencilSymbolₗ_apply (p' : EuclideanSpace ℝ (Fin 4)) (Γ : P → D' → D → V₀ →L[ℝ] W₀) :
    realStencilSymbolₗ e₀ e₀' v p' Γ = realStencilSymbol e₀ e₀' v Γ p' :=
  rfl

/-- **The symbol of a stencil with real coefficients is smooth**, a trigonometric polynomial. -/
theorem weaklyContDiff_realStencilSymbol {n : WithTop ℕ∞} (Γ : P → D' → D → V₀ →L[ℝ] W₀) :
    WeaklyContDiff ℂ n (realStencilSymbol e₀ e₀' v Γ) := by
  unfold realStencilSymbol
  exact WeaklyContDiff.sum fun r _ ↦ ContDiff.weaklyContDiff_smul_const (by fun_prop) _

/-- **The symbols of stencils compose as the stencils**: the composite of the symbols of `F` with
the shifts `v^A` and of `G` with the shifts `v^B` is the symbol of the stencil with the shifts
`v^A_r + v^B_{r'}` and the coefficients `F_{r d'' d'} G_{r' d' d}`, indexed by `(r, r', d')`. -/
theorem realStencilSymbol_comp [Fintype D'] [Fintype Q] (vA : Q → Fin 4 → ℤ)
    (F : Q → D'' → D' → W₀ →L[ℝ] U₀) (G : P → D' → D → V₀ →L[ℝ] W₀)
    (p' : EuclideanSpace ℝ (Fin 4)) :
    realStencilSymbol e₀' e₀'' vA F p' ∘ₗ realStencilSymbol e₀ e₀' v G p' =
      realStencilSymbol e₀ e₀'' (fun k : Q × P × D' ↦ vA k.1 + v k.2.1)
        (fun k d'' d ↦ (F k.1 d'' k.2.2).comp (G k.2.1 k.2.2 d)) p' := by
  refine LinearMap.ext fun u ↦ funext fun d'' ↦ ?_
  simp only [LinearMap.comp_apply, realStencilSymbol_apply, map_sum, map_smul,
    Fintype.sum_prod_type, Finset.smul_sum, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib, Complex.ofReal_add, Complex.exp_add, mul_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun d' _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ContinuousLinearMap.toLinearMap_comp, RealForm.extendHom_comp e₀ e₀' e₀'',
    LinearMap.comp_apply]

end RealStencil

/-! ### Leibniz rules of composites of symbols which vanish along a subspace -/

section Leibniz

variable {F ι₁ ι₂ ι₃ M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι₁] [Fintype ι₂]
  [Fintype ι₃] [NormedAddCommGroup M] [NormedSpace ℝ M]

omit [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] in
private theorem fderiv_apply₃ [Finite ι₁] [Finite ι₂] [Finite ι₃] {Φ : F → ι₁ → ι₂ → ι₃ → M}
    {x : F} (hΦ : DifferentiableAt ℝ Φ x) (u : F) (a : ι₁) (b : ι₂) (c : ι₃) :
    fderiv ℝ Φ x u a b c = fderiv ℝ (fun y ↦ Φ y a b c) x u := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  have := Fintype.ofFinite ι₃
  have ha := differentiableAt_pi.1 hΦ a
  have hb := differentiableAt_pi.1 ha b
  rw [fderiv_apply_apply hΦ, fderiv_apply_apply ha, fderiv_apply_apply hb]

private theorem fderiv_fderiv_apply₃ {Φ : F → ι₁ → ι₂ → ι₃ → M} {x : F}
    (hΦ : ContDiffAt ℝ 2 Φ x) (u v : F) (a : ι₁) (b : ι₂) (c : ι₃) :
    fderiv ℝ (fderiv ℝ Φ) x u v a b c = fderiv ℝ (fderiv ℝ fun y ↦ Φ y a b c) x u v := by
  have ha := contDiffAt_pi.1 hΦ a
  have hb := contDiffAt_pi.1 ha b
  rw [fderiv_fderiv_apply_apply hΦ, fderiv_fderiv_apply_apply ha, fderiv_fderiv_apply_apply hb]

variable [Fintype D'] [Finite D''] [Fintype Q] [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ U₀]
  (v : P → Fin 4 → ℤ) (vA : Q → Fin 4 → ℤ) {ΓA : F → Q → D'' → D' → W₀ →L[ℝ] U₀}
  {Γ : F → P → D' → D → V₀ →L[ℝ] W₀} {L : Submodule ℝ F} {p' : EuclideanSpace ℝ (Fin 4)}

/-- The composite coefficients `(k, d'', d) ↦ ΓA_{k₁ d'' k₃} ∘ Γ_{k₂ k₃ d}` of
`realStencilSymbol_comp`, at `y`. -/
private abbrev compCoeff (ΓA : F → Q → D'' → D' → W₀ →L[ℝ] U₀)
    (Γ : F → P → D' → D → V₀ →L[ℝ] W₀) (y : F) : Q × P × D' → D'' → D → V₀ →L[ℝ] U₀ :=
  fun k d'' d ↦ (ΓA y k.1 d'' k.2.2).comp (Γ y k.2.1 k.2.2 d)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite D''] [FiniteDimensional ℝ V₀]
  [FiniteDimensional ℝ U₀] in
private theorem realStencilSymbol_comp_eq_realStencilSymbolₗ (y : F) :
    realStencilSymbol e₀' e₀'' vA (ΓA y) p' ∘ₗ realStencilSymbol e₀ e₀' v (Γ y) p' =
      realStencilSymbolₗ e₀ e₀'' (fun k : Q × P × D' ↦ vA k.1 + v k.2.1) p'
        (compCoeff ΓA Γ y) :=
  realStencilSymbol_comp e₀ e₀' e₀'' v vA _ _ p'

omit [Finite D''] [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ U₀] in
/-- Along the subspace on which the symbols compose to `0`, the composite coefficients lie in the
kernel of `realStencilSymbolₗ`, a closed subspace. -/
private theorem compCoeff_mem_ker
    (hW : ∀ y ∈ L,
      realStencilSymbol e₀' e₀'' vA (ΓA y) p' ∘ₗ realStencilSymbol e₀ e₀' v (Γ y) p' = 0)
    {y : F} (hy : y ∈ L) :
    compCoeff ΓA Γ y ∈
      LinearMap.ker (realStencilSymbolₗ e₀ e₀'' (fun k : Q × P × D' ↦ vA k.1 + v k.2.1) p') := by
  rw [LinearMap.mem_ker, ← realStencilSymbol_comp_eq_realStencilSymbolₗ e₀ e₀' e₀'']
  exact hW y hy

/-- **The Leibniz rule of first order of composites of symbols which vanish along a subspace**:
if the symbols of the coefficients `ΓA(y)` and `Γ(y)` compose to `0` at `p'` for every `y` in a
subspace `L`, then so does the derivative of the composite along `L`:
`σ(DΓA(0)[u]) σ(Γ(0)) + σ(ΓA(0)) σ(DΓ(0)[u]) = 0` for `u ∈ L`.  The composite is the symbol of
the composite coefficients (`realStencilSymbol_comp`), which lie in the closed kernel of
`realStencilSymbolₗ` along `L`, and so does their derivative along `L`
(`fderiv_apply_mem_of_forall_add_smul_mem`). -/
theorem realStencilSymbol_fderiv_comp_add_comp_fderiv_eq_zero (hΓA : DifferentiableAt ℝ ΓA 0)
    (hΓ : DifferentiableAt ℝ Γ 0)
    (hW : ∀ y ∈ L,
      realStencilSymbol e₀' e₀'' vA (ΓA y) p' ∘ₗ realStencilSymbol e₀ e₀' v (Γ y) p' = 0)
    {u : F} (hu : u ∈ L) :
    realStencilSymbol e₀' e₀'' vA (fderiv ℝ ΓA 0 u) p' ∘ₗ realStencilSymbol e₀ e₀' v (Γ 0) p' +
      realStencilSymbol e₀' e₀'' vA (ΓA 0) p' ∘ₗ realStencilSymbol e₀ e₀' v (fderiv ℝ Γ 0 u) p' =
      0 := by
  have := Fintype.ofFinite D''
  have hmem := fderiv_apply_mem_of_forall_add_smul_mem (x := 0) (u := u)
    (Submodule.isClosed_of_finiteDimensional _)
    fun t ↦ compCoeff_mem_ker e₀ e₀' e₀'' v vA hW (by simpa using L.smul_mem t hu)
  have hA (a : Q) (b : D'') (c : D') : HasFDerivAt (fun y ↦ ΓA y a b c)
      (fderiv ℝ (fun y ↦ ΓA y a b c) 0) 0 :=
    (differentiableAt_pi.1 (differentiableAt_pi.1 (differentiableAt_pi.1 hΓA a) b) c).hasFDerivAt
  have hB (a : P) (b : D') (c : D) : HasFDerivAt (fun y ↦ Γ y a b c)
      (fderiv ℝ (fun y ↦ Γ y a b c) 0) 0 :=
    (differentiableAt_pi.1 (differentiableAt_pi.1 (differentiableAt_pi.1 hΓ a) b) c).hasFDerivAt
  have hΦ : DifferentiableAt ℝ (compCoeff ΓA Γ) 0 :=
    differentiableAt_pi.2 fun k ↦ differentiableAt_pi.2 fun b ↦ differentiableAt_pi.2 fun c ↦
      ((hA k.1 b k.2.2).clm_comp (hB k.2.1 k.2.2 c)).differentiableAt
  have hD : fderiv ℝ (compCoeff ΓA Γ) 0 u =
      (fun k d'' d ↦ (fderiv ℝ ΓA 0 u k.1 d'' k.2.2).comp (Γ 0 k.2.1 k.2.2 d)) +
        fun k d'' d ↦ (ΓA 0 k.1 d'' k.2.2).comp (fderiv ℝ Γ 0 u k.2.1 k.2.2 d) := by
    funext k b c
    rw [fderiv_apply₃ hΦ, ((hA k.1 b k.2.2).clm_comp (hB k.2.1 k.2.2 c)).fderiv]
    simp only [Pi.add_apply, fderiv_apply₃ hΓA, fderiv_apply₃ hΓ]
    simp [add_comm]
  rw [LinearMap.mem_ker, hD, map_add] at hmem
  rw [realStencilSymbol_comp, realStencilSymbol_comp]
  exact hmem

omit [Finite D''] in
/-- **The Leibniz rule of second order of composites of symbols which vanish along a subspace**:
if the symbols of the coefficients `ΓA(y)` and `Γ(y)`, of class `C²` at `0`, compose to `0` at `p'`
for every `y` in a subspace `L`, then for `u, v ∈ L`
`σ(D²ΓA[u, v]) σ(Γ) + σ(DΓA[u]) σ(DΓ[v]) + σ(DΓA[v]) σ(DΓ[u]) + σ(ΓA) σ(D²Γ[u, v]) = 0` at `0`:
the second derivative of the composite coefficients along `L` lies in the closed kernel of
`realStencilSymbolₗ` (`fderiv_fderiv_apply_mem_of_forall_add_smul_add_smul_mem`). -/
theorem realStencilSymbol_fderiv_fderiv_comp_add_eq_zero [Fintype D''] (hΓA : ContDiffAt ℝ 2 ΓA 0)
    (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hW : ∀ y ∈ L,
      realStencilSymbol e₀' e₀'' vA (ΓA y) p' ∘ₗ realStencilSymbol e₀ e₀' v (Γ y) p' = 0)
    {u w : F} (hu : u ∈ L) (hw : w ∈ L) :
    realStencilSymbol e₀' e₀'' vA (fderiv ℝ (fderiv ℝ ΓA) 0 u w) p' ∘ₗ
        realStencilSymbol e₀ e₀' v (Γ 0) p' +
      realStencilSymbol e₀' e₀'' vA (fderiv ℝ ΓA 0 u) p' ∘ₗ
        realStencilSymbol e₀ e₀' v (fderiv ℝ Γ 0 w) p' +
      realStencilSymbol e₀' e₀'' vA (fderiv ℝ ΓA 0 w) p' ∘ₗ
        realStencilSymbol e₀ e₀' v (fderiv ℝ Γ 0 u) p' +
      realStencilSymbol e₀' e₀'' vA (ΓA 0) p' ∘ₗ
        realStencilSymbol e₀ e₀' v (fderiv ℝ (fderiv ℝ Γ) 0 u w) p' = 0 := by
  have hmem := fderiv_fderiv_apply_mem_of_forall_add_smul_add_smul_mem (x := 0) (u := u) (v := w)
    (Submodule.isClosed_of_finiteDimensional _) fun t s ↦ compCoeff_mem_ker e₀ e₀' e₀'' v vA hW
      (by simpa using L.add_mem (L.smul_mem t hu) (L.smul_mem s hw))
  have hA (a : Q) (b : D'') (c : D') : ContDiffAt ℝ 2 (fun y ↦ ΓA y a b c) 0 :=
    contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 hΓA a) b) c
  have hB (a : P) (b : D') (c : D) : ContDiffAt ℝ 2 (fun y ↦ Γ y a b c) 0 :=
    contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 hΓ a) b) c
  have hΦ : ContDiffAt ℝ 2 (compCoeff ΓA Γ) 0 :=
    contDiffAt_pi.2 fun k ↦ contDiffAt_pi.2 fun b ↦ contDiffAt_pi.2 fun c ↦
      (hA k.1 b k.2.2).clm_comp (hB k.2.1 k.2.2 c)
  have hD : fderiv ℝ (fderiv ℝ (compCoeff ΓA Γ)) 0 u w =
      (fun k d'' d ↦ (fderiv ℝ (fderiv ℝ ΓA) 0 u w k.1 d'' k.2.2).comp (Γ 0 k.2.1 k.2.2 d)) +
        (fun k d'' d ↦ (fderiv ℝ ΓA 0 u k.1 d'' k.2.2).comp (fderiv ℝ Γ 0 w k.2.1 k.2.2 d)) +
        (fun k d'' d ↦ (fderiv ℝ ΓA 0 w k.1 d'' k.2.2).comp (fderiv ℝ Γ 0 u k.2.1 k.2.2 d)) +
        fun k d'' d ↦ (ΓA 0 k.1 d'' k.2.2).comp (fderiv ℝ (fderiv ℝ Γ) 0 u w k.2.1 k.2.2 d) := by
    funext k b c
    rw [fderiv_fderiv_apply₃ hΦ, fderiv_fderiv_clm_comp_apply (hA k.1 b k.2.2) (hB k.2.1 k.2.2 c)]
    simp only [Pi.add_apply, fderiv_fderiv_apply₃ hΓA, fderiv_fderiv_apply₃ hΓ,
      fderiv_apply₃ (hΓA.differentiableAt (by norm_num)),
      fderiv_apply₃ (hΓ.differentiableAt (by norm_num))]
  rw [LinearMap.mem_ker, hD, map_add, map_add, map_add] at hmem
  simp only [realStencilSymbol_comp]
  exact hmem

end Leibniz

/-! ### Symbols which agree at the momenta of the tori -/

/-- **Continuous symbols are determined by their values at the momenta of the tori**: if `f` and
`g` are continuous for every linear form (`WeaklyContDiff ℂ 0`) and agree at the momenta `2πm/K`,
`m ∈ ℤ^ι`, of the characters of all the tori `(ℤ/K)^ι`, they agree: the linear forms separate the
points, and continuous functions agreeing on the lattices `(2π/K) ℤ^ι` are equal
(`eq_of_eventually_eqOn_torusMomenta`). -/
theorem WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div {ι M : Type*} [Fintype ι] [AddCommGroup M]
    [Module ℂ M] {f g : EuclideanSpace ℝ ι → M} (hf : WeaklyContDiff ℂ 0 f)
    (hg : WeaklyContDiff ℂ 0 g)
    (h : ∀ (K : ℕ+) (m : ι → ℤ), f (WithLp.toLp 2 fun i ↦ 2 * π * m i / K) =
      g (WithLp.toLp 2 fun i ↦ 2 * π * m i / K)) : f = g := by
  funext p
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  refine congrFun (eq_of_eventually_eqOn_torusMomenta (K := fun K : ℕ+ ↦ (K : ℕ))
    tendsto_PNat_val_atTop_atTop (hf φ).continuous (hg φ).continuous
    (.of_forall fun K x hx ↦ ?_)) p
  choose m hm using EuclideanSpace.mem_cubicLattice.1 hx
  have hx : x = WithLp.toLp 2 fun i ↦ 2 * π * m i / K := by
    ext i
    rw [← hm i]
    ring
  rw [hx, h]

/-- **The plane wave of an integer vector of momenta**: on the torus `(ℤ/K)^4` the plane wave of
the label of `m ∈ ℤ⁴` is `u ↦ e^{ip·u}` on the integer vectors, at the momentum `p = 2πm/K` itself
and not only at the representative `torusMomentum` of the label. -/
theorem planeWave_intCast_eq_exp_two_pi_mul_div (K : ℕ+) (m u : Fin 4 → ℤ) :
    planeWave (fun i ↦ (m i : ZMod K)) (fun i ↦ (u i : ZMod K)) =
      Complex.exp (Complex.I * ∑ i, ((WithLp.toLp 2 fun i ↦ 2 * π * m i / K :
        EuclideanSpace ℝ (Fin 4)) i * u i : ℝ)) := by
  have hℓ := toLp_sub_torusMomentum_mem_cubicLattice (q := fun i ↦ (m i : ZMod K))
    (v := m) fun _ ↦ rfl
  rw [planeWave_intCast_eq_exp_torusMomentum, ← intPhase_def,
    ← intPhase_add_of_mem_cubicLattice _ hℓ, add_sub_cancel, intPhase_def]

/-! ### Bond-local stencils at constant fields -/

section ConstantField

variable (v : P → Fin 4 → ℤ) (κ : J → Fin 4) (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)

/-- **The symbol of a bond-local stencil at a constant field** `b(μ, x) = β_μ`:
`σ(β)(p') = Σ_r e^{ip'·v_r} C̃_r((β_{κ_j})_j)`, the symbol of the stencil with the coefficients at
the values of the field at the slots (`realStencilSymbol`).  The stencil at the constant field maps
the Bloch waves of momentum `p'` to Bloch waves through `σ(β)(p')`
(`IsBondLocalStencil.extendHom_apply_blochWave_const`), and the vertex symbols at `p = 0` are its
derivatives at `β = 0` (`bondStencilVertexSymbol_zero_right`). -/
def bondStencilSymbolAt (β : Fin 4 → E) (p' : EuclideanSpace ℝ (Fin 4)) :
    (D → V') →ₗ[ℂ] (D' → W') :=
  realStencilSymbol e₀ e₀' v (fun r d' d ↦ C r d' d (β ∘ κ)) p'

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weaklyContDiff_bondStencilSymbolAt {n : WithTop ℕ∞} (β : Fin 4 → E) :
    WeaklyContDiff ℂ n (bondStencilSymbolAt e₀ e₀' v κ C β) :=
  weaklyContDiff_realStencilSymbol e₀ e₀' v _

variable [Fintype J] [DecidableEq J] (w : J → Fin 4 → ℤ)

omit [Fintype J] [DecidableEq J] in
/-- At the real weights `r_j`, the field `(r_j X)_j` at the slots. -/
private theorem single_smul_eq_comp (ν : Fin 4) (X : E) :
    (fun j ↦ (Pi.single ν 1 : Fin 4 → ℝ) (κ j) • X) = Pi.single ν X ∘ κ := by
  funext j
  simp only [comp_apply, Pi.single_apply]
  split_ifs <;> simp

omit [Fintype J] [DecidableEq J] in
/-- The weights `δ_{κ_j ν} e^{i0·w_j}` of the plane wave of zero momentum are real. -/
private theorem single_mul_exp_zero (ν : Fin 4) :
    (fun j ↦ (Pi.single ν 1 : Fin 4 → ℂ) (κ j) *
      Complex.exp (Complex.I * ∑ i, ((0 : EuclideanSpace ℝ (Fin 4)) i * w j i : ℝ))) =
      fun j ↦ (((Pi.single ν 1 : Fin 4 → ℝ) (κ j) : ℝ) : ℂ) := by
  funext j
  simp only [PiLp.zero_apply, zero_mul, Complex.ofReal_zero, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, mul_one, Pi.single_apply]
  split_ifs <;> simp

/-- **The vertex symbols at `p = 0` are derivatives of the symbols at the constant fields**:
`s₁(p', 0)_ν[X] = Σ_r e^{ip'·v_r} (DC_r(0)[(β_{κ_j})_j])~` with `β = Pi.single ν X`, the
derivative of `β ↦ σ(β)(p')` (`bondStencilSymbolAt`) at `0` in the direction `Pi.single ν X`. -/
theorem bondStencilVertexSymbol_zero_right (p' : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4) (X : E) :
    bondStencilVertexSymbol e₀ e₀' v κ w C p' 0 ν X = realStencilSymbol e₀ e₀' v
      (fun r d' d ↦ fderiv ℝ (C r d' d) 0 (Pi.single ν X ∘ κ)) p' := by
  simp only [bondStencilVertexSymbol, realStencilSymbol, single_mul_exp_zero, complexVertex,
    LinearMap.extendSingle_ofReal, single_smul_eq_comp, LinearMap.comp_apply,
    ContinuousLinearMap.coeLM_apply]
  rfl

/-- **The vertex symbols of second order at `p = 0` are second derivatives of the symbols at the
constant fields**: `s₂(p', 0)_{μν}[X] = Σ_r e^{ip'·v_r} (D²C_r(0)[(β_{κ_j})_j, (β'_{κ_j})_j])~`
with `β = Pi.single μ X`, `β' = Pi.single ν X`. -/
theorem bondStencilVertexSymbol₂_zero_right (p' : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) (X : E) :
    bondStencilVertexSymbol₂ e₀ e₀' v κ w C p' 0 μ ν X = realStencilSymbol e₀ e₀' v
      (fun r d' d ↦ fderiv ℝ (fderiv ℝ (C r d' d)) 0 (Pi.single μ X ∘ κ)
        (Pi.single ν X ∘ κ)) p' := by
  simp only [bondStencilVertexSymbol₂, realStencilSymbol, neg_zero, single_mul_exp_zero,
    complexVertex₂, LinearMap.extendSingle₂_ofReal, single_smul_eq_comp,
    LinearMap.compr₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coeLM_apply]
  rfl

/-! ### Leibniz rules of the vertices of composites at zero momentum -/

section Composite

omit [DecidableEq J] in
private theorem contDiff_comp_slots : ContDiff ℝ 2 fun β : Fin 4 → E ↦ β ∘ κ :=
  contDiff_pi.2 fun j ↦ (contDiff_apply ℝ (fun _ : Fin 4 ↦ E) (κ j) :)

omit [Fintype D] [Fintype P] [Fintype J] [DecidableEq J] in
/-- The derivative of the coefficients at the constant fields, `β ↦ C(β ∘ κ)`. -/
private theorem hasFDerivAt_slotCoeff [Finite D] [Finite P] [Finite J] [Finite D']
    (hC : ∀ r d' d, DifferentiableAt ℝ (C r d' d) 0) :
    HasFDerivAt (fun β r d' d ↦ C r d' d (β ∘ κ))
      (ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.pi fun d' ↦
        ContinuousLinearMap.pi fun d ↦ (fderiv ℝ (C r d' d) 0).comp
          (ContinuousLinearMap.pi (R := ℝ) fun j ↦ ContinuousLinearMap.proj (κ j))) 0 := by
  have := Fintype.ofFinite D
  have := Fintype.ofFinite P
  have := Fintype.ofFinite J
  have := Fintype.ofFinite D'
  have hκ : HasFDerivAt (fun β : Fin 4 → E ↦ β ∘ κ)
      (ContinuousLinearMap.pi (R := ℝ) fun j ↦ ContinuousLinearMap.proj (κ j)) 0 :=
    hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_apply (κ j) 0
  exact hasFDerivAt_pi.2 fun r ↦ hasFDerivAt_pi.2 fun d' ↦ hasFDerivAt_pi.2 fun d ↦
    (hC r d' d).hasFDerivAt.comp (0 : Fin 4 → E) hκ

omit [DecidableEq J] in
private theorem contDiffAt_slotCoeff [Fintype D'] (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) :
    ContDiffAt ℝ 2 (fun β r d' d ↦ C r d' d (β ∘ κ)) 0 :=
  contDiffAt_pi.2 fun r ↦ contDiffAt_pi.2 fun d' ↦ contDiffAt_pi.2 fun d ↦
    (hC r d' d).comp (0 : Fin 4 → E) (contDiff_comp_slots κ).contDiffAt

omit [Fintype D] [Fintype P] [DecidableEq J] in
private theorem fderiv_fderiv_slotCoeff [Finite D] [Finite P] [Finite D']
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) (u u' : Fin 4 → E) :
    fderiv ℝ (fderiv ℝ fun β r d' d ↦ C r d' d (β ∘ κ)) 0 u u' = fun r d' d ↦
      fderiv ℝ (fderiv ℝ (C r d' d)) 0 (u ∘ κ) (u' ∘ κ) := by
  have := Fintype.ofFinite D
  have := Fintype.ofFinite P
  have := Fintype.ofFinite D'
  have hD : fderiv ℝ (fun β : Fin 4 → E ↦ β ∘ κ) = fun _ ↦
      ContinuousLinearMap.pi (R := ℝ) fun j ↦ ContinuousLinearMap.proj (κ j) :=
    funext fun β ↦ (hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_apply (κ j) β).fderiv
  funext r d' d
  rw [fderiv_fderiv_apply₃ (contDiffAt_slotCoeff κ C hC)]
  have h := fderiv_fderiv_comp_apply (g := fun β : Fin 4 → E ↦ β ∘ κ) (x := 0) (hC r d' d)
    (contDiff_comp_slots κ).contDiffAt u u'
  simp only [hD, fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, add_zero] at h
  exact h

variable [Fintype D'] [Finite D''] [Fintype Q] [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ U₀]
  {JA : Type*} [Fintype JA] [DecidableEq JA] (vA : Q → Fin 4 → ℤ) (κA : JA → Fin 4)
  (wA : JA → Fin 4 → ℤ) (CA : Q → D'' → D' → (JA → E) → W₀ →L[ℝ] U₀)

/-- **The Leibniz rule of first order of the vertices of a composite at zero momentum**: if two
families `A`, `B` of bond-local stencils, with coefficients differentiable at `0`, compose to `0`
at the constant fields of a subspace `L` (at the symbol level at `p'`), then
`A₁(p', 0)_ν[X] B₀(p') + A₀(p') B₁(p', 0)_ν[X] = 0` for `Pi.single ν X ∈ L`
(`realStencilSymbol_fderiv_comp_add_comp_fderiv_eq_zero`).  This is `(A B)₁(p', 0) = 0` in the
calculus of vertex symbols (`VertexSymbols.comp`). -/
theorem bondStencilVertexSymbol_comp_add_comp_eq_zero
    (hCA : ∀ r d'' d', DifferentiableAt ℝ (CA r d'' d') 0)
    (hC : ∀ r d' d, DifferentiableAt ℝ (C r d' d) 0) {L : Submodule ℝ (Fin 4 → E)}
    {p' : EuclideanSpace ℝ (Fin 4)}
    (hW : ∀ β ∈ L, bondStencilSymbolAt e₀' e₀'' vA κA CA β p' ∘ₗ
      bondStencilSymbolAt e₀ e₀' v κ C β p' = 0) {ν : Fin 4} {X : E} (hX : Pi.single ν X ∈ L) :
    bondStencilVertexSymbol e₀' e₀'' vA κA wA CA p' 0 ν X ∘ₗ
        bondStencilSymbolAt e₀ e₀' v κ C 0 p' +
      bondStencilSymbolAt e₀' e₀'' vA κA CA 0 p' ∘ₗ
        bondStencilVertexSymbol e₀ e₀' v κ w C p' 0 ν X = 0 := by
  have := Fintype.ofFinite D''
  have h := realStencilSymbol_fderiv_comp_add_comp_fderiv_eq_zero e₀ e₀' e₀'' v vA
    (hasFDerivAt_slotCoeff κA CA hCA).differentiableAt
    (hasFDerivAt_slotCoeff κ C hC).differentiableAt hW hX
  rw [(hasFDerivAt_slotCoeff κA CA hCA).fderiv, (hasFDerivAt_slotCoeff κ C hC).fderiv] at h
  rw [bondStencilVertexSymbol_zero_right, bondStencilVertexSymbol_zero_right]
  exact h

/-- **The Leibniz rule of second order of the vertices of a composite at zero momentum**: if two
families `A`, `B` of bond-local stencils, with coefficients of class `C²` at `0`, compose to `0`
at the constant fields of a subspace `L` (at the symbol level at `p'`), then
`A₂(p', 0)_{μν}[X] B₀ + A₁(p', 0)_μ[X] B₁(p', 0)_ν[X] + A₁(p', 0)_ν[X] B₁(p', 0)_μ[X] +
A₀ B₂(p', 0)_{μν}[X] = 0` for `Pi.single μ X, Pi.single ν X ∈ L`
(`realStencilSymbol_fderiv_fderiv_comp_add_eq_zero`). -/
theorem bondStencilVertexSymbol₂_comp_add_comp_eq_zero
    (hCA : ∀ r d'' d', ContDiffAt ℝ 2 (CA r d'' d') 0)
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) {L : Submodule ℝ (Fin 4 → E)}
    {p' : EuclideanSpace ℝ (Fin 4)}
    (hW : ∀ β ∈ L, bondStencilSymbolAt e₀' e₀'' vA κA CA β p' ∘ₗ
      bondStencilSymbolAt e₀ e₀' v κ C β p' = 0) {μ ν : Fin 4} {X : E}
    (hμ : Pi.single μ X ∈ L) (hν : Pi.single ν X ∈ L) :
    bondStencilVertexSymbol₂ e₀' e₀'' vA κA wA CA p' 0 μ ν X ∘ₗ
        bondStencilSymbolAt e₀ e₀' v κ C 0 p' +
      bondStencilVertexSymbol e₀' e₀'' vA κA wA CA p' 0 μ X ∘ₗ
        bondStencilVertexSymbol e₀ e₀' v κ w C p' 0 ν X +
      bondStencilVertexSymbol e₀' e₀'' vA κA wA CA p' 0 ν X ∘ₗ
        bondStencilVertexSymbol e₀ e₀' v κ w C p' 0 μ X +
      bondStencilSymbolAt e₀' e₀'' vA κA CA 0 p' ∘ₗ
        bondStencilVertexSymbol₂ e₀ e₀' v κ w C p' 0 μ ν X = 0 := by
  have := Fintype.ofFinite D''
  have hdA := hasFDerivAt_slotCoeff κA CA fun r d'' d' ↦
    (hCA r d'' d').differentiableAt (by norm_num)
  have hd := hasFDerivAt_slotCoeff κ C fun r d' d ↦ (hC r d' d).differentiableAt (by norm_num)
  have h := realStencilSymbol_fderiv_fderiv_comp_add_eq_zero e₀ e₀' e₀'' v vA
    (contDiffAt_slotCoeff κA CA hCA) (contDiffAt_slotCoeff κ C hC) hW hμ hν
  rw [hdA.fderiv, hd.fderiv, fderiv_fderiv_slotCoeff κA CA hCA,
    fderiv_fderiv_slotCoeff κ C hC] at h
  simp only [bondStencilSymbolAt]
  rw [bondStencilVertexSymbol₂_zero_right, bondStencilVertexSymbol₂_zero_right,
    bondStencilVertexSymbol_zero_right, bondStencilVertexSymbol_zero_right,
    bondStencilVertexSymbol_zero_right, bondStencilVertexSymbol_zero_right]
  exact h

/-- **The vertex symbols of a composite of bond-local stencils vanish at zero momentum**: if the
symbols `τ` and `σ` of two families of bond-local stencils `A` and `B`, with coefficients of class
`C²` at `0`, are at `p = 0` those of the stencils (`bondStencilSymbolAt`,
`bondStencilVertexSymbol`, `bondStencilVertexSymbol₂`), and if `σ_A(β)(p') σ_B(β)(p') = 0` at the
constant fields `β` of subspaces `L X ∋ Pi.single ν X`, then the symbols `τ σ` of the composite
(`VertexSymbols.comp`) vanish at `p'` and zero external momentum: the Leibniz rules
`bondStencilVertexSymbol_comp_add_comp_eq_zero` and
`bondStencilVertexSymbol₂_comp_add_comp_eq_zero` in the calculus of vertex symbols. -/
theorem VertexSymbols.vanishesAtZeroMomentum_comp_of_bondStencil
    (hCA : ∀ r d'' d', ContDiffAt ℝ 2 (CA r d'' d') 0)
    (hC : ∀ r d' d, ContDiffAt ℝ 2 (C r d' d) 0) {L : E → Submodule ℝ (Fin 4 → E)}
    (hL : ∀ ν X, Pi.single ν X ∈ L X) {p' : EuclideanSpace ℝ (Fin 4)}
    (hW : ∀ X, ∀ β ∈ L X, bondStencilSymbolAt e₀' e₀'' vA κA CA β p' ∘ₗ
      bondStencilSymbolAt e₀ e₀' v κ C β p' = 0)
    {τ : VertexSymbols E D' W' D'' U'} {σ : VertexSymbols E D V' D' W'}
    (hτ₀ : τ.f₀ p' = bondStencilSymbolAt e₀' e₀'' vA κA CA 0 p')
    (hτ₁ : ∀ ν X, τ.s₁ p' 0 ν X = bondStencilVertexSymbol e₀' e₀'' vA κA wA CA p' 0 ν X)
    (hτ₁' : ∀ μ X, τ.s₁' p' 0 μ X = bondStencilVertexSymbol e₀' e₀'' vA κA wA CA p' 0 μ X)
    (hτ₂ : ∀ μ ν X, τ.s₂ p' 0 μ ν X = bondStencilVertexSymbol₂ e₀' e₀'' vA κA wA CA p' 0 μ ν X)
    (hσ₀ : σ.f₀ p' = bondStencilSymbolAt e₀ e₀' v κ C 0 p')
    (hσ₁ : ∀ ν X, σ.s₁ p' 0 ν X = bondStencilVertexSymbol e₀ e₀' v κ w C p' 0 ν X)
    (hσ₁' : ∀ μ X, σ.s₁' p' 0 μ X = bondStencilVertexSymbol e₀ e₀' v κ w C p' 0 μ X)
    (hσ₂ : ∀ μ ν X, σ.s₂ p' 0 μ ν X = bondStencilVertexSymbol₂ e₀ e₀' v κ w C p' 0 μ ν X) :
    (τ.comp σ).VanishesAtZeroMomentum p' := by
  have h₁ (ν X) := bondStencilVertexSymbol_comp_add_comp_eq_zero (e₀ := e₀) (e₀' := e₀')
    (e₀'' := e₀'') (v := v) (κ := κ) (C := C) (w := w) (vA := vA) (κA := κA) (wA := wA) (CA := CA)
    (fun r d'' d' ↦ (hCA r d'' d').differentiableAt two_ne_zero)
    (fun r d' d ↦ (hC r d' d).differentiableAt two_ne_zero) (hW X) (hL ν X)
  refine ⟨?_, fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · rw [VertexSymbols.comp_f₀, hτ₀, hσ₀]
    exact hW 0 0 (zero_mem _)
  · rw [VertexSymbols.comp_s₁, add_zero, hτ₁, hσ₀, hτ₀, hσ₁]
    exact h₁ ν X
  · rw [VertexSymbols.comp_s₁', sub_zero, hτ₁', hσ₀, hτ₀, hσ₁']
    exact h₁ μ X
  · rw [VertexSymbols.comp_s₂, add_zero, sub_zero, hτ₂, hσ₀, hτ₁', hσ₁, hτ₁, hσ₁', hτ₀, hσ₂]
    exact bondStencilVertexSymbol₂_comp_add_comp_eq_zero (e₀ := e₀) (e₀' := e₀') (e₀'' := e₀'')
      (v := v) (κ := κ) (C := C) (w := w) (vA := vA) (κA := κA) (wA := wA) (CA := CA) hCA hC
      (hW X) (hL μ X) (hL ν X)

end Composite

/-! ### Bond-local stencils at constant fields on a torus -/

section Torus

variable {n : ℕ} {Y Y' : Type*} [AddAction (Site n) Y] [AddAction (Site n) Y']
  {c : FundamentalChart (Site n) D Y} {c' : FundamentalChart (Site n) D' Y'}
  {A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J] in
/-- **At a constant field a bond-local stencil maps Bloch waves to Bloch waves through its symbol
at the field**: if `χ(u) = e^{ip'·u}` on the integer vectors, the complex extension of `A(b)` at the
constant field `b(μ, x) = β_μ` maps the Bloch wave of `χ` with the values `u` on the cell to the
Bloch wave of `χ` with the values `σ(β)(p') u` (`bondStencilSymbolAt`). -/
theorem IsBondLocalStencil.extendHom_apply_blochWave_const
    (hA : IsBondLocalStencil c c' v κ w C A)
    (β : Fin 4 → E) {χ : AddChar (Site n) ℂ} {p' : EuclideanSpace ℝ (Fin 4)}
    (hχ : ∀ u : Fin 4 → ℤ,
      χ (fun i ↦ (u i : ZMod n)) = Complex.exp (Complex.I * ∑ i, (p' i * u i : ℝ)))
    (u : D → V') :
    (RealForm.piLp (fun _ : Y ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' ↦ e₀') 2)
        (A (fun b ↦ β b.1) : PiLp 2 (fun _ : Y ↦ V₀) →ₗ[ℝ] PiLp 2 (fun _ : Y' ↦ W₀))
        (blochWave c χ u) =
      blochWave c' χ (bondStencilSymbolAt e₀ e₀' v κ C β p' u) := by
  funext y'
  obtain ⟨⟨x, d'⟩, rfl⟩ := c'.equiv.surjective y'
  have h (a : PiLp 2 (fun _ : Y ↦ V₀)) :
      ((A (fun b ↦ β b.1) : PiLp 2 (fun _ : Y ↦ V₀) →ₗ[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) a).ofLp
      (c'.equiv (x, d')) = ∑ k : P × D, (C k.1 d' k.2 (β ∘ κ) : V₀ →ₗ[ℝ] W₀)
        (a.ofLp (c.equiv (x + fun i ↦ (v k.1 i : ZMod n), k.2))) := by
    rw [ContinuousLinearMap.coe_coe, hA _ a x d', Fintype.sum_prod_type]
    rfl
  rw [RealForm.piLp_extendHom_apply_eq_sum e₀ e₀' _ _ h, blochWave_apply_equiv,
    bondStencilSymbolAt, realStencilSymbol_apply, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [blochWave_apply_equiv, map_smul, Finset.smul_sum, AddChar.map_add_eq_mul, hχ,
    mul_smul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J] in
/-- **A composite which vanishes at a constant field on a torus has a vanishing symbol at the
momenta of the characters**: if `A(b) B(b) = 0` at the constant field `b(μ, x) = β_μ` and
`χ(u) = e^{ip'·u}` on the integer vectors, then `σ_A(β)(p') σ_B(β)(p') = 0`: the composite maps
the Bloch waves of `χ` to `0` (`IsBondLocalStencil.extendHom_apply_blochWave_const`), and a Bloch
wave is `0` only if its values on the cell are. -/
theorem IsBondLocalStencil.bondStencilSymbolAt_comp_eq_zero {D'' Y'' JA Q U₀ U' : Type*}
    [Fintype D'] [Fintype Q] [AddAction (Site n) Y'']
    [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] [AddCommGroup U'] [Module ℂ U']
    (e₀'' : RealForm U₀ U') {c'' : FundamentalChart (Site n) D'' Y''} {vA : Q → Fin 4 → ℤ}
    {κA : JA → Fin 4} {wA : JA → Fin 4 → ℤ} {CA : Q → D'' → D' → (JA → E) → W₀ →L[ℝ] U₀}
    {A' : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y' ↦ W₀) →L[ℝ] PiLp 2 (fun _ : Y'' ↦ U₀)}
    (hA' : IsBondLocalStencil c' c'' vA κA wA CA A') (hA : IsBondLocalStencil c c' v κ w C A)
    {β : Fin 4 → E} (hAA : (A' fun b ↦ β b.1).comp (A fun b ↦ β b.1) = 0)
    {χ : AddChar (Site n) ℂ} {p' : EuclideanSpace ℝ (Fin 4)}
    (hχ : ∀ u : Fin 4 → ℤ,
      χ (fun i ↦ (u i : ZMod n)) = Complex.exp (Complex.I * ∑ i, (p' i * u i : ℝ))) :
    bondStencilSymbolAt e₀' e₀'' vA κA CA β p' ∘ₗ bondStencilSymbolAt e₀ e₀' v κ C β p' = 0 := by
  have h0 : (RealForm.piLp (fun _ : Y' ↦ e₀') 2).extendHom (RealForm.piLp (fun _ : Y'' ↦ e₀'') 2)
        (A' fun b ↦ β b.1 : PiLp 2 (fun _ : Y' ↦ W₀) →ₗ[ℝ] PiLp 2 (fun _ : Y'' ↦ U₀)) ∘ₗ
      (RealForm.piLp (fun _ : Y ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' ↦ e₀') 2)
        (A fun b ↦ β b.1 : PiLp 2 (fun _ : Y ↦ V₀) →ₗ[ℝ] PiLp 2 (fun _ : Y' ↦ W₀)) = 0 := by
    rw [← RealForm.extendHom_comp, ← ContinuousLinearMap.toLinearMap_comp, hAA,
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  refine LinearMap.ext fun u ↦ ?_
  have h1 := congr($h0 (blochWave c χ u))
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h1
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← blochRestrict_blochWave c'' χ
      (bondStencilSymbolAt e₀' e₀'' vA κA CA β p' (bondStencilSymbolAt e₀ e₀' v κ C β p' u)),
    ← IsBondLocalStencil.extendHom_apply_blochWave_const e₀' e₀'' vA κA CA wA hA' β hχ,
    ← IsBondLocalStencil.extendHom_apply_blochWave_const e₀ e₀' v κ C w hA β hχ, h1, map_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J] in
/-- **A composite which vanishes at a constant field on every torus has a vanishing symbol**: if
`A(b) B(b) = 0` at the constant field `b(μ, x) = β_μ` on every torus `(ℤ/K)⁴`, then
`σ_A(β)(p') σ_B(β)(p') = 0` for every momentum `p'`: it vanishes at the momenta `2πm/K` of the
plane waves of all the tori (`IsBondLocalStencil.bondStencilSymbolAt_comp_eq_zero`), which are
dense, and it is continuous (`WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div`). -/
theorem bondStencilSymbolAt_comp_eq_zero_of_forall_torus {D'' JA Q U₀ U' : Type*}
    [Fintype D'] [Fintype Q] [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] [AddCommGroup U']
    [Module ℂ U'] (e₀'' : RealForm U₀ U') {Y Y' Y'' : ℕ+ → Type*}
    [∀ K : ℕ+, AddAction (Site K) (Y K)]
    [∀ K : ℕ+, AddAction (Site K) (Y' K)] [∀ K : ℕ+, AddAction (Site K) (Y'' K)]
    {c : ∀ K : ℕ+, FundamentalChart (Site K) D (Y K)}
    {c' : ∀ K : ℕ+, FundamentalChart (Site K) D' (Y' K)}
    {c'' : ∀ K : ℕ+, FundamentalChart (Site K) D'' (Y'' K)} {vA : Q → Fin 4 → ℤ}
    {κA : JA → Fin 4} {wA : JA → Fin 4 → ℤ} {CA : Q → D'' → D' → (JA → E) → W₀ →L[ℝ] U₀}
    {A : ∀ K : ℕ+,
      (Fin 4 × Site K → E) → PiLp 2 (fun _ : Y K ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' K ↦ W₀)}
    {A' : ∀ K : ℕ+,
      (Fin 4 × Site K → E) → PiLp 2 (fun _ : Y' K ↦ W₀) →L[ℝ] PiLp 2 (fun _ : Y'' K ↦ U₀)}
    (hA' : ∀ K, IsBondLocalStencil (c' K) (c'' K) vA κA wA CA (A' K))
    (hA : ∀ K, IsBondLocalStencil (c K) (c' K) v κ w C (A K)) {β : Fin 4 → E}
    (hAA : ∀ K, (A' K fun b ↦ β b.1).comp (A K fun b ↦ β b.1) = 0)
    (p' : EuclideanSpace ℝ (Fin 4)) :
    bondStencilSymbolAt e₀' e₀'' vA κA CA β p' ∘ₗ bondStencilSymbolAt e₀ e₀' v κ C β p' = 0 := by
  have hsymb : (fun p' ↦ bondStencilSymbolAt e₀' e₀'' vA κA CA β p' ∘ₗ
      bondStencilSymbolAt e₀ e₀' v κ C β p') = fun p' ↦ realStencilSymbol e₀ e₀''
        (fun k : Q × P × D' ↦ vA k.1 + v k.2.1)
        (fun k d'' d ↦ (CA k.1 d'' k.2.2 (β ∘ κA)).comp (C k.2.1 k.2.2 d (β ∘ κ))) p' :=
    funext fun p' ↦ realStencilSymbol_comp e₀ e₀' e₀'' v vA _ _ p'
  have h := WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div (f := fun p' ↦
      bondStencilSymbolAt e₀' e₀'' vA κA CA β p' ∘ₗ bondStencilSymbolAt e₀ e₀' v κ C β p')
    (g := 0) (hsymb ▸ weaklyContDiff_realStencilSymbol e₀ e₀'' _ _)
    (weaklyContDiff_const 0) fun K m ↦
      (hA' K).bondStencilSymbolAt_comp_eq_zero e₀ e₀' v κ C w e₀'' (hA K) (hAA K)
        (χ := planeWave fun i ↦ (m i : ZMod K)) fun u ↦
          planeWave_intCast_eq_exp_two_pi_mul_div K m u
  exact congr_fun h p'

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J] in
/-- **The symbol at a constant field is the fibre symbol of the family there**: if the stencils at
the constant field `b(μ, x) = β_μ` on the tori `(ℤ/K)⁴` have the fibre symbol `f` on all the tori
(`HasFibreSymbol`), `f` continuous and periodic modulo `2πℤ⁴`, then `f = σ(β)`: the fibre at the
plane wave of the label of `m ∈ ℤ⁴` is `σ(β)` at `2πm/K`
(`IsBondLocalStencil.extendHom_apply_blochWave_const`), and `f` at the momentum of the label,
which differs from `2πm/K` by a vector of `2πℤ⁴`; these momenta are dense
(`WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div`).  This identifies `σ(0)` with the symbols of
the operators at `U = 1` given in another form, such as `hessianSymbol`. -/
theorem bondStencilSymbolAt_eq_of_hasFibreSymbol {Y Y' : ℕ+ → Type*}
    [∀ K : ℕ+, AddAction (Site K) (Y K)] [∀ K : ℕ+, AddAction (Site K) (Y' K)]
    {c : ∀ K : ℕ+, FundamentalChart (Site K) D (Y K)}
    {c' : ∀ K : ℕ+, FundamentalChart (Site K) D' (Y' K)}
    {A : ∀ K : ℕ+,
      (Fin 4 × Site K → E) → PiLp 2 (fun _ : Y K ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' K ↦ W₀)}
    (hA : ∀ K, IsBondLocalStencil (c K) (c' K) v κ w C (A K)) {β : Fin 4 → E}
    {f : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hf : WeaklyContDiff ℂ 0 f)
    (hper : ∀ p ℓ, ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π → f (p + ℓ) = f p)
    (hfib : HasFibreSymbol ⊤ c c' (fun K ↦
      (RealForm.piLp (fun _ : Y K ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y' K ↦ e₀') 2)
        (A K fun b ↦ β b.1 : PiLp 2 (fun _ : Y K ↦ V₀) →ₗ[ℝ] PiLp 2 (fun _ : Y' K ↦ W₀))) f) :
    bondStencilSymbolAt e₀ e₀' v κ C β = f := by
  refine WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div
    (weaklyContDiff_bondStencilSymbolAt e₀ e₀' v κ C β) hf fun K m ↦ ?_
  have hfK := Filter.eventually_top.1 hfib K fun i ↦ (m i : ZMod K)
  have hp := hper (torusMomentum fun i ↦ (m i : ZMod K)) _
    (toLp_sub_torusMomentum_mem_cubicLattice (q := fun i ↦ (m i : ZMod K)) (v := m) fun _ ↦ rfl)
  rw [add_sub_cancel] at hp
  rw [hp, ← hfK]
  refine LinearMap.ext fun u ↦ ?_
  rw [blochFibre_apply, IsBondLocalStencil.extendHom_apply_blochWave_const e₀ e₀' v κ C w (hA K) β
    (planeWave_intCast_eq_exp_two_pi_mul_div K m), blochRestrict_blochWave]

end Torus

end ConstantField

end CoreLean.WilsonLoop
