module

public import CoreLean.WilsonLoop.Core.BoxCurvatureSymbol
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.HessianCurvaturePairing
public import CoreLean.WilsonLoop.Core.TowerGradientSymbol
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology

/-!
# The curvature at `U = 1` and the symbol of the Hessian `𝐇(1) = ½ ∂ᵀ∂`

Core `lem:hessian`(ii), `eq:hessian-form` at `U = 1`; Supplement `S-sec:symbols`, "Symbols" and
"Cosets".  At the trivial configuration the Hessian is the energy of the curvature:
`⟪δ, 𝐇(1) X⟫ = ⟨∂X, ∂δ⟩` (`inner_levelHessian_one_eq_curvaturePairing`), the pairing
`½ Σ_{x, μ, ν} ⟪(∂X)_{μν}(x), (∂δ)_{μν}(x)⟫` of the curvatures over the ordered pairs `(μ, ν)`.
So with the curvature `∂` of the `𝔤`-valued `ℓ²` `1`-forms of a torus, with values on the
plaquettes `(Fin 4 × Fin 4) × Site n` (`curvatureL2`, the stencil `d1Coeff`),
`𝐇(1) = ½ ∂ᵀ∂` (`levelHessian_one_eq_smul_adjoint_comp_curvatureL2`).

Along the chain, read on the cells of the top lattice (`towerBondChart` for the bonds,
`towerPlaquetteChart` for the plaquettes), the fibres of `∂` are the curvature symbol of the
boxes (`curvatureSymbol`, `hasFibreSymbol_curvatureL2`), and so those of `𝐇(1)` are
`h(p) = ½ c(p)^* c(p)` (`hessianSymbol`, `hasFibreSymbol_levelHessian_one`), its only continuous
periodic symbol (`eq_hessianSymbol_of_hasFibreSymbol`).  It is positive,
`⟨v, h(p) v⟩ = ½ ‖c(p) v‖²` (`sesqExtend_hessianSymbol_apply_self`), with the kernel of `c(p)`
(`ker_hessianSymbol`), which off the periods is the range of the gradient symbol (the Poincaré
lemma `ker_boxCurvatureSymbol_eq_range_boxGradientSymbol`): `ker h(p) = ran d(p)` at `p ≢ 0`
(`ker_hessianSymbol_eq_range_levelGaugeSymbol`).

## Main definitions

* `curvatureL2 hG`: the curvature `∂` of the `𝔤`-valued `ℓ²` `1`-forms of a torus.
* `ZeroCouplingSetting.towerPlaquetteChart`: the chart of the plaquettes of a level by the cells
  of the top lattice.
* `ZeroCouplingSetting.curvatureSymbol`, `ZeroCouplingSetting.hessianSymbol`: the symbols `c` of
  `∂` and `½ c^* c` of `𝐇(1)` on the cells of the fine lattice.

## Main statements

* `levelHessian_one_eq_smul_adjoint_comp_curvatureL2`: `𝐇(1) = ½ ∂ᵀ∂`.
* `extendHom_curvatureL2`: the complex extension of `∂` is the stencil `d1Coeff`.
* `boxStencilSymbol_unitShift_d1Coeff`: the symbol of that stencil on boxes is
  `boxCurvatureSymbol`.
* `ZeroCouplingSetting.hasFibreSymbol_curvatureL2`,
  `ZeroCouplingSetting.hasFibreSymbol_levelHessian_one`: the symbols of `∂` and `𝐇(1)`.
* `ZeroCouplingSetting.eq_hessianSymbol_of_hasFibreSymbol`: it is the only continuous periodic
  symbol of `𝐇(1)`.
* `ZeroCouplingSetting.sesqExtend_hessianSymbol_apply_self`,
  `ZeroCouplingSetting.ker_hessianSymbol_eq_range_levelGaugeSymbol`: `h(p)` is positive, and off
  the periods its kernel is the range of the gradient symbol.

## References

* Core `lem:hessian`(ii), `eq:hessian-form`, `def:differences`; Supplement `S-sec:symbols`
  ("Symbols", "Cosets").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup
open scoped LieSpace RealInnerProductSpace

/-! ### The curvature on a torus -/

/-- **The symbol of the curvature stencil on boxes is the curvature symbol**: the stencil
`A ↦ a⁻¹ (A_ν(· + e_μ) - A_ν - A_μ(· + e_ν) + A_μ)` of the curvature (`unitShift`, `d1Coeff`) has
on the boxes of side `s` the symbol `boxCurvatureSymbol s a`. -/
theorem boxStencilSymbol_unitShift_d1Coeff {V : Type*} [AddCommGroup V] [Module ℂ V] (s : ℕ)
    [NeZero s] (a : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    boxStencilSymbol s Prod.fst (fun (b : (Fin 4 × Fin 4) × (Fin 4 → Fin s)) μ ↦ (b.2 μ : ℤ))
        (unitShift 1) (fun r b i ↦ (a⁻¹ • d1Coeff) r b i • (LinearMap.id : V →ₗ[ℂ] V)) p =
      boxCurvatureSymbol s (a : ℂ) p := by
  refine LinearMap.ext fun w ↦ funext fun ⟨⟨μ, ν⟩, t⟩ ↦ ?_
  have h0 : (fun μ ↦ (t μ : ℤ)) + unitShift 1 none = fun μ ↦ (t μ : ℤ) := by
    simp [unitShift]
  simp only [boxStencilSymbol_apply, boxCurvatureSymbol_apply, boxDiff_apply, boxShift_apply,
    Fintype.sum_option, h0, boxDiv_natCast, boxMod_natCast]
  simp only [unitShift, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    Complex.ofReal_zero, Complex.exp_zero, one_smul, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, d1Coeff, ← intPhase_def, ite_and, smul_eq_mul]
  simp only [mul_sub, sub_smul, smul_sub, Finset.sum_sub_distrib, ← Complex.coe_smul,
    Complex.ofReal_inv, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    smul_comm (intPhase _ _) (a : ℂ)⁻¹]
  abel

/-- **The curvature is the stencil `d1Coeff`** (Core `def:differences`(ii) at the spacing `1`):
`(∂A)_{μν}(x) = A_ν(x + e_μ) - A_ν(x) - A_μ(x + e_ν) + A_μ(x)`. -/
theorem bondCurvature_eq_scalarStencilOp {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : Fin 4 × Site n → M) (μ ν : Fin 4) (x : Site n) :
    bondCurvature A μ ν x =
      scalarStencilOp ℝ (fun p μ ↦ (unitShift 1 p μ : ZMod n)) d1Coeff A ((μ, ν), x) := by
  rw [scalarStencilOp_apply, Fintype.sum_option]
  simp only [intCast_unitShift_none, intCast_unitShift_some]
  simp [bondCurvature_apply, d1Coeff, sub_smul, Finset.sum_sub_distrib, ite_and, unit]
  abel

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The curvature of the `𝔤`-valued `ℓ²` `1`-forms of a torus** (Core `def:differences`(ii) at
the spacing `1`), with values on the plaquettes `(Fin 4 × Fin 4) × Site n`:
`(∂A)_{μν}(x) = A_ν(x + e_μ) - A_ν(x) - A_μ(x + e_ν) + A_μ(x)` (`ofLp_curvatureL2_apply`), the
stencil `d1Coeff`. -/
def curvatureL2 :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG ((Fin 4 × Fin 4) × Site n) :=
  (WithLp.linearEquiv 2 ℝ ((Fin 4 × Fin 4) × Site n → LieSpace hG)).symm.toLinearMap ∘ₗ
    scalarStencilOp ℝ (fun p μ ↦ (unitShift 1 p μ : ZMod n)) d1Coeff ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).toLinearMap

omit [NeZero N] in
theorem ofLp_curvatureL2_apply (f : LieSpace.L2 hG (Fin 4 × Site n)) (μ ν : Fin 4)
    (x : Site n) : (curvatureL2 hG f).ofLp ((μ, ν), x) = bondCurvature f.ofLp μ ν x :=
  (bondCurvature_eq_scalarStencilOp _ μ ν x).symm

/-- **`𝐇(1) = ½ ∂ᵀ∂`** (Core `lem:hessian`(ii), `eq:hessian-form` at `U = 1`): the form
`⟪δ, 𝐇(1) X⟫` is the pairing `½ Σ_{x, μ, ν} ⟪(∂X)_{μν}(x), (∂δ)_{μν}(x)⟫` of the curvatures
(`inner_levelHessian_one_eq_curvaturePairing`), over the ordered pairs `(μ, ν)`.  The curvature
being antisymmetric in `(μ, ν)`, this is the Core's `∂ᵀ∂` over the plaquettes `μ < ν`. -/
theorem levelHessian_one_eq_smul_adjoint_comp_curvatureL2 [NeZero n] :
    levelHessian hG (1 : Config N n) =
      (1 / 2 : ℝ) • ((curvatureL2 hG).adjoint ∘ₗ curvatureL2 hG) := by
  refine LinearMap.ext fun X ↦ ext_inner_left ℝ fun δ ↦ ?_
  rw [inner_levelHessian_one_eq_curvaturePairing, LinearMap.smul_apply, inner_smul_right,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, PiLp.inner_apply, curvaturePairing_apply,
    ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [ofLp_curvatureL2_apply, real_inner_comm]

omit [NeZero N] in
/-- **The complex extension of the curvature is the stencil `d1Coeff`** on the `𝔤^c`-valued
forms: its coefficients are real. -/
theorem extendHom_curvatureL2 :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2) (curvatureL2 hG (n := n)) =
      scalarStencilOp ℂ (fun p μ ↦ (unitShift 1 p μ : ZMod n)) d1Coeff := by
  refine (RealForm.eq_extendHom_of_incl _ _ fun g ↦ funext fun b ↦ ?_).symm
  simp [curvatureL2, map_sum, map_smul]

/-- **The translations of the plaquettes through `φ`**: `g ∈ H` moves the plaquette `(μ, ν, x)`
to `(μ, ν, φ g + x)`, as `bondAddAction` the bonds. -/
abbrev plaquetteAddAction {H : Type*} [AddCommGroup H] (φ : H →+ Site n) :
    AddAction H ((Fin 4 × Fin 4) × Site n) :=
  letI := siteAddAction φ
  AddAction.prodSnd H (Fin 4 × Fin 4) (Site n)

omit [NeZero N] in
/-- **The curvature commutes with the translations**, acting through `φ` on the bonds and the
plaquettes. -/
theorem isIntertwiningMap_curvatureL2 {H : Type*} [AddCommGroup H] (φ : H →+ Site n) :
    letI := bondAddAction φ
    letI := plaquetteAddAction φ
    (translationL2 ℝ (LieSpace hG) H (Fin 4 × Site n)).IsIntertwiningMap
      (translationL2 ℝ (LieSpace hG) H ((Fin 4 × Fin 4) × Site n)) (curvatureL2 hG) := by
  refine ⟨fun g f ↦ PiLp.ext fun ⟨⟨μ, ν⟩, x⟩ ↦ ?_⟩
  simp only [translationL2_apply, ofLp_curvatureL2_apply, bondCurvature_apply]
  change _ = (curvatureL2 hG f).ofLp ((μ, ν), φ (Multiplicative.toAdd g) + x)
  rw [ofLp_curvatureL2_apply, bondCurvature_apply]
  change f.ofLp (ν, φ _ + (x + _)) - f.ofLp (ν, φ _ + x) -
    (f.ofLp (μ, φ _ + (x + _)) - f.ofLp (μ, φ _ + x)) = _
  simp only [add_assoc]

/-! ### The symbols along the chain -/

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

/-- **The action of the top lattice `T^{(n+1)}` on the plaquettes of the level `j`**:
`a +ᵥ ((μ, ν), x) = ((μ, ν), ψ_j a + x)`, as `towerBondAction` on the bonds. -/
abbrev towerPlaquetteAction (n m j : ℕ) :
    AddAction (Site ((P.chainScales n m).cellNum (n + 1)))
      ((Fin 4 × Fin 4) × Site (P.levelSize n m j)) :=
  plaquetteAddAction (P.towerTranslationHom n m j)

end ZeroCouplingSetting

namespace TowerAction

attribute [scoped instance] ZeroCouplingSetting.towerPlaquetteAction

end TowerAction

namespace ZeroCouplingSetting

open scoped TowerAction LinearMap.ModuleTopology

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The chart of the plaquettes of the level `j`** (`AddAction.FundamentalChart.prodSnd` of
`towerChart`), with the cell `(Fin 4 × Fin 4) × (Fin 4 → Fin (L^{n+1-j}))` of the plaquettes of
a cell. -/
noncomputable def towerPlaquetteChart (n m j : ℕ) (hj : j ≤ n + 1) :
    @FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1)))
      ((Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1 - j))))
      ((Fin 4 × Fin 4) × Site (P.levelSize n m j)) _ (P.towerPlaquetteAction n m j) :=
  letI := P.towerSiteAction n m j
  (P.towerChart n m j hj).prodSnd (Fin 4 × Fin 4)

/-- **The symbol of the curvature `∂` of the fine lattice** (Supplement `S-sec:symbols`,
"Symbols"), on the cells `{0, …, L^{n+1} - 1}^4` of the top lattice `T^{(n+1)}`: the curvature
symbol of the boxes at the spacing `1` (`boxCurvatureSymbol`),
`(c(p) w)_{μν} = ∂_μ w_ν - ∂_ν w_μ` with the twisted differences `∂_μ` of the cell (`boxDiff`). -/
def curvatureSymbol (n : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  haveI := P.neZero_pow (n + 1)
  boxCurvatureSymbol (L ^ (n + 1)) 1 p

/-- **The symbol of the curvature is the symbol of its limit kernel**
(`kernelSymbol_stencilKernel_eq_boxStencilSymbol`, `boxStencilSymbol_unitShift_d1Coeff`), in the
charts of the cells, summed over a finite set of translations off which the kernel vanishes. -/
theorem exists_curvatureSymbol_eq_kernelSymbol (n : ℕ) :
    ∃ S : Finset (Fin 4 → ℤ),
      (∀ k ∉ S, stencilKernel (L ^ (n + 1 - 0))
        (fun (t : Fin 4 → Fin (L ^ (n + 1 - 0))) μ ↦ blockOffset _ (t μ)) Prod.fst
        (fun (b : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1 - 0)))) μ ↦ blockOffset _ (b.2 μ))
        (unitShift 1) (fun r b i ↦ d1Coeff r b i • (LinearMap.id : 𝔤ᶜ →ₗ[ℂ] 𝔤ᶜ)) k = 0) ∧
      P.curvatureSymbol n = kernelSymbol S (stencilKernel (L ^ (n + 1 - 0))
        (fun (t : Fin 4 → Fin (L ^ (n + 1 - 0))) μ ↦ blockOffset _ (t μ)) Prod.fst
        (fun (b : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1 - 0)))) μ ↦ blockOffset _ (b.2 μ))
        (unitShift 1) (fun r b i ↦ d1Coeff r b i • (LinearMap.id : 𝔤ᶜ →ₗ[ℂ] 𝔤ᶜ))) := by
  have := P.neZero_pow (n + 1 - 0)
  have ho (t : Fin 4 → Fin (L ^ (n + 1 - 0))) (μ : Fin 4) : blockOffset _ (t μ) =
      (t μ : ℤ) + (fun _ ↦ -(((L ^ (n + 1 - 0) - 1) / 2 : ℕ) : ℤ)) μ := by
    simp [blockOffset, sub_eq_add_neg]
  obtain ⟨S, hS⟩ := exists_finset_stencilKernel_eq_zero (NeZero.ne (L ^ (n + 1 - 0)))
    (fun (t : Fin 4 → Fin (L ^ (n + 1 - 0))) μ ↦ blockOffset _ (t μ)) Prod.fst
    (o' := fun (b : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1 - 0)))) μ ↦ blockOffset _ (b.2 μ))
    ((Set.finite_range _).subset (Set.range_comp_subset_range Prod.snd
      fun (t : Fin 4 → Fin (L ^ (n + 1 - 0))) μ ↦ blockOffset _ (t μ))) (unitShift 1)
    (fun r b i ↦ d1Coeff r b i • (LinearMap.id : 𝔤ᶜ →ₗ[ℂ] 𝔤ᶜ))
  refine ⟨S, hS, funext fun p ↦ ?_⟩
  rw [kernelSymbol_stencilKernel_eq_boxStencilSymbol ho _ (fun b μ ↦ (b.2 μ : ℤ))
    (fun b μ ↦ ho b.2 μ) _ _ hS]
  have h := boxStencilSymbol_unitShift_d1Coeff (V := 𝔤ᶜ) (L ^ (n + 1)) 1 p
  simp only [inv_one, one_smul, Complex.ofReal_one] at h
  exact h.symm

/-- **The symbol of the curvature is periodic** modulo `2πℤ^4`. -/
theorem curvatureSymbol_add_of_mem_cubicLattice (n : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    P.curvatureSymbol n (p + ℓ) = P.curvatureSymbol n p := by
  obtain ⟨S, -, hsym⟩ := P.exists_curvatureSymbol_eq_kernelSymbol n
  rw [hsym, kernelSymbol_add_of_mem_cubicLattice _ _ _ hℓ]

/-- **The symbol of the curvature is continuous**. -/
theorem continuous_curvatureSymbol (n : ℕ) : Continuous (P.curvatureSymbol n) := by
  obtain ⟨S, -, hsym⟩ := P.exists_curvatureSymbol_eq_kernelSymbol n
  rw [hsym]
  exact continuous_kernelSymbol S _

/-- **The fibres of the curvature are its symbol** (Supplement `S-sec:symbols`, "Symbols"):
along the chain, the fibre of the complex extension of the curvature `∂` of the fine lattice at
the plane wave of a label `q`, read on the cells of `T^{(n+1)}`, is eventually `curvatureSymbol`
at the momentum of `q`.  The extension is the stencil `d1Coeff` (`extendHom_curvatureL2`), whose
limit kernel (`hasLimitKernel_stencilOp`) has the explicit symbol (`boxCurvatureSymbol`). -/
theorem hasFibreSymbol_curvatureL2 (n : ℕ) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm ((Fin 4 × Fin 4) × Site (P.levelSize n m 0)))
        (curvatureL2 G.lieInput_of_compactSpace)) (P.curvatureSymbol n) := by
  have := P.neZero_pow (n + 1 - 0)
  simp only [extendHom_curvatureL2]
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  obtain ⟨S, hS, hsym⟩ := P.exists_curvatureSymbol_eq_kernelSymbol n
  rw [hsym]
  exact (hasLimitKernel_stencilOp hK (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerChart_isAffineIntChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerChart_isAffineIntChart n m 0 (Nat.zero_le _)) _ _).hasFibreSymbol hK hS

/-- **The symbol of the Hessian `𝐇(1)`** of the fine lattice (Supplement `S-sec:symbols`,
"Symbols"), on the cells of the top lattice: `h(p) = ½ c(p)^* c(p)`, `c = curvatureSymbol`, the
adjoint for the extended inner products of the cells (`𝐇(1) = ½ ∂ᵀ∂`,
`levelHessian_one_eq_smul_adjoint_comp_curvatureL2`). -/
def hessianSymbol (n : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  (1 / 2 : ℂ) • ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
    (cellForm ((Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))))) (P.curvatureSymbol n p) ∘ₗ
      P.curvatureSymbol n p)

/-- **The fibres of the Hessian `𝐇(1)` are `h(p) = ½ c(p)^* c(p)`** (Supplement `S-sec:symbols`,
"Symbols"): `𝐇(1) = ½ ∂ᵀ∂` (`levelHessian_one_eq_smul_adjoint_comp_curvatureL2`), and the fibres
of `∂` are `c` (`hasFibreSymbol_curvatureL2`, `HasFibreSymbol.adjoint_comp`). -/
theorem hasFibreSymbol_levelHessian_one (n : ℕ) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0))))
      (P.hessianSymbol n) := by
  have h := (HasFibreSymbol.adjoint_comp _ _ _ (P.hasFibreSymbol_curvatureL2 n)
    (P.hasFibreSymbol_curvatureL2 n)
    (.of_forall fun m ↦ isIntertwiningMap_curvatureL2 _ (P.towerTranslationHom n m 0))
    (.of_forall fun m ↦ isIntertwiningMap_curvatureL2 _ (P.towerTranslationHom n m 0))).smul
    (1 / 2 : ℂ)
  simp only [RealForm.extendHom_self] at h
  unfold hessianSymbol
  simp only [levelHessian_one_eq_smul_adjoint_comp_curvatureL2, RealForm.extendHom_self,
    RealForm.extend_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  exact h

/-- **The symbol of the Hessian is periodic** modulo `2πℤ^4`
(`curvatureSymbol_add_of_mem_cubicLattice`). -/
theorem hessianSymbol_add_of_mem_cubicLattice (n : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    P.hessianSymbol n (p + ℓ) = P.hessianSymbol n p := by
  simp only [hessianSymbol, P.curvatureSymbol_add_of_mem_cubicLattice n p hℓ]

/-- **The symbol of the Hessian is continuous** (`continuous_curvatureSymbol`,
`RealForm.continuous_adjoint`). -/
theorem continuous_hessianSymbol (n : ℕ) : Continuous (P.hessianSymbol n) :=
  continuous_const_smul (1 / 2 : ℂ) |>.comp <|
    ((RealForm.continuous_adjoint _ _).comp (P.continuous_curvatureSymbol n)).linearMap_comp
      (P.continuous_curvatureSymbol n)

/-- **`h` is the only continuous periodic symbol of `𝐇(1)`** (`HasFibreSymbol.unique`): the
symbols are fixed by the operators on the momenta of the tori, which are dense. -/
theorem eq_hessianSymbol_of_hasFibreSymbol (n : ℕ)
    {h : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hh : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)))) h)
    (hhc : Continuous h)
    (hhper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, h (p + ℓ) = h p) :
    h = P.hessianSymbol n :=
  hh.unique (P.tendsto_chainScales_cellNum n (n + 1)) (P.hasFibreSymbol_levelHessian_one n) hhc
    (P.continuous_hessianSymbol n) hhper fun _ hℓ p ↦ P.hessianSymbol_add_of_mem_cubicLattice n p hℓ

/-- **The symbol of the Hessian is positive**: `⟨v, h(p) v⟩ = ½ ‖c(p) v‖²` for the extended inner
product of the cell, the norm of `c(p) v` being that of its real and imaginary parts
(`RealForm.sesqExtend_adjoint_comp_self_apply`). -/
theorem sesqExtend_hessianSymbol_apply_self (n : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    (v : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).sesqExtend (innerₗ _) v
        (P.hessianSymbol n p v) =
      ((‖(cellForm ((Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))))).reHom
          (P.curvatureSymbol n p v)‖ ^ 2 +
        ‖(cellForm ((Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))))).imHom
          (P.curvatureSymbol n p v)‖ ^ 2) / 2 : ℝ) := by
  rw [hessianSymbol, LinearMap.smul_apply, LinearMap.map_smulₛₗ, LinearMap.comp_apply,
    RealForm.sesqExtend_adjoint_comp_self_apply]
  simp only [map_div₀, map_one, map_ofNat, smul_eq_mul]
  push_cast
  ring

/-- **The null vectors of the form of `h(p)` are the kernel of `c(p)`**: `⟨v, h(p) v⟩ = 0` iff
`c(p) v = 0` (`RealForm.sesqExtend_inner_self_eq_zero`). -/
theorem sesqExtend_hessianSymbol_apply_self_eq_zero_iff (n : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    (v : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).sesqExtend (innerₗ _) v
        (P.hessianSymbol n p v) = 0 ↔ P.curvatureSymbol n p v = 0 := by
  rw [hessianSymbol, LinearMap.smul_apply, LinearMap.map_smulₛₗ, LinearMap.comp_apply,
    ← (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).isAdjointPair_adjoint
      (cellForm ((Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))))), smul_eq_zero,
    RealForm.sesqExtend_inner_self_eq_zero]
  simp

/-- **The kernel of `h(p)` is the kernel of `c(p)`** (`RealForm.ker_adjoint_comp_self`). -/
theorem ker_hessianSymbol (n : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    LinearMap.ker (P.hessianSymbol n p) = LinearMap.ker (P.curvatureSymbol n p) := by
  rw [hessianSymbol, LinearMap.ker_smul _ _ (by norm_num), RealForm.ker_adjoint_comp_self]

/-- **Off the periods the kernel of the symbol of the Hessian is the range of the symbol of the
gradient** (Supplement `S-sec:symbols`, "Cosets": "the kernel of `h` on `(ran D)^⊥` consists of
harmonic `1`-forms, which are constant"; read on one fibre): at `p ≢ 0` modulo `2π`,
`ker h(p) = ker c(p) = ran d(p)`, `d = levelGaugeSymbol` the symbol of the gradient `D̄_0(1)`, by
the twisted Poincaré lemma on the cell (`ker_boxCurvatureSymbol_eq_range_boxGradientSymbol`). -/
theorem ker_hessianSymbol_eq_range_levelGaugeSymbol (n : ℕ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∉ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    LinearMap.ker (P.hessianSymbol n p) = LinearMap.range (P.levelGaugeSymbol n 0 p) := by
  have := P.neZero_pow (n + 1)
  rw [ker_hessianSymbol, curvatureSymbol, levelGaugeSymbol]
  simp only [pow_zero, Complex.ofReal_one]
  exact ker_boxCurvatureSymbol_eq_range_boxGradientSymbol one_ne_zero hp

end ZeroCouplingSetting

end CoreLean.WilsonLoop
