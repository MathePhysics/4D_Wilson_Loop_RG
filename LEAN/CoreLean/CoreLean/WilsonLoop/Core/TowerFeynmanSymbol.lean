module

public import CoreLean.WilsonLoop.Core.CosetFeynmanGauge
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.HessianNearOne
public import CoreLean.WilsonLoop.Core.LaplacianFibreSymbol
public import CoreLean.WilsonLoop.Core.LevelOperatorsSpacing
public import CoreLean.WilsonLoop.Core.TowerPropagatorSymbol
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormProdSnd

/-!
# The symbol of the Feynman operator of the cosets at `U = 1`

Supplement `S-eq:feynman-functional` and `S-sec:symbols` ("Cosets", "Symbols"): "At `U = 1` both
`𝐇 + D_U D_Uᵀ` and `D_Uᵀ D_U` are the lattice Laplacian, with the symbol `s(ℓ)` on each
component."

On every torus, the complex extension of the Hodge Laplacian `𝐇(1) + D(1) D(1)ᵀ` of the
`𝔤`-valued `1`-forms is the Laplacian `D(1)ᵀ D(1)` of the `0`-forms acting on each component
(`extend_levelHessian_one_add_covariantDerivative_comp_adjoint_one`,
`LinearMap.prodSndMap`): `𝐇(1) = ∂ᵀ ∂` (`RetainedUnit.hessLin_oneC`) and the commutator term of
the Weitzenböck identity vanishes at `U = 1` (`Kop_one`).

So, along the chain, the fibres of the Feynman operator of the cosets at `U = 1`,
`Δ̃(1) = 𝐇(1) + D(1) D(1)ᵀ + Q₀` (`chainCosetFeynmanOperator`, `cosetFeynmanOperator_one`), at the
plane waves of the labels `q' ∉ ℤq` are the symbol `σ(p')^* σ(p')` of the Laplacian of the fine
lattice on each component (`levelFeynmanSymbol`), `σ` the symbol of the gradient of the fine
lattice in the cells of the top lattice (`levelGaugeSymbol`), the projection `Q₀` onto the coset
`ℤq` vanishing on these fibres.  The symbol is positive definite at `p ≢ 0`: `σ(p)` is injective
there (`levelGaugeSymbol_injective`), a field of the cell killed by `σ(p)` being constant on the
cell and multiplied by `e^{ip_μ}` across its faces.
This is the curl–div positivity of `S-sec:symbols` ("Cosets": "on a nonzero fibre … `h` is
positive on `(ran D)^⊥`") read on the symbols: a field of the cell in the kernels of the curl and
of the divergence at `p ≢ 0` vanishes.

## Main definitions

* `ZeroCouplingSetting.levelFeynmanSymbol P n p`: `σ(p)^* σ(p)` on each component of the fields
  of the cell of the bonds of the fine lattice.

## Main statements

* `extend_levelHessian_one_add_covariantDerivative_comp_adjoint_one`: `𝐇(1) + D(1) D(1)ᵀ` is the
  Laplacian of the components, on every torus;
  `extend_smul_levelHessian_one_add_covariantDerivative_comp_adjoint_one`, at the spacing `a`.
* `ZeroCouplingSetting.isPosDef_levelFeynmanSymbol`: the symbol is positive definite at `p ≢ 0`.
* `ZeroCouplingSetting.hasFibreSymbol_smul_levelHessian_add_chainLevelGaugeAction_comp_adjoint_one`:
  at every level `j ≤ n + 1`, `σ(p)^* σ(p)` on each component is the symbol of
  `a_j⁻² 𝐇(1) + D̄_j(1) D̄_j(1)ᵀ`, `a_j = L^j`.
* `ZeroCouplingSetting.hasFibreSymbol_chainGaugeInvariantHessian_one_add_comp_adjoint`,
  `ZeroCouplingSetting.add_comp_adjoint_levelGaugeSymbol_eq_levelFeynmanSymbol`: it is the symbol
  of `𝐇(1) + D(1) D(1)ᵀ` along the chain, and `h(p) + σ(p) σ(p)^*` for every continuous periodic
  symbol `h` of `𝐇(1)`.
* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one`: it is
  the symbol of the Feynman operator of the cosets at `U = 1` along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:feynman-functional`, `S-sec:symbols` ("Cosets",
  "Symbols").
* Core `def:hessian`, `lem:current-expansion`(ii).
-/

@[expose] public section

open Filter Representation
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-! ### The Hodge Laplacian at `U = 1` on a torus -/

section Torus

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} (hG : G.LieInput)

/-- **At `U = 1` the Hodge Laplacian of the `1`-forms is the Laplacian of their components**
(Supplement `S-eq:feynman-functional`: "At `U = 1` both `𝐇 + D_U D_Uᵀ` and `D_Uᵀ D_U` are the
lattice Laplacian, with the symbol `s(ℓ)` on each component"): on the `𝔤^c`-valued `1`-forms of
every torus, the complex extension of `𝐇(1) + D(1) D(1)ᵀ` is that of `D(1)ᵀ D(1)` acting on each
component (`LinearMap.prodSndMap`).  The Hessian at `U = 1` is `∂ᵀ ∂` (`hessLin_one_apply`), and
`∂ᵀ ∂ + ∂ ∂ᵀ - Δ` is the commutator term `𝖪(1)` of the Weitzenböck identity, which vanishes
(`Kop_one`). -/
theorem extend_levelHessian_one_add_covariantDerivative_comp_adjoint_one :
    (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2).extend
        (levelHessian hG (1 : Config N n) + covariantDerivative hG 1 (1 : Config N n) ∘ₗ
          (covariantDerivative hG 1 (1 : Config N n)).adjoint) =
      LinearMap.prodSndMap ℂ (Fin 4)
        ((RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2).extend
          ((covariantDerivative hG 1 (1 : Config N n)).adjoint ∘ₗ
            covariantDerivative hG 1 (1 : Config N n))) := by
  have hD := extend_covariantDerivative_one (N := N) (n := n) hG 1
  have hDs := extendHom_adjoint_covariantDerivative_one (N := N) (n := n) hG 1
  simp only [Complex.ofReal_one, inv_one, one_smul] at hD hDs
  rw [RealForm.extend_add, extend_levelHessian_one, ← RealForm.extendHom_self,
    ← RealForm.extendHom_self, RealForm.extendHom_comp _
      (RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2),
    RealForm.extendHom_comp _ (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2),
    hD, hDs]
  refine LinearMap.ext fun F ↦ funext fun b ↦ Subtype.ext ?_
  set A : Form1 N n := fun μ x ↦ (F (μ, x) : Matrix (Fin N) (Fin N) ℂ)
  -- the three operators, read on the matrices
  have hH : ((scalarStencilOp ℂ (fun q μ ↦ (hessShift q μ : ZMod n)) hessCoeff F b :
      G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) =
        hessLin 1 hG one_ne_zero (1 : Config N n) A b.1 b.2 := by
    rw [hessLin_one_apply]
    simp only [scalarStencilOp_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, A]
  have hDs (F' : Fin 4 × Site n → G.lieCSubmodule hG) (x : Site n) :
      ((scalarStencilOp ℂ (fun r μ ↦ (unitShift (-1) r μ : ZMod n)) ds1Coeff F' ((), x) :
        G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) =
        Ds1 1 (1 : Config N n) (fun μ y ↦ (F' (μ, y) : Matrix (Fin N) (Fin N) ℂ)) x := by
    have h := Ds1_one_apply (N := N) 1 (fun μ y ↦ (F' (μ, y) : Matrix (Fin N) (Fin N) ℂ)) x
    simp only [Complex.ofReal_one, inv_one, one_smul] at h
    rw [h]
    simp only [scalarStencilOp_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  have hD (l : Unit × Site n → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) :
      ((scalarStencilOp ℂ (fun p μ ↦ (unitShift 1 p μ : ZMod n)) d0Coeff l (μ, x) :
        G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) =
        SequenceOperators.D0L 1 (1 : Config N n)
          (fun y ↦ (l ((), y) : Matrix (Fin N) (Fin N) ℂ)) μ x := by
    have h := D0L_one_apply (N := N) 1 (fun y ↦ (l ((), y) : Matrix (Fin N) (Fin N) ℂ)) μ x
    simp only [Complex.ofReal_one, inv_one, one_smul] at h
    rw [h]
    simp only [scalarStencilOp_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  obtain ⟨μ, x⟩ := b
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.prodSndMap_apply, Pi.add_apply,
    Submodule.coe_add, LinearMap.funLeft_apply, hH, hD, hDs]
  -- the Weitzenböck identity at `U = 1`: `∂ᵀ ∂ A + ∂ ∂ᵀ A = Δ A` componentwise
  have hK := congrFun (congrFun (Kop_one 1 A) μ) x
  rw [Kop, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at hK
  have h1 : (1 : Config N n) = RelativeAverage.oneC := rfl
  rw [h1, RetainedUnit.hessLin_oneC hG one_ne_zero, ← h1]
  exact hK

/-- **The Hodge Laplacian at the spacing `a`** (Supplement `S-eq:feynman-functional`): the complex
extension of `a⁻² 𝐇(1) + D(1) D(1)ᵀ`, `D` the covariant derivative at the spacing `a`, is
`D(1)ᵀ D(1)` acting on each component: both sides are `a⁻²` times those of
`extend_levelHessian_one_add_covariantDerivative_comp_adjoint_one`
(`covariantDerivative_ofReal_eq_inv_smul`). -/
theorem extend_smul_levelHessian_one_add_covariantDerivative_comp_adjoint_one (a : ℝ) :
    (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2).extend
        (a⁻¹ ^ 2 • levelHessian hG (1 : Config N n) +
          covariantDerivative hG (a : ℂ) (1 : Config N n) ∘ₗ
            (covariantDerivative hG (a : ℂ) (1 : Config N n)).adjoint) =
      LinearMap.prodSndMap ℂ (Fin 4)
        ((RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2).extend
          ((covariantDerivative hG (a : ℂ) (1 : Config N n)).adjoint ∘ₗ
            covariantDerivative hG (a : ℂ) (1 : Config N n))) := by
  rw [covariantDerivative_ofReal_eq_inv_smul, map_smulₛₗ, conj_trivial, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← sq,
    ← smul_add, RealForm.extend_smul, RealForm.extend_smul, map_smul,
    extend_levelHessian_one_add_covariantDerivative_comp_adjoint_one]

end Torus

/-! ### The symbol along the chain -/

namespace ZeroCouplingSetting

open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The symbol of the Feynman operator of the cosets at `U = 1`** (Supplement
`S-eq:feynman-functional`, `S-sec:symbols`): `σ(p)^* σ(p)` (`levelLaplacianSymbol`), `σ` the
symbol of the gradient of the fine lattice in the cells of the top lattice (`levelGaugeSymbol`),
acting on each component of the fields of the cell `Fin 4 × (Fin 4 → Fin L^{n+1})` of the bonds
(`LinearMap.prodSndMap`): the Laplacian of the components.

Implementation note: the cell is typed `Fin (L ^ (n + 1))`, the cell `Fin (L ^ (n + 1 - j))` of
the level `j = 0`, with which it is definitionally equal, so that the symbol composes with those
of the other levels. -/
def levelFeynmanSymbol (n : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  LinearMap.prodSndMap ℂ (Fin 4) (P.levelLaplacianSymbol n 0 p)

/-- **The symbol of the Feynman operator of the cosets is positive definite at `p ≢ 0`** for the
extended inner product of the cells: the symbol `σ(p)` of the gradient is injective there
(`levelGaugeSymbol_injective`), so `σ(p)^* σ(p)` is positive definite
(`RealForm.isPosDef_adjoint_comp_self`), and so is its action on each component
(`RealForm.IsPosDef.prodSndMap`).  This is the positivity of `S-sec:symbols` ("Cosets"): a field
of the cell in the kernels of the curl and of the divergence at `p ≢ 0` vanishes. -/
theorem isPosDef_levelFeynmanSymbol (n : ℕ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsPosDef (P.levelFeynmanSymbol n p) :=
  (RealForm.isPosDef_adjoint_comp_self _
    (P.levelGaugeSymbol_injective n 0 (momentumDist_pos_iff.1 hp))).prodSndMap

/-- **The symbol of the Feynman operator of the cosets is invertible at `p ≢ 0`**
(`isPosDef_levelFeynmanSymbol`). -/
theorem isUnit_levelFeynmanSymbol (n : ℕ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) : IsUnit (P.levelFeynmanSymbol n p) :=
  (P.isPosDef_levelFeynmanSymbol n hp).isUnit

/-- **The symbol of the Feynman operator of the cosets is periodic** modulo `2πℤ^4`
(`levelLaplacianSymbol_add_of_mem_cubicLattice`). -/
theorem levelFeynmanSymbol_add_of_mem_cubicLattice (n : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    P.levelFeynmanSymbol n (p + ℓ) = P.levelFeynmanSymbol n p := by
  rw [levelFeynmanSymbol, P.levelLaplacianSymbol_add_of_mem_cubicLattice n 0 p hℓ,
    levelFeynmanSymbol]

/-- **The symbol of the Feynman operator of the cosets is continuous**, in the module topology of
the operators on the cells (`continuous_levelLaplacianSymbol`, the slice map
`LinearMap.prodSndMap` being linear). -/
theorem continuous_levelFeynmanSymbol (n : ℕ)
    [TopologicalSpace (Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ))] :
    Continuous (P.levelFeynmanSymbol n) := by
  have := IsModuleTopology.toContinuousAdd ℂ
    (Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ))
  exact (IsModuleTopology.continuous_of_linearMap (LinearMap.prodSndMap ℂ (Fin 4))).comp
    (P.continuous_levelLaplacianSymbol n 0)

/-- **The symbol of the Hodge Laplacian of a level is the Laplacian of the components** (Supplement
`S-eq:feynman-functional`: "At `U = 1` both `𝐇 + D_U D_Uᵀ` and `D_Uᵀ D_U` are the lattice
Laplacian"; `S-sec:symbols`, "Symbols"): at every level `j ≤ n + 1` of the chain, the fibres of
the complex extension of `a_j⁻² 𝐇(1) + D̄_j(1) D̄_j(1)ᵀ`, `a_j = L^j`, in the charts of the bonds
are eventually `σ(p)^* σ(p)` (`levelLaplacianSymbol`) on each component.  The operator is
`D̄_j(1)ᵀ D̄_j(1)` on the components
(`extend_smul_levelHessian_one_add_covariantDerivative_comp_adjoint_one`), whose fibres are those of
`D̄_j(1)ᵀ D̄_j(1)` on each component (`blochFibre_prodSndMap`,
`hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`). -/
theorem hasFibreSymbol_smul_levelHessian_add_chainLevelGaugeAction_comp_adjoint_one (n j : ℕ)
    (hj : j ≤ n + 1) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
        (((L : ℝ) ^ j)⁻¹ ^ 2 • levelHessian G.lieInput_of_compactSpace 1 +
          P.chainLevelGaugeAction n m 1 j ∘ₗ (P.chainLevelGaugeAction n m 1 j).adjoint))
      fun p ↦ LinearMap.prodSndMap ℂ (Fin 4) (P.levelLaplacianSymbol n j p) := by
  filter_upwards [P.hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one n j hj] with m hm q
  rw [P.chainLevelGaugeAction_one hj,
    extend_smul_levelHessian_one_add_covariantDerivative_comp_adjoint_one,
    ← P.chainLevelGaugeAction_one hj, towerBondChart, blochFibre_prodSndMap, hm q]
  rfl

/-- **The symbol of `𝐇(1) + D(1) D(1)ᵀ` on the fine lattice**: along the chain, the fibres of the
complex extension of `h(1) + D̄_0(1) D̄_0(1)ᵀ` in the charts of the bonds are eventually
`levelFeynmanSymbol`, the case `j = 0` of
`hasFibreSymbol_smul_levelHessian_add_chainLevelGaugeAction_comp_adjoint_one`. -/
theorem hasFibreSymbol_chainGaugeInvariantHessian_one_add_comp_adjoint (n : ℕ) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
        (P.chainGaugeInvariantHessian n m 1 +
          P.chainLevelGaugeAction n m 1 0 ∘ₗ (P.chainLevelGaugeAction n m 1 0).adjoint))
      (P.levelFeynmanSymbol n) := by
  have h := P.hasFibreSymbol_smul_levelHessian_add_chainLevelGaugeAction_comp_adjoint_one n 0
    (Nat.zero_le _)
  simp only [pow_zero, inv_one, one_pow, one_smul,
    ← P.chainGaugeInvariantHessian_one_eq_levelHessian] at h
  exact h

/-- **`h(p) + σ(p) σ(p)^*` is the Laplacian of the components** at every momentum (Supplement
`S-eq:feynman-functional`, `S-sec:symbols`, "Symbols"): for a continuous periodic symbol `h` of
`h(1)` along the chain, with `σ = levelGaugeSymbol` the symbol of `D̄_0(1)`, the symbol
`h(p) + σ(p) σ(p)^*` of `h(1) + D̄_0(1) D̄_0(1)ᵀ` is `levelFeynmanSymbol`: both are continuous
periodic symbols of the same operators
(`hasFibreSymbol_chainGaugeInvariantHessian_one_add_comp_adjoint`), and such a symbol is unique
(`HasFibreSymbol.unique`). -/
theorem add_comp_adjoint_levelGaugeSymbol_eq_levelFeynmanSymbol (n : ℕ)
    {sh : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hh : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) sh)
    (hhc : Continuous sh) (hhp : MomentumPeriodic sh) (p : EuclideanSpace ℝ (Fin 4)) :
    sh p + P.levelGaugeSymbol n 0 p ∘ₗ (cellForm (Fin 4 → Fin (L ^ (n + 1)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))) (P.levelGaugeSymbol n 0 p) =
        P.levelFeynmanSymbol n p := by
  have hD := P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _)
  have hDa := P.hasFibreSymbol_adjoint_chainLevelGaugeAction_one n 0 (Nat.zero_le _)
  have h₁ := hh.add (hDa.comp hD (.of_forall fun _ ↦
    P.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one (Nat.zero_le _)))
  simp only [complexChainGaugeInvariantHessian, complexChainLevelGaugeAction,
    ← RealForm.extendHom_comp, RealForm.extendHom_self, ← RealForm.extend_add] at h₁
  refine congrFun (h₁.unique (P.tendsto_chainScales_cellNum n (n + 1))
    (P.hasFibreSymbol_chainGaugeInvariantHessian_one_add_comp_adjoint n)
    (hhc.add ((P.continuous_levelGaugeSymbol n 0).linearMap_comp
      (P.continuous_adjoint_levelGaugeSymbol n 0)))
    (P.continuous_levelFeynmanSymbol n) (fun ℓ hℓ q ↦ ?_)
    fun ℓ hℓ q ↦ P.levelFeynmanSymbol_add_of_mem_cubicLattice n q hℓ) p
  simp only [hhp ℓ hℓ q, P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 q hℓ]

/-- **The symbol of the Feynman operator of the cosets at `U = 1`** (Supplement
`S-eq:feynman-functional`, `S-sec:symbols`, "Cosets", "Symbols"): along the chain, the fibre of
the complex extension of `Δ̃(1) = 𝐇(1) + D(1) D(1)ᵀ + Q₀` (`chainCosetFeynmanOperator`,
`cosetFeynmanOperator_one`) at the plane wave of a label `q' ∉ ℤq` is eventually
`levelFeynmanSymbol`: `𝐇(1) + D(1) D(1)ᵀ` has that symbol
(`hasFibreSymbol_chainGaugeInvariantHessian_one_add_comp_adjoint`), and the projection `Q₀`
onto the coset `ℤq` vanishes on the fibre (`blochFibre_extend_realBlochProj_blochPair_zero`). -/
theorem isTorusSymbolAlong_blochFibre_extend_chainCosetFeynmanOperator_one (n : ℕ) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m 0 (Nat.zero_le _))
        (P.towerBondChart n m 0 (Nat.zero_le _)) (planeWave q')
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
          (P.chainCosetFeynmanOperator n m (AddMonoidHom.id _) (planeWave q) 1)))
      fun p' _ ↦ P.levelFeynmanSymbol n p' where
  periodic_left ℓ hℓ p' _ := P.levelFeynmanSymbol_add_of_mem_cubicLattice n p' hℓ
  periodic_right _ _ _ _ := rfl
  continuousOn := ((P.continuous_levelFeynmanSymbol n).comp continuous_fst).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [P.hasFibreSymbol_chainGaugeInvariantHessian_one_add_comp_adjoint n]
      with m hm q q' ⟨_, hq'⟩
    have h₀ := blochFibre_extend_realBlochProj_blochPair_zero
      (P.towerBondChart n m 0 (Nat.zero_le _))
      (ρ := P.levelBondRep n m (AddMonoidHom.id _) 0)
      (e := cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (isComplexification_bondTranslationRep (P.towerTranslationHom n m 0) _) hq'
    have hD : P.chainLevelGaugeAction n m 1 0 =
        covariantDerivative G.lieInput_of_compactSpace 1 1 := by
      rw [P.chainLevelGaugeAction_one (Nat.zero_le _)]
      simp
    rw [chainCosetFeynmanOperator, towerConfig, Config.cast_one, cosetFeynmanOperator_one,
      cosetFeynmanGaugeOperator, RealForm.extend_add, blochFibre_add, h₀, add_zero, ← hD,
      ← P.chainGaugeInvariantHessian_one_eq_levelHessian]
    exact (hm q').symm

end ZeroCouplingSetting

end CoreLean.WilsonLoop
