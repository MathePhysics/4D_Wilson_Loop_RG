module

public import CoreLean.WilsonLoop.Core.LevelCosetCovariance
public import CoreLean.WilsonLoop.Core.OneLoopSymbol
public import CoreLean.WilsonLoop.Core.TowerGradientSymbol
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The symbol of the propagator of the cosets at `U = 1`

Supplement `S-sec:symbols` ("Cosets": "inverses, projections, and Schur complements are taken
fibrewise"; "Symbols") and `S-prop:top-level`: the Laplacian of the cosets of the level `j`,
`Γ₀(1) = D̄_j(1)ᵀ D̄_j(1) + P₀` with the projection `P₀` onto the coset `ℤp`
(`cosetLevelLaplacian`), is invertible, and along the chain the fibres of its inverse at the plane
waves `ψ_{q'}`, `q' ∉ ℤq`, are `(σ(p')^* σ(p'))⁻¹` at the momentum `p'` of `q'`, `σ` the symbol of
`D̄_j(1)` (`levelGaugeSymbol`): `σ(p')^* σ(p')` is the symbol of `D̄_j(1)ᵀ D̄_j(1)`
(`hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`), invertible at `p' ≢ 0` since `σ(p')` is
injective there (`levelGaugeSymbol_injective`, `RealForm.ker_adjoint_comp_self`), and its inverse
is periodic and continuous off `p' ≡ 0` (`continuous_levelGaugeSymbol`,
`RealForm.continuous_adjoint`, `Module.End.continuousAt_ringInverse`).

## Main definitions

* `ZeroCouplingSetting.levelLaplacianSymbol P n j p`: `σ(p)^* σ(p)`.

## Main statements

* `ZeroCouplingSetting.isUnit_levelLaplacianSymbol`: it is invertible at `p ≢ 0`.
* `ZeroCouplingSetting.continuous_adjoint_levelGaugeSymbol`,
  `ZeroCouplingSetting.continuous_levelLaplacianSymbol`: `σ^*` and `σ^*σ` are continuous.
* `ZeroCouplingSetting.isIntertwiningMap_cosetLevelLaplacian_one`: `Γ₀(1)` commutes with all the
  translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.continuousOn_ringInverse_levelLaplacianSymbol`: its inverse is continuous
  off `p ≡ 0`.
* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_ringInverse_cosetLevelLaplacian_one`:
  `(σ^*σ)⁻¹` is the symbol of the propagator `Γ₀(1)⁻¹` along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-prop:top-level`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The symbol of the Laplacian `D̄_j(1)ᵀ D̄_j(1)` of the level `j`**: `σ(p)^* σ(p)`, `σ` the
symbol of `D̄_j(1)` (`levelGaugeSymbol`) and `σ^*` its adjoint for the extended inner products of
the cells (`hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`). -/
def levelLaplacianSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p) ∘ₗ
    P.levelGaugeSymbol n j p

/-- **The symbol of the Laplacian of the level is invertible at `p ≢ 0`**: it has the kernel of
`σ(p)` (`RealForm.ker_adjoint_comp_self`), which is trivial there
(`levelGaugeSymbol_injective`). -/
theorem isUnit_levelLaplacianSymbol (n j : ℕ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) : IsUnit (P.levelLaplacianSymbol n j p) := by
  rw [levelLaplacianSymbol, LinearMap.isUnit_iff_ker_eq_bot, RealForm.ker_adjoint_comp_self,
    LinearMap.ker_eq_bot]
  exact P.levelGaugeSymbol_injective n j (momentumDist_pos_iff.1 hp)

/-- **The symbol of the Laplacian of the level is periodic** modulo `2πℤ^4`
(`levelGaugeSymbol_add_of_mem_cubicLattice`). -/
theorem levelLaplacianSymbol_add_of_mem_cubicLattice (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    P.levelLaplacianSymbol n j (p + ℓ) = P.levelLaplacianSymbol n j p := by
  simp only [levelLaplacianSymbol, P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ]

/-- **The adjoint of the symbol of `D̄_j(1)` is continuous**, in the module topologies of the
operators between the cells: `σ` is continuous (`continuous_levelGaugeSymbol`) and the adjoint is
conjugate linear, hence continuous (`RealForm.continuous_adjoint`). -/
theorem continuous_adjoint_levelGaugeSymbol (n j : ℕ)
    [TopologicalSpace (((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [IsModuleTopology ℂ (((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [TopologicalSpace ((Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [IsModuleTopology ℂ ((Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))] :
    Continuous fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p) := by
  have := IsModuleTopology.toContinuousAdd ℂ (((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))
  exact (RealForm.continuous_adjoint _ _).comp (P.continuous_levelGaugeSymbol n j)

/-- **The symbol of the Laplacian of the level is continuous**, in the module topology of the
operators on the cells: `σ` and `σ^*` are continuous (`continuous_levelGaugeSymbol`,
`continuous_adjoint_levelGaugeSymbol`), and so is the composition
(`LinearMap.continuous_uncurry_comp`), in the module topologies of the spaces of operators
between the cells. -/
theorem continuous_levelLaplacianSymbol (n j : ℕ)
    [TopologicalSpace (Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [IsModuleTopology ℂ (Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))] :
    Continuous (P.levelLaplacianSymbol n j) := by
  open scoped LinearMap.ModuleTopology in
  exact LinearMap.continuous_uncurry_comp.comp
    ((P.continuous_adjoint_levelGaugeSymbol n j).prodMk (P.continuous_levelGaugeSymbol n j))

/-- **The inverse of the symbol of the Laplacian of the level is continuous off `p ≡ 0`**
(`continuous_levelLaplacianSymbol`, `isUnit_levelLaplacianSymbol`,
`ContinuousOn.moduleEnd_ringInverse`). -/
theorem continuousOn_ringInverse_levelLaplacianSymbol (n j : ℕ)
    [TopologicalSpace (Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [IsModuleTopology ℂ (Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))] :
    ContinuousOn (fun p ↦ Ring.inverse (P.levelLaplacianSymbol n j p))
      {p | 0 < momentumDist p} :=
  (P.continuous_levelLaplacianSymbol n j).continuousOn.moduleEnd_ringInverse fun _ hp ↦
    P.isUnit_levelLaplacianSymbol n j hp

variable {P} in
/-- **The Laplacian of the cosets at `U = 1` commutes with all the translations** of the top
lattice (`isTranslationCovariant_cosetLevelLaplacian`,
`IsTranslationCovariant.isIntertwiningMap_apply_one`), not only with those of the kernel of `ψ₀`
(`isKerIntertwining_cosetLevelLaplacian`). -/
theorem isIntertwiningMap_cosetLevelLaplacian_one {H : Type*} [AddCommGroup H] [Fintype H]
    {n m j : ℕ} (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
    (hj : j ≤ n + 1) :
    (P.levelSiteRep n m θ j).IsIntertwiningMap (P.levelSiteRep n m θ j)
      (P.cosetLevelLaplacian n m θ ψ₀ 1 j) :=
  (P.isTranslationCovariant_cosetLevelLaplacian θ ψ₀ hj).isIntertwiningMap_apply_one

/-- **The symbol of the propagator of the cosets at `U = 1`** (Supplement `S-sec:symbols`,
"Cosets" and "Symbols"; `S-prop:top-level`): along the chain, the fibre of the complex extension
of `Γ₀(1)⁻¹`, `Γ₀(1) = D̄_j(1)ᵀ D̄_j(1) + P₀` the Laplacian of the cosets of the level `j` at the
label `q` (`cosetLevelLaplacian`), at the plane wave of a label `q' ∉ ℤq` is eventually
`(σ(p')^* σ(p'))⁻¹` at the momentum `p'` of `q'`
(`isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`): the symbol of
`D̄_j(1)ᵀ D̄_j(1)` is `σ^*σ` (`hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`), invertible
at `p' ≢ 0` (`isUnit_levelLaplacianSymbol`), with an inverse periodic and continuous there. -/
theorem isTorusSymbolAlong_blochFibre_extend_ringInverse_cosetLevelLaplacian_one (n j : ℕ)
    (hj : j ≤ n + 1) [TopologicalSpace (Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [IsModuleTopology ℂ (Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))] :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerChart n m j hj) (P.towerChart n m j hj) (planeWave q')
        ((cellForm (Site (P.levelSize n m j))).extend (Ring.inverse
          (P.cosetLevelLaplacian n m (AddMonoidHom.id _) (planeWave q) 1 j))))
      fun p' _ ↦ Ring.inverse (P.levelLaplacianSymbol n j p') :=
  isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj
    (fun m ↦ P.towerChart n m j hj) (fun _ ↦ isComplexification_siteTranslationRep _ _)
    (fun _ q ↦ isIntertwiningMap_cosetLevelLaplacian_one (AddMonoidHom.id _) (planeWave q) hj)
    (fun m q ↦ P.isUnit_cosetLevelLaplacian_one (AddMonoidHom.id _) (planeWave q) hj)
    (P.hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one n j hj)
    (fun _ hp ↦ Ring.inverse_mul_cancel _ (P.isUnit_levelLaplacianSymbol n j hp))
    (fun _ hℓ p ↦ by simp only [P.levelLaplacianSymbol_add_of_mem_cubicLattice n j p hℓ])
    (P.continuousOn_ringInverse_levelLaplacianSymbol n j)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
