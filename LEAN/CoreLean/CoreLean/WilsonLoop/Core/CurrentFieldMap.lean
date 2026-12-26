module

public import CoreLean.WilsonLoop.Core.BlochFieldMap
public import CoreLean.WilsonLoop.Core.CurrentBondLocal
public import CoreLean.WilsonLoop.Core.LandauSystemTranslation

/-!
# The current as a map of the fields with symbols

The current `J(e^{iz})` of the fine lattice (Core `eq:current`,
`ZeroCouplingSetting.chainCurrentAt`) vanishes at `z = 0`, commutes with the translations of the top
lattice, and its first derivative at `0`, the Hessian `𝐇(1)`, and its second derivative have symbols
at the Bloch waves on the tori of the chain (Supplement `S-sec:symbols`, "Symbols"): it is a map of
the fields in the sense of `IsBlochFieldMapOn`.

## Main statements

* `ZeroCouplingSetting.exists_isBlochFibreFieldMapAlong_chainCurrentAt`.

## References

Core `eq:current`, `lem:current-expansion`(i).  Supplement `S-sec:symbols` ("Symbols"),
`S-lem:top-taylor` (i).
-/

@[expose] public section

open Filter Representation

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm G.lieInput_of_compactSpace

/-- **The current is a map of the fields with symbols** (Core `eq:current`,
`lem:current-expansion`(i); Supplement `S-sec:symbols`, "Symbols") at every pair of
labels, continuous on the whole torus. -/
theorem exists_isBlochFibreFieldMapAlong_chainCurrentAt (n : ℕ) :
    ∃ (j₁ : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ))
      (j₂ : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
          Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)),
      IsBlochFibreFieldMapAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ) 2)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.chainCurrentAt n m) j₁ j₂ := by
  obtain ⟨j₂, hj₂⟩ := P.exists_hasBlochFibreSymbol₂Along_chainCurrentAt n
  obtain ⟨S, κ, hS, hH⟩ := P.exists_hasLimitKernel_levelHessian_one n
  have hh := hH.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS
  simp only [← RealForm.extendHom_self] at hh
  refine ⟨_, j₂, {
    isComplexification := fun m ↦ RealForm.isComplexification_translation _ _ _
    map_zero := .of_forall fun m ↦ P.chainCurrentAt_zero n m
    isEquivariantNear := .of_forall fun m ↦ P.isEquivariantNear_chainCurrentAt 0
    contDiffAt := .of_forall fun m ↦ (P.analyticAt_chainCurrentAt n m).contDiffAt
    hasFibreSymbol := ?_
    periodic := fun ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ
    continuousOn := ((continuous_kernelSymbol S κ).comp continuous_snd).continuousOn
    hasBlochSymbol₂ := hj₂ }⟩
  filter_upwards [hh] with m hm q
  rw [(P.hasFDerivAt_chainCurrentAt n m).fderiv, LinearMap.coe_toContinuousLinearMap,
    ← RealForm.piLp_extendHom]
  exact hm q

end CoreLean.WilsonLoop.ZeroCouplingSetting
