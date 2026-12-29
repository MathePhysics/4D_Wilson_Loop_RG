module

public import CoreLean.WilsonLoop.Core.BlochFieldMap
public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.FineBlochFamilies
public import CoreLean.WilsonLoop.Core.LevelPairingStencil

/-!
# Local bilinear maps on a level paired with the image of a free current

The second-order terms of a step by a current `c` on the fine bonds have the form
`⟨H S(A', A), c⟩ = ⟨S(A', A), Hᵀ c⟩` with a local bilinear map `S` of the `1`-forms of a level and a
linear map `H` from the fields of the level to the fine `1`-forms (Core `def:landau-operators`(iii),
`eq:unit-form`).  If `H` commutes with the translations and has a fibre symbol, the operators of
these forms are a Bloch vertex family in the current.

## Main definitions

* `fieldMapL2`: a linear map of the `ℓ²` fields as a map of the fields.

## Main statements

* `ZeroCouplingSetting.IsLevelLocalBilinear.exists_isBlochVertexFamilyAlong_adjoint`.

## References

Core `def:landau-operators`(iii), `eq:unit-form`.  Supplement `S-prop:current-terms`(d),
`S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

attribute [local instance] AddAction.prodSnd

section FieldMap

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {ι κ : Type*} [Finite ι]

/-- A linear map of the `𝔤`-valued `ℓ²` functions as a map of the functions. -/
def fieldMapL2 (T : LieSpace.L2 hG ι →ₗ[ℝ] LieSpace.L2 hG κ) :
    (ι → LieSpace hG) →L[ℝ] (κ → LieSpace hG) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ T ∘ₗ
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap)

@[simp]
theorem fieldMapL2_apply (T : LieSpace.L2 hG ι →ₗ[ℝ] LieSpace.L2 hG κ) (z : ι → LieSpace hG) :
    fieldMapL2 hG T z = (T (WithLp.toLp 2 z)).ofLp :=
  rfl

/-- The complex extension does not see the norms. -/
theorem extendHom_fieldMapL2 (T : LieSpace.L2 hG ι →ₗ[ℝ] LieSpace.L2 hG κ) :
    (RealForm.pi fun _ : ι ↦ LieSpace.realForm hG).extendHom
        (RealForm.pi fun _ : κ ↦ LieSpace.realForm hG) (fieldMapL2 hG T).toLinearMap =
      (RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : κ ↦ LieSpace.realForm hG) 2) T := by
  refine RealForm.ext_incl (RealForm.pi fun _ : ι ↦ LieSpace.realForm hG) fun B ↦ ?_
  rw [RealForm.extendHom_incl]
  exact ((RealForm.piLp (fun _ : ι ↦ LieSpace.realForm hG) 2).extendHom_incl
    (RealForm.piLp (fun _ : κ ↦ LieSpace.realForm hG) 2) T (WithLp.toLp 2 B)).symm

end FieldMap

namespace ZeroCouplingSetting

open scoped TowerAction LevelAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n i : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2
local notation "fieldForm" D => RealForm.pi fun _ : D ↦ LieSpace.realForm h𝔤

variable {D' : Type*} [Finite D'] {Y : ℕ → Type*} [∀ m, Fintype (Y m)]
  [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
  {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y m)}
  {κ : ∀ m, Y m → Fin 4 × Site (P.levelSize n m i)}
  {S : ∀ m, (Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace) →
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Y m)} {R : ℕ}

/-- **A local bilinear map paired with the image `Hᵀ c` of a free current is a Bloch vertex family**
(Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`): for operators `H` from the fields on
the bonds of the level to the fine `1`-forms which commute with the translations and have a
periodic fibre symbol, continuous at `p ≢ 0`. -/
theorem IsLevelLocalBilinear.exists_isBlochVertexFamilyAlong_adjoint
    (h : P.IsLevelLocalBilinear n i c' κ S R) (hi : i ≤ n + 1)
    (hS : ∀ m A A', AnalyticAt ℝ (fun z ↦ S m z A A') 0)
    {H : ∀ m, LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hH : ∀ m, (P.levelBondRep n m (.id _) i).IsIntertwiningMap (P.levelBondRep n m (.id _) 0)
      (H m))
    {t : EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → G.lieCSubmodule G.lieInput_of_compactSpace)}
    (ht : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m i hi)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m i) ↦
          LieSpace.realForm G.lieInput_of_compactSpace) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
          LieSpace.realForm G.lieInput_of_compactSpace) 2) (H m)) t)
    (hp : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π, ∀ p, t (p + ℓ) = t p)
    (hc : ContinuousOn t {p | 0 < momentumDist p}) :
    ∃ s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))) 𝔤ᶜ
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))) 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m i hi)
        (fun m ↦ P.towerBondChart n m i hi) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m i)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m i)))
        (fun m ↦ fieldForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) i)
        (fun m ↦ P.levelBondRep n m (.id _) i)
        (fun m _ c ↦ levelPairingFamily (κ m) (S m) (ContinuousLinearMap.inr ℝ (LieSpace h𝔤)
          (LieSpace h𝔤) ∘ fieldMapL2 h𝔤 (H m).adjoint c)) s := by
  obtain ⟨s, hs⟩ := h.exists_isBlochFibreFamilyAlong hi hS (LieSpace.realForm h𝔤)
    (ContinuousLinearMap.inr ℝ (LieSpace h𝔤) (LieSpace h𝔤))
  have hH' (m : ℕ) := (isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m i).comp (AddMonoidHom.id _)) h𝔤).isIntertwiningMap_extendHom
      (isComplexification_bondTranslationRep
        ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤) (hH m)
  have hT := HasFibreSymbol.adjoint (l := atTop) (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤)
    (c := fun m ↦ P.towerBondChart n m i hi)
    (c' := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) ht (.of_forall hH')
  exact ⟨_, hs.isBlochVertexFamilyAlong.comp_field (isShiftReading_torusSymbolRegularSet _)
    (cz₁ := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (ez₁ := fun m ↦ fieldForm (Fin 4 × Site (P.levelSize n m 0)))
    (ζ₁ := fun m ↦ P.towerFieldRep n m 0)
    (fun _ ↦ RealForm.isComplexification_translation _ _ _)
    (T := fun m ↦ fieldMapL2 h𝔤 (H m).adjoint)
    (t := fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))) (t p))
    (fun m ↦ ⟨fun g b ↦ congrArg WithLp.ofLp (((hH m).adjoint (P.isUnitary_levelBondRep n m _ i)
      (P.isUnitary_levelBondRep n m _ 0)).isIntertwining g (WithLp.toLp 2 b))⟩)
    (by simpa only [extendHom_fieldMapL2] using hT)
    (fun ℓ hℓ p ↦ by simp only [hp ℓ hℓ p])
    ((RealForm.continuous_adjoint _ _).comp_continuousOn
      (hc.comp continuous_snd.continuousOn fun _ hx ↦ hx.1))⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
