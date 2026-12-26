module

public import CoreLean.WilsonLoop.Core.BoundedFieldAdjoint
public import CoreLean.WilsonLoop.Core.LevelPairingCurrent
public import CoreLean.WilsonLoop.Core.LevelSlotBilinearJet

/-!
# The transpose of a local linear map of one step at a background, applied to a field

A step of the averages at a configuration `V = e^{iz}` of the level `i` is a linear map of the bond
fields: its value at the bond `(μ, y)` of the level `i + 1` is the sum of `Γ_{μ,s}(z) A(ν_s, L y +
w_s)` over a finite stencil, and the coefficients depend on `z` at the bonds of the same stencil
only (Core `prop:relative-average`(viii)).  Its change from `z = 0`, transposed and applied to a
field `u(x, y)` along a background `z(x)`, is the sum of the transposes of the readings of the
stencil, applied to `(Γ_{μ,s}(z(x)) - Γ_{μ,s}(0))ᵀ u(x, y)`.  So if the mixed part of `u` is bounded
in the norm of the supremum (`HasBoundedMixedPart`), that of the new field is bounded by a constant,
which depends on the coefficients only, times the bounds of the first order of `z` and of the part
of `u` linear in the current (Supplement `S-prop:current-terms`(d)).

## Main definitions

* `ZeroCouplingSetting.slotTransposeConst`: the constant.

## Main statements

* `ZeroCouplingSetting.hasBoundedMixedPart_sum_adjoint_levelSlotReading`.

## References

* Core `prop:relative-average`(viii).  Supplement `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

namespace ZeroCouplingSetting

open GaugeGroup LatticePaths MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable {J : Type*} [Fintype J] [DecidableEq J] {ν : J → Fin 4} {w : J → Fin 4 → ℤ}

/-- The transposed change of a coefficient of the stencil. -/
def slotCoeffChange (Γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) → J →
    LieSpace G.lieInput_of_compactSpace →L[ℝ] LieSpace G.lieInput_of_compactSpace) (s : J)
    (μ : Fin 4) (z : J → LieSpace G.lieInput_of_compactSpace) :
    LieSpace G.lieInput_of_compactSpace →L[ℝ] LieSpace G.lieInput_of_compactSpace :=
  ContinuousLinearMap.adjoint (Γ μ z s - Γ μ 0 s)

/-- The constant of the transpose of a local linear map of one step, at a background: it is given by
the first derivatives of the coefficients at `0`. -/
def slotTransposeConst (Γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) → J →
    LieSpace G.lieInput_of_compactSpace →L[ℝ] LieSpace G.lieInput_of_compactSpace) (R : ℕ) : ℝ :=
  ∑ s, 4 * ∑ j, 2 * (∑ μ, ‖(LieSpace.realForm G.lieInput_of_compactSpace).valueL₂
    (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
    (complexDerivMap (LieSpace.realForm G.lieInput_of_compactSpace)
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
      (pointBilinear (slotCoeffChange Γ s μ) j))‖) * (1 + 2 * (R + 1))

omit [NeZero N] in
theorem slotTransposeConst_nonneg (Γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) → J →
    LieSpace G.lieInput_of_compactSpace →L[ℝ] LieSpace G.lieInput_of_compactSpace) (R : ℕ) :
    0 ≤ slotTransposeConst Γ R := by
  unfold slotTransposeConst
  positivity

/-- **The transposed change of a local linear map of one step along a background, applied to a
field** `u(x, y)` (Supplement `S-prop:current-terms`(d)).  The part of `u` which is linear in the
current only enters in the bound. -/
theorem hasBoundedMixedPart_sum_adjoint_levelSlotReading {n i R : ℕ} (hi : i ≤ n)
    (hwR : ∀ s μ, |w s μ| ≤ R)
    {Γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) → J →
      LieSpace G.lieInput_of_compactSpace →L[ℝ] LieSpace G.lieInput_of_compactSpace}
    (hΓ : ∀ μ s, ContDiffAt ℝ 2 (fun z ↦ Γ μ z s) 0)
    {u : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
        Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace h𝔤}
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace h𝔤)} {M₀ M M' : ℝ}
    (hu : HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m (i + 1) (Nat.succ_le_succ hi))
      𝔤ᵣ 𝔤ᵣ u T M₀)
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m (i + 1) (Nat.succ_le_succ hi))
      𝔤ᵣ 𝔤ᵣ T M)
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m i) → LieSpace h𝔤)}
    (hS : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ S M')
    {z : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m i) → LieSpace h𝔤}
    (hz : ∀ᶠ m in atTop, z m 0 = 0 ∧ ContDiffAt ℝ 2 (z m) 0 ∧ fderiv ℝ (z m) 0 = S m) :
    HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ
      (fun m p ↦ ∑ s, fieldMapL2 h𝔤 (P.levelSlotReading n m i (ν s) (w s)).adjoint fun b ↦
        slotCoeffChange Γ s b.1 (fun j ↦ z m p.1 (ν j, ofs (up (P.chainScales n m).blockRadius
          (P.chainScales n m).mT (P.chainScales n m).k i b.2) (w j))) (u m p b))
      (fun _ ↦ 0) (slotTransposeConst Γ R * M' * M) := by
  choose k δ hk hφ using fun s ↦ P.exists_isCellReindex_levelSlot hi (ν s) (hwR s)
  have hpt (s : J) := hu.pointwise_of_zero hT (e₂ := 𝔤ᵣ) (e₃ := 𝔤ᵣ)
    (N := fun d ↦ slotCoeffChange Γ s d.1)
    (fun d ↦ ((hΓ d.1 s).sub contDiffAt_const).adjoint)
    (fun d ↦ by simp [slotCoeffChange])
    (β := fun j ↦ ∑ μ, ‖(𝔤ᵣ).valueL₂ 𝔤ᵣ 𝔤ᵣ (complexDerivMap 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ
      (pointBilinear (slotCoeffChange Γ s μ) j))‖)
    (fun j ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun j d ↦ Finset.single_le_sum (f := fun μ ↦ ‖(𝔤ᵣ).valueL₂ 𝔤ᵣ 𝔤ᵣ (complexDerivMap 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ
      (pointBilinear (slotCoeffChange Γ s μ) j))‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ d.1))
    (fun j ↦ hS.funLeft (hφ j) (r := R + 1) (by positivity) fun b μ ↦ by exact_mod_cast hk j b μ)
    (z := fun j m x b ↦ z m x (ν j, ofs (up (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k i b.2) (w j)))
    (hz.mono fun m hm j ↦ by
      set r := ContinuousLinearMap.funLeft ℝ (LieSpace h𝔤) fun b : Fin 4 ×
        Site (P.levelSize n m (i + 1)) ↦ (ν j, ofs (up (P.chainScales n m).blockRadius
          (P.chainScales n m).mT (P.chainScales n m).k i b.2) (w j))
      refine ⟨funext fun b ↦ congrFun hm.1 _, r.contDiff.contDiffAt.comp _ hm.2.1, ?_⟩
      exact (r.hasFDerivAt.comp _ (hm.2.2 ▸
        (hm.2.1.differentiableAt two_ne_zero).hasFDerivAt)).fderiv)
  have key := HasBoundedMixedPart.sum Finset.univ fun s (_ : s ∈ Finset.univ) ↦
    (hpt s).comp_adjoint_left (e₂ := 𝔤ᵣ)
      (fun m ↦ P.isIntertwiningMap_levelSlotReading hi (ν s) (w s))
      (P.hasFibreSymbol_levelSlotReading hi (ν s) (w s)) (fun m f ↦ fieldMapL2_apply h𝔤 _ f)
      (P.norm_columnL_levelSlotSymbol_zero_le hi)
  simp only [ContinuousLinearMap.comp_zero, Finset.sum_const_zero] at key
  refine key.mono (le_of_eq ?_)
  rw [slotTransposeConst, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc 4, mul_assoc 4, Finset.sum_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
