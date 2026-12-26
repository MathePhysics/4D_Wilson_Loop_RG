module

public import CoreLean.WilsonLoop.Core.LevelDelta2Bounds
public import CoreLean.WilsonLoop.Core.LevelStepOperatorOne
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamilyInverse

/-!
# The operator `G₁(1, c)` of a step along the current of a coarse field has one-loop bounds

The form of a step in the independent current `c` is `G₁(1, c)⁻¹ = a₀⁻² Δ_𝖺(1) + D(c)`, with
`D(c) = a₀ (K - Δ'_π)(1, c) - Δ^{(2)}_π(1, c)` linear in the current (Supplement
`S-eq:g-one-inverse`).  At `c = Qᵀ B`, for a field `B` of the top lattice, `D` is a one-loop vertex
family of the degree `0` with the cost `1` of an insertion.  In the units of the level the operator
is `a_j² G₁(1, c)⁻¹ = L^{2j} Δ_𝖺(1) + a_j² D(c)`, with `a_j ≤ 1`; the inverse of the first term is
bounded uniformly in the level, so `a_j⁻² G₁(1, c)` has one-loop bounds with a constant which
depends on `G`, `L` and the bounds of the Landau gauge only.

## Main statements

* `ZeroCouplingSetting.isOneLoopLevelBond_const`: constant families from their symbols.
* `ZeroCouplingSetting.IsLevelLandauFactors.isOneLoopBondBond_levelStepDefectOne`: the bounds of
  `D(c)`.
* `ZeroCouplingSetting.IsLevelLandauFactors.isOneLoopBondBond_ringInverse_levelStepOperatorOne`: the
  bounds of `a_j⁻² G₁(1, c)`.

## References

* Supplement `S-eq:g-one-inverse`, `S-prop:current-terms`(d).  Core `eq:unit-form`,
  `def:operators`(iv).
-/

@[expose] public section

open Filter Representation AddAction LinearMap

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **A constant family of operators between the bond fields of two levels has the bounds of its
symbol** (Supplement `S-sec:symbols`, "Symbols"; `IsOneLoopVertexFamily.const`). -/
theorem isOneLoopLevelBond_const {i : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1)
    {C : ∀ m, LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))}
    (hC : ∀ m, (P.levelBondRep n m (.id _) i).IsIntertwiningMap (P.levelBondRep n m (.id _) j)
      (C m))
    {s : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))) →
        G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → G.lieCSubmodule G.lieInput_of_compactSpace)}
    (h : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m i hi)
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m i))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (C m)) s)
    (hsp : MomentumPeriodic s) (hsc : Continuous s) {w M : ℝ}
    (hM : IsSingularFactor w M fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (s p)) (κ : ℝ) :
    P.IsOneLoopLevelBond n hi hj (fun m _ ↦ LinearMap.toContinuousLinearMap (C m)) w κ M :=
  ⟨_, IsVertexFamilyAlong.const (E := LieSpace G.lieInput_of_compactSpace)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) i)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) j)
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (C m)) (fun m _ ↦ hC m)
    (HasFibreSymbol.isTorusSymbolAlong_of_continuousOn h hsp {0} hsc.continuousOn),
    VertexSymbols.hasOneLoopDegree_const hM⟩

/-- **The inverse of an operator of a level in other units, as a constant family**: if `T` commutes
with the translations, is invertible and has the continuous periodic invertible symbol `s`, then
`(r T)⁻¹` has the bounds of the singular factor `r⁻¹ s⁻¹`. -/
theorem isOneLoopLevelBond_ringInverse_smul (hj : j ≤ n + 1)
    {T : ∀ m, Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace
      (Fin 4 × Site (P.levelSize n m j)))}
    (hT : ∀ m, (P.levelBondRep n m (.id _) j).IsIntertwiningMap (P.levelBondRep n m (.id _) j)
      (T m)) (hu : ∀ m, IsUnit (T m))
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) →
      G.lieCSubmodule G.lieInput_of_compactSpace)}
    (h : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extend (T m)) s)
    (hsp : MomentumPeriodic s) (hsc : Continuous s) (hsu : ∀ p, IsUnit (s p)) {r w M : ℝ}
    (hr : r ≠ 0) (hM : IsSingularFactor w M fun p ↦
      ((r⁻¹ : ℝ) : ℂ) • (𝔤ᵣ).cellL 𝔤ᵣ (Ring.inverse (s p))) (κ : ℝ) :
    P.IsOneLoopLevelBond n hj hj (fun m _ ↦ Ring.inverse
      (r • LinearMap.toContinuousLinearMap (T m))) w κ M := by
  have hρ (m) := P.isComplexification_levelBondRep n m (.id _) j
  have hs := (h.ringInverse (.of_forall fun m ↦ (hρ m).isIntertwiningMap_extend (hT m))
    (.of_forall fun m ↦ (hu m).map (RealForm.extendAlgHom _))).smul ((r⁻¹ : ℝ) : ℂ)
  have hsc' : Continuous fun p ↦ Ring.inverse (s p) :=
    continuousOn_univ.1 (hsc.continuousOn.moduleEnd_ringInverse fun p _ ↦ hsu p)
  refine (P.isOneLoopLevelBond_const hj hj (C := fun m ↦ r⁻¹ • Ring.inverse (T m))
    (s := fun p ↦ ((r⁻¹ : ℝ) : ℂ) • Ring.inverse (s p))
    (fun m ↦ (IsIntertwiningMap.ringInverse (hT m)).smul _) (hs.mono fun m hm q ↦ ?_)
    (fun ℓ hℓ p ↦ by beta_reduce; rw [hsp ℓ hℓ p])
    (hsc'.const_smul ((r⁻¹ : ℝ) : ℂ)) (w := w) (M := M) ?_ κ).congr fun m _ _ ↦ ?_
  · refine Eq.trans (congrArg (blochFibre _ _ (planeWave q)) ?_) (hm q)
    beta_reduce
    rw [map_smul, ← Complex.coe_smul, RealForm.extendHom_self, RealForm.extend_ringInverse]
  · simpa only [map_smul] using hM
  · beta_reduce
    rw [Ring.inverse_smul hr, map_smul, LinearMap.toContinuousLinearMap_ringInverse]

namespace IsLevelLandauFactors

variable {P} {M : ℝ}

/-- The constant of the bounds of the part of the form of a step which is linear in the current. -/
def _root_.CoreLean.WilsonLoop.stepDefectConst (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ)
    (M : ℝ) : ℝ :=
  hessianDifferenceConst G (5 * (Real.pi / 2 + 4 * Real.pi ^ 2)) (5 * (1 + 8 * Real.pi)) +
    hessianDifferenceConst G M M +
    6 * (30 + M) * (6 * ((L : ℝ) ^ 2 * levelSecondConst G L +
        (L : ℝ) ^ 2 * levelSecondConst G L) * (30 + M))

/-- **The part of the form of a step which is linear in the current has one-loop bounds** along the
current of a field of the top lattice (Supplement `S-eq:g-one-inverse`,
`S-prop:current-terms`(d)). -/
theorem isOneLoopBondBond_levelStepDefectOne (h : P.IsLevelLandauFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopBondBond n (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelStepDefectOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1
      (stepDefectConst G L M) := by
  refine (((P.isOneLoopBondBond_hessianDifference_one n).sub
    (h.isOneLoopBondBond_levelDeltaPiOne hj)).sub
      ((h.isOneLoopBondBond_levelDelta2piOne hj).mono_degree zero_le_one)).congr fun m _ B ↦ ?_
  beta_reduce
  rw [levelStepDefectOne_eq_of_spacing P hj rfl, map_sub, map_smul, map_sub, smul_sub]

/-- The spacing of a level is at most `1`. -/
theorem _root_.CoreLean.WilsonLoop.ZeroCouplingSetting.chainScales_spacing_le_one
    (P : ZeroCouplingSetting G L) (m : ℕ) (hj : j ≤ n + 1) :
    (P.chainScales n m).spacing j ≤ 1 := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast P.odd_L.pos
  rw [Scales.spacing, chainScales_L, chainScales_k]
  exact zpow_le_one_of_nonpos₀ h1 (by omega)

/-- The constant of the bounds of the operator `a_j⁻² G₁(1, c)`. -/
def _root_.CoreLean.WilsonLoop.stepPropagatorConst (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) (M : ℝ) : ℝ :=
  6 * (1 + 4 * (1 + 6 * M * stepDefectConst G L M) +
    16 * (1 + 6 * M * stepDefectConst G L M) ^ 2) * M

/-- **The propagator `L^{-2j} Δ_𝖺(1)⁻¹` of a level** as a constant family. -/
theorem isOneLoopBondBond_ringInverse_levelDeltaAOne (h : P.IsLevelLandauFactors n j M)
    (hj : j ≤ n) (κ : ℝ) :
    P.IsOneLoopBondBond n (fun m _ ↦ Ring.inverse ((((L : ℝ) ^ j) ^ 2) •
      LinearMap.toContinuousLinearMap (P.levelDeltaAOne n m j))) 0 κ M := by
  have hj' : j ≤ n + 1 := hj.trans n.le_succ
  have hr (m) := P.isComplexification_levelBondRep n m (.id _) 0
  exact P.isOneLoopLevelBond_ringInverse_smul (Nat.zero_le _)
    (fun m ↦ ((hr m).isIntertwiningMap_extendHom_iff (hr m)).1 (by
      rw [RealForm.extendHom_self]
      exact P.isIntertwiningMap_translation_extend_levelDeltaAOne hj'))
    (fun m ↦ P.isUnit_levelDeltaAOne hj') (P.hasFibreSymbol_levelDeltaAOne hj')
    (P.momentumPeriodic_levelDeltaASymbol n j) (P.continuous_levelDeltaASymbol hj')
    (fun p ↦ (P.isPosDef_levelDeltaASymbol hj' p).isUnit) (pow_pos (P.L_pow_pos j) 2).ne'
    h.propagator.isSingularFactor κ

/-- **`a_j⁻² G₁(1, c)` has one-loop bounds** along the current `c = Qᵀ B` of a field of the top
lattice (Supplement `S-eq:g-one-inverse`, `S-prop:current-terms`(d)). -/
theorem isOneLoopBondBond_ringInverse_levelStepOperatorOne (h : P.IsLevelLandauFactors n j M)
    (hj : j ≤ n) :
    P.IsOneLoopBondBond n (fun m B ↦ ((P.chainScales n m).spacing j ^ 2)⁻¹ •
      LinearMap.toContinuousLinearMap (Ring.inverse (P.levelStepOperatorOne n m j hj
        (WithLp.toLp 2 (P.currentAverageField n m B))))) 0 1 (stepPropagatorConst G L M) := by
  have hj' : j ≤ n + 1 := hj.trans n.le_succ
  have hL : ((L : ℝ) ^ j) ^ 2 ≠ 0 := (pow_pos (P.L_pow_pos j) 2).ne'
  have ha (m) := (P.chainScales n m).spacing_pos j
  have ha0 (m) := (P.chainScales n m).spacing_pos 0
  have hD : P.IsOneLoopBondBond n (fun m B ↦ (P.chainScales n m).spacing j ^ 2 •
      LinearMap.toContinuousLinearMap (P.levelStepDefectOne n m j hj
        (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1 (stepDefectConst G L M) := by
    have hd := h.isOneLoopBondBond_levelStepDefectOne hj
    simp only [fun m ↦ P.chainScales_spacing_eq n m 0 j]
    refine (hd.const_smul ((P.chainScales n 0).spacing j ^ 2)).mono ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left hd.nonneg
      (pow_le_one₀ (ha 0).le (P.chainScales_spacing_le_one 0 hj'))
  have key := IsOneLoopVertexFamily.ringInverse_add (E := LieSpace G.lieInput_of_compactSpace)
    (A₀ := fun m _ ↦ (((L : ℝ) ^ j) ^ 2) •
      LinearMap.toContinuousLinearMap (P.levelDeltaAOne n m j))
    (.of_forall fun m _ ↦ IsUnit.smul (Units.mk0 _ hL)
      ((P.isUnit_levelDeltaAOne hj').map (Module.End.toContinuousLinearMap _)))
    (h.isOneLoopBondBond_ringInverse_levelDeltaAOne hj 1) hD (.of_forall fun m _ ↦ by
      beta_reduce
      rw [map_zero, WithLp.toLp_zero, levelStepDefectOne_zero, map_zero, smul_zero]) le_rfl le_rfl
  rw [zero_add, zero_add] at key
  refine key.congr fun m _ B ↦ ?_
  beta_reduce
  rw [LinearMap.toContinuousLinearMap_ringInverse, ← Ring.inverse_smul (pow_pos (ha m) 2).ne',
    levelStepOperatorOne, map_add, map_smul, smul_add, smul_smul]
  congr 3
  rw [P.chainScales_spacing_sq n m j, mul_assoc, mul_inv_cancel₀ (pow_pos (ha0 m) 2).ne', mul_one,
    pow_mul']

end IsLevelLandauFactors

end CoreLean.WilsonLoop.ZeroCouplingSetting
