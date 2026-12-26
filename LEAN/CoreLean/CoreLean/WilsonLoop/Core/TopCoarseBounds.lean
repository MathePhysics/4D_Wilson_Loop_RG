module

public import CoreLean.WilsonLoop.Core.CoarseVertexBounds
public import CoreLean.WilsonLoop.Core.LevelSplitVertexFamilies

/-!
# The top Laplacian and projection along the chain

## Main statements

* `eventually_hasTopFibreProductBoundAlong_levelLaplacianFamily` treats the ghost.
* `eventually_hasTopFibreProductBoundAlong_levelSplitProjFamily` treats the projection.

## Implementation notes

Supplement `S-prop:top-level` (d). In the ghost, the two derivative factors cancel
the square of the spacing in the propagator. In the projection the same cancellation
takes place inside the second vertex (`S-eq:coarse-projection-term`).
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator Real LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

local notation "op" T:max => LinearMap.toContinuousLinearMap T
local notation "Mom" => EuclideanSpace ℝ (Fin 4)

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule lie
local notation "𝔤" => LieSpace lie
local notation "cellForm" D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2
local notation "side" n:max => (L ^ (n + 1 - (n + 1)))
local notation "sites" n:max => (Fin 4 → Fin (side n))
local notation "bonds" n:max => (Fin 4 × sites n)
local notation "scale" n:max => ((L : ℝ) ^ (n + 1))

local notation "rf" => LieSpace.realForm lie
local notation "top" n:max => (n + 1)
local notation "chartS" P:max n:max => fun m ↦
  ZeroCouplingSetting.towerChart P n m (top n) le_rfl
local notation "chartB" P:max n:max => fun m ↦
  ZeroCouplingSetting.towerBondChart P n m (top n) le_rfl
local notation "formS" P:max n:max => fun m ↦
  cellForm (Site (ZeroCouplingSetting.levelSize P n m (top n)))
local notation "formB" P:max n:max => fun m ↦
  cellForm (Fin 4 × Site (ZeroCouplingSetting.levelSize P n m (top n)))
local notation "repS" P:max n:max => fun m ↦
  siteTranslationRep (ZeroCouplingSetting.towerTranslationHom P n m (top n)) lie
local notation "repB" P:max n:max => fun m ↦
  bondTranslationRep (ZeroCouplingSetting.towerTranslationHom P n m (top n)) lie

section Symbols

variable {P : ZeroCouplingSetting G L} {n : ℕ}

local notation "gauge" => VertexSymbols 𝔤 (sites n) 𝔤ᶜ (bonds n) 𝔤ᶜ
local notation "gram" d:max => VertexSymbols.comp (VertexSymbols.adjoint rf rf d) d
local notation "transverse" => fun p ↦ 1 - P.levelRangeProjSymbol n (top n) p

/-- The ghost has the vertices of the Gram family. The projection on the excluded
coset has zero symbol on every internal line. -/
private theorem ghost_family {d : gauge}
    (h : IsVertexFamilyAlong atTop (chartS P n) (chartB P n) (formS P n) (formB P n)
      (repS P n) (repB P n) (fun m _ ↦ P.levelGaugeActionFamily n m (top n)) d) :
    IsVertexFamilyAlong atTop (chartS P n) (chartS P n) (formS P n) (formS P n)
      (repS P n) (repS P n) (fun m q ↦ P.levelLaplacianFamily n m q (top n)) (gram d) := by
  convert (h.adjoint.comp (U' := 𝔤ᶜ) h).add_realBlochProj using 1
  funext m q b
  refine ContinuousLinearMap.coe_injective ?_
  simp only [levelLaplacianFamily, cosetLevelLaplacian, levelSiteRep_id, coe_configFamily,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_toContinuousLinearMap]
  rfl

private theorem gram_zero {d : gauge} (hd : d.f₀ = P.levelGaugeSymbol n (top n)) (q : Mom) :
    (gram d).f₀ q = P.levelLaplacianSymbol n (top n) q := by
  rw [VertexSymbols.comp_f₀, VertexSymbols.adjoint_f₀, hd]
  rfl

private theorem projection_family {d : gauge}
    (h : IsVertexFamilyAlong atTop (chartS P n) (chartB P n) (formS P n) (formB P n)
      (repS P n) (repB P n) (fun m _ ↦ P.levelGaugeActionFamily n m (top n)) d)
    (hd : d.f₀ = P.levelGaugeSymbol n (top n)) :
    IsVertexFamilyAlong atTop (chartB P n) (chartB P n) (formB P n) (formB P n)
      (repB P n) (repB P n) (fun m q ↦ P.levelSplitProjFamily n m q (top n))
      (VertexSymbols.compressedProjection d (d.adjoint rf rf)
        ((gram d).inverse fun q ↦ Ring.inverse ((gram d).f₀ q)) transverse) := by
  have hi := (ghost_family h).ringInverse_of_isUnit
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_cosetLevelLaplacian_one _ _ le_rfl))
    (fun q hq ↦ by rw [gram_zero hd]; exact P.isUnit_levelLaplacianSymbol n (top n) hq)
  have hQ := h.comp (U' := 𝔤ᶜ) (hi.comp (U' := 𝔤ᶜ) h.adjoint)
  have he (m : ℕ) (b) : (P.levelGaugeActionFamily n m (top n) b).adjoint =
      P.levelAdjointGaugeActionFamily n m (top n) b := rfl
  simp only [he, ← levelRangeProjFamily_eq_comp] at hQ
  have hQ₁ (m : ℕ) (q : Site ((P.chainScales n m).cellNum (top n))) :=
    isIntertwiningMap_cosetLevelRangeProj_one (P := P) (m := m) (AddMonoidHom.id _)
      (planeWave q) (n := n) le_rfl
  have hT := IsVertexFamilyAlong.const (E := 𝔤)
    hQ.isComplexification_left hQ.isComplexification_left
    (fun m q ↦ ((bondTranslationRep (P.towerTranslationHom n m (top n)) lie).isIntertwiningMap_id
      ).sub (hQ₁ m q))
    (P.isTorusSymbolAlong_blochFibre_extendHom_one_sub_cosetLevelRangeProj_one n (top n) le_rfl)
  have hv := (hT.comp (U' := 𝔤ᶜ) (hQ.one_sub.comp (U' := 𝔤ᶜ) hT)).add_const
    hQ₁ (P.isTorusSymbolAlong_blochFibre_extendHom_cosetLevelRangeProj_one n (top n) le_rfl)
  simp only [← levelSplitProjFamily_eq_comp] at hv
  have hw := hv.withSymbolAtOne (g₀ := fun _ ↦ 1) (by
    simpa only [RealForm.extendHom_self] using
      P.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one n (top n) le_rfl)
  unfold VertexSymbols.compressedProjection
  rw [show 1 - transverse = P.levelRangeProjSymbol n (top n) from
    funext fun p ↦ sub_sub_cancel 1 (P.levelRangeProjSymbol n (top n) p)]
  convert hw using 1

private theorem transverse_gauge_zero {d : gauge} (hd : d.f₀ = P.levelGaugeSymbol n (top n))
    (q : Mom) (hq : 0 < momentumDist q) :
    (1 - P.levelRangeProjSymbol n (top n) q) ∘ₗ d.f₀ q = 0 ∧
    (d.adjoint rf rf).f₀ q ∘ₗ (1 - P.levelRangeProjSymbol n (top n) q) = 0 := by
  rw [VertexSymbols.adjoint_f₀, hd]
  have he := (cellForm (sites n)).rangeProj_comp_self_of_isUnit (cellForm (bonds n))
    (T := P.levelGaugeSymbol n (top n) q) (P.isUnit_levelLaplacianSymbol n (top n) hq)
  have h := congrArg ((cellForm (sites n)).adjoint (cellForm (bonds n))) he
  rw [RealForm.adjoint_comp _ (cellForm (bonds n)), RealForm.adjoint_rangeProj] at h
  rw [LinearMap.sub_comp, LinearMap.comp_sub, Module.End.one_eq_id, LinearMap.id_comp,
    LinearMap.comp_id, levelRangeProjSymbol, he, h, sub_self, sub_self]
  exact ⟨rfl, rfl⟩

end Symbols

/-- The bound for the coarse ghost `D̄ᵀD̄` (`S-prop:top-level` (d)). The inverse
and vertices separately carry factors of `L^(2(n+1))` and its reciprocal. -/
theorem eventually_hasTopFibreProductBoundAlong_levelLaplacianFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ R : ℝ, ∀ n : ℕ, HasTopFibreProductBoundAlong atTop
      (chartS P n) (formS P n) (fun m q ↦ P.levelLaplacianFamily n m q (top n)) R := by
  filter_upwards [eventually_exists_hasUniformBounds_levelGaugeActionFamily] with P hD
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨A, ha, hadj⟩ := exists_norm_adjoint_top_le (G := G) (L := L)
  refine ⟨4 * A * C ^ 2 * (π ^ 2 / 4), fun n ↦ ?_⟩
  obtain ⟨d, hd, hb, hv⟩ := hD n
  have ht := hb.adjoint ha (hadj n)
  have ha' : 0 < scale n := pow_pos (Nat.cast_pos.mpr P.odd_L.pos) _
  refine ⟨(scale n) ^ 2 * (π ^ 2 / 4), 4 * (A * ((scale n)⁻¹ * C)) * ((scale n)⁻¹ * C),
    by positivity, by positivity, le_of_eq (by field_simp), ?_⟩
  refine (ghost_family hv).hasTopFibreBoundsAlong
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_cosetLevelLaplacian_one _ _ le_rfl)) ?_ ?_
    (fun q _ hx ↦ (ht.comp hb).hasTopVertexBoundsAt q hx.1)
  · intro q hq
    rw [gram_zero hd]
    exact P.isUnit_levelLaplacianSymbol n (top n) hq
  · intro q hq
    rw [gram_zero hd]
    exact P.norm_ringInverse_levelLaplacianSymbol_top_le n hq

/-- The compressed transverse projection has zero first variation. Its second
variation is bounded uniformly in the level by the two shifted poles
(`S-prop:top-level` (d), `S-eq:coarse-projection-term`). -/
theorem eventually_hasTopFibreProductBoundAlong_levelSplitProjFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ R : ℝ, ∀ n : ℕ, HasTopFibreProductBoundAlong atTop
      (chartB P n) (formB P n) (fun m q ↦ P.levelSplitProjFamily n m q (top n)) R := by
  filter_upwards [eventually_exists_hasUniformBounds_levelGaugeActionFamily] with P hD
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨A, ha, hadj⟩ := exists_norm_adjoint_top_le (G := G) (L := L)
  let H := 1 + A * (π ^ 2 / 4)
  let B := (π * 2) ^ (2 : ℝ)
  refine ⟨B * (H ^ 2 * C ^ 2 * A * (π ^ 2 / 4)), fun n ↦ ?_⟩
  obtain ⟨d, hd, hb, hv⟩ := hD n
  have ht := hb.adjoint ha (hadj n)
  have ha' : 0 < scale n := pow_pos (Nat.cast_pos.mpr P.odd_L.pos) _
  refine ⟨B, H * ((scale n)⁻¹ * C) * ((scale n) ^ 2 * (π ^ 2 / 4)) *
    (A * ((scale n)⁻¹ * C)) * H, by unfold B; positivity, by unfold H; positivity,
    le_of_eq (by field_simp), ?_⟩
  refine (projection_family hv hd).hasTopFibreBoundsAlong
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_cosetLevelSplitProj_one _ _ le_rfl)) (fun _ _ ↦ isUnit_one) ?_ ?_
  · intro q hq
    change ‖op (Ring.inverse (1 : Module.End ℂ (bonds n → 𝔤ᶜ)))‖ ≤ _
    rw [Ring.inverse_one]
    refine le_trans (b := (1 : ℝ)) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v ↦ by simp) ?_
    simpa [B, show √4 = 2 by norm_num] using
      rpow_neg_momentumDist_le_mul_rpow_neg hq (show (0 : ℝ) ≤ 2 by norm_num)
  · intro q p hx
    refine VertexSymbols.hasTopVertexBoundsAt_compressedProjection hb ht ?_
      (fun _ hq ↦ P.norm_one_sub_levelRangeProjSymbol_top_le n ha (hadj n) hq)
      (fun r hr ↦ (transverse_gauge_zero hd r hr).1)
      (fun r hr ↦ (transverse_gauge_zero hd r hr).2) hx
    intro r hr
    rw [VertexSymbols.inverse_f₀, gram_zero hd]
    exact P.norm_ringInverse_levelLaplacianSymbol_top_le n hr

end ZeroCouplingSetting

end CoreLean.WilsonLoop
