module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.StageChainStep

/-!
# Bounds along the composite of the stages

The composite of the stages `h, …, n - 1` of the operation `𝐑` on a small and old component
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`(iii),
`thm:r-operation`(v); `Label.IsSmallOld.stageChain`) is a change of variables with the product of
the densities `g_j^{𝖽 #D*_j} 𝒥(W, g_j B_j)` of the stages (`eq:stage-jacobian`).  This file bounds
its domain and its density, uniformly in the data from which the chain starts.

* **The density.**  On the domain of a stage, `𝒥(W, g_j B)` is the Jacobian of the coordinates of
  `thm:fluctuation-coordinates` about a reference field which forms a setting of the coordinates
  (`lem:stage-coordinates`(i)), at `‖g_j B‖_∞ ≤ a_8`; it is bounded uniformly in the reference field
  (`lem:jacobian-factor`(ii), (iv), `exists_fluctJacobian_le`).  So the density of every stage, and
  their product, are bounded uniformly in the data.
* **The domain.**  The coordinates `B_j` of the stage `j` are variables of the integral which the
  later stages keep (`stageChain_apply_inr`), and the domain of the stage `j` asks
  `g_j ‖B_j‖_∞ ≤ a_8`.  So on the domain of the composite every coordinate variable lies in a ball
  (`abs_g_mul_norm_val_le_of_mem_stageChainDomain`), whatever the data.

## Main statements

* `Label.IsSmallOld.stageChain_apply_inr`: the composite of the stages keeps the coordinates of the
  stages still to come.
* `Label.IsSmallOld.abs_g_mul_norm_val_le_of_mem_stageChainDomain`: `g_j ‖B_j(b)‖ ≤ a_8` on the
  domain of the composite.
* `MinimiserConstants.IsStageNumbers.stageDensity_pos`,
  `MinimiserConstants.IsStageNumbers.exists_stageDensity_le`,
  `MinimiserConstants.IsStageNumbers.exists_stageChainWeight_le`: the densities of the stages are
  positive on their domains, and they and their composite are bounded uniformly in the data.

## References

* Core, `lem:stage-coordinates`(i), (iii), `eq:stage-jacobian`, `thm:fluctuation-coordinates`(iii),
  `lem:jacobian-factor`(ii), (iv), `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory Function

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The coordinates of the stages along the chain -/

/-- **The coordinates of the scale `i` at the level `s`** are those of `D*_i`, for a stage
`h ≤ i < s` of the operation. -/
theorem mem_stageChainStars {s i : ℕ} {b : Fin 4 × Site (C.cellNum i)} :
    b ∈ ℓ.stageChainStars P X s i ↔
      ∃ h : P.oldOrder n ≤ i ∧ i < s ∧ i < n, b ∈ ℓ.stageStarBonds P X i h.2.2 := by
  unfold stageChainStars
  split_ifs with h
  · exact ⟨fun hb ↦ ⟨h, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩
  · exact ⟨fun hb ↦ absurd hb (notMem_empty _), fun ⟨h', _⟩ ↦ absurd h' h⟩

/-- The coordinates still to come at a level are still to come at the higher levels. -/
theorem stageChainStars_mono {s s' : ℕ} (h : s ≤ s') (i : ℕ) :
    ℓ.stageChainStars P X s i ⊆ ℓ.stageChainStars P X s' i := fun _ hb ↦ by
  obtain ⟨hi, hb⟩ := mem_stageChainStars.1 hb
  exact mem_stageChainStars.2 ⟨⟨hi.1, hi.2.1.trans_le h, hi.2.2⟩, hb⟩

namespace IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (V₀ : Data G C.toScales)

omit [CompactSpace G.carrier] in
/-- **The coordinates which the stage `j = h + m` takes**, as the coordinates `B` on `D*_j` of the
stage (`stageInEquiv`): `B` at the bond `b` of `D*_j`, read on the unit lattice of `T^{(j+1)}`, is
the variable of the coordinate at `b`. -/
theorem stageInEquiv_apply_snd {m : ℕ} (hm : P.oldOrder n + m < n)
    (w : (i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
    (hb' : C.unitBond _ (hm.trans_le ℓ.ord_le) b ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    (stageInEquiv 𝔫 hm w).2 ⟨_, hb'⟩ =
      w ⟨.inr ⟨P.oldOrder n + m, b⟩, inr_mem_disjSum.2 (mem_map_of_mem _ hb)⟩ := by
  change MeasurableEquiv.finsetPiCongr _ _ _ _ = _
  rw [MeasurableEquiv.finsetPiCongr_apply]
  exact MeasurableEquiv.piFinsetMap_symm_apply _ _

/-- **The composite of the stages keeps the coordinates of the stages still to come** (Core,
`lem:stage-coordinates`(iii)): the coordinate `B_i(b)` of a stage `i < h + s` is a variable of the
level `h + s` which the stages `h + s, …, n - 1` keep, so that the composite of these stages leaves
it unchanged. -/
theorem stageChain_apply_inr
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))) {s i : ℕ} {b : Fin 4 × Site (C.cellNum i)}
    (hs : s ≤ n - P.oldOrder n)
    (h₁ : .inr ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n + s))
    (h₂ : .inr ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder n + (n - P.oldOrder n))) :
    hX.stageChain hL 𝔫 V₀ s x ⟨_, h₁⟩ = x ⟨_, h₂⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, s + d = n - P.oldOrder n := ⟨_, Nat.add_sub_cancel' hs⟩
  induction d generalizing s with
  | zero =>
    obtain rfl : s = n - P.oldOrder n := hd
    rw [stageChain_self]
    rfl
  | succ d ih =>
    have hsN : s < n - P.oldOrder n := by omega
    have hm : P.oldOrder n + s < n := by omega
    obtain ⟨hi, -⟩ := mem_stageChainStars.1 (inr_mk_mem_stageChainIndex.1 h₁)
    have h₁' : .inr ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n + s + 1) :=
      inr_mk_mem_stageChainIndex.2 <| stageChainStars_mono (Nat.le_succ _) _ <|
        inr_mk_mem_stageChainIndex.1 h₁
    have hk : .inr ⟨i, b⟩ ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + s) hm :=
      mem_sdiff.2 ⟨h₁', fun h ↦ Scales.mk_notMem_map_bondMk hi.2.1.ne
        (inr_mem_disjSum.1 h)⟩
    rw [hX.stageChain_of_lt hL 𝔫 V₀ hsN, comp_apply, hX.stageStep_of_lt hL 𝔫 V₀ hm,
      piFinsetUnionSkew_apply_of_mem_left _ hk h₁']
    exact ih (s := s + 1) (by omega) h₁' (by omega)

/-- **On the domain of the composite of the stages the coordinates lie in balls** (Core,
`lem:stage-coordinates`(iii), `thm:r-operation`(v)): a coordinate `B_i(b)` among the variables of
the integral satisfies `|g_i| ‖B_i(b)‖ ≤ a_8`, whatever the data from which the chain starts.  The
stage `i` takes it unchanged (`stageChain_apply_inr`), and its domain asks `g_i ‖B_i‖_∞ ≤ a_8`
(`stageCoordinateBall`). -/
theorem abs_g_mul_norm_val_le_of_mem_stageChainDomain
    {y : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))} (hy : y ∈ hX.stageChainDomain hL 𝔫 V₀) {i : ℕ}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : .inr ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder n + (n - P.oldOrder n))) :
    |𝔫.g i| * ‖LieSpace.val (y ⟨.inr ⟨i, b⟩, hb⟩ : LieSpace 𝔫.cubeTest.hG)‖ ≤
      fluctCoordRadius 𝔫.cubeTest.r C.L := by
  obtain ⟨⟨hhi, hlt, hin⟩, hbs⟩ := mem_stageChainStars.1 (inr_mk_mem_stageChainIndex.1 hb)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hhi
  have hm : P.oldOrder n + m < n := hin
  have hstep := hy m (mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
  rw [hX.stageStepSet_of_lt hL 𝔫 V₀ hm] at hstep
  have hb' : C.unitBond _ (hm.trans_le ℓ.ord_le) b ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds := by
    rw [starBonds_stageCoordinateSets]
    exact mem_map_of_mem _ hbs
  have h := (norm_val_le_norm_lieForm _ ⟨_, hb'⟩).trans hstep.2
  rw [Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, stageInEquiv_apply_snd 𝔫 hm _ hbs] at h
  have h₁ : .inr ⟨P.oldOrder n + m, b⟩ ∈
      ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n + (m + 1)) :=
    inr_mk_mem_stageChainIndex.2 (mem_stageChainStars.2 ⟨⟨hhi, by omega, hin⟩, hbs⟩)
  rw [← hX.stageChain_apply_inr hL 𝔫 V₀ y (by omega) h₁ hb]
  exact h

end IsSmallOld

end Label

/-! ### The densities of the stages -/

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

include hN hc in
/-- **The density of the coordinates of a stage is positive on its domain** (Core,
`eq:stage-jacobian`, `thm:fluctuation-coordinates`(iii)): `g_j > 0`, and `𝒥 > 0` at the
fluctuations `g_j ‖B‖_∞ ≤ a_8` of a setting of the coordinates
(`IsCoordinateSetting.fluctJacobian_pos`). -/
theorem IsStageNumbers.stageDensity_pos {m : ℕ} (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales} {p} (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V) :
    0 < hX.stageDensity hL 𝔫 m hm V p :=
  mul_pos (pow_pos (hN.g_pos hm) _)
    (((hN.isReferenceFamily hc hX hL hm V).isCoordinateSetting p.1 hp.1).fluctJacobian_pos
      𝔫.cubeTest.hr C.odd_L (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
      (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos) hp.2)

include hN hc in
/-- **The density of the coordinates of a stage is bounded on its domain, uniformly in the data**
(Core, `eq:stage-jacobian`, `lem:jacobian-factor`(ii), (iv)): `g_j^{𝖽 #D*_j} 𝒥(W, g_j B)` with
`g_j ‖B‖_∞ ≤ a_8` and the reference fields `V^ref_W` forming settings of the coordinates
(`lem:stage-coordinates`(i)), where `𝒥` is bounded uniformly in the reference field
(`exists_fluctJacobian_le`). -/
theorem IsStageNumbers.exists_stageDensity_le {m : ℕ} (hm : P.oldOrder n + m < n) :
    ∃ M, ∀ V p, p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V → hX.stageDensity hL 𝔫 m hm V p ≤ M := by
  obtain ⟨M, hM⟩ := exists_fluctJacobian_le 𝔫.cubeTest.hG 𝔫.cubeTest.hr C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)
    (S := ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
  exact ⟨_, fun V p hp ↦ mul_le_mul_of_nonneg_left
    (hM _ _ ((hN.isReferenceFamily hc hX hL hm V).isCoordinateSetting p.1 hp.1) _ hp.2).2
    (pow_nonneg (hN.g_pos hm).le _)⟩

include hN hc in
/-- **The density of a stage, as a step of the chain, is bounded uniformly in the data**
(`exists_stageDensity_le`; zero off the domain and beyond the last stage). -/
theorem IsStageNumbers.exists_stageStepWeight_le (m : ℕ) :
    ∃ M : ℝ≥0, ∀ V₀ y, hX.stageStepWeight hL 𝔫 V₀ m y ≤ M := by
  classical
  by_cases hm : P.oldOrder n + m < n
  · obtain ⟨M, hM⟩ := hN.exists_stageDensity_le hc hX hL hm
    refine ⟨M.toNNReal, fun V₀ y ↦ ?_⟩
    rw [hX.stageStepWeight_of_lt hL 𝔫 V₀ hm, comp_apply]
    simp only [uncurry, stageStepDensity, curry_apply, Set.piecewise]
    split_ifs with hd
    · exact ENNReal.ofReal_le_ofReal (hM _ _ hd)
    · exact zero_le
  · exact ⟨0, fun V₀ y ↦ by simp [stageStepWeight, hm]⟩

include hN hc in
/-- **The density of the composite of the stages is bounded uniformly in the data** (Core,
`eq:stage-jacobian` at the stages `h, …, n - 1`): the product of the bounds of the stages
(`exists_stageStepWeight_le`). -/
theorem IsStageNumbers.exists_stageChainWeight_le :
    ∃ M : ℝ≥0, ∀ V₀ x, hX.stageChainWeight hL 𝔫 V₀ x ≤ M := by
  choose M hM using hN.exists_stageStepWeight_le hc hX hL
  refine ⟨∏ k ∈ range (n - P.oldOrder n), M k, fun V₀ x ↦ ?_⟩
  push_cast
  exact prod_le_prod fun k _ ↦ hM k V₀ _

include hN hc in
/-- **The density of the composite of the stages is positive on its domain** (Core,
`eq:stage-jacobian` at the stages `h, …, n - 1`): so are the densities of the stages
(`stageDensity_pos`). -/
theorem IsStageNumbers.stageChainWeight_pos {V₀ : Data G C.toScales}
    {x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))} (hx : x ∈ hX.stageChainDomain hL 𝔫 V₀) :
    0 < hX.stageChainWeight hL 𝔫 V₀ x := by
  classical
  refine pos_iff_ne_zero.2 (prod_ne_zero_iff.2 fun k hk ↦ ?_)
  have hm : P.oldOrder n + k < n := by have := mem_range.1 hk; omega
  have hk' := hx k (mem_Ico.2 ⟨Nat.zero_le _, mem_range.1 hk⟩)
  simp only [stageStepSet, hm, ↓reduceDIte] at hk'
  simp only [stageStepWeight, hm, ↓reduceDIte, comp_apply, uncurry, stageStepDensity,
    curry_apply]
  rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_preimage.1 hk')]
  exact (ENNReal.ofReal_pos.2 (hN.stageDensity_pos hc hX hL hm hk')).ne'

end MinimiserConstants

end WilsonLoop

end CoreLean
