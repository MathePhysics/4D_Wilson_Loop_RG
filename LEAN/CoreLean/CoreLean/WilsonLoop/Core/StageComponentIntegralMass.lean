module

public import CoreLean.WilsonLoop.Core.StageChainBounds
public import CoreLean.WilsonLoop.Core.StageComponentIntegral
public import CoreLean.WilsonLoop.Core.StageComponentIntegralSlab

/-!
# The masses of the integral of a component in the coordinates of the stages are bounded

The integral `𝐓'_n(X)` of a small and old component in the coordinates of the stages (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`(v), `lem:stage-coordinates`(iii);
`MinimiserConstants.IsStageNumbers.componentIntegral`) has the density `J(W, β)`, the product of
the densities of the stages on the domain of their composite (`eq:stage-jacobian`), cut off to a
set `R` of parameters.  For `R = univ ×ˢ R'`, `R'` a measurable set of rests of finite measure, its
masses `∫ J(W, β) dν(β)` are bounded uniformly in the field `W` off the box.

* The density of the composite is bounded uniformly in the data from which it starts
  (`IsStageNumbers.exists_stageChainWeight_le`, by `lem:jacobian-factor`).
* On the domain of the composite the coordinates `B_j` lie in the balls `g_j ‖B_j(b)‖ ≤ a_8`
  (`Label.IsSmallOld.abs_g_mul_norm_val_le_of_mem_stageChainDomain`), and the averages are gauge
  fields, with the Haar measure, of mass `1`.  So the coordinates `β = (o, r)` where `J` does not
  vanish lie in a box of finite measure times `R'`.

The mass is at most the bound of the density times the measure of the box times that of `R'`.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageOtherBox`: the box of the other variables of the level `n`, of
  finite measure.

## Main statements

* `MinimiserConstants.IsStageNumbers.exists_mass_componentIntegral_le`: the masses of the integral
  of a component in the coordinates of the stages, cut off to `univ ×ˢ R'`, are bounded uniformly
  in `W` (`thm:r-operation`(v)).

## References

* Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii), `eq:stage-jacobian`,
  `lem:jacobian-factor`, `def:step-operation`.
-/

@[expose] public section

open Finset MeasureTheory Function

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open GaugeGroup

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {j : ℕ} (ℓ : Label C (j + 1)) (P : ROperationParams)
  (X : Finset (C.pi (j + 1) ℓ.ord_le).Idx) {G : GaugeGroup N} (𝔫 : StageNumbers C G)

/-- **The box of the other variables of the level `n`** (Core, `lem:stage-coordinates`(iii)): the
averages are free, and the coordinates `B_i(b)` lie in the closed operator-norm balls of radius
`a_8 / |g_i|`, of finite measure by construction; where `g_i ≠ 0` these are the balls
`|g_i| ‖B_i(b)‖ ≤ a_8` of the source, in which the domain of the composite of the stages puts them
(`MinimiserConstants.IsStageNumbers.mem_stageOtherBox_of_mem_stageChainDomain`). -/
def stageOtherBox : Set (ℓ.stageOtherSpace P X 𝔫.cubeTest.hG) :=
  Set.univ.pi fun i ↦ fieldOrCoordBall G 𝔫.cubeTest.hG
    (fun b ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|) i.1

variable {ℓ P X 𝔫}

/-- The box of the other variables of the level `n` is a Borel set. -/
theorem measurableSet_stageOtherBox : MeasurableSet (ℓ.stageOtherBox P X 𝔫) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_fieldOrCoordBall _ i.1

/-- **The box of the other variables of the level `n` has finite measure.** -/
theorem stageOtherMeasure_stageOtherBox_lt_top [CompactSpace G.carrier] :
    ℓ.stageOtherMeasure P X 𝔫.cubeTest.hG (ℓ.stageOtherBox P X 𝔫) < ⊤ := by
  rw [stageOtherBox, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ fieldOrCoordMeasure_fieldOrCoordBall_lt_top _ _

end Label

/-! ### The bound of the masses -/

namespace MinimiserConstants

open Label Label.IsSmallOld DensityTerm.ComponentForm DensityTerm.ComponentForm.HaarBlock

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {j : ℕ} {t : CoreTerm C G (j + 1)}
  {f : t.ComponentForm} {P : ROperationParams} {X : t.label.largeComponents}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hc : K.IsStageConstant hr hG c)
  (B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X)
    (t.label.stageHaarBond P.toOperationParams X))
  (hX : t.label.IsSmallOld P.toOperationParams X) (hℓ : t.label.IsolatedRelics) (hL : 28 ≤ C.L)
  (x₀ : t.Field) (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier)

include hN in
/-- **Where the density of the integral in the coordinates of the stages does not vanish, the
other variables of the level `n` lie in the balls `g_j ‖B_j(b)‖ ≤ a_8`** (Core,
`lem:stage-coordinates`(iii), `thm:r-operation`(v)): they are those of a point of the domain of
the composite of the stages (`stageSlabEquiv_symm_apply_of_notMem_slab`), whose coordinates lie in
these balls (`abs_g_mul_norm_val_le_of_mem_stageChainDomain`), and `g_j > 0` at the stages. -/
theorem IsStageNumbers.mem_stageOtherBox_of_mem_stageChainDomain
    {w : t.label.slabBonds P X → G.carrier}
    {o : t.label.stageOtherSpace P X 𝔫.cubeTest.hG} {V₀ : Data G C.toScales}
    (h : (hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm (w, o) ∈ hX.stageChainDomain hL 𝔫 V₀) :
    o ∈ t.label.stageOtherBox P X 𝔫 := by
  rintro ⟨⟨k, b⟩ | ⟨k, b⟩, hi⟩ -
  · exact Set.mem_univ _
  have hk := (mem_sdiff.1 hi).1
  obtain ⟨⟨hhk, -, hkn⟩, -⟩ := mem_stageChainStars.1 (inr_mk_mem_stageChainIndex.1 hk)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hhk
  have hg : 0 < |𝔫.g (P.oldOrder (j + 1) + m)| := abs_pos_of_pos (hN.g_pos hkn)
  have hb := hX.abs_g_mul_norm_val_le_of_mem_stageChainDomain hL 𝔫 V₀ h hk
  rw [hX.stageSlabEquiv_symm_apply_of_notMem_slab 𝔫.cubeTest.hG hℓ w o ⟨_, hi⟩] at hb
  exact (le_div_iff₀' hg).2 hb

include hN hc in
/-- **The masses of the integral of a component in the coordinates of the stages are bounded**
(Core, `thm:r-operation`(v), `eq:stage-jacobian`, `lem:jacobian-factor`, `def:step-operation`):
with the parameters cut off to `univ ×ˢ R'`, `R'` a measurable set of rests of finite measure, the
masses `∫ J(W, β) dν(β)` are bounded uniformly in the field `W` off the box.  The density of the
composite of the stages is bounded uniformly in the data (`exists_stageChainWeight_le`), and the
coordinates `β = (o, r)` where it does not vanish lie in the box of the balls
`g_j ‖B_j(b)‖ ≤ a_8` times `R'` (`mem_stageOtherBox_of_mem_stageChainDomain`), of finite
measure: the mass is at most the bound of the density times the measure of the box times that
of `R'`. -/
theorem IsStageNumbers.exists_mass_componentIntegral_le {R' : Set B.factor.Rest}
    (hR'm : MeasurableSet R') (hR' : B.factor.restMeasure R' < ⊤) :
    ∃ m : ℝ≥0, ∀ W, (hN.componentIntegral hc B hX hℓ hL x₀ c₀
      (MeasurableSet.univ.prod hR'm)).mass W ≤ m := by
  obtain ⟨M, hM⟩ := hN.exists_stageChainWeight_le hc hX hL
  have hfin : (M : ℝ≥0∞) * (t.label.stageOtherMeasure P X 𝔫.cubeTest.hG
      (t.label.stageOtherBox P X 𝔫) * B.factor.restMeasure R') ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top stageOtherMeasure_stageOtherBox_lt_top.ne hR'.ne)
  refine ⟨((M : ℝ≥0∞) * (t.label.stageOtherMeasure P X 𝔫.cubeTest.hG
      (t.label.stageOtherBox P X 𝔫) * B.factor.restMeasure R')).toNNReal, fun W ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  -- The density is at most `M` on the box times `R'` and vanishes off it.
  have hJ : ∀ β, (B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ (Set.univ ×ˢ R') (W, β)) ≤
      (t.label.stageOtherBox P X 𝔫 ×ˢ R').indicator (fun _ ↦ (M : ℝ≥0∞)) β := by
    rintro ⟨o, r⟩
    refine Set.indicator_apply_le' (fun hR ↦ Set.indicator_apply_le' (fun hy ↦ ?_)
      fun _ ↦ zero_le) fun _ ↦ zero_le
    have hmem : (o, r) ∈ t.label.stageOtherBox P X 𝔫 ×ˢ R' :=
      ⟨hN.mem_stageOtherBox_of_mem_stageChainDomain hX hℓ hL hy, hR.1.2⟩
    rw [Set.indicator_of_mem hmem]
    exact hM _ _
  calc (hN.componentIntegral hc B hX hℓ hL x₀ c₀ (MeasurableSet.univ.prod hR'm)).mass W
      ≤ ∫⁻ β, (t.label.stageOtherBox P X 𝔫 ×ˢ R').indicator (fun _ ↦ (M : ℝ≥0∞)) β
          ∂((t.label.stageOtherMeasure P X 𝔫.cubeTest.hG).prod B.factor.restMeasure) :=
        lintegral_mono fun β ↦ ENNReal.coe_toNNReal_le_self.trans (hJ β)
    _ = M * (t.label.stageOtherMeasure P X 𝔫.cubeTest.hG (t.label.stageOtherBox P X 𝔫) *
          B.factor.restMeasure R') := by
        rw [lintegral_indicator_const (measurableSet_stageOtherBox.prod hR'm), Measure.prod_prod]

include hN hc in
/-- **The mass of the integral of a component in the coordinates of the stages vanishes exactly
where the coordinates reaching the domain of the composite of the stages are null** (Core,
`eq:stage-jacobian`): the density is the density of the composite on its domain, positive there
(`stageChainWeight_pos`), cut off to the parameters in `R`.  So at the field `W` off the box the
mass is not `0` iff the coordinates `β` with parameters in `R` and level-`n` variables in the domain
of the composite at the local data of the parameters have positive measure. -/
theorem IsStageNumbers.mass_componentIntegral_ne_zero_iff
    {R : Set ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest)} (hR : MeasurableSet R)
    (W : t.label.offBoxBonds P X → G.carrier) :
    (hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).mass W ≠ 0 ↔
      (t.label.stageOtherMeasure P X 𝔫.cubeTest.hG).prod B.factor.restMeasure
        {β | (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1 ∈ R ∧
          (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).2 ∈ hX.stageChainDomain hL 𝔫
            (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1)} ≠ 0 := by
  have hm : Measurable fun β ↦ ((hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).dens (W, β) :
      ℝ≥0∞) :=
    ((hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).measurable_dens.comp
      measurable_prodMk_left).coe_nnreal_ennreal
  rw [ComponentIntegral.mass, Ne, lintegral_eq_zero_iff hm, Filter.EventuallyEq, ae_iff]
  refine not_congr (Eq.to_iff ?_)
  congr 2
  refine Set.ext fun (β : t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest) ↦ ?_
  simp only [Pi.zero_apply, ENNReal.coe_eq_zero]
  change ¬(B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R (W, β)).toNNReal = 0 ↔ _
  rw [ENNReal.toNNReal_eq_zero_iff, not_or, and_iff_left (B.stageJacobian_ne_top hX hℓ hL 𝔫 x₀ c₀
    R _), stageJacobian]
  by_cases h₁ : (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1 ∈ R
  · have h₁' : (W, β) ∈ B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG ⁻¹' (R ×ˢ Set.univ) :=
      ⟨h₁, Set.mem_univ _⟩
    rw [Set.indicator_of_mem h₁', comp_apply, uncurry]
    by_cases h₂ : (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).2 ∈ hX.stageChainDomain hL 𝔫
        (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1)
    · rw [Set.indicator_of_mem h₂]
      exact iff_of_true (hN.stageChainWeight_pos hc hX hL h₂).ne' ⟨h₁, h₂⟩
    · rw [Set.indicator_of_notMem h₂]
      exact iff_of_false (not_not.2 rfl) fun h ↦ h₂ h.2
  · have h₁' : (W, β) ∉ B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG ⁻¹' (R ×ˢ Set.univ) :=
      fun h ↦ h₁ h.1
    rw [Set.indicator_of_notMem h₁']
    exact iff_of_false (not_not.2 rfl) fun h ↦ h₁ h.1

end MinimiserConstants

end WilsonLoop

end CoreLean
