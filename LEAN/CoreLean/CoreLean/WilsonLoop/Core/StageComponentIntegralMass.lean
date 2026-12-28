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

* `CoreLean.WilsonLoop.fieldOrCoordBall`: the values of the variables whose coordinates lie in
  given balls, the gauge fields being free.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.isBounded_setOf_norm_val_le`: the elements of `𝔤` of
  bounded operator norm form a bounded set.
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

namespace GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The elements of `𝔤` of bounded operator norm form a bounded set**: the inclusion
`𝔤 → M_N(ℂ)` is injective and linear on a finite-dimensional space, hence antilipschitz. -/
theorem isBounded_setOf_norm_val_le (ρ : ℝ) :
    Bornology.IsBounded {B : LieSpace hG | ‖val B‖ ≤ ρ} := by
  obtain ⟨K, -, hK⟩ := (val (hG := hG)).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 val_injective)
  convert hK.isBounded_preimage (Metric.isBounded_closedBall (x := (0 : Matrix (Fin N) (Fin N) ℂ))
    (r := ρ)) using 1
  ext B
  simp

end GaugeGroup.LieSpace

open GaugeGroup

namespace WilsonLoop

variable {N : ℕ}

/-! ### Boxes of variables -/

section FieldOrCoord

variable (G : GaugeGroup N) (hG : G.LieInput) {ι : Type*}

/-- **The values of the variables whose coordinates lie in balls**: a gauge field is free, a
coordinate `B` at the index `b` satisfies `‖B‖ ≤ ρ b`, in the operator norm of `M_N(ℂ)`. -/
def fieldOrCoordBall (ρ : ι → ℝ) : ∀ i, Set (FieldOrCoord G hG ι i)
  | .inl _ => Set.univ
  | .inr b => {B : LieSpace hG | ‖LieSpace.val B‖ ≤ ρ b}

variable {G hG}

theorem measurableSet_fieldOrCoordBall (ρ : ι → ℝ) :
    ∀ i, MeasurableSet (fieldOrCoordBall G hG ρ i)
  | .inl _ => MeasurableSet.univ
  | .inr _ => (isClosed_le (LieSpace.continuous_val.norm) continuous_const).measurableSet

variable [CompactSpace G.carrier]

/-- **The balls of the coordinates have finite measure**, and so has the Haar measure of the gauge
fields. -/
theorem fieldOrCoordMeasure_fieldOrCoordBall_lt_top (ρ : ι → ℝ) :
    ∀ i, fieldOrCoordMeasure G hG ι i (fieldOrCoordBall G hG ρ i) < ⊤
  | .inl _ => measure_lt_top (haar G) _
  | .inr b => (LieSpace.isBounded_setOf_norm_val_le (hG := hG) (ρ b)).measure_lt_top
    (μ := (volume : Measure (LieSpace hG)))

end FieldOrCoord

namespace Label

variable {C : CubeSystem} {j : ℕ} (ℓ : Label C (j + 1)) (P : ROperationParams)
  (X : Finset (C.pi (j + 1) ℓ.ord_le).Idx) {G : GaugeGroup N} (𝔫 : StageNumbers C G)

/-- **The box of the other variables of the level `n`** (Core, `lem:stage-coordinates`(iii)): the
averages are free, and the coordinates `B_i(b)` lie in the balls `|g_i| ‖B_i(b)‖ ≤ a_8`, in which
the domain of the composite of the stages puts them
(`MinimiserConstants.IsStageNumbers.mem_stageOtherBox_of_mem_stageChainDomain`). -/
def stageOtherBox : Set (ℓ.stageOtherSpace P X 𝔫.cubeTest.hG) :=
  Set.univ.pi fun i ↦ fieldOrCoordBall G 𝔫.cubeTest.hG
    (fun b ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|) i.1

variable {ℓ P X 𝔫}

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

end MinimiserConstants

end WilsonLoop

end CoreLean
