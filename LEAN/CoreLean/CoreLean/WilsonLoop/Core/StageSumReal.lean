module

public import CoreLean.StepPartsReal
public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.StageMeasure

/-!
# The contribution of the stages at real fields

The terms `log 𝒥(W_j, g_j B_j) - g_j⁻² 𝐆(𝖯_j, V_j^{(m)})` of the lumped term (Core, `BALABAN_CORE.tex`, `def:left-behind`(K6)) at data with values in `G`, as `prop:lumped-real` uses them: the gauge action is at least zero, and the logarithms of the Jacobians are bounded by the numbers of bonds.

* `Scales.re_complexGaugeFixing_nonneg`: the gauge action of a gauge field which is near `1` in the blocks.
* `Label.IsSmallOld.re_pairStageSum_le`: the bound of the sum over the stages.
* `Label.IsSmallOld.re_pairStageSum_le_of_isGaugeFixingCentre`: the bound at a real centre.
-/

@[expose] public section

open Finset Module

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The gauge action is at least zero at real fields** (Core, `def:gauge-fixing`): if the values of a gauge field at the bonds inside the blocks are within `ϱ_L/4` of `1`, `ϱ_L` the number `blockTransportRadius`, then the mean transports are unitary, and `1 - Re tr` of each is at least zero. -/
theorem Scales.re_complexGaugeFixing_nonneg {S : Scales} {j : ℕ} {hj : j < S.k} {P : Finset (S.cells (j + 1) hj).Idx} {V : Config N (S.cellNum j)} (hV : ∀ μ x, V μ x ∈ G.carrier)
    (hb : ∀ z ∈ S.offCentrePoints j hj P, ∀ b ∈ bondsIn (S.blockPts hj (CubeGrid.parent (S.cells j (Nat.le_of_succ_le hj)) (S.cells (j + 1) hj) z)), ‖(V b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ blockTransportRadius S.L / 4) :
    0 ≤ (S.complexGaugeFixing hj P V).re := by
  rw [Scales.complexGaugeFixing, Complex.re_sum]
  refine sum_nonneg fun z hz ↦ ?_
  have hg := (Scales.goodAt_norm_meanTrans_moveC_le (hj := hj) (z := z) (V := V) (hb z hz) (B := 0) (by rw [norm_zero]; exact (blockTransportRadius_pos _).le)).1
  rw [moveC_zero] at hg
  have hu := RetainedUnit.trans_unitary hV hg (S.blockPt hj z)
  rw [Scales.meanTrans, aTerm, ntr_reW_of_unitary _ hu, Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_nonneg]
  exact (Complex.re_le_norm _).trans ((norm_ntr_le_opNorm _).trans (CStarRing.norm_of_mem_unitary hu).le)

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The contribution of the stages at real fields** (Core, the proof of `prop:lumped-real`, "The parts of `𝖥_X`", with `def:left-behind`(K6)): let the data of every stage have values in `G` and be within `ϱ_L/4` of `1` at the bonds inside the blocks of the gauge fixing, and let the density
of the Haar measure be at most `M ≥ 1` at the coordinates of the stages. Then `Re Σ_j (log 𝒥(W_j, g_jB_j) - g_j⁻² 𝐆(𝖯_j, V_j^{(m)}))` is at most `Σ_j (#D^*_j log M + #𝖼(D_j) (3 𝖽 log L + 𝖽/3))`: the gauge actions are at least zero. -/
theorem Label.IsSmallOld.re_pairStageSum_le (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (V : ComplexData N C.toScales)
    (hV : ∀ m : Fin P.depth, ∀ μ x, hX.pairLabelData hL 𝔫 Z V B.toForms m (P.oldOrder n + m) μ x ∈ G.carrier)
    (hb : ∀ m : Fin P.depth, ∀ z ∈ ℓ.stageGaugeSites P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2),
      ∀ b ∈ bondsIn (C.blockPts ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le) (CubeGrid.parent (C.cells _ ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le).le) (C.cells _ ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le)) z)),
        ‖(hX.pairLabelData hL 𝔫 Z V B.toForms m (P.oldOrder n + m) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ blockTransportRadius C.L / 4)
    {M : ℝ} (hM : 1 ≤ M) (hσ : ∀ m : Fin P.depth, ∀ s, haarDensity 𝔫.cubeTest.hG (B m (hX.isActive.oldOrder_add_lt m.2) s) ≤ M) :
    (hX.pairStageSum hL 𝔫 Z B V).re ≤ ∑ m : Fin P.depth, (#(ℓ.stageCoordinateSets P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)).starBonds * Real.log M +
      #(ℓ.stageCoarseBonds P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) * (3 * finrank ℝ (LieSpace 𝔫.cubeTest.hG) * Real.log C.L + finrank ℝ (LieSpace 𝔫.cubeTest.hG) / 3)) := by
  rw [Label.IsSmallOld.pairStageSum, Complex.re_sum]
  refine sum_le_sum fun m _ ↦ ?_
  have hm := hX.isActive.oldOrder_add_lt m.2
  have hG₀ : 0 ≤ (hX.pairStageGaugeAction hL 𝔫 Z B V m).re := by
    rw [Label.IsSmallOld.pairStageGaugeAction, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (Scales.re_complexGaugeFixing_nonneg (hV m) (hb m))
  have hlog (s) : Real.log (haarDensity 𝔫.cubeTest.hG (B m hm s)) ≤ Real.log M := by
    rcases (haarDensity_nonneg 𝔫.cubeTest.hG (B m hm s)).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact Real.log_nonneg hM
    · exact Real.log_le_log h (hσ m s)
  have hsum : ∑ s, Real.log (haarDensity 𝔫.cubeTest.hG (B m hm s)) ≤ #(ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds * Real.log M := by
    refine (sum_le_card_nsmul univ _ _ fun s _ ↦ hlog s).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_coe]
  have hJ (U : Config N (C.L * C.cellNum (P.oldOrder n + m + 1))) : (∑ c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm, jacobianTerm 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L U c).re ≤ #(ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) * (finrank ℝ (LieSpace 𝔫.cubeTest.hG) / 3 : ℝ) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun c _ ↦ norm_jacobianTerm_le 𝔫.cubeTest.hG).trans_eq (nsmul_eq_mul _ _)))
  rw [Complex.sub_re, Label.IsSmallOld.pairStageLogJacobian, logFluctJacobianAt, Complex.add_re, Complex.ofReal_re, coarse_stageCoordinateSets]
  linarith only [hG₀, hsum, hJ ((hX.pairLabelData hL 𝔫 Z V B.toForms m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))]

/-- **The contribution of the stages at a real centre** (Core, the proof of `prop:lumped-real`, with `cor:label-data-orders`(iii)): `Label.IsSmallOld.re_pairStageSum_le` at the data and the coordinates of a centre, where the recursion of the pair gives the real data of the label
(`Label.IsSmallOld.exists_pairLabelData_eq`) and the blocks satisfy `Label.IsSmallOld.IsGaugeFixingCentre`. -/
theorem Label.IsSmallOld.re_pairStageSum_le_of_isGaugeFixingCentre (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
    (hdata : ∀ m, hX.pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms m = (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex)
    (hZ : ∀ m : Fin P.depth, hX.IsGaugeFixingCentre hL 𝔫 Z (hX.isActive.oldOrder_add_lt m.2)) {M : ℝ} (hM : 1 ≤ M) (hσ : ∀ m : Fin P.depth, ∀ s, haarDensity 𝔫.cubeTest.hG (Z.coord m (hX.isActive.oldOrder_add_lt m.2) s) ≤ M) :
    (hX.pairStageSum hL 𝔫 Z Z.coord Z.data.toComplex).re ≤ ∑ m : Fin P.depth, (#(ℓ.stageCoordinateSets P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)).starBonds * Real.log M +
      #(ℓ.stageCoarseBonds P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) * (3 * finrank ℝ (LieSpace 𝔫.cubeTest.hG) * Real.log C.L + finrank ℝ (LieSpace 𝔫.cubeTest.hG) / 3)) := by
  refine hX.re_pairStageSum_le hL 𝔫 Z Z.coord Z.data.toComplex (fun m μ x ↦ ?_) (fun m z hz b hb ↦ ?_) hM hσ
  · rw [hdata]
    exact (hX.realLabelData hL 𝔫 Z.data Z.coord m (P.oldOrder n + m) μ x).2
  · rw [hdata]
    exact ((hZ m).norm_sub_one_le z hz b hb).trans (by linarith only [blockTransportRadius_pos C.L])

end CoreLean.WilsonLoop

end
