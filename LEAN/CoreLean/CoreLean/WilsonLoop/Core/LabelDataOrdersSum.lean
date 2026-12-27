module

public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.CollectionDepths
public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.LabelDataOrdersGaugeFixing
public import CoreLean.WilsonLoop.Core.LabelDataOrdersJacobian

/-!
# The changes of the stage terms summed over a component

## Main definitions

* `ThresholdData.stageLogThreshold` fixes how small `γ` must be for the two scale comparisons.
* `Label.IsSmallOld.IsBoundedAnalyticStageFamily` collects the real-centre bounds, definedness,
  the bound on the move and holomorphy for a single stage.
* `Label.IsSmallOld.pairStageLogJacobian` and `Label.IsSmallOld.pairStageGaugeAction`
  evaluate the two varying terms at the data of one stage.
* `Label.IsSmallOld.pairStageSum` is their sum over the stages, the terms of `𝖦_X` other than the
  constants.

## Main statements

* `Label.IsSmallOld.card_stageGaugePoints_le` and `Label.IsSmallOld.card_stageCoarseBonds_le`
  bound both counts by multiples of `(M R_j)⁴`.
* `StepNumbers.IsAdmissible.stage_bounds` compares the rounded radii and the scaled cutoffs.
* `Label.IsSmallOld.norm_sum_pairStage_sub_le` bounds the change of the sum over all stages.

## Implementation notes

At order `j + 1` the box covering `Z_{j+1} ∩ X` already covers the whole stage domain.
Counting there saves a factor of `L` in each direction. We spend it on rounding `R_j`.
For `x = log ĝ_n⁻²`, the depth is at most `x²`. Thus `log ĝ_j⁻² ≤ x + 3 log x` throughout
the stages. Taking `x` large in terms of the exponents keeps them out of the final constant.

## References

Core `cor:label-data-orders`(iii), `def:left-behind`(K6), `def:treated-components`(ii),
`def:successive-sequences`, `lem:preparatory-geometry` and `def:admissible`.
-/

@[expose] public section

open Finset Metric Module Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo Blocks Cubes CubeGrid

variable {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace Label.IsSmallOld

/-- The points of the lattice of order `j + 1` in the stage domain of
`def:successive-sequences` fit in the box of `def:treated-components`(ii) at that order. -/
theorem card_pointsIn_stageDomain_le (hX : ℓ.IsSmallOld P X)
    (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    #((C.cells (j + 1) (hjn.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P X j)) ≤
      (100 * (C.M * C.R j)) ^ 4 := by
  obtain ⟨hk, c, hc⟩ := hX.inCube_inter (j + 1) (by omega) hjn
  rw [hX.Z_inter j hj hjn] at hc
  have hquot : (C.r (j + 1) hk).side / (C.cells (j + 1) hk).side = C.M * C.R (j + 1) := by
    refine Nat.div_eq_of_eq_mul_left (C.cells (j + 1) hk).side_pos ?_
    rw [C.r_side, Scales.cells_side]
  have hR : C.R (j + 1) ≤ C.R j := Nat.pow_le_pow_right C.L_pos (C.eR_succ_le j hk)
  calc
    _ ≤ #((C.cells (j + 1) hk).pointsIn ((C.r (j + 1) hk).unionSites
          (box c fun _ ↦ 100))) := card_le_card fun z hz ↦ mem_pointsIn.2
        (hc (oldNbhd_mono (by norm_num) (hX.stageDomain_subset_oldNbhd j (mem_pointsIn.1 hz))))
    _ = #(box c fun _ ↦ 100) * (C.M * C.R (j + 1)) ^ 4 := by
        rw [card_pointsIn_unionSites (C.cells_side_dvd_r hk), hquot]
    _ ≤ _ := by
        rw [mul_pow 100]
        gcongr
        simpa using card_box_le c fun _ ↦ 100

/-- **Core `cor:label-data-orders`(iii)**, the number of gauge points `#𝖯_j`. -/
theorem card_stageGaugePoints_le (hX : ℓ.IsSmallOld P X)
    (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    #(ℓ.stageGaugePoints P X j hjn) ≤ (100 * (C.M * C.R j)) ^ 4 := by
  refine (card_le_card ?_).trans (hX.card_pointsIn_stageDomain_le hj hjn)
  exact fun _ hz ↦ mem_pointsIn.2 (mem_inter.1 (mem_stageGaugePoints.1 hz)).1

/-- **Core `cor:label-data-orders`(iii)**, the number of central bonds `#𝖼(D_j)`. -/
theorem card_stageCoarseBonds_le (hX : ℓ.IsSmallOld P X)
    (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    #(ℓ.stageCoarseBonds P X j hjn) ≤ 8 * (100 * (C.M * C.R j)) ^ 4 := by
  exact (card_le_card sdiff_subset).trans
    ((Scales.card_bondsMeeting_le (hjn.trans_le ℓ.ord_le) _).trans
      (Nat.mul_le_mul_left _ (hX.card_pointsIn_stageDomain_le hj hjn)))

end Label.IsSmallOld

/-- A single lower threshold for the logarithms in `cor:label-data-orders`(iii).
The first inequality controls the depth, the second both powers used at a stage. -/
theorem exists_stageLogThreshold (r ν p : ℝ) (hr : 2 ≤ r) :
    ∃ Y : ℝ, 12 ≤ Y ∧ ∀ x ≥ Y, 6 + 2 * (r + |ν|) * Real.log x ≤ x ∧
      (1 + 3 * (Real.log x / x)) ^ max r p ≤ 2 := by
  obtain ⟨Y, hY, hlog⟩ := StepNumbers.exists_log_le (r + |ν|) (by linarith [abs_nonneg ν])
  have ht : Tendsto (fun x : ℝ ↦ 1 + 3 * (Real.log x / x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
  have hp := ht.rpow_const (p := max r p) (.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (hp.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  exact ⟨max Y Z, hY.trans (le_max_left ..), fun x hx ↦
    ⟨hlog x (le_trans (le_max_left ..) hx), hZ x (le_trans (le_max_right ..) hx)⟩⟩

/-- A threshold for `log γ⁻²` depending only on the exponents of `def:admissible`.
Only its specification in `exists_stageLogThreshold` is used. -/
def ThresholdData.stageLogThreshold (D : ThresholdData) : ℝ :=
  (exists_stageLogThreshold D.r D.ν D.p₁ D.two_le_r).choose

variable {s : StepNumbers} {D : ThresholdData} {N₀ : ℕ}

/-- The power comparison for both exponents in `cor:label-data-orders`(iii). -/
private theorem stage_rpow_le {x y r p : ℝ} (hx : 12 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ x + Real.log (2 * x ^ 2)) (hr : 2 ≤ r)
    (hb : (1 + 3 * (Real.log x / x)) ^ max r p ≤ 2) ⦃q : ℝ⦄ (hq : q ≤ max r p) :
    y ^ q ≤ 2 * x ^ q := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hxy
  have hdiv : y / x ≤ 1 + 3 * (Real.log x / x) := by
    rw [div_le_iff₀ hx', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hx'.ne']
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at hy
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ x by linarith)]
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hx' q), ← Real.div_rpow hy'.le hx'.le]
  exact (Real.rpow_le_rpow_of_exponent_le ((one_le_div hx').2 hxy) hq).trans
    ((Real.rpow_le_rpow (by positivity) hdiv (by linarith [le_max_left r p])).trans hb)

/-- Account for the difference between the reference and actual couplings in
`cor:label-data-orders`(iii) using `def:admissible`(i). -/
private theorem StepNumbers.IsAdmissible.delta_stage_le (h : s.IsAdmissible D C)
    (hn : n ≤ C.k) (hj : j ≤ C.k) (hx : 0 < logInv (s.ĝ j))
    (hp : logInv (s.ĝ j) ^ D.p₁ ≤ 2 * logInv (s.ĝ n) ^ D.p₁) :
    (s.g j ^ 2)⁻¹ * s.δ' D j ^ 2 ≤ 6 * ((s.g n ^ 2)⁻¹ * s.δ' D n ^ 2) := by
  have hu := h.ĝ_pos j hj
  have hv := h.ĝ_pos n hn
  have hg := hu.trans_le (h.ĝ_le_g j hj)
  have hg' := hv.trans_le (h.ĝ_le_g n hn)
  have ha := D.A₁_pos
  have ht : s.δ' D j / s.g j ≤ 2 * Real.sqrt (3 / 2) * (s.δ' D n / s.g n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hg hg']
    unfold StepNumbers.δ'
    calc
      _ ≤ D.A₁ * s.g j * (2 * logInv (s.ĝ n) ^ D.p₁) * (Real.sqrt (3 / 2) * s.ĝ n) := by
        have hpos := (Real.rpow_pos_of_pos hx D.p₁).trans_le hp
        have hgj := h.ĝ_le_g j hj
        have hgn := h.g_le_ĝ n hn
        gcongr
      _ = _ := by ring
  have hh := pow_le_pow_left₀ (by unfold StepNumbers.δ'; positivity) ht 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hh
  rw [div_pow, div_pow] at hh
  convert hh using 1 <;> ring

/-- **The two comparisons in the last step of Core `cor:label-data-orders`(iii)**.
Rounding costs at most one power of `L`. In the scaled coordinates we lose a factor of
two on the logarithmic power and a factor of `√(3/2)` on the ratio of couplings. -/
theorem StepNumbers.IsAdmissible.stage_bounds (h : s.IsAdmissible D C)
    (hL : 4 ≤ C.L) (hγ : D.stageLogThreshold ≤ logInv D.γ) (hn : n ≤ C.k)
    {k : ℕ} (hk : s.IsDepth D C n N₀ k) (hj : n - k ≤ j) (hjn : j < n) :
    C.R j ≤ C.L * C.R n ∧
      (s.g j ^ 2)⁻¹ * s.δ' D j ^ 2 ≤ 6 * ((s.g n ^ 2)⁻¹ * s.δ' D n ^ 2) := by
  have hspec : 12 ≤ D.stageLogThreshold ∧ ∀ x ≥ D.stageLogThreshold,
      6 + 2 * (D.r + |D.ν|) * Real.log x ≤ x ∧
      (1 + 3 * (Real.log x / x)) ^ max D.r D.p₁ ≤ 2 :=
    (exists_stageLogThreshold D.r D.ν D.p₁ D.two_le_r).choose_spec
  have hxn := hγ.trans (h.logInv_ge hn)
  have hx := hspec.1.trans hxn
  have hxj := h.logInv_le hjn.le hn
  have hkn : (n : ℝ) - j ≤ logInv (s.ĝ n) ^ 2 := by
    have hβ : 1 ≤ (1 + D.β₀) ^ 2 := one_le_pow₀ (by linarith [D.β₀_pos])
    calc
      _ ≤ (k : ℝ) := by
        rw [← Nat.cast_sub hjn.le]
        exact_mod_cast (show n - j ≤ k by omega)
      _ ≤ (1 + D.β₀) ^ 2 * k := le_mul_of_one_le_left (by positivity) hβ
      _ ≤ _ := h.depth_le hL hspec.1 (fun x hx ↦ (hspec.2 x hx).1) hγ hn hk le_rfl
  have hnj : (j : ℝ) < n := by exact_mod_cast hjn
  have hlog := (h.logInv_le_add_log hjn hn).trans (add_le_add_right
    (Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hnj))
      (mul_le_mul_of_nonneg_left hkn (by norm_num))) _)
  have hpow := stage_rpow_le hx hxj hlog D.two_le_r (hspec.2 _ hxn).2
  refine ⟨?_, h.delta_stage_le hn (hjn.le.trans hn) (by linarith) (hpow (le_max_right ..))⟩
  unfold CubeSystem.R
  rw [← pow_succ']
  apply Nat.pow_le_pow_right C.L_pos
  apply (h.R_least j (hjn.le.trans hn)).2
  change logInv (s.ĝ j) ^ D.r ≤ (C.L : ℝ) ^ (C.eR n + 1)
  rw [pow_succ']
  exact (hpow (le_max_left ..)).trans (mul_le_mul
    (by exact_mod_cast (show 2 ≤ C.L by omega)) (h.R_least n hn).1
    (Real.rpow_nonneg (by linarith) _) (by positivity))

/-- Combine the two bounds at one stage of `cor:label-data-orders`(iii),
with `V = (L M R_n)⁴` and `t = (δ'_n / g_n)²`. -/
private theorem stage_change_le {p q d L : ℕ} {a V t g δ ρ R : ℝ}
    (hV : 0 ≤ V) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (hp : (p : ℝ) ≤ 100 ^ 4 * V) (hq : (q : ℝ) ≤ 8 * (100 ^ 4 * V))
    (hg : (g ^ 2)⁻¹ * δ ^ 2 ≤ 6 * t) :
    q * ((16 / 3) * (d : ℝ) * ρ / R) +
      4 * (8 / a) ^ 2 * p * (L : ℝ) ^ 4 * (g ^ 2)⁻¹ * δ ^ 2 * ρ / R ≤
      100 ^ 4 * (8 * (16 / 3) * d + 24 * (8 / a) ^ 2 * (L : ℝ) ^ 4) *
        V * (t + 1) * ρ / R := by
  have h₁ : 1 ≤ t + 1 := by linarith
  have h₂ := hg.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num))
  calc
    _ = q * (16 / 3 * (d : ℝ) * ρ / R) * 1 +
        4 * (8 / a) ^ 2 * p * (L : ℝ) ^ 4 * ((g ^ 2)⁻¹ * δ ^ 2) * ρ / R := by ring
    _ ≤ 8 * (100 ^ 4 * V) * (16 / 3 * (d : ℝ) * ρ / R) * (t + 1) +
        4 * (8 / a) ^ 2 * (100 ^ 4 * V) * (L : ℝ) ^ 4 * (6 * (t + 1)) * ρ / R := by gcongr
    _ = _ := by ring

namespace Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
  (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG)

/-- The logarithm of the Jacobian in `def:left-behind`(K6), at the scaled coordinates `B`. -/
def pairStageLogJacobian (V : ComplexData N C.toScales) (m : Fin P.depth) : ℂ :=
  logFluctJacobianAt 𝔫.cubeTest.hG 𝔫.cubeTest.r _ (B m (hX.isActive.oldOrder_add_lt m.2))
    ((hX.pairLabelData hL 𝔫 Z V B.toForms m (P.oldOrder n + m)).cast
      (ℓ.cellNum_eq_of_lt (hX.isActive.oldOrder_add_lt m.2)))

/-- The gauge action in `def:left-behind`(K6), including the inverse squared coupling. -/
def pairStageGaugeAction (V : ComplexData N C.toScales) (m : Fin P.depth) : ℂ :=
  ((𝔫.g (P.oldOrder n + m) : ℂ) ^ 2)⁻¹ *
    C.complexGaugeFixing ((hX.isActive.oldOrder_add_lt m.2).trans_le ℓ.ord_le)
      (ℓ.stageGaugePoints P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2))
      (hX.pairLabelData hL 𝔫 Z V B.toForms m (P.oldOrder n + m))

/-- **The terms of `𝖦_X` other than the constants** (Core, `def:left-behind`(K6),
`cor:label-data-orders`(iii)), at the data `V` of the last stage and the scaled coordinates `B`: the
logarithm of the Jacobian minus the gauge action, summed over the stages. -/
def pairStageSum (V : ComplexData N C.toScales) : ℂ :=
  ∑ m : Fin P.depth, (hX.pairStageLogJacobian hL 𝔫 Z B V m - hX.pairStageGaugeAction hL 𝔫 Z B V m)

variable {hX hL 𝔫 Z B} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {W : E → ComplexData N C.toScales} {R ρ : ℝ} {b : ℕ → ℝ}

/-- **One stage at fixed real coordinates** (Core, `cor:label-data-orders`(iii)).
`exists_isGaugeFixingCentre_isRealNearTrivial` derives both centre bounds from the plaquettes
of `lem:label-data-real`(ii) at the next stage and the size of the coordinates. It uses the
mean axial gauge for `gaugeFixing` and `prop:unit-linearising`(iv) for `nearTrivial`.
The remaining fields express definedness, the move bound and holomorphy on the outer ball
from `lem:label-data-complex`. -/
structure IsBoundedAnalyticStageFamily (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
    (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (W : E → ComplexData N C.toScales)
    (R b : ℝ) (m : Fin P.depth) : Prop where
  /-- Trivial mean transports and the bound on the internal bonds. -/
  gaugeFixing : hX.IsGaugeFixingCentre hL 𝔫 Z (hX.isActive.oldOrder_add_lt m.2)
  /-- The real data on the two blocks of each coarse bond. -/
  nearTrivial : ∀ c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2),
    IsRealNearTrivial C.L G (((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex
      (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt (hX.isActive.oldOrder_add_lt m.2))) c
      (unitNearRadius 𝔫.cubeTest.r C.L)
  /-- The recursion is defined on the ball. -/
  defined : ∀ p ∈ ball 0 R, hX.IsLabelDataDefined hL 𝔫 Z (W p) B.toForms
  /-- The move on the layer of the stage has size at most `b`. -/
  isMoveOn : ∀ p ∈ ball 0 R,
    hX.IsStageDataMove hL 𝔫 Z (W p) B.toForms (hX.isActive.oldOrder_add_lt m.2) b
  /-- Holomorphy on the same layer. -/
  analyticAt : ∀ p ∈ ball 0 R,
    hX.IsStageDataAnalyticAt hL 𝔫 Z W B.toForms (hX.isActive.oldOrder_add_lt m.2) p

namespace IsBoundedAnalyticStageFamily

variable {m : Fin P.depth} {t : ℝ} (h : hX.IsBoundedAnalyticStageFamily hL 𝔫 Z B W R t m) {u : E}

include h

/-- The change of the logarithm of the Jacobian at stage `m` (`cor:label-data-orders`(iii)). -/
theorem norm_pairStageLogJacobian_sub_le
    (ht : t + unitNearRadius 𝔫.cubeTest.r C.L < jacobianHoloRadius 𝔫.cubeTest.r C.L)
    (hR : 0 < R) (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ R / 4) :
    ‖hX.pairStageLogJacobian hL 𝔫 Z B (W u) m - hX.pairStageLogJacobian hL 𝔫 Z B (W 0) m‖ ≤
      #(ℓ.stageCoarseBonds P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) *
        ((16 / 3) * finrank ℝ (LieSpace 𝔫.cubeTest.hG) * ρ / R) :=
  norm_logFluctJacobianAt_sub_le _ ht h.nearTrivial h.isMoveOn h.analyticAt hR hu hρ _

/-- The change of the gauge action at stage `m` (`cor:label-data-orders`(iii)). -/
theorem norm_pairStageGaugeAction_sub_le {δ : ℝ} (hR : 0 < R)
    (ht : t ≤ blockTransportRadius C.L / 16)
    (hA : ‖B.toForms m (hX.isActive.oldOrder_add_lt m.2)‖ ≤ δ)
    (hδ : δ ≤ blockTransportRadius C.L / 256) (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ R / 4) :
    ‖hX.pairStageGaugeAction hL 𝔫 Z B (W u) m - hX.pairStageGaugeAction hL 𝔫 Z B (W 0) m‖ ≤
      4 * (8 / blockTransportRadius C.L) ^ 2 *
        #(ℓ.stageGaugePoints P X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) *
        (C.L : ℝ) ^ 4 * (𝔫.g (P.oldOrder n + m) ^ 2)⁻¹ * δ ^ 2 * ρ / R :=
  norm_complexGaugeFixing_pairLabelData_sub_le _ hR ht hA hδ h.gaugeFixing h.defined
    h.isMoveOn h.analyticAt hu hρ

end IsBoundedAnalyticStageFamily

/-- **Core `cor:label-data-orders`(iii), summed over the stages.** The terms in
`def:left-behind`(K6) which vary with the outer field are the logarithm of the Jacobian
and the negative gauge action (`pairStageSum`). Here `B` denotes the real scaled coordinates
`g_j B_j`.
At a real pair the family hypotheses hold at every stage, which gives
`HasSupportMovedMinimiser.exists_norm_sum_pairStage_sub_le`. We make the smallness
conditions on `γ`, the moves and the cutoffs explicit. -/
theorem norm_sum_pairStage_sub_le
    (hs : s.IsAdmissible D C) (hγ : D.stageLogThreshold ≤ logInv D.γ)
    (hk : s.IsDepth D C n N₀ P.depth) (hg : ∀ j, P.oldOrder n ≤ j → j < n → 𝔫.g j = s.g j)
    (hR : 0 < R) (hb : ∀ m < P.depth, b m ≤ blockTransportRadius C.L / 16)
    (hj : ∀ m < P.depth, b m + unitNearRadius 𝔫.cubeTest.r C.L <
      jacobianHoloRadius 𝔫.cubeTest.r C.L)
    (hA : ∀ m hm, ‖B.toForms m hm‖ ≤ s.δ' D (P.oldOrder n + m))
    (hδ : ∀ j, P.oldOrder n ≤ j → j < n → s.δ' D j ≤ blockTransportRadius C.L / 256)
    (hstage : ∀ m : Fin P.depth, hX.IsBoundedAnalyticStageFamily hL 𝔫 Z B W R (b m) m)
    {u : E} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ R / 4) :
    ‖hX.pairStageSum hL 𝔫 Z B (W u) - hX.pairStageSum hL 𝔫 Z B (W 0)‖ ≤
      100 ^ 4 * (8 * (16 / 3) * finrank ℝ (LieSpace 𝔫.cubeTest.hG) +
        24 * (8 / blockTransportRadius C.L) ^ 2 * (C.L : ℝ) ^ 4) *
        ((C.L : ℝ) * C.M * C.R n) ^ 4 * P.depth * ((s.g n ^ 2)⁻¹ * s.δ' D n ^ 2 + 1) * ρ / R := by
  set V := ((C.L : ℝ) * C.M * C.R n) ^ 4
  set t := (s.g n ^ 2)⁻¹ * s.δ' D n ^ 2
  set K := 100 ^ 4 * (8 * (16 / 3) * finrank ℝ (LieSpace 𝔫.cubeTest.hG) +
    24 * (8 / blockTransportRadius C.L) ^ 2 * (C.L : ℝ) ^ 4)
  rw [pairStageSum, pairStageSum, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ K * V * (t + 1) * ρ / R) ?_).trans ?_
  · intro m _
    have hm := hX.isActive.oldOrder_add_lt m.2
    have hlo : P.oldOrder n ≤ P.oldOrder n + m := Nat.le_add_right ..
    obtain ⟨hr, hscale⟩ := hs.stage_bounds (by omega) hγ ℓ.ord_le hk hlo hm
    have hcount : (100 * (C.M * C.R (P.oldOrder n + m))) ^ 4 ≤
        100 ^ 4 * (C.L * C.M * C.R n) ^ 4 := by
      rw [mul_pow 100, mul_comm C.L C.M, mul_assoc C.M]
      gcongr
    have hp := (hX.card_stageGaugePoints_le hlo hm).trans hcount
    have hq := (hX.card_stageCoarseBonds_le hlo hm).trans (Nat.mul_le_mul_left 8 hcount)
    rw [← hg _ hlo hm] at hscale
    rw [sub_sub_sub_comm]
    refine (norm_sub_le ..).trans ((add_le_add
      ((hstage m).norm_pairStageLogJacobian_sub_le (hj m m.2) hR hu hρ)
      ((hstage m).norm_pairStageGaugeAction_sub_le hR (hb m m.2) (hA m hm) (hδ _ hlo hm)
        hu hρ)).trans ?_)
    exact stage_change_le (by positivity) (by positivity) ((norm_nonneg _).trans hu) hR
      (by unfold V; exact_mod_cast hp) (by unfold V; exact_mod_cast hq) hscale
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)

end Label.IsSmallOld

end CoreLean.WilsonLoop
