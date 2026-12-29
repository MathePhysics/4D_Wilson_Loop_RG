module

public import CoreLean.WilsonLoop.Core.DataDeviation
public import CoreLean.WilsonLoop.Core.GrowthData
public import CoreLean.WilsonLoop.Core.TwoMinimisersNear

/-!
# The minimisers of a sequence and of the sequence grown from it as two minimisers of one sequence

Core (`BALABAN_CORE.tex`), `lem:stage-test-action`, step (2) of the proof: the minimiser `U'` of the grown sequence `D'` is a minimal configuration of the sequence `D` for its own averages, which differ from the data of `U` only on the bonds `𝖻(D_j)` of the layer `j` which meet the new part of the domain.
So `U` and `U'` are a pair of `lem:two-minimisers`(ii).

* `MinimiserConstants.IsGrowthData.action_grown_le`: `A(U') ≤ A(U)`.
* `MinimiserConstants.IsGrowthData.isMinimal_of_grown`: `U'` is minimal for `D`.
* `MinimiserConstants.IsGrowthData.exists_isTwoMinimisersSetting`: the setting of `lem:two-minimisers`(ii), with `b₁ = 0` and `b₂ = 2δ`, `δ` a bound of the deviation of `V_j` from `M^j(U')` on `𝖻(D_j)`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MinimiserConstants.IsGrowthData

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {p : ℕ}
  {Z : Finset (Site S.size)} {V V' : Data G S} {ε η' : ℝ}

omit [NeZero R] in
/-- The domains of `D` lie in those of `D'`. -/
theorem Ω_subset (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (i : ℕ) : D.Ω i ⊆ D'.Ω i := by
  by_cases hi : i = j + 1
  · rw [hi]; exact h.growth.Ω_subset
  · rw [h.growth.Ω_eq_of_ne i hi]

/-- **The action decreases from `U` to `U'`** (Core, `lem:stage-action`, for two sequences): `U` is a competitor for `U'`. -/
theorem action_grown_le (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) (hεa : (S.L : ℝ) ^ 3 * (K.B₃ * ε) ≤ K.a₀v) :
    (K.minimiser hr hG D' Z V').action ≤ (K.minimiser hr hG D Z V).action := by
  have H := h.minimiserHyp hK (D₁ := D) subset_rfl
  have H' := h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset
  have hU := H.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) h.ε_nonneg hε h.regular
  exact h.growth.action_le H.two_mul_L_le hj H.containsLayerBlocks H'.containsLayerBlocks h.eq_data h.eq_average (mul_nonneg K.B₃_nonneg h.ε_nonneg) hεa hU.1 hU.2 (H'.isMinimal_axialMinimiser _ (h.regular'.mono hε))

/-- The averages of `U'` are regular data of `D`. -/
theorem isRegularData_averages_grown (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) (hc : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L) :
    IsRegularData hr D Z (K.minimiserAverages hr hG D' Z V') (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε))) :=
  have H := h.minimiserHyp hK (D₁ := D) subset_rfl
  have H' := h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset
  isRegularData_averages_extend_of_mem_regularFields hr D H.two_mul_L_le H.hasCollar D' h.Ω_subset subset_rfl hG
    (mul_nonneg K.B₃_nonneg h.ε_nonneg) hc (H'.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) h.ε_nonneg hε h.regular').1 _

/-- **`U'` is a minimal configuration of `D` for its own averages** (Core, `prop:comparison`(i)). -/
theorem isMinimal_of_grown (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) (hc : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L) (hε₂ : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ K.a₁v) :
    IsMinimal hr D Z hG K.a₀v (K.minimiserAverages hr hG D' Z V') (K.minimiser hr hG D' Z V') := by
  have H := h.minimiserHyp hK (D₁ := D) subset_rfl
  have H' := h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset
  have key := H'.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset H.minimalOrbit.criticalOrbit (V' := K.minimiserAverages hr hG D' Z V') h.Ω_subset H'.two_mul_L_le H.two_mul_L_le H'.hasCollar H.hasCollar subset_rfl H.containsLayerBlocks
    (ε₁ := max ε (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)))) (h.ε_nonneg.trans (le_max_left _ _)) (max_le hε hε₂) (h.regular'.mono (le_max_left _ _)) ((h.isRegularData_averages_grown hK hε hc).mono (le_max_right _ _))
    (H'.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (h.regular'.mono hε))
  rw [SupportField.restrict_extend] at key
  refine key fun i hi b hb hb₁ hb₂ ↦ ?_
  rw [K.minimiserAverages_apply hr hG D' Z V' hi]
  exact fieldAverage_extend_eq_of_subset hr _ _ _ hi (H.containsLayerBlocks i hi b hb hb₁ hb₂)

/-- **`U` and `U'` are a pair of `lem:two-minimisers`(ii)** (Core, `lem:stage-test-action`, step (2) of the proof): for the sequence `D`, the data `V` and the averages of `U'` differ only on `𝖻(D_j)`, where the logarithm is at most `2δ`. -/
theorem exists_isTwoMinimisersSetting {k₁ : K.eM₁ ≤ S.mT + S.k} {W : D.Support K.eM₁ k₁ K.R₂} (h : K.IsGrowthData hr hG D D' hj p W.sites V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) (hc : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L)
    (hε₂ : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ K.a₁v) {Kd : BackgroundFieldNumbers} {eMc : ℕ} (hεs : ε ≤ K.εStar Kd eMc) (heMc : eMc ≤ e) (hR : 27 ≤ R) {δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (hdev : ∀ b ∈ D.layerBonds j (by omega), b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)) →
      ‖(((V j b.1 b.2 : G.carrier) : GLN) : Mat) - ((fieldAverage S hr j (by omega) ((K.minimiser hr hG D' W.sites V').extend V'.background) b.1 b.2 : G.carrier) : GLN)‖ ≤ δ) :
    ∃ B : (i : ℕ) → Fin 4 × Site (S.cellNum i) → LieSpace hG, K.IsTwoMinimisersSetting hr hG eMc Kd W V (K.minimiserAverages hr hG D' W.sites V') (K.minimiser hr hG D W.sites V) (K.minimiser hr hG D' W.sites V') B
      (fun i ↦ {b | ∃ hi : i ≤ S.k, i = j ∧ b ∈ S.bondsMeeting i hi (D'.Ω (j + 1))}) 0 (2 * δ) := by
  have H := h.minimiserHyp hK (D₁ := D) subset_rfl
  have H' := h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset
  have hU'D := (H'.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) h.ε_nonneg hε h.regular').2
  have hBε : 0 ≤ (S.L : ℝ) ^ 2 * (K.B₃ * ε) := mul_nonneg (by positivity) (mul_nonneg K.B₃_nonneg h.ε_nonneg)
  -- off `𝖻(D_j)` the averages of `U'` are the data `V' = V`
  have heq : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, ¬ (i = j ∧ b ∈ S.bondsMeeting i hi (D'.Ω (j + 1))) → (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
      K.minimiserAverages hr hG D' W.sites V' i b.1 b.2 = V i b.1 b.2 := fun i hi b hb hbS hb₁ hb₂ ↦ by
    have hb' : b ∈ D'.layerBonds i hi := by
      by_cases hij : i = j
      · subst hij
        have hb₃ := mt (fun h ↦ (⟨rfl, Scales.mem_bondsMeeting.2 h⟩ : i = i ∧ _)) hbS
        exact D'.mem_layerBonds.2 ⟨by rw [h.growth.Ω_eq_of_ne i (by omega)]; exact (D.mem_layerBonds.1 hb).1, not_or.1 hb₃⟩
      · by_cases hij' : i = j + 1
        · subst hij'; exact h.growth.layerBonds_succ_subset hi hb
        · rw [h.growth.layerBonds_eq hi hij hij']; exact hb
    rw [K.minimiserAverages_apply hr hG D' W.sites V' hi, ← h.eq_data i hi b hb hb' hb₁ hb₂]
    exact hU'D i hi b hb' hb₁ hb₂
  have hdevs : (K.minimiserAverages hr hG D' W.sites V').DeviationOnLayersLe D W.sites V δ := fun i hi b hb hb₁ hb₂ ↦ by
    by_cases hbS : i = j ∧ b ∈ S.bondsMeeting i hi (D'.Ω (j + 1))
    · obtain ⟨rfl, hbS⟩ := hbS
      rw [bondDeviation_comm, bondDeviation_eq_ofReal_norm_sub, K.minimiserAverages_apply hr hG D' W.sites V' hi]
      exact ENNReal.ofReal_le_ofReal (hdev b hb hbS)
    · rw [bondDeviation_congr (W' := V i) (V' := V i) (heq i hi b hb hbS hb₁ hb₂) rfl, bondDeviation_self]
      exact bot_le
  obtain ⟨B, hB, hB₁, hB₂, hB₃⟩ := hdevs.exists_eqOnLayers_expMul_bondDeviation hr hG hδ hδr
  have hπ := Real.pi_le_four
  refine ⟨B, { fits := h.fits, eMc_le := heMc, twentySeven_le := hR
               isCritical_left := H.minimalOrbit.isCritical_of_isMinimal h.ε_nonneg hε h.regular (H.isMinimal_axialMinimiser _ (h.regular.mono hε))
               isCritical_right := H.minimalOrbit.isCritical_of_isMinimal (by positivity) hε₂ (h.isRegularData_averages_grown hK hε hc) (h.isMinimal_of_grown hK hε hc hε₂)
               isRegularData := h.regular.mono hεs, b₁_nonneg := le_rfl, b₂_nonneg := by positivity, eqOnLayers := hB
               norm_le_of_notMem := fun i hi b hb hbS ↦ ?_, norm_le_of_mem := fun i hi b _ _ ↦ (hB₁ i b).trans (mul_le_mul_of_nonneg_right (by linarith) hδ) }⟩
  by_cases hbW : (S.cells i hi).centre b.2 ∈ W.sites ∧ (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites
  · refine (hB₂ i b).trans_eq ?_
    rw [bondDeviation_congr (W' := V i) (V' := V i) (heq i hi b hb (fun h ↦ hbS ⟨hi, h⟩) hbW.1 hbW.2) rfl, bondDeviation_self]
    simp
  · rw [hB₃ i hi b hbW]
    simp

end MinimiserConstants.IsGrowthData

end CoreLean.WilsonLoop

end
