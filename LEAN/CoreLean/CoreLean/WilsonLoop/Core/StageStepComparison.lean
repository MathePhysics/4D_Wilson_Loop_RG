module

public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.GrowthTwoMinimisers
public import CoreLean.WilsonLoop.Core.StageNearPlaquettes

/-!
# The configurations of two successive stages near the old region and near the boundary

Core (`BALABAN_CORE.tex`), `lem:stage-test-action`, steps (2) and (3) of the proof: if the field `V^{(m)}_j` deviates from the reference field `V^{(j)}_X` by at most `δ` on `𝖻(D_j)`, the actions of `U^{(m)}` and `U^{(m+1)}` on the plaquettes based at the near sites differ by an exponentially small amount.

* `MinimiserConstants.IsStageComparison`: the conditions on the regularity `ε` of the data and on `δ`.
* `Label.IsSmallOld.nearWeight`: the exponentially small count of the near plaquettes.
* `Label.IsSmallOld.abs_near_action_sub_le`: the comparison.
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

/-- **The conditions of the comparison of two stages** (Core, `lem:stage-test-action`): the data are regular with `ε`, small against the numbers of `thm:minimiser` and of `lem:two-minimisers`, the deviations on `𝖻(D_j)` are at most `δ`, and the layers are wide against the rate `δ₂`. -/
structure MinimiserConstants.IsStageComparison {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (Q : LocalisedBackgroundConstants) (eMc : ℕ) (ε δ : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  ε_le : ε ≤ K.a₁v
  ε_le_εStar : ε ≤ K.εStar Kd eMc
  isOperationClass : K.IsOperationClass Kd eMc (K.B₃ * ε)
  averages_le : 2 * ((L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ K.a₁v
  pow_mul_le : (L : ℝ) ^ 3 * (K.B₃ * ε) ≤ K.a₀v
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ r
  δ_le_room : 2 * δ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc
  log_le : 32 * Real.log L ≤ Q.δ₂ / 2 * ((27 * L ^ eMc : ℕ) : ℝ)

/-- **The weight of the near plaquettes** (Core, `lem:stage-test-action`, the number `η` of step (3) of the proof): the bound of `Label.IsSmallOld.sum_near_plaquettes_le` at the rate `δ₂/2`. -/
def CubeSystem.nearWeight (C : CubeSystem) (δ₂ : ℝ) (h n : ℕ) : ℝ :=
  6 * (C.L : ℝ) ^ 4 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (h + 1) : ℝ) ^ 4 * Real.exp (-(δ₂ / 2 / 2 * (C.L * C.M * C.R (h + 1) - 2))) +
    C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 * Real.exp (-(δ₂ / 2 * (C.M * C.R n / 4))))

omit [NeZero N] [CompactSpace G.carrier] in
/-- A bond of the layer `j` of the `m`-th sequence localised to `X` which meets the domain of the index `j + 1` of the `(m+1)`-th is a bond of `𝖻(D_j)`. -/
theorem Label.IsSmallOld.mem_stageFineBonds_of_mem_layerBonds {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    {m : ℕ} (hm : P.oldOrder n + m < n) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ (hm.trans_le ℓ.ord_le).le)
    (hb' : b ∈ C.bondsMeeting _ (hm.trans_le ℓ.ord_le).le ((hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1))) : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm := by
  have hnot := not_or.1 (mt Scales.mem_bondsMeeting.2 (mem_sdiff.1 (DomainSeq.layerBonds_eq_sdiff _ _ _ ▸ hb)).2)
  have hsd := hX.stageLocalSeq_succ_Ω_sdiff hL 𝔫 hm
  have hbD : b ∈ C.bondsMeeting _ (hm.trans_le ℓ.ord_le).le (ℓ.stageDomain P X (P.oldOrder n + m)) :=
    Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hb').imp (fun h ↦ hsd ▸ mem_sdiff.2 ⟨h, hnot.1⟩) fun h ↦ hsd ▸ mem_sdiff.2 ⟨h, hnot.2⟩)
  -- `b` lies within `Ω_{j+1}(X)`
  have hw := Scales.mem_bondsWithin.1 (hX.bondsMeeting_stageDomain_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le (hm.trans_le ℓ.ord_le).le (Nat.le_add_right _ _) hm le_rfl hbD)
  have hin : ∀ x, x ∈ ℓ.Ω (P.oldOrder n + m + 1) → x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) (P.oldOrder n + m + 1) → x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1) := fun x h h' ↦ by
    rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm, stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)]
    exact mem_inter.2 ⟨h, h'⟩
  exact mem_stageFineBonds.2 ⟨hbD, fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (fun h ↦ hnot.1 (hin _ h hw.1)) fun h ↦ hnot.2 (hin _ h hw.2)⟩

/-- **The actions of two successive stages on the near plaquettes** (Core, `lem:stage-test-action`, steps (2) and (3) of the proof). -/
theorem Label.IsSmallOld.abs_near_action_sub_le {L : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {m : ℕ} (hm : P.oldOrder n + m < n) {W : Data G C.toScales} {ε δ : ℝ} (hsm : K.IsStageComparison Kd Q eMc ε δ)
    (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε)
    (hV' : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) ε)
    (hdev : ∀ b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm, ‖(((W (P.oldOrder n + m) b.1 b.2 : G.carrier) : GLN) : Mat) - ((hX.stageReferenceField hL 𝔫 m hm W b.1 b.2 : G.carrier) : GLN)‖ ≤ δ)
    {Pl : Finset (Site C.size × Fin 4 × Fin 4)} (hPl : Pl ⊆ plaquettesIn (ℓ.componentSupport X)) (hPl' : ∀ p ∈ Pl, p.1 ∈ ℓ.nearSites X P.toOperationParams) (E E' : GField G C.size) :
    |regionAction (fun _ ↦ 1) Pl ((hX.stageMinimiser hL 𝔫 m W).extend E).toConfig - regionAction (fun _ ↦ 1) Pl ((hX.stageMinimiser hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).extend E').toConfig| ≤
      10 * Q.Cc * (K.B₃ * ε) * (2 * δ) * C.nearWeight Q.δ₂ (P.oldOrder n) n := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hε := hsm.ε_nonneg
  have hB := mul_nonneg K.B₃_nonneg hε
  have hop := hsm.isOperationClass
  -- the transports are within `2` of `id`
  have hG' := hX.isGrowthData_stage hS hL hm (η' := 2) hε zero_le_two hV hV' fun z _ ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _))]
    norm_num
  have hmin : ∀ (m' : ℕ) (W' : Data G C.toScales), hX.stageMinimiser hL 𝔫 m' W' = K.minimiser hr hG (hX.stageLocalSeq hL 𝔫 m') (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m' W') := fun m' W' ↦ by
    rw [hX.stageMinimiser_eq hL 𝔫 (hS.minimiserHyp_stageLocalSeq hX hL m').toMinimiserUniquenessHyp, hS.a₀v_eq, hS.a₁v_eq, hS.𝔱_eq h𝔱]
  obtain ⟨B, hB'⟩ := MinimiserConstants.IsGrowthData.exists_isTwoMinimisersSetting (W := hS.stageSupport hX hL m) hG' hS.isMinimalOrbit hsm.ε_le hop.le_regAvgSmallConst hsm.averages_le hsm.ε_le_εStar le_rfl le_rfl hsm.δ_nonneg hsm.δ_le fun b hb hbΩ ↦ by
    have hbF := hX.mem_stageFineBonds_of_mem_layerBonds hL 𝔫 hm hb hbΩ
    have hd := hdev b hbF
    rw [stageReferenceField, hmin] at hd
    rw [hX.stageLocalData_of_mem_stageFineBonds hL 𝔫 hm W hbF]
    exact hd
  have hreg₁ := ((hS.minimiserHyp_stageLocalSeq hX hL m).axialMinimiser_mem_constraintSet (TransportRule.mean C.toScales hr hG) hε (hsm.ε_le.trans hS.a₁v_eq.ge) hV).1
  have hreg₂ := mem_regularFields_of_Ω_subset (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m) ((hS.minimiserHyp_stageLocalSeq hX hL (m + 1)).axialMinimiser_mem_constraintSet (TransportRule.mean C.toScales hr hG) hε (hsm.ε_le.trans hS.a₁v_eq.ge) hV').1
  have hPl₁ : ∀ p ∈ Pl, p.2.1 < p.2.2 := fun p hp ↦ (mem_plaquettesIn.1 (hPl hp)).1
  have hPlX : ∀ p ∈ Pl, p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) := fun p hp ↦ plaquettesIn_mono inter_subset_left (hPl hp)
  rw [hS.a₀v_eq, hS.a₁v_eq] at hreg₁ hreg₂
  have hmd : m ≤ P.depth := by have := hm; unfold OperationParams.oldOrder at this; omega
  have key := hQ.abs_action_sub_le_sum hB' (by rw [zero_add]; exact hsm.δ_le_room) hop hreg₁ hreg₂ (Pl := Pl) hPl (fun _ ↦ 1) (j := (hX.stageLocalSeq hL 𝔫 m).plaqMinLayer) (fun p _ z hz ↦ DomainSeq.plaqMinLayer_le_sc _ hz)
    (d := fun p ↦ hX.nearDist hL 𝔫 m p.1) (fun p hp z hz i hi b hb hbS y hy ↦ by
      obtain ⟨_, rfl, hbS⟩ := hbS
      exact hX.nearDist_le_siteDist hL 𝔫 hmd hm (hPlX p hp) (hPl' p hp) hz (hX.mem_stageFineBonds_of_mem_layerBonds hL 𝔫 hm hb hbS) hy) E E'
  rw [hmin, hmin]
  refine key.trans ?_
  have hsum := hX.sum_near_plaquettes_le hL 𝔫 hsm.log_le m hPl₁ hPl'
  have hc : 0 ≤ 10 * Q.Cc * (K.B₃ * ε) := mul_nonneg (mul_nonneg (by norm_num) Q.Cc_nonneg) hB
  calc _ = 10 * Q.Cc * (K.B₃ * ε) * (2 * δ) * ∑ p ∈ Pl, (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)) ^ 4 * Real.exp (-(Q.δ₂ / 2 * hX.nearDist hL 𝔫 m p.1)) := by
        rw [mul_assoc _ (2 * δ)]
        refine congrArg _ ((sum_congr rfl fun p _ ↦ ?_).trans (mul_sum _ _ _).symm)
        rw [abs_one]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hc (mul_nonneg zero_le_two hsm.δ_nonneg))

end CoreLean.WilsonLoop

end
