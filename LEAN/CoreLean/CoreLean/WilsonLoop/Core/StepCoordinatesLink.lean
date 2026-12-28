module

public import CoreLean.RemBoxLocal
public import CoreLean.WilsonLoop.Core.CoordinatesLink
public import CoreLean.WilsonLoop.Core.GaugeFixingLink
public import CoreLean.WilsonLoop.Core.StepReferenceFamily
public import CoreLean.WilsonLoop.Core.StepUnitFormSetting

@[expose] public section

/-!
# The gauge fixing and the Jacobian of a step in the terms of the fluctuation remainder

Core (`BALABAN_CORE.tex`) `eq:step-identity`, `def:fluctuation-remainder`: at a step in the coordinate setting, let `τ` be a coordinate setting of the
sequence of the step on the coarse bonds `𝖼(Ω_{n+1})` with the reference field `V^{(n)} = M^n(U_{n+1})`. Then the field `B'(A)`, the gauge-fixing
function, and the logarithm of the Jacobian ratio of the step are those of `τ` at the form `g_nA` (`fluctForm`).

* `BoundaryChangeStep.isCoordinateLink`: the setting `τ` is linked to the step.
* `BoundaryChangeStep.cast_moveField_eq_Bprime`: the field `B'(A)`.
* `BoundaryChangeStep.gaugeFixing_eq_gaugeFix_Vref`: the gauge-fixing function.
* `BoundaryChangeStep.exists_log_jacobianRatio_eq`: the Jacobian.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SeqDom GaugeGroup SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RelativeAverage

namespace WilsonLoop

/-- **Agreement on the blocks `B¹(c)` of the sequence is agreement on the two blocks of `c`** of a unit lattice of the same sizes. -/
theorem cast_apply_eq_of_inBc {S : SeqDom} {n : ℕ} (hn : n < S.k) {L m : ℕ} [NeZero (L * m)] (eL : L = S.L) (e : m = nn (hS S) S.mT S.k (n + 1))
    (h : nn (hS S) S.mT S.k n = L * m) {V W : Config N (nn (hS S) S.mT S.k n)} {c : Fin 4 × Site m}
    (H : ∀ b ∈ Form1.bondsIn (InBc (cm (hS S) S.mT S.k n (c.1, c.2.cast e)) (hS S) c.1), V b.1 b.2 = W b.1 b.2)
    (t : Fin 4) (w : Site (L * m)) (hw : blockPair L c.1 c.2 w) (hw' : blockPair L c.1 c.2 (w + unit _ t)) : V.cast h t w = W.cast h t w := by
  subst eL e
  exact cast_apply_eq_of_inBc_cm h hn H t w hw hw'

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk}

/-- **The form `g_nA`** on the lattice of the scale `n` of the sequence of the step. -/
def fluctForm {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂ σ) (A : S.unitBonds → LieSpace S.P.hG) :
    Form1 N (nn (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n) :=
  Form1.cast ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk).symm
    (lieForm H.cubeTest.hG (ℓ.stepCoordinateSets S.hLR σ.region).starBonds (H.stepScaledFluct ℓ S.hLR σ.region S.g A))

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)

/-- The average `V^{(n)}` of the step on the lattice of the sequence, as the average of the unit form. -/
theorem cast_evaluationField_eq_Mpow :
    S.evaluationField.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk.le) =
      Mpow (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k
        (Average.InBall H.cubeTest.r) Average.logU
        (S.background.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).size_eq_N0_oldSeq n)) n := by
  have h1 : (Mpow (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k
      (Average.InBall H.cubeTest.r) Average.logU (S.background.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).size_eq_N0_oldSeq n)) n).cast
        ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) = _ :=
    ((ℓ.stepSeq S.hLR σ.region).config_stepData_toConfig H.cubeTest.hr n hk S.background 0)
  have h2 := congrArg (Config.cast ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk).symm) h1
  rw [GField.toConfig_cast, Config.cast_cast, Config.cast_cast, Config.cast_rfl, ← S.evaluationField_eq] at h2
  exact h2.symm

variable {τ : CoordSetting G (r0 (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (avgHoloRadius H.cubeTest.r (ℓ.stepSeq S.hLR σ.region).toSeqDom.L))
    (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n}

/-- **A coordinate setting of the sequence on `𝖼(Ω_{n+1})` with the reference field `V^{(n)}` is linked to the step** (Core, `def:step-setting`,
`thm:fluctuation-coordinates`): on the two blocks of a coarse bond the reference field of the step is `V^{(n)}`, since `V^{(n)} = V_n` on `𝖿'`. -/
theorem isCoordinateLink (hms : H.MinimiserSetting K hr hG eMc) {ε a₈ : ℝ} (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v)
    (hp : S.IsCoordinateStep ε a₈)
    (hset : τ.IsUnitFormSetting hk H.cubeTest.r (S.background.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).size_eq_N0_oldSeq n))
      ((ℓ.stepCoordinateSets S.hLR σ.region).cast (ℓ.stepSeq S.hLR σ.region).toSeqDom_L.symm ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk)))
    (hbs : ∀ b ∈ bO (ℓ.stepSeq S.hLR σ.region).toSeqDom n, b ∈ τ.bset) :
    IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
      (ℓ.stepCoordinateSets S.hLR σ.region) (H.stepReference ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn).toConfig := by
  have hmem : ∀ c, c ∈ τ.cset ↔ (c.1, c.2.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk).symm) ∈ (ℓ.stepCoordinateSets S.hLR σ.region).coarse :=
    fun c ↦ by rw [hset.cset_eq, CoordinateSets.mem_coarse_cast]
  refine ⟨hmem, fun b hb ↦ hbs b (((ℓ.stepSeq S.hLR σ.region).cast_mem_fine_stepCoordinateSets_iff hk b).1 hb), fun c hc t w hw hw' ↦ ?_⟩
  have hcτ : (c.1, c.2.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk)) ∈ τ.cset := (hmem _).2 (by rw [Site.cast_cast]; exact hc)
  have h1 := cast_apply_eq_of_inBc hk (V := τ.Vref) (W := S.evaluationField.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk.le))
    rfl ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) (c := c)
    (fun b hb ↦ (hset.Vref_eqOn_coarse _ hcτ b hb).trans (congrFun (congrFun S.cast_evaluationField_eq_Mpow b.1) b.2).symm) t w hw hw'
  have h3 : (S.evaluationField.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk.le)).cast
      ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) = (S.evaluationField.cast (C.L_mul_cellNum_succ (hk.trans_le (Nat.le_add_left _ _))).symm).toConfig := by
    rw [Config.cast_cast, GField.toConfig_cast]
  refine h1.trans ((congrFun (congrFun h3 t) w).trans ?_)
  have h2 : (S.evaluationField.cast (C.L_mul_cellNum_succ (hk.trans_le (Nat.le_add_left _ _))).symm) t w = H.stepReference ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn t w := by
    have hE : S.evaluationField = H.stepEvaluationFieldAt ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn := by
      rw [coarseField, HistoryTests.stepEvaluationFieldAt_restrict_stepAverage]
    by_cases hf : (t, w) ∈ (ℓ.stepCoordinateSets S.hLR σ.region).fine
    · rw [H.stepReference_apply_of_mem_fine (b := (t, w)) hf, hE]
    · rw [H.stepReference_apply_of_notMem_fine (b := (t, w)) hf, hE]
      exact H.stepEvaluationFieldAt_cast_apply_of_mem_fixedBonds (W := S.W.congr (ℓ.toDomainSeq_step σ)) hms hε hp.mem_stepRegularSet
        (b := (t, w)) ⟨hf, c, hc, hw, hw'⟩
  exact congrArg Subtype.val h2

variable (A : S.unitBonds → LieSpace S.P.hG)

/-- **The field `B'(A)` of a step is `B'(g_nA)` of the setting** (Core, `eq:fluctuation-coordinates`), for `‖g_nA‖ ≤ a₈`. -/
theorem cast_moveField_eq_Bprime {ε a₈ : ℝ} (hp : S.IsCoordinateStep ε a₈)
    (hL : IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
      (ℓ.stepCoordinateSets S.hLR σ.region) (H.stepReference ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn).toConfig)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ S.hLR σ.region S.g A)‖ ≤ a₈) :
    Form1.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk.le) (S.moveField A) = Bprime τ (S.fluctForm A) := by
  have hC := hp.isCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two H.cubeTest.hr C.odd_L
    (by have := C.three_le_cellNum_succ hk; omega) hp.a₈_le hA
  have hpos := (unitFixedRadius_pos H.cubeTest.hr.pos C.odd_L.pos).le
  have h1 := hL.cast_Bprime rfl H.cubeTest.hr H.cubeTest.hG hk (hC.trans (half_le_self hpos))
  rw [moveField, H.stepMoveField_eq_cast_linearisedForm hp hA, ← h1, Form1.cast_cast, Form1.cast_cast]
  rfl

/-- **The gauge-fixing function of a step in the terms of the setting** (Core, `eq:gauge-fixing-function`, `def:fluctuation-remainder`): for the mean
rule, a background `U_{n+1}` in the axial gauge whose plaquettes in `Ω_{n+1}` are at most `a(a₀/a_n)²`, and `‖B'(A)‖ ≤ b`, the function
`𝐆(Γ_{n+1}, V_n(A))` is `gaugeFix` of the reference field of `τ` and `B'(g_nA)`. -/
theorem gaugeFixing_eq_gaugeFix_Vref {ε a₈ : ℝ} (hp : S.IsCoordinateStep ε a₈)
    (hset : τ.IsUnitFormSetting hk H.cubeTest.r (S.background.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).size_eq_N0_oldSeq n))
      ((ℓ.stepCoordinateSets S.hLR σ.region).cast (ℓ.stepSeq S.hLR σ.region).toSeqDom_L.symm ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk)))
    (hL : IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
      (ℓ.stepCoordinateSets S.hLR σ.region) (H.stepReference ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn).toConfig)
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ S.hLR σ.region S.g A)‖ ≤ a₈) {a b : ℝ}
    (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hax : (ℓ.stepSeq S.hLR σ.region).IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr S.background)
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hP : ∀ x ν κ, plaqCorners x ν κ ⊆ (ℓ.stepSeq S.hLR σ.region).Ω (n + 1) →
      (plaqDev S.background (x, ν, κ) : ℝ) ≤ a * (C.spacing 0 / C.spacing n) ^ 2)
    (hb : ‖S.moveField A‖ ≤ b) (hb1 : b ≤ 1)
    (hρ : Real.sqrt N * (6 * (((C.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * a + 8 * b)) ≤ GaugeGroup.meanRadiusOf H.cubeTest.r) :
    ((S.gaugeFixing A : ℝ) : ℂ) = gaugeFix (ℓ.stepSeq S.hLR σ.region).toSeqDom n τ.Vref (Bprime τ (S.fluctForm A)) := by
  classical
  rw [S.gaugeFixing_eq_gaugeFix A h𝔱 hax ha hc hP hb hb1 hρ, S.cast_moveField_eq_Bprime A hp hL hA]
  refine Finset.sum_congr rfl fun y hy ↦ gaugeTerm_local (four_mul_add_two_le_nn _ _ _ _ hk) (fun μ z hz hz' ↦ ?_) fun _ _ _ _ ↦ rfl
  rw [S.cast_evaluationField_eq_Mpow]
  exact (hset.Vref_eqOn_layer y (mem_stepLayerSites.2 (Finset.mem_filter.1 hy).2) (μ, z) ⟨hz, hz'⟩).symm

/-- **The Jacobian of a step** (Core, `eq:jacobian`, `eq:fluctuation-remainder`): for `‖g_nA‖ ≤ a₈` and small `B'(A)`,
`log(𝒥/𝒥|_{A=0}) = Σ_c J_c(C(g_nA)) + Σ_b log det φ(ad_{B'(b)})`. -/
theorem exists_log_jacobianRatio_eq (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {eM₁ R₂ : ℕ}
      (S : H.BoundaryChangeStep eM₁ R₂ σ) (_ : H.cubeTest.r = r) {ε a₈ : ℝ} (_ : S.IsCoordinateStep ε a₈)
      {τ : CoordSetting G (r0 (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (avgHoloRadius H.cubeTest.r (ℓ.stepSeq S.hLR σ.region).toSeqDom.L))
        (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n}
      (_ : IsCoordinateLink ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) τ
        (ℓ.stepCoordinateSets S.hLR σ.region) (H.stepReference ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn).toConfig)
      (A : S.unitBonds → LieSpace S.P.hG) (_ : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ S.hLR σ.region S.g A)‖ ≤ a₈)
      (_ : ‖S.moveField A‖ < ρ),
      ((Real.log (S.jacobianRatio A) : ℝ) : ℂ) =
        ∑ c ∈ τ.cset, Jc τ hG (τ.Cmap (S.fluctForm A)) c + ∑ b ∈ τ.bset, Complex.log (detC hG (Bprime τ (S.fluctForm A) b.1 b.2)) := by
  obtain ⟨ρ, hρ, hJ⟩ := IsCoordinateLink.exists_log_fluctJacobian_div_eq hr hG
  refine ⟨ρ, hρ, ?_⟩
  intro C H n ℓ hk σ eM₁ R₂ S hrr ε a₈ hp τ hL A hA hb
  subst hrr
  have hC := hp.isCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two H.cubeTest.hr C.odd_L
    (by have := C.three_le_cellNum_succ hk; omega) hp.a₈_le hA
  refine hJ hL rfl hk (C.three_le_cellNum_succ hk) hp.isCoordinateSetting (by rw [restrict_fine_stepReference]; rfl)
    (H.stepScaledFluct ℓ S.hLR σ.region S.g A) hC ?_
  rw [moveField, H.stepMoveField_eq_cast_linearisedForm hp hA, Form1.norm_cast] at hb
  exact hb

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
