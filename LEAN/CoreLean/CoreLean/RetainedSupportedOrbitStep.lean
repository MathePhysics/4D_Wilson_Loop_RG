module

public import CoreLean.RetainedSupportExteriorConstraint
public import CoreLean.RetainedSupportOrbitInduction
public import CoreLean.RetainedCriticalSupportedConfigurations
public import CoreLean.RetainedCriticalSupportedEstimates
public import CoreLean.RetainedBackgroundGauge
public import CoreLean.RetainedSupportedCriticalCurrent

@[expose] public section

/-! The nearby fibre step from the actual supported critical reconstruction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
  WalkLocal LatticePaths BlockFormDirichlet LayerBump SupportCont PairConcrete LatticeKappa
  QLieC SFBounds SequenceOperators RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- Full stars and plaquettes on a support keep their actual bounds through restriction. -/
theorem retained_supported_regular_of_base_bounds (hG : G.LieInput) (S : SeqDom)
    (W : Set (Fine[S])) (U : Cfg[S]) (hU : IsGField G U) {α : ℝ}
    (hReg : RetainedBaseFieldBounds hG W U α) :
    SupportedRegularField S hG W (restrictSupport S W U) α := by
  let F := supportedConfigValue S W (restrictSupport S W U)
  refine ⟨fun b => hU b.val.1 b.val.2, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x hx
    have hp : PlaqIn W i k x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    have he := support_plaq_local S F U i k x fun b hb =>
      support_config_value_on S W U b.1 b.2 ((supportPlaquetteLinks_inside S W i k x).mpr hp hb)
    change hs ((plaq F i k x : Mat) - 1) ≤ _
    rw [he]
    exact (hReg j hj).1 i k x hx
  · intro i x hx hy hStar
    have he := support_current_local S hG F U i x fun b hb =>
      support_config_value_on S W U b.1 b.2 ((supportCurrentLinks_inside S W i x).mpr hStar hb)
    change ‖current (aC S) hG F i x‖ ≤ _
    rw [he]
    exact (hReg j hj).2 i x hx hy hStar

omit [NeZero N] in
/-- The retained constraint determines the full nearby constraint when
the prescribed fine-scale data agree outside the inner domain. -/
theorem retained_supported_nearby_relative_eq (S : SeqDom) (hG : G.LieInput) (Ω : Set (Torus[S]))
    (hΩ : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg[S]) (A : Forms[S]) (V : LBond S → Matˣ)
    (hScale : ∀ c ∉ retainedLayerBonds S Ω, V c = layerData S U c)
    (hP : piF1 hG (S.ef ⁻¹' Ω) A = A)
    (hQ : retainedLinearisingConstraint Ω U A =
      fun c : retainedLayerBonds S Ω => constraintField S .mean V (layerData S U) c.val) :
    relativeAverage S U A = constraintField S .mean V (layerData S U) := by
  classical
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · exact congrFun hQ ⟨c, hc⟩
  have h₀ : c.scale = 0 := by
    by_contra h
    exact hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hΩ) c (Nat.pos_of_ne_zero h))
  have hOff : initialFine S c ∉ bondsOf (S.ef ⁻¹' Ω) c.val.2.2 := by
    intro h
    have ha := h.1
    have hb := h.2
    change S.ef (initialFine S c) ∈ Ω at ha
    change S.ef (initialFine S c + unit _ c.val.2.2) ∈ Ω at hb
    rw [ef_initialFine] at ha
    rw [ef_add_unit, ef_initialFine, ← h₀] at hb
    exact hc ⟨ha, hb⟩
  rw [relativeAverage_scale_zero U A c h₀]
  change A c.val.2.2 (initialFine S c) = constraintField S .mean V (layerData S U) c
  rw [retained_critical_projection_zero_off S hG _ A hP _ _ hOff,
    constraintField_scale_zero .mean V (layerData S U) c h₀, hScale c hc, mul_inv_cancel, Units.val_one, LogM_one,
    smul_zero]

/-- The real nearby problem at a specified continuation, using its
actual series datum and the recovered exponential of the quotient. -/
def RetainedSupportedOrbitSolutionAt (hG : G.LieInput) (S : SeqDom) (W : Set (Fine[S]))
    (U : Cfg[S]) (δ aV0 : ℝ) : Prop :=
  ∀ V : LBond S → Matˣ,
    let V₀ := layerData S U
    let b := constraintField S .mean V V₀
    (∀ c : LBond S, c.scale = 0 → V c = V₀ c) →
    nearbyCriticalLayerNorm S b ≤ 480 * (S.L : ℝ) * δ →
    (∀ c, expU (LogM (constraintDataQuotient S V V₀ c : Mat)) = constraintDataQuotient S V V₀ c) →
    (∀ c, b c ∈ G.lie) →
    ∃ U' : SupportedConfig S W N,
      U' ∈ SupportedDataFibre S W V ∧ SupportedRegularField S hG W U' aV0 ∧ SupportedCriticalField S hG W U'


/-- **The nearby critical configuration on a support.** Let `𝓗` be the critical solution of the chart on the inner domain at
the constraint field of the data `V` relative to the averages of `U`. The gauge transform of `e^{ia₀𝓗}U` by the principal
admissible transformation has the data `V`, and it is regular and critical on the support. The data `V` agree with the
averages of `U` at the bonds which are not in the inner domain. -/
theorem retained_supported_nearby_configuration_at (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cChart cCov cMove CMove : ℝ, 0 < cChart ∧ 0 < cCov ∧ 0 < cMove ∧ 1 ≤ CMove ∧
    ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])), SupportCollar S W → S.IsWide Ω →
      S.ef ⁻¹' Ω ⊆ W →
    ∀ α αOp s ρ aV0 a₅ B₅ : ℝ,
      0 ≤ α → (S.L : ℝ)^2 * α ≤ cChart → 0 ≤ s → 0 ≤ ρ → 0 ≤ B₅ →
      s ≤ a₅ → s < Real.log 2 →
      B₅ * (αOp + s) ≤ ρ → ρ ≤ cChart / 4 →
      Real.sqrt N * α ≤ 1/512 → (S.L : ℝ)^2 * ρ ≤ 1/512 →
      let β := Real.sqrt N * α + 10 * ((S.L : ℝ)^2 * ρ)
      β ≤ cMove → CMove * β ≤ aV0 → aV0 ≤ cCov →
      ∀ U : Cfg[S], IsGField G U → RetainedBaseFieldBounds hG W U α →
      ∀ (D : Forms[S] → retainedLayerBonds S Ω → Mat) (F₀ F₁ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
        RetainedPlaquetteCriticalSupportedConclusion hG Ω U D F₀ F₁ αOp a₅ B₅ →
      ∀ V : LBond S → Matˣ, (∀ c ∉ retainedLayerBonds S Ω, V c = layerData S U c) →
        nearbyCriticalLayerNorm S (constraintField S .mean V (layerData S U)) ≤ s →
        (∀ c, expU (LogM (constraintDataQuotient S V (layerData S U) c : Mat)) =
          constraintDataQuotient S V (layerData S U) c) →
        (∀ c, constraintField S .mean V (layerData S U) c ∈ G.lie) →
        let A := retainedDivergenceFixedSolution hG Ω U (current (aC S) hG U) D F₀
          (dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω)
          (fun c : retainedLayerBonds S Ω => constraintField S .mean V (layerData S U) c.val)
        let F := AverageHolo.moveC U (aC S • A)
        let u := principalAdmissibleTransformation S .mean U F
        let X := gaugeSupportedConfig S W u (restrictSupport S W F)
        (∀ x, u x ∈ G.carrier) ∧ (∀ i x, A i x ∈ G.lie) ∧ layerData S (F.gauge u) = V ∧
          RetainedBaseFieldBounds hG W F (CMove * β) ∧ CriticalField S hG F ∧
          X ∈ SupportedDataFibre S W V ∧ SupportedRegularField S hG W X aV0 ∧ SupportedCriticalField S hG W X ∧
          InAxialGauge S .mean U (F.gauge u) := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cRows, hcRows, hRows⟩ := retained_constraintChart_data_fibre_and_row_identity_of_local_charts G hGc h hh
  obtain ⟨cGauge, hcGauge, hGauge⟩ := retained_background_gauge_chart_on_blocks G hGc L hL
  obtain ⟨cCov, hcCov, hCov⟩ := retained_support_problem_covariance hG hGc hconn L hL
  obtain ⟨cMove, CMove, hcMove, hCMove, hMoved⟩ := retained_critical_supported_moved_base_bounds hG hGc L hL
  let cChart := min cRows cGauge
  have hcChart : 0 < cChart := lt_min hcRows hcGauge
  refine ⟨cChart, cCov, cMove, CMove, hcChart, hcCov, hcMove, hCMove, ?_⟩
  intro S hSL hRM W Ω hW hΩ hΩW α αOp s ρ aV0 a₅ B₅ hα hαs hs0 hρ hB₅
    hbSize hbSmall hRho hρs hαp hρp β hβMove hβCov haCov U hU hReg D F₀ F₁ hSol V hZero hb hExp hLie
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRMℝ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hΩCollar : SupportCollar S (S.ef ⁻¹' Ω) :=
    fun x y hy hx => retained_nested_wide_margin Ω hΩ y hy _ hx
  have hS : hS S = h := by simp only [hS, hSL, h]
  let V₀ := layerData S U
  let b₀ := constraintField S .mean V V₀
  let b (c : retainedLayerBonds S Ω) := constraintField S .mean V V₀ c.val
  have hbLie (c : retainedLayerBonds S Ω) : b c ∈ G.lie := hLie c.val
  have hbNorm : retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ s := by
    apply (retainedLinearisingLayerNorm_le Ω (fun _ => 1) b (by positivity)).2
    intro c
    have h := (nearbyCritical_layer_sample S b₀ c.val).trans hb
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.val.ac_pos.le] at h
    simpa only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul, b, b₀] using h
  obtain ⟨_, hPi, hAReal, _, hQ, hCrit, hNorm⟩ := hSol.1 b hbLie (hbNorm.trans hbSize)
  let J := current (aC S) hG U
  let H₀ := dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω
  let A := retainedDivergenceFixedSolution hG Ω U J D F₀ H₀ b
  let F := AverageHolo.moveC U (aC S • A)
  let u := principalAdmissibleTransformation S .mean U F
  have hAρ : landauFieldNorm U (fun _ => 1) A ≤ ρ := by
    have h₁ := landauValueNorm_nonneg (fun _ : Bp S => (1 : ℝ)) (fun _ => zero_le_one) (-3)
      (piF1 hG (S.ef ⁻¹' Ω) (Ds2 (aC S) U (D1 (aC S) U A)))
    have h₂ := landauValueNorm_nonneg (fun _ : Bp S => (1 : ℝ)) (fun _ => zero_le_one) (-3)
      (piF1 hG (S.ef ⁻¹' Ω) (fun i => Lap (aC S) U (A i)))
    have hN : landauFieldNorm U (fun _ => 1) A ≤ B₅ * (αOp + retainedLinearisingLayerNorm Ω (fun _ => 1) b) := by
      dsimp only [A, J, H₀] at h₁ h₂ ⊢
      linarith only [h₁, h₂, hNorm]
    exact hN.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hbNorm _) hB₅).trans hRho)
  have hQall := retained_supported_nearby_relative_eq S hG Ω hΩ hRM₂ U A V hZero hPi hQ
  have hBlock (p : BPt S) (hp : 1 ≤ p.val.1) : DeterminingBlockPlaquetteChart S p U α := by
    apply determiningBlock_chart_plaquettes_local S p hp hRMℝ U hα W
      (fun _ hx hd => support_pair_chart_cover S hW p hp hx hd)
    intro i k x _ hx
    have hAt (y : Fine[S]) (hy : y ∈ W ∩ (S.ef ⁻¹' S.Ω (p.val.1 - 1))) :
        y ∈ W ∩ S.toDomSeq.Ω (p.val.1 - 1) := ⟨hy.1, S.mem_toDomSeq_Ω.mpr hy.2⟩
    exact (hReg _ ((Nat.sub_le _ _).trans p.property.1)).1 i k x
      ⟨hAt _ hx.1, hAt _ hx.2.1, hAt _ hx.2.2.1, hAt _ hx.2.2.2⟩
  have hPosRows := retained_support_nearby_chart_row_plaquettes hG S W hW hRM₂ U α hReg
  have hAllRows (c : LBond S) (i k : Fin 4) (x : Fine[S]) (hik : i ≠ k)
      (hp : PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) i k x) :
      hs ((plaq U i k x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1))^2 := by
    by_cases hc : 0 < c.scale
    · exact hPosRows c hc i k x hik hp
    · exact (no_plaquette_at_scale_zero S c (by omega) i k x hik
        ⟨hp.1.2, hp.2.1.2, hp.2.2.1.2, hp.2.2.2.2⟩).elim
  have hSmallA (i : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖A i x‖ < cRows := by
    have hSample : vectorBlockSpacing S x * ‖A i x‖ ≤ landauFieldNorm U (fun _ => 1) A := by
      have h := (landauValue_sample_le (fun _ => 1) (-1) A i x).trans
        (show landauValueNorm (fun _ => 1) (-1) A ≤ landauFieldNorm U (fun _ => 1) A from le_max_left _ _)
      simpa only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] using h
    have hCap : cChart / 4 < cRows :=
      (show cChart / 4 < cChart by linarith only [hcChart]).trans_le (min_le_left _ _)
    exact ((hSample.trans hAρ).trans hρs).trans_lt hCap
  have hIdentity := (hRows S hS hRM₂ U α hα (hαs.trans (min_le_left _ _)) hU hBlock hAllRows).1 A hSmallA
  have hData : layerData S (F.gauge u) = V :=
    nearbyCritical_recover_data S U A u V hExp hQall hIdentity
      (fun c => by rw [congrFun hQall c]; exact
        ((nearbyCritical_layer_sample S b₀ c).trans hb).trans_lt hbSmall)
  have hCapGauge : landauFieldNorm U (fun _ => 1) A ≤ cGauge / 4 :=
    (hAρ.trans hρs).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hGA := hGauge S hSL U α hα (hαs.trans (min_le_right _ _)) hU hBlock A hCapGauge
  have hu := hGA.2.2.2.2 hAReal
  have hF : IsGField G F := fun i x => G.carrier.mul_mem
    (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hAReal i x) (a0 S))) (hU i x)
  have hBase := hMoved S hSL hRM _ W hΩCollar hΩW U A α ρ hU hAReal hα hρ hAρ
    (fun j hj => (hReg j hj).1) hαp hρp hβMove hCrit
  let X := restrictSupport S W F
  have hXReg := retained_supported_regularField_mono hG S W X hβCov
    (retained_supported_regular_of_base_bounds hG S W F hF hBase)
  have hXC : SupportedCriticalField S hG W X :=
    (retained_support_critical_iff S hG W hW hRM₂ F).mp
      ((retained_support_critical_iff S hG (S.ef ⁻¹' Ω) hΩCollar hRM₂ F).mpr hCrit)
  have hXF : X ∈ SupportedDataFibre S W (layerData S F) :=
    fun c hc => supportSetting_restricted_data S W hW hRM₂ F c hc
  have h0 : 0 ≤ aV0 := (mul_nonneg (zero_le_one.trans hCMove) (by dsimp only [β]; positivity)).trans hβCov
  obtain ⟨hBij, _, hGaugeCrit, _, _⟩ := hCov S hSL hRM₂ W hW aV0 h0 haCov (layerData S F) u hu
  have hMem := hBij.1
    (show X ∈ SupportedDataFibre S W (layerData S F) ∩ {Y | SupportedRegularField S hG W Y aV0} from ⟨hXF, hXReg⟩)
  have hGaugeData : gaugeLayerData S (layerData S F) u = V :=
    (layerData_gauge S F u).symm.trans hData
  rw [hGaugeData] at hMem
  exact ⟨hu, hAReal, hData, hBase, (retained_support_critical_iff S hG (S.ef ⁻¹' Ω) hΩCollar hRM₂ F).mpr hCrit,
    hMem.1, hMem.2, hGaugeCrit X ⟨hXF, hXReg⟩ hXC, hGA.2.1.1⟩

/-- A supported critical reconstruction on the inner domain supplies the real
nearby step on the original support after the principal gauge is applied. -/
theorem retained_supported_nearby_solution_of_critical_at (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cChart cCov cMove CMove : ℝ, 0 < cChart ∧ 0 < cCov ∧ 0 < cMove ∧ 1 ≤ CMove ∧
    ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])), SupportCollar S W → S.IsWide Ω →
      S.ef ⁻¹' Ω ⊆ W →
    ∀ α αOp δ ρ aV0 a₄ B_H C₆ a₅ B₅ : ℝ,
      0 ≤ α → (S.L : ℝ)^2 * α ≤ cChart → 0 ≤ δ → 0 ≤ ρ → 0 ≤ B₅ →
      480 * (S.L : ℝ) * δ ≤ a₅ → 480 * (S.L : ℝ) * δ < Real.log 2 →
      B₅ * (αOp + 480 * (S.L : ℝ) * δ) ≤ ρ → ρ ≤ cChart / 4 →
      Real.sqrt N * α ≤ 1/512 → (S.L : ℝ)^2 * ρ ≤ 1/512 →
      let β := Real.sqrt N * α + 10 * ((S.L : ℝ)^2 * ρ)
      β ≤ cMove → CMove * β ≤ aV0 → aV0 ≤ cCov →
      ∀ U : Cfg[S], IsGField G U → RetainedBaseFieldBounds hG W U α →
        RetainedPlaquetteCriticalSupportedAt hG Ω U αOp a₄ B_H C₆ a₅ B₅ →
        RetainedSupportedOrbitSolutionAt hG S W U δ aV0 := by
  obtain ⟨cChart, cCov, cMove, CMove, hcChart, hcCov, hcMove, hCMove, h⟩ :=
    retained_supported_nearby_configuration_at hG hGc hconn L hL
  refine ⟨cChart, cCov, cMove, CMove, hcChart, hcCov, hcMove, hCMove, ?_⟩
  intro S hSL hRM W Ω hW hΩ hΩW α αOp δ ρ aV0 a₄ B_H C₆ a₅ B₅ hα hαs hδ hρ hB₅
    hbSize hbSmall hRho hρs hαp hρp β hβMove hβCov haCov U hU hReg hChart V V₀ b hZero hb hExp hLie
  obtain ⟨_, _, D, F₀, F₁, _, hSol⟩ := hChart
  have hOff : ∀ c ∉ retainedLayerBonds S Ω, V c = layerData S U c := fun c hc => hZero c (by
    by_contra h0
    exact hc (retained_of_scale_pos S Ω (by omega) (retained_nested_wide_margin Ω hΩ) c (Nat.pos_of_ne_zero h0)))
  obtain ⟨-, -, -, -, -, h1, h2, h3, -⟩ := h S hSL hRM W Ω hW hΩ hΩW α αOp (480 * (S.L : ℝ) * δ) ρ aV0 a₅ B₅ hα hαs (by positivity) hρ hB₅
    hbSize hbSmall hRho hρs hαp hρp hβMove hβCov haCov U hU hReg D F₀ F₁ hSol V hOff hb hExp hLie
  exact ⟨_, h1, h2, h3⟩

omit [NeZero N] in
private theorem supported_nearby_quotient_local (S : SeqDom) (V V' V₀ V₀' : LBond S → Matˣ)
    (c : LBond S) (hV : ∀ b, criticalRegularConstraintUses S c b → V b = V' b)
    (hV₀ : ∀ b, criticalRegularConstraintUses S c b → V₀ b = V₀' b) :
    constraintDataQuotient S V V₀ c = constraintDataQuotient S V' V₀' c := by
  classical
  have hAt (p : Torus[S]) (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      constraintFactor S .mean V V₀ c.scale p = constraintFactor S .mean V' V₀' c.scale p := by
    cases hc : c.scale with
    | zero => simp only [constraintFactor]
    | succ n =>
      by_cases hIn : p ∈ S.Ω (n + 1)
      · simp only [constraintFactor, ite_eq_left hIn]
      · simp only [constraintFactor, ite_eq_right hIn]
        apply congrArg (expMeanLog S)
        funext x
        have h := critical_regular_constraint_local_transport S V V' c hV n hc p hp hIn x
        have h' := critical_regular_constraint_local_transport S V₀ V₀' c hV₀ n hc p hp hIn x
        dsimp only at h h'
        simp only [blockTransport, h, h']
  unfold constraintDataQuotient
  rw [hAt _ (Or.inl rfl), hAt _ (Or.inr rfl), hV c (Or.inl rfl), hV₀ c (Or.inl rfl)]

/-- The canonical field used by the operators is group valued and
has the physical base bounds on the given support. -/
theorem retained_supported_nearby_extension_bounds (hG : G.LieInput) (S : SeqDom) (W : Set (Fine[S]))
    (U : Cfg[S]) (hU : IsGField G U) {α : ℝ} (hReg : RetainedBaseFieldBounds hG W U α) :
    let U' := retainedBaseGaugeExtension W U
    IsGField G U' ∧ RetainedBaseFieldBounds hG W U' α := by
  intro U'
  have hEq : U' = supportedConfigValue S W (restrictSupport S W U) := by
    funext i x
    classical
    by_cases hx : x ∈ bondsOf W i
    · have hb : (i, x) ∈ supportBondSet S W := hx
      simp only [U', retainedBaseGaugeExtension, supportedConfigValue, dite_eq_left hb,
        ite_eq_left (show x ∈ W ∧ x + unit _ i ∈ W from hx), restrictSupport]
    · have hb : (i, x) ∉ supportBondSet S W := hx
      simp only [U', retainedBaseGaugeExtension, supportedConfigValue, dite_eq_right hb,
        ite_eq_right (show ¬ (x ∈ W ∧ x + unit _ i ∈ W) from hx)]
  have hr := retained_supported_regular_of_base_bounds hG S W U hU hReg
  rw [hEq]
  exact ⟨supportedConfigValue_isGField S G W _ hr.1, hr.2⟩

/-- The nearby step can be solved at the canonical continuation of the
reference. Its modification of the omitted data is at scale zero only. -/
theorem retained_supported_orbit_step_of_canonical (hG : G.LieInput) (S : SeqDom)
    (W : Set (Fine[S])) (Ω : Set (Torus[S])) (hW : SupportCollar S W)
    (hΩ : S.IsWide Ω) (hΩW : S.ef ⁻¹' Ω ⊆ W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (α δ aV0 : ℝ)
    (hSolve : ∀ U : Cfg[S], IsGField G U → RetainedBaseFieldBounds hG W U α →
      RetainedSupportedOrbitSolutionAt hG S W (retainedBaseGaugeExtension W U) δ aV0) :
    RetainedSupportedOrbitStep hG S W α δ aV0 := by
  classical
  intro U hU hReg V _ V₀ hZero _ _ hb hSeries hExp hLie
  let U' := retainedBaseGaugeExtension W U
  let V₀' := layerData S U'
  let V' (c : LBond S) := if c ∈ retainedLayerBonds S (S.ef '' W) then V c else V₀' c
  have hRestrict : restrictSupport S W U' = restrictSupport S W U := by
    funext b
    change U' b.val.1 b.val.2 = U b.val.1 b.val.2
    exact ite_eq_left b.property
  have hBase (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) : V₀' c = V₀ c := by
    have h := supportSetting_restricted_data S W hW hRM U' c hc
    rw [hRestrict] at h
    exact h.symm.trans (supportSetting_restricted_data S W hW hRM U c hc)
  have hV' (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) : V' c = V c := ite_eq_left hc
  have hVZero (c : LBond S) (hc : c.scale = 0) : V' c = V₀' c := by
    by_cases h : c ∈ retainedLayerBonds S (S.ef '' W)
    · exact (hV' c h).trans ((hZero c hc).trans (hBase c h).symm)
    · exact ite_eq_right h
  have hWrows (c : LBond S) (hc : c ∈ retainedLayerBonds S Ω) : c ∈ retainedLayerBonds S (S.ef '' W) := by
    have hEnd : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) =
        S.bend c.scale c.val.2.1 c.val.2.2 := by rw [ef_ynext, ef_initialFine]; rfl
    have h₀ : initialFine S c ∈ S.ef ⁻¹' Ω := by
      change S.ef (initialFine S c) ∈ Ω
      rw [ef_initialFine]
      exact hc.1
    have h₁ : ynext S c.scale (initialFine S c) c.val.2.2 ∈ S.ef ⁻¹' Ω := by
      change S.ef _ ∈ Ω
      rw [hEnd]
      exact hc.2
    exact ⟨⟨initialFine S c, hΩW h₀, ef_initialFine S c⟩, ⟨_, hΩW h₁, hEnd⟩⟩
  have hQ (c : LBond S) : constraintDataQuotient S V' V₀' c = constraintDataQuotient S V V₀ c := by
    by_cases hc : c.scale = 0
    · rw [show constraintDataQuotient S V' V₀' c = 1 by
        simp [constraintDataQuotient, constraintFactor, hc, hVZero c hc]]
      simp [constraintDataQuotient, constraintFactor, hc, hZero c hc]
    · have hRow := retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hΩ) c (Nat.pos_of_ne_zero hc)
      exact supported_nearby_quotient_local S V' V V₀' V₀ c
        (fun b h => hV' b (hWrows b (retained_support_constraint_reads_inside Ω hΩ hRM c b hRow h)))
        (fun b h => hBase b (hWrows b (retained_support_constraint_reads_inside Ω hΩ hRM c b hRow h)))
  have hField : constraintField S .mean V' V₀' = constraintField S .mean V V₀ := by
    funext c
    change (Complex.I * (c.ac : ℂ))⁻¹ • LogM (constraintDataQuotient S V' V₀' c : Mat) =
      (Complex.I * (c.ac : ℂ))⁻¹ • LogM (constraintDataQuotient S V V₀ c : Mat)
    rw [hQ]
  obtain ⟨X, hF, hReg', hCrit⟩ := hSolve U hU hReg V' hVZero
    (by rw [hField, ← hSeries]; exact hb)
    (fun c => by rw [hQ]; exact hExp c) (by rw [hField]; exact hLie)
  exact ⟨X, fun c hc => (hF c hc).trans (hV' c hc), hReg', hCrit⟩


end

end CoreLean.RetainedVariational