module

public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.MinimiserJoint
public import CoreLean.WilsonLoop.Core.OperationConstraintHolomorphic
public import CoreLean.WilsonLoop.Core.OuterOperationCharts
public import CoreLean.WilsonLoop.Core.OuterSurfaceData
public import CoreLean.WilsonLoop.Core.ThirdDataReal

@[expose] public section

/-!
# The averages of the third configuration of an operation in all parameters together

Core, `prop:chain-membership`(iii), `prop:average-order`, `lem:average-domain`: at a bond of `T^{(m)}` which meets `Ω_m` and whose two cells lie in the reading set, the average of the third configuration is a holomorphic function of the parameters and the member together, and it has values in `G` at the real members for real parameters.

* `MinimiserConstants.IsMinimalOrbit.exists_joint_thirdAverages`: the averages of the minimiser of the third link.
* `MinimiserConstants.IsMinimalOrbit.exists_isMovedConfig_labelSeqOn`: a minimiser over the sequence of the third link is a move of the field of its centre.
* `OperationFamily.mem_bondsMeeting_seq`: a bond of the reading set in the third link.
* `forSmall_thirdAverages`: the averages of the third configuration of an operation.
* `forSmall_thirdMoved`: the third configuration is a small move of a regular gauge field.
-/

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label ParamExp Label.TermPieceChain Lattices SeqDom

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The averages of the minimiser of the third link** (Core, `prop:chain-membership`(iii), `lem:average-domain`(ii)): at a bond which meets the domain of its scale and whose cells lie in the support, they are holomorphic in a parameter where the data are, and they have values in `G` at real data. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_joint_thirdAverages [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄, 28 ≤ C.L → ∀ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄, ℓ.AreSmallOld P.toOperationParams 𝒳 → ∀ ⦃Y₁ : Finset (Site C.size)⦄, (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      ∀ (m : ℕ) (hm : m ≤ C.k), ∀ b ∈ C.bondsMeeting m hm ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω m), C.bondCells hm b ⊆ Y₁ ∩ ℓ.linkSupport →
      (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : E → ComplexData N C.toScales} {e₀ : E},
        (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) (ε / 18) (V e₀ i)) →
        (∀ i (hi : i ≤ C.k), ∀ a ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), AnalyticAt ℂ (fun e ↦ (V e i a.1 a.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ ∧ ∀ᶠ e in 𝓝 e₀, V e i a.1 a.2 ∈ G.complexified) →
        AnalyticAt ℂ (fun e ↦ (C.complexAverages ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredMinimiser 𝔫.toBoundaryParams.hG (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) (V e)) m b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
      ∀ {V : ComplexData N C.toScales}, (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) (ε / 18) (V i)) →
        (∀ i (hi : i ≤ C.k), ∀ a ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), V i a.1 a.2 ∈ G.carrier) →
        C.complexAverages ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredMinimiser 𝔫.toBoundaryParams.hG (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) V) m b.1 b.2 ∈ G.carrier := by
  obtain ⟨c₁, ϱ₁, hc₁, H₁⟩ := hK.exists_joint_centredMinimiser hS
  obtain ⟨c₂, ϱ₂, C₂, hc₂, -, H₂⟩ := hK.exists_analytic_centredMinimiser hS
  obtain ⟨c₃, hc₃, H₃⟩ := hK.exists_isAverageDefined_centredMinimiser
  obtain ⟨c₄, ϱ₄, hc₄, H₄⟩ := hS.exists_isCentredMinimiserDefined_thirdLink hK
  have hB₃ : 0 < K.B₃ := K.B₃_pos
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  obtain ⟨c, hc, hcc₁, hcc₂, hcc₄, hca, hc₃₁, hc₃₂⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ c₄ ∧ c ≤ K.a₁v ∧ c ≤ c₃ / K.B₃ ∧ c ≤ c₃ / (Kd.B₆ * Kd.Cd + 1) :=
    ⟨min (min c₁ (min c₂ c₄)) (min K.a₁v (min (c₃ / K.B₃) (c₃ / (Kd.B₆ * Kd.Cd + 1)))), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨c, max ϱ₁ (max ϱ₂ ϱ₄), hc, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ hY₁ Z ε hε hεc hV₁ hZ₁ m hm b hb hbW
  have hϱ₁ : ϱ₁ ≤ (L : ℝ) ^ eMc := (le_max_left _ _).trans hϱ
  have hϱ₂ : ϱ₂ ≤ (L : ℝ) ^ eMc := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ₄ : ϱ₄ ≤ (L : ℝ) ^ eMc := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hdef := H₄ hMc hϱ₄ hL h𝔫 h𝒳 hY₁ (Z := Z) hε.le (hεc.trans hcc₄) hV₁ hZ₁
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  have hpow : (C.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  rw [h𝔫.a₀v_eq] at hdef
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₁] at hV₁ hbW hdef ⊢
  have h₃ : K.B₃ * ε ≤ c₃ := by
    have h : ε ≤ c₃ / K.B₃ := hεc.trans hc₃₁
    rwa [le_div_iff₀ hB₃, mul_comm] at h
  have h₆ : Kd.B₆ * (Kd.Cd * ε) ≤ c₃ := by
    have h : ε ≤ c₃ / (Kd.B₆ * Kd.Cd + 1) := hεc.trans hc₃₂
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hε]
  refine ⟨fun {E _ _ V e₀} hmv hV ↦ ?_, fun {V} hmv hV ↦ ?_⟩
  · -- the average is defined at the point, and the minimiser is holomorphic there
    have hav := H₃ C.two_le_mT (hfit _) W₁ hε.le (hεc.trans hca) h₃ h₆ hV₁ hZ₁ (V := V e₀) (hdef fun i hi ↦ GaugeGroup.IsMoveOn.mono (hmv i hi) subset_rfl (by linarith only [hε])) m hm b hb hbW
    have key := H₁ C.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl W₁ hε.le (hεc.trans hcc₁) hV₁ hZ₁ (η := ε / 18) (by positivity) (by linarith only [hε]) (V := V) (e₀ := e₀) hmv hV
    exact (Scales.IsAverageDefined.analyticAt (S := C.toScales) (U := fun e ↦ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredMinimiser 𝔫.toBoundaryParams.hG W₁.sites (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) (V e)) (e₀ := e₀) hav fun a _ ↦ key.1 a.1 a.2).congr (.of_forall fun e ↦ congrArg (fun F : Config N (C.cellNum m) ↦ (F b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (Scales.complexAverages_of_le (S := C.toScales) _ hm).symm)
  · -- the constant family
    obtain ⟨-, -, hreal, -⟩ := H₂ C.two_le_mT (hfit _) (hϱ₂.trans hpow) hMc le_rfl W₁ hε (hεc.trans hcc₂) hV₁ hZ₁ (η := ε / 18) (by positivity) (by linarith only []) (V := fun _ ↦ V) (fun _ _ ↦ hmv) (fun _ _ _ _ _ _ ↦ analyticAt_const) (.of_forall fun _ ↦ hV)
    exact hreal.self_of_nhds m hm b hb hbW

/-- **A minimiser of the third link's sequence as a moved configuration** (Core, `eq:moved-minimiser`, `lem:support-moved-minimiser`): about a centre with regular data of the constant `ε`, the field of the centre is regular with the constant `Aε`, and the minimiser at data within `η ≤ ε` is a move of it with the bounds `Aη`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isMovedConfig_labelSeqOn {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃Y₁ : Finset (Site C.size)⦄, (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃Z : MinimiserCentre G C.toScales⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) Z.data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε Z.data Z →
      SupportField.restrict (Y₁ ∩ ℓ.linkSupport) Z.field ∈ regularFields (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG (A * ε) ∧
      ∀ {V : ComplexData N C.toScales} {η : ℝ}, 0 ≤ η → η ≤ ε → (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) (Z.data.toComplex i) η (V i)) →
        (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsMovedConfig Z.field (A * η) (A * η) ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).centredMinimiser 𝔫.toBoundaryParams.hG (Y₁ ∩ ℓ.linkSupport) Z V) := by
  obtain ⟨c₁, A₁, hc₁, hA₁, H⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  have hB₃ : 0 < K.B₃ := K.B₃_pos
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 1 ≤ Kd.Cd' := Kd.one_le_Cd'
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  have hAB : 0 ≤ A₁ * Kd.B₆ := mul_nonneg (zero_le_one.trans hA₁) hB₆
  have hBA : Kd.B₆ ≤ A₁ * Kd.B₆ := le_mul_of_one_le_left hB₆ hA₁
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Kd.Cd' + K.B₃ + A₁ * Kd.B₆ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith only [hA, hCd', hB₃, hAB]
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨min c₁ K.a₁v / A, A, by positivity, hA1, ?_⟩
  intro eMc hMc C 𝔫 h𝔫 n ℓ Y₁ hY₁ Z ε hε hεc hV₁ hZ₁
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  have hfit : K.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) := h𝔫.fits le_rfl (by norm_num) _
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₁] at hV₁ ⊢
  have hAε : A * ε ≤ min c₁ K.a₁v := by rwa [le_div_iff₀ hA0, mul_comm] at hεc
  have hε₁ : Kd.Cd' * ε ≤ A * ε := mul_le_mul_of_nonneg_right (by linarith only [hA, hB₃, hAB]) hε.le
  have hε₂ : K.B₃ * ε ≤ A * ε := mul_le_mul_of_nonneg_right (by linarith only [hA, hCd', hAB]) hε.le
  have hCdε : Kd.Cd' * ε ≤ K.a₁v := hε₁.trans (hAε.trans (min_le_right _ _))
  have hBε : K.B₃ * ε ≤ c₁ := hε₂.trans (hAε.trans (min_le_left _ _))
  refine ⟨?_, fun {V η} hη hηε hmv ↦ ?_⟩
  · rw [hZ₁.restrict_field]
    exact regularFields_mono hε₂ ((hK.minimiserHyp hfit W₁).axialMinimiser_mem_regularFields _ hε.le (Kd.le_of_Cd'_mul_le hε.le hCdε) hV₁)
  · have hη₁ : Kd.B₆ * η ≤ A * η := mul_le_mul_of_nonneg_right (by linarith only [hA, hCd', hB₃, hBA]) hη
    have hη₂ : A₁ * (Kd.B₆ * η) ≤ A * η := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hA, hCd', hB₃]) hη
    have hη₃ : A * η ≤ c₁ := (mul_le_mul_of_nonneg_left hηε hA0.le).trans (hAε.trans (min_le_left _ _))
    have hη₄ : η ≤ A * η := le_mul_of_one_le_left hη hA1
    obtain ⟨-, ⟨F, w, hF, h₁, h₂, h₃⟩⟩ := H C.two_le_mT hfit hMc le_rfl W₁ hε.le hCdε hBε hV₁ hZ₁ (V := V) (η := η) hη (hηε.trans (le_mul_of_one_le_left hε.le hCd)) (hη₄.trans hη₃) (hη₁.trans hη₃) hmv
    exact ⟨F, w, hF, fun μ x ↦ (h₁ μ x).trans hη₁, fun ν μ x ↦ (h₂ ν μ x).trans hη₁, fun x ↦ (h₃ x).trans hη₂⟩

/-- **A bond of the reading set in the third link**: a bond which meets `Ω_m` and has its two cells in the reading set meets the domain of the sequence of the third link, and its cells lie in the sites of the link. -/
theorem OperationFamily.mem_bondsMeeting_seq {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) (m : ℕ) (hm : m ≤ C.k) (b : Fin 4 × Site (C.cellNum m)) (hb : b ∈ C.bondsMeeting m hm (S.ℓ.Ω m)) (hbc : C.bondCells hm b ⊆ S.A.readSites ∩ S.ℓ.linkSupport) :
    b ∈ C.bondsMeeting m hm (S.seq.Ω m) ∧ C.bondCells hm b ⊆ S.sites := by
  have hL : 28 ≤ C.L := S.A.hL
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  have hsub : S.A.readSites ⊆ S.D.Y₁ := by
    rw [hD₁, S.hY₁]
    exact (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).subset_enlargeSites 1 S.A.readSites
  refine ⟨?_, hbc.trans (Finset.inter_subset_inter_right hsub)⟩
  -- the bond meets the domain of the sequence of the third link
  have hmn : m ≤ n := by
    by_contra h
    have h₁ : S.ℓ.Ω m = ∅ := S.ℓ.Ω_of_lt m (not_le.1 h)
    rw [h₁] at hb
    rcases Scales.mem_bondsMeeting.1 hb with h' | h'
    · exact Finset.notMem_empty _ h'
    · exact Finset.notMem_empty _ h'
  have hdeep {x : Site C.size} (hx : x ∈ S.A.readSites) (hxΩ : x ∈ S.ℓ.Ω m) : x ∈ S.seq.Ω m := by
    refine Finset.mem_inter.2 ⟨hxΩ, ?_⟩
    change x ∈ minimalΩ C.toScales S.A.𝔫.toBoundaryParams.eMc S.A.𝔫.toBoundaryParams.M₁ S.D.Y₁ n m
    rw [minimalΩ_of_le hmn]
    refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega) S.A.𝔫.toBoundaryParams.M₁_le S.A.𝔫.toBoundaryParams.eMc_add_two_le S.ℓ.ord_le (y := x) (fun z hz ↦ ?_) ((dinf_self x).trans_le (Nat.zero_le _)) hmn
    have h₁ : C.L ^ (C.eM - 1 + n) < dinf z x := by
      by_contra! h
      refine hz ?_
      rw [hD₁, S.hY₁]
      exact (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.ℓ.ord_le)).siteNbhd_subset_enlargeSites 1 S.A.readSites (mem_siteNbhd.2 ⟨x, hx, h.trans_eq (mul_one _).symm⟩)
    refine lt_of_le_of_lt ?_ h₁
    rw [pow_add]
    refine Nat.mul_le_mul_right _ ?_
    have h₂ : C.L ^ (S.A.𝔫.toBoundaryParams.eMc + 1) ≤ C.L ^ (C.eM - 1) := Nat.pow_le_pow_right C.L_pos (by have := S.A.𝔫.toBoundaryParams.eMc_add_two_le; omega)
    have h₃ : 28 * C.L ^ S.A.𝔫.toBoundaryParams.eMc ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hL
    have h₄ : 1 ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := Nat.one_le_pow _ _ C.L_pos
    rw [pow_succ] at h₂
    omega
  rcases Scales.mem_bondsMeeting.1 hb with h | h
  · exact Scales.mem_bondsMeeting.2 (.inl (hdeep (Finset.mem_inter.1 (hbc (C.centre_mem_bondCells_left hm b))).1 h))
  · exact Scales.mem_bondsMeeting.2 (.inr (hdeep (Finset.mem_inter.1 (hbc (C.centre_mem_bondCells_right hm b))).1 h))

/-- **The averages of the third configuration** (Core, `prop:chain-membership`(iii), `prop:average-order`) at a bond with its two cells in the reading set: they are holomorphic jointly in the parameters and the member, and real at the real members for real parameters. -/
theorem forSmall_thirdAverages [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.HasThirdField →
    ∀ m (hm : m ≤ C.k), ∀ b ∈ C.bondsMeeting m hm (S.ℓ.Ω m), C.bondCells hm b ⊆ S.A.readSites ∩ S.ℓ.linkSupport →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (C.complexAverages ((S.v q.2).pieceThird S.D q.1) m b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) ∧
    ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), C.complexAverages ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) m b.1 b.2 ∈ G.carrier := by
  obtain ⟨c, ϱ, hc, H⟩ := B.hKₘ.exists_joint_thirdAverages B.moved
  obtain ⟨Q₁, -⟩ : ∃ Q : OperationFamily.OuterConstants, Q.rF = 1 := ⟨⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, by simp⟩, rfl⟩
  have hϑ (K : OperationConstants G B) : 0 < K.nb.ε / 36 := div_pos K.hε.1 (by norm_num)
  refine ((OperationFamily.forSmall_constants B ϱ (lt_min hc (by norm_num : (0 : ℝ) < 1 / 1024))).and ((forSmall_outerCharts B Q₁ hϑ).and (forSmall_eventually_thirdData_mem_carrier B))).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨hMc, hϱ, hε₁⟩, ⟨hcha, hreal⟩⟩ hthird m hm b hb hbc
  have hreal := hreal hthird
  have hε : 0 < K.nb.ε := K.hε.1
  have hkd : K.nb.Kd = B.Kd := K.hKd
  have hL : 28 ≤ C.L := S.A.hL
  have h𝔫 := S.minimiserSetting hMc
  -- the geometry of the piece
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by rw [hD₁]; exact ⟨he₁, hgr⟩
  obtain ⟨hbs, hbW⟩ := S.mem_bondsMeeting_seq m hm b hb hbc
  -- the centre and the moves
  obtain ⟨L⟩ := OperationFamily.HasThirdField.nonempty_thirdLink (S := S) hthird
  have hcent : S.A.IsRealCentre K.nb.Kd K.nb.ε S.D S.centre := (S.hcentre S.D S.hD).1
  have cV₁ := hcent.regular₁
  have cZ₁ := hcent.centre₁
  rw [hkd] at cZ₁
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨-, -, fm₁, -⟩ := hcha L Ω hΩ (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨hana, hcar⟩ := H hMc hϱ hL h𝔫 (ℓ := S.ℓ) S.A.h𝒳 hY₁ (Z := S.centre) hε (hε₁.trans (min_le_left _ _)) cV₁ cZ₁ m hm b hbs hbW
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · have key := hana (V := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (S.v q.2).thirdData S.centre S.D q.1) (e₀ := (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) (fun i hi ↦ GaugeGroup.IsMoveOn.mono (fm₁ y hy i hi) subset_rfl (by linarith only [hε])) (hthird.joint S.D S.hD S.s S.hs_mem y hy)
    exact key.congr (.of_forall fun q ↦ congrArg (fun U : Config N C.size ↦ (C.complexAverages U m b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (S.third_eq q.1 q.2).symm)
  · -- the real members
    have h00 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
    obtain ⟨l, hl⟩ : ∃ l : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ → (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ, ∀ q, l q = (pieceParameterLine q.1 q.2, (q.2 : ℂ)) := ⟨_, fun _ ↦ rfl⟩
    have hlc : Continuous l := by
      rw [funext hl]
      refine Continuous.prodMk (continuous_pi fun j ↦ continuous_pi fun a ↦ ?_) (Complex.continuous_ofReal.comp continuous_snd)
      change Continuous fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ ↦ ((q.1 j a).re : ℂ) + ((q.1 j a).im : ℂ) * (q.2 : ℂ)
      fun_prop
    have hl₀ : l (S.s, 0) = (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I) := by rw [hl, h0, Complex.ofReal_zero]
    have hlr : Tendsto l (𝓝 (S.s, 0)) (𝓝 (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I)) := by
      rw [← hl₀]
      exact hlc.tendsto _
    have hmv : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (pieceParameterLine S.s (((0 : ℝ) : ℂ) * Complex.I), ((0 : ℝ) : ℂ) * Complex.I),
        ∀ j ∈ Set.Iic C.k, ∀ hj : j ≤ C.k, G.IsMoveOn (S.seq.layerBonds j hj ∩ C.bondsWithin j hj S.sites) (S.link.data.toComplex j) (K.nb.ε / 18) ((S.v q.2).thirdData S.centre S.D q.1 j) := by
      refine (eventually_all_finite (Set.finite_Iic C.k)).2 fun j hj ↦ eventually_all.2 fun hj ↦ ?_
      have hε₂ : K.nb.ε ≤ 1 / 1024 := hε₁.trans (min_le_right _ _)
      exact GaugeGroup.IsMoveOn.eventually (G := G) (T := S.seq.layerBonds j hj ∩ C.bondsWithin j hj S.sites) (V₀ := S.link.data.toComplex j) (V := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (S.v q.2).thirdData S.centre S.D q.1 j)
        (η := K.nb.ε / 36) (η' := K.nb.ε / 18) (by linarith only [hε]) (by linarith only [hε, hε₂]) (fun a _ ↦ (S.link.data j a.1 a.2).2) (fm₁ 0 h00 j hj) (fun a ha ↦ (hthird.joint S.D S.hD S.s S.hs_mem 0 h00 j hj a ha).1.continuousAt) fun a ha ↦ (hthird.joint S.D S.hD S.s S.hs_mem 0 h00 j hj a ha).2
    filter_upwards [hlr.eventually hmv, hreal] with q hq hr
    rw [hl] at hq
    rw [S.third_eq (pieceParameterLine q.1 q.2) q.2]
    exact hcar (V := (S.v q.2).thirdData S.centre S.D (pieceParameterLine q.1 q.2)) (fun i hi ↦ hq i hi hi) hr

/-- **The third configuration as a moved configuration** (Core, `prop:chain-membership`(iii), `eq:moved-minimiser`): along the segment it is a small move of a regular gauge field, for the sequence and the sites of the third link. -/
theorem forSmall_thirdMoved (B : OperationBase G) {τ : ℝ} (hτ : 0 < τ) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.HasThirdField →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ V : GField G C.size, SupportField.restrict S.sites V ∈ regularFields S.seq S.sites B.hG τ ∧ S.seq.IsMovedConfig V τ τ (S.config (y * Complex.I)) := by
  obtain ⟨c, A, hc, hA, H⟩ := B.hKₘ.exists_isMovedConfig_labelSeqOn B.moved
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨Q₁, -⟩ : ∃ Q : OperationFamily.OuterConstants, Q.rF = 1 := ⟨⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, by simp⟩, rfl⟩
  have hϑ (K : OperationConstants G B) : 0 < K.nb.ε / 36 := div_pos K.hε.1 (by norm_num)
  refine ((OperationFamily.forSmall_constants B 0 (lt_min hc (div_pos hτ hA0))).and (forSmall_outerCharts B Q₁ hϑ)).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨hMc, _, hε₁⟩, hcha⟩ hthird y hy
  have hε : 0 < K.nb.ε := K.hε.1
  have hAε : A * K.nb.ε ≤ τ := by
    have h : K.nb.ε ≤ τ / A := hε₁.trans (min_le_right _ _)
    rwa [le_div_iff₀ hA0, mul_comm] at h
  have hAε' : A * (K.nb.ε / 36) ≤ τ := (mul_le_mul_of_nonneg_left (by linarith only [hε]) hA0.le).trans hAε
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by rw [hD₁]; exact ⟨he₁, hgr⟩
  obtain ⟨L⟩ := OperationFamily.HasThirdField.nonempty_thirdLink (S := S) hthird
  have hcent : S.A.IsRealCentre K.nb.Kd K.nb.ε S.D S.centre := (S.hcentre S.D S.hD).1
  have cZ₁ := hcent.centre₁
  rw [K.hKd] at cZ₁
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨-, -, fm₁, -⟩ := hcha L Ω hΩ (C.toScales.toTorus S.pairSites₂) rfl
  obtain ⟨hreg, hmov⟩ := H hMc (S.minimiserSetting hMc) (ℓ := S.ℓ) hY₁ (Z := S.link) hε (hε₁.trans (min_le_left _ _)) hcent.regular₁ cZ₁
  obtain ⟨F, w, hF, h₁, h₂, h₃⟩ := hmov (V := S.data (y * Complex.I)) (η := K.nb.ε / 36) (by positivity) (by linarith only [hε]) (fm₁ y hy)
  refine ⟨S.link.field, regularFields_mono hAε hreg, F, w, ?_, fun μ x ↦ (h₁ μ x).trans hAε', fun ν μ x ↦ (h₂ ν μ x).trans hAε', fun x ↦ (h₃ x).trans hAε'⟩
  have e : S.config (y * Complex.I) = S.seq.centredMinimiser S.A.𝔫.toBoundaryParams.hG S.sites S.link (S.data (y * Complex.I)) := S.third_eq (pieceParameterLine S.s (y * Complex.I)) (y * Complex.I)
  rw [e]
  exact hF

end CoreLean.WilsonLoop

end
