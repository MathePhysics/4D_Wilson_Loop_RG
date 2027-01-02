module

public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.LabelDataComplexAnalytic
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.ThirdConstraintOperation

/-!
# The constraint field of the third field along the family of an operation

Core, `prop:chain-membership`(iii), `eq:third-constraint`: the constraint field of the third field is holomorphic along the family of an operation. It is a function of the data of the label on `Y₂` and of the averages of the glued configuration `𝖢₂`, in the components of the operation. The data of the label are holomorphic where the boxes and the stages are defined. The averages of `𝖢₂` are those of the second configuration on the bonds whose blocks lie outside `𝒲₂`, where they are defined, and next to the old region they are the data of the inner problem, which are fixed.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_isAverageDefined_centredMinimiser`: the averages of a minimiser about a centre at regular data are defined at every bond which meets the domain of its order.
* `OperationFamily.SecondLink.analyticAt_config₂`: the second configuration is holomorphic along the family.
* `forSmall_eventually_isAverageDefined_config₂`, `forSmall_eventually_gluedAverages_cases`: near the segment the averages of the second configuration are defined, and those of the glued configuration are either these or the data of the inner problem.
* `forSmall_analyticAt_gluedAverages`: the averages of the glued configuration are holomorphic.
* `OperationFamily.analyticAt_pairLabelData`: the data of the label on `Y₂` are holomorphic.
* `forSmall_analyticAt_thirdConstraint`: **the constraint field is holomorphic**.

## References

* Core, `prop:chain-membership`(iii), `eq:third-constraint`, `lem:average-domain`(ii), `lem:label-data-complex`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Label Cubes Blocks Lattices SeqDom AverageHolo OperationFamily SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The averages of a minimiser about a centre are defined** (Core, `lem:average-domain`(ii), `def:chain-pair`(ii)): there is `c > 0`, depending on `G` and `L` only, such that for a sequence which fits the numbers of `thm:minimiser`, a support `W` of it, and the centre at data which are regular on `W` with the constant `ε`, where `B₃ε ≤ c` and `B₆C_dε ≤ c`, the average of the order `i` of the minimiser at data at which it is defined is defined at every bond of `T^{(i)}` which meets `Ω_i` and whose blocks lie in `W`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isAverageDefined_centredMinimiser {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) :
    ∃ c > (0 : ℝ), ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 ≤ S.mT → K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {Kd : BackgroundFieldNumbers} {ε : ℝ} {V₀ : Data G S} {Z : MinimiserCentre G S},
      0 ≤ ε → ε ≤ K.a₁v → K.B₃ * ε ≤ c → Kd.B₆ * (Kd.Cd * ε) ≤ c → IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → ∀ {V : ComplexData N S}, D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V →
      ∀ (i : ℕ) (hi : i ≤ S.k), ∀ b ∈ S.bondsMeeting i hi (D.Ω i), S.bondCells hi b ⊆ W.sites → S.IsAverageDefined i hi (D.centredMinimiser hG W.sites Z V) b := by
  obtain ⟨c, hc, H⟩ := DomainSeq.exists_isAverageDefined_complexAxialMinimiser (N := N) (G := G) hG L
  refine ⟨c, hc, ?_⟩
  intro S e he R _ D hmT hD heM₁ W Kd ε V₀ Z hε hεa hB₃ hB₆ hV₀ hZ V hdef i hi b hb hbW
  have HW : D.MinimiserHyp hr W.sites hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp hD W
  obtain rfl : Z.data = V₀ := hZ.data_eq
  have hreg : SupportField.restrict W.sites Z.field ∈ regularFields D W.sites hG (K.B₃ * ε) := hZ.restrict_field ▸ HW.axialMinimiser_mem_regularFields _ hε hεa hV₀
  have h2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := by
    have h₁ : 21 * L ≤ K.R₂ := K.twentyOne_mul_le_R₂
    have h₂ : 0 < L := hD.L_eq ▸ S.L_pos
    exact le_trans (by omega) (Nat.le_mul_of_pos_right K.R₂ (pow_pos S.L_pos _))
  have hrow : Z.bound * Z.radius ≤ c := by rw [hZ.bound_eq, hZ.radius_eq]; exact hB₆
  have hB₀ : 0 ≤ Z.bound := by rw [hZ.bound_eq]; exact Kd.B₆_nonneg
  exact (H hD.L_eq hmT D HW.two_mul_L_le W.sites (W.hasCollar h2) K.a₀v Z.radius Z.bound Z.data Z.field hdef.isSupportBackgroundBase (K.B₃ * ε) (mul_nonneg K.B₃_nonneg hε) hB₃ hreg _ hdef.layerRows_mem ((mul_le_mul_of_nonneg_left hdef.layerRows_mem.2 hB₀).trans hrow) i hi b hb hbW).1

/-- **The averages of the second configuration are defined** (Core, `lem:average-domain`(ii), the proof of `prop:third-configuration`), for a centre of the chain whose second link has regular data with a small constant. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isAverageDefined_secondConfig {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) :
    ∃ c > (0 : ℝ), ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₂ Y₃ : Finset (Site C.size)⦄, (C.pi n ℓ.ord_le).IsUnion Y₂ →
      ∀ ⦃Kd : BackgroundFieldNumbers⦄ ⦃ε : ℝ⦄ ⦃Z : ℓ.ChainCentre G⦄, 0 ≤ ε → ε ≤ K.a₁v → K.B₃ * ε ≤ c → Kd.B₆ * (Kd.Cd * ε) ≤ c →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃A : ℓ.ChainArguments N⦄,
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentredMinimiserDefined 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)
          (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A.cutReference A.config) A.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A)) →
      ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ C.bondsMeeting i hi ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω i), C.bondCells hi b ⊆ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) →
        C.IsAverageDefined i hi (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A) b := by
  obtain ⟨c, hc, H⟩ := hK.exists_isAverageDefined_centredMinimiser
  refine ⟨c, hc, ?_⟩
  intro eMc hMc C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₂ Y₃ hY₂ Kd ε Z hε hεa hB₃ hB₆ hV₀ hZ A hdef i hi b hb hbW
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
  rw [h𝔫.a₀v_eq, ← hW₂] at hdef
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq, ← hW₂] at hZ
  rw [← hW₂] at hV₀ hbW
  have key := H C.two_le_mT (h𝔫.fits le_rfl (by norm_num) (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂)) W₂ hε hεa hB₃ hB₆ hV₀ hZ hdef i hi b hb hbW
  rw [hW₂] at key
  exact key

/-- **The second configuration is holomorphic along the family of an operation** (Core, `prop:second-configuration`), on the bonds of its support in `Y₂`. -/
theorem OperationFamily.SecondLink.analyticAt_config₂ {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn S.setting₂.Y) : AnalyticAt ℂ (fun z ↦ (S.config₂ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := by
  obtain ⟨hI, hy₂, hk⟩ := L.analytic y hy
  have hbX : b ∈ bondsIn S.setting₂.X := bondsIn_mono S.setting₂.Y_subset_X hb
  have h₁ : AnalyticAt ℂ (fun z ↦ NormedSpace.exp ((Complex.I * (C.spacing 0 : ℂ)) • L.y₂ z b.1 b.2)) ((y : ℂ) * Complex.I) :=
    AnalyticAt.comp_of_eq (g := (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)) (f := fun z ↦ (Complex.I * (C.spacing 0 : ℂ)) • L.y₂ z b.1 b.2) (x := (y : ℂ) * Complex.I) (NormedSpace.exp_analytic (𝕂 := ℂ) _) ((hy₂ b hbX).1.fun_const_smul (c := Complex.I * (C.spacing 0 : ℂ))) rfl
  have key : AnalyticAt ℂ (fun z ↦ (L.k₂ z b.2 : Matrix (Fin N) (Fin N) ℂ) * (NormedSpace.exp ((Complex.I * (C.spacing 0 : ℂ)) • L.y₂ z b.1 b.2) * ((L.J z).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) * (((L.k₂ z (b.2 + unit _ b.1))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) :=
    ((hk b.2 (mem_bondsIn.1 hb).1).fun_mul (h₁.fun_mul (hI.config b hbX))).fun_mul (hk (b.2 + unit _ b.1) (mem_bondsIn.1 hb).2).val_units_inv
  refine key.congr ?_
  filter_upwards [L.near y hy] with z hz
  have e : S.config₂ z b.1 b.2 = L.k₂ z b.2 * (expU ((Complex.I * (C.spacing 0 : ℂ)) • L.y₂ z b.1 b.2) * (L.J z).config b.1 b.2) * (L.k₂ z (b.2 + unit _ b.1))⁻¹ := hz.1.secondConfig.eq_gauge b hb
  rw [e, Units.val_mul, Units.val_mul, Units.val_mul, expU_val]

/-- **The averages of the second configuration are defined** (Core, `lem:average-domain`(ii)), at every argument at which the second configuration is, for a small number `ε` of the bases and a large block size `M_c`. -/
theorem exists_isAverageDefined_config₂ (B : OperationBase G) : ∃ c₀ > (0 : ℝ), ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n), B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc → K.nb.ε ≤ c₀ →
    ∀ {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}, S.A.IsPieceGeometry → ∀ {D : S.t.1.label.ChainDomains}, S.A.IsPieceStage D → S.A.IsRealCentre K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated fc) →
    ∀ {Cfl Cl e : ℝ} {𝔄 : Form1 N C.size} {A : S.t.1.label.ChainArguments N} {J : LinkArgument N C.toScales} {y₂ : Form1 N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, S.A.h𝒳.IsSecondConfig S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport Cfl Cl e 𝔄 A J y₂ k →
      ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ C.bondsMeeting i hi ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Ω i), C.bondCells hi b ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport) →
        C.IsAverageDefined i hi (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A) b := by
  obtain ⟨c₅, hc₅, H⟩ := B.hKₘ.exists_isAverageDefined_secondConfig
  have hCd : 0 < B.Kd.Cd := zero_lt_one.trans_le B.Kd.one_le_Cd
  have hB₆ : 0 ≤ B.Kd.B₆ := B.Kd.B₆_nonneg
  have hB₃ : 0 < B.Kₘ.B₃ := B.Kₘ.B₃_pos
  have ha₁ : 0 < B.Kₘ.a₁v := B.Kₘ.a₁v_pos
  obtain ⟨c₀, hc₀, hc₀₁, hc₀₃, hc₀₄⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ B.Kₘ.a₁v ∧ c₀ ≤ c₅ / B.Kₘ.B₃ ∧ c₀ ≤ c₅ / (B.Kd.B₆ * B.Kd.Cd + 1) :=
    ⟨min B.Kₘ.a₁v (min (c₅ / B.Kₘ.B₃) (c₅ / (B.Kd.B₆ * B.Kd.Cd + 1))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨c₀, hc₀, fun {K T f c ϖ a C n} S hMc hεc₀ {fc} hg {D} hpst hcent {Cfl Cl e 𝔄 A J y₂ k} h ↦ ?_⟩
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.isMinimiserSetting hMc
  have hreg₂ := hcent.regular₂
  have hcen₂ := hcent.centre₂
  rw [K.hKd] at hcen₂
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have h₃ : B.Kₘ.B₃ * K.nb.ε ≤ c₅ := by
    have h : K.nb.ε ≤ c₅ / B.Kₘ.B₃ := hεc₀.trans hc₀₃
    rwa [le_div_iff₀ hB₃, mul_comm] at h
  have h₆ : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ c₅ := by
    have h : K.nb.ε ≤ c₅ / (B.Kd.B₆ * B.Kd.Cd + 1) := hεc₀.trans hc₀₄
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hε₀]
  have ha₀ : K.ν.a₀v = S.A.𝔫.cubeTest.a₀v := K.hν.1.trans hS.a₀v_eq.symm
  refine H hMc S.A.hL hS S.A.h𝒳 (Y₂ := ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) (Y₃ := ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)) (CubeGrid.isUnion_unionSites D.Y₂) (Kd := B.Kd) (ε := K.nb.ε) (Z := (S.A.centre.chainOf S.ξ.treated fc)) hε₀.le (hεc₀.trans hc₀₁) h₃ h₆ hreg₂ hcen₂ (A := A) ?_
  rw [← ha₀]
  exact h.isDefined

/-- **The averages of the second configuration of an operation are defined near the segment** (Core, `lem:average-domain`(ii)), for a small number `ε` of the bases and a large block size `M_c`. -/
theorem forSmall_eventually_isAverageDefined_config₂ (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ C.bondsMeeting i hi ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).Ω i),
    C.bondCells hi b ⊆ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) → C.IsAverageDefined i hi (S.config₂ z) b := by
  obtain ⟨c₀, hc₀, H⟩ := exists_isAverageDefined_config₂ B
  refine (forSmall_constants B 0 hc₀).mono ?_
  intro K T f c' ϖ' a C n S ⟨hMc, _, hεc₀⟩ L y hy
  filter_upwards [L.near y hy] with z hz
  exact H S.toOperationSetting hMc hεc₀ S.hv.geometry (D := S.D) (S.h𝒟 S.D S.hD).1 (S.hcentre S.D S.hD).1 hz.1.secondConfig

/-- **The averages of the second configuration of an operation are defined** (Core, `lem:average-domain`(ii)), for a small number `ε` of the bases and a large block size `M_c`. -/
theorem forSmall_isAverageDefined_config₂ (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ C.bondsMeeting i hi ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).Ω i),
    C.bondCells hi b ⊆ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) → C.IsAverageDefined i hi (S.config₂ (y * Complex.I)) b :=
  (forSmall_eventually_isAverageDefined_config₂ B).mono fun _ H L y hy ↦ (H L y hy).self_of_nhds

/-- **The averages of the glued configuration at one argument** (Core, `def:glued-pair`, `eq:third-constraint`), on the bonds of the layers of the label in the components in `Y₂`, for a small number `ε` of the bases and a large block size `M_c`: either they are the data of the inner problem wherever the second configuration is defined, or the blocks of the bond lie in `Y₂` outside `𝒲₂` and they are those of the outer configuration. -/
theorem exists_gluedAverages_cases (B : OperationBase G) : ∃ c₀ > (0 : ℝ), ∀ {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n), B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc → K.nb.ε ≤ c₀ →
    ∀ {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G}, S.A.IsPieceGeometry → ∀ {D : S.t.1.label.ChainDomains}, S.A.IsPieceStage D → S.A.IsRealCentre K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated fc) →
    ∀ (F : Data G C.toScales) (U₂ : Config N C.size), S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL F U₂ → ∀ X ∈ S.ξ.treated, (C.pi n S.t.1.label.ord_le).unionSites X ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) → ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.t.1.label.componentInterior X),
      (∀ {Cfl Cl e : ℝ} {𝔄 : Form1 N C.size} {A : S.t.1.label.ChainArguments N} {J : LinkArgument N C.toScales} {y₂ : Form1 N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, S.A.h𝒳.IsSecondConfig S.A.hL S.A.𝔫 K.ν D.Y₃ D.Y₂ (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport Cfl Cl e 𝔄 A J y₂ k →
        C.complexAverages (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A) U₂) i b.1 b.2 = (S.t.1.label.chainInnerData (S.op n).toOperationParams S.ξ.treated F).toComplex i b.1 b.2) ∨
      (C.bondCells hi b ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport) ∧ b ∈ C.bondsMeeting i hi ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Ω i) ∧
        ∀ c₂ : Config N C.size, C.complexAverages (S.t.1.label.cutPairConfig (S.op n).toOperationParams S.ξ.treated c₂ U₂) i b.1 b.2 = C.complexAverage i hi c₂ b.1 b.2) := by
  obtain ⟨c₀, hc₀, Hav⟩ := exists_secondAverages_eq B
  refine ⟨c₀, hc₀, fun {K T f c ϖ a C n} S hMc hε {fc} hg {D} hpst hcent F U₂ hU₂ X hX hXY i hi b hb ↦ ?_⟩
  obtain ⟨hbℓ, hbI⟩ : b ∈ S.t.1.label.toDomainSeq.layerBonds i hi ∧ b ∈ C.bondsWithin i hi (S.t.1.label.componentInterior X) := mem_inter.1 hb
  obtain ⟨hI₁, hI₂⟩ : (C.cells i hi).centre b.2 ∈ S.t.1.label.componentInterior X ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ S.t.1.label.componentInterior X := Scales.mem_bondsWithin.1 hbI
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (S.t.1.label.Ω_of_lt (n + 1) n.lt_succ_self) hbℓ
  have hcI : C.bondCells hi b ⊆ S.t.1.label.componentInterior X := C.bondCells_subset hi ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells hi S.t.1.label.ord_le hin)) hI₁ hI₂
  by_cases hout : C.bondCells hi b ⊆ S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∧ b ∈ C.bondsMeeting i hi (cutSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].Ω i)
  swap
  · refine .inl fun {Cfl Cl e 𝔄 A J y₂ k} h ↦ ?_
    have hcases := S.A.h𝒳.complexAverages_cutPairConfig_cases (F := F) (c₂ := S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A) (U₂ := U₂) hX S.A.hL S.A.𝔫 (S.isMinimiserSetting hMc).cubeTest_M₁_pos S.A.𝔫.one_le_eMc hU₂.eq_one hU₂.averages_eq
      (fun j hj hjh c hc hcY hcell ↦ Label.AreSmallOld.complexAverages_eq_one_of_secondLink (W₀ := A.cutReference) (U := A.config) (H₂ := A.form₂) (U₁ := S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A) hX hXY (Hav S hMc hε hg hpst hcent h) hj hjh hc hcY hcell) hi hbℓ hbI
    obtain ⟨-, -, -, e⟩ | ⟨h₁, h₂, -⟩ := hcases
    · exact e
    · exact absurd ⟨h₁, h₂⟩ hout
  obtain ⟨hcO, hbc⟩ := hout
  have hW : C.bondCells hi b ⊆ ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂) ∩ (S.t.1.label.chainOuterRegion (S.op n).toOperationParams S.ξ.treated ∩ S.t.1.label.linkSupport) := fun x hx ↦
    mem_inter.2 ⟨hXY (componentInterior_subset X (hcI hx)), mem_inter.2 ⟨hcO hx, S.A.h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨unionSites_subset_bodyDomain (componentInterior_subset X (hcI hx)), mem_compl.1 (hcO hx)⟩)⟩⟩
  have hmono : (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites X)).Ω i ⊆ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Ω i :=
    DomainSeq.localisedSeq_Ω_mono (D := outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams]) (D' := outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams]) (eMc := S.A.𝔫.toBoundaryParams.eMc) (M₁ := S.A.𝔫.toBoundaryParams.M₁) (heMc := S.A.𝔫.toBoundaryParams.heMc) (hle := le_rfl) (hle' := le_rfl)
      (hR := le_rfl) (hR' := le_rfl) (hn := S.t.1.label.ord_le) (fun _ ↦ subset_rfl) hXY i
  have hΩ {x : Site C.size} (hx : x ∈ C.bondCells hi b) (hxc : x ∈ cutSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].Ω i) : x ∈ (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Ω i :=
    hmono (mem_inter.2 ⟨(S.A.h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω S.A.hL S.A.𝔫.toBoundaryParams.M₁_le S.A.𝔫.eMc_add_two_le (hcO hx) i).2 hxc, (minimalΩ_of_le hin).ge (componentInterior_subset_minimalDomain S.A.hL S.A.𝔫.M₁_le S.A.𝔫.eMc_add_two_le hin (hcI hx))⟩)
  have hmeet : b ∈ C.bondsMeeting i hi ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Ω i) :=
    Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hbc).imp (hΩ (C.centre_mem_bondCells_left hi b)) (hΩ (C.centre_mem_bondCells_right hi b)))
  exact .inr ⟨hW, hmeet, fun c₂ ↦ by rw [Label.AreSmallOld.complexAverages_cutPairConfig_of_subset_chainOuterRegion hi hcO, Scales.complexAverages_of_le _ hi]⟩

/-- **The averages of the glued configuration near the segment** (Core, `def:glued-pair`, `eq:third-constraint`), on the bonds of the layers of the label in the components in `Y₂`, for small couplings: either they are the data of the inner problem, or the blocks of the bond lie in `Y₂` outside `𝒲₂` and they are those of the second configuration. -/
theorem forSmall_eventually_gluedAverages_cases (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ (F : Data G C.toScales) (U₂ : Config N C.size), S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL F U₂ →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X),
      (∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂) i b.1 b.2 = (S.ℓ.chainInnerData S.ops S.ξ.treated F).toComplex i b.1 b.2) ∨
      (C.bondCells hi b ⊆ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) ∧ b ∈ C.bondsMeeting i hi ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).Ω i) ∧
        ∀ z, C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂) i b.1 b.2 = C.complexAverage i hi (S.config₂ z) b.1 b.2) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_gluedAverages_cases B
  refine (forSmall_constants B 0 hc₀).mono ?_
  intro K T f c' ϖ' a C n S ⟨hMc, _, hεc₀⟩ L F U₂ hU₂ y hy X hX hXY i hi b hb
  obtain h₁ | ⟨h₂, h₃, h₄⟩ := H S.toOperationSetting hMc hεc₀ S.hv.geometry (D := S.D) (S.h𝒟 S.D S.hD).1 (S.hcentre S.D S.hD).1 F U₂ hU₂ X hX hXY i hi b hb
  · exact .inl ((L.near y hy).mono fun z hz ↦ h₁ hz.1.secondConfig)
  · exact .inr ⟨h₂, h₃, fun z ↦ h₄ (S.config₂ z)⟩

/-- **The averages of the glued configuration are holomorphic along the family** (Core, `eq:third-constraint`, `prop:chain-membership`(iii)), on the bonds of the layers of the label in the components in `Y₂`, for small couplings: on a bond whose blocks lie outside `𝒲₂` they are those of the second configuration, and on the other bonds they are the data of the inner problem. -/
theorem forSmall_analyticAt_gluedAverages (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ (F : Data G C.toScales) (U₂ : Config N C.size), S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL F U₂ →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ (i : ℕ) (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X),
      AnalyticAt ℂ (fun z ↦ (C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := by
  refine ((forSmall_isAverageDefined_config₂ B).and (forSmall_eventually_gluedAverages_cases B)).mono ?_
  intro K T f c' ϖ' a C n S ⟨Hdef, Hcases⟩ L F U₂ hU₂ y hy X hX hXY i hi b hb
  obtain h₁ | ⟨hW, hmeet, e⟩ := Hcases L F U₂ hU₂ y hy X hX hXY i hi b hb
  · refine (analyticAt_const (v := ((S.ℓ.chainInnerData S.ops S.ξ.treated F).toComplex i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))).congr ?_
    filter_upwards [h₁] with z hz
    rw [hz]
  have hY : S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) ⊆ S.setting₂.Y := fun x hx ↦ by
    obtain ⟨h₁, h₂, h₃⟩ : x ∈ S.Y₂ ∧ x ∈ S.ℓ.chainOuterRegion S.ops S.ξ.treated ∧ x ∈ S.ℓ.linkSupport := ⟨(mem_inter.1 hx).1, mem_inter.1 (mem_inter.1 hx).2⟩
    exact mem_inter.2 ⟨mem_sdiff.2 ⟨h₁, mem_compl.1 h₂⟩, h₃⟩
  have key : AnalyticAt ℂ (fun z ↦ (C.complexAverage i hi (S.config₂ z) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) :=
    Scales.IsAverageDefined.analyticAt (U := S.config₂) (Hdef L y hy i hi b hmeet hW) fun d hd ↦ L.analyticAt_config₂ hy (bondsIn_mono (hW.trans hY) hd)
  refine key.congr (.of_forall fun z ↦ ?_)
  beta_reduce
  rw [e z]

/-- **The data of the label on `Y₂` are holomorphic along the family** (Core, `lem:label-data-complex`), on the bonds of the layers of the label in a component in `Y₂` in which the box at the pair is defined. -/
theorem OperationFamily.analyticAt_pairLabelData {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hXY : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂) {ϑ : ℝ}
    (hbox : (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n) ϑ) (hav : ∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.IsAverageDefined n S.ℓ.ord_le (S.v (y * Complex.I)).F.pairConfig b)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X)) :
    AnalyticAt ℂ (fun z ↦ (S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.Y₂ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := by
  have hXs : S.ℓ.IsSmallOld (S.op n).toOperationParams X := S.A.h𝒳 X hX
  have hcomp : S.A.IsComponentBounded hX S.Φ.nb.Kd S.Φ.nb.ε S.ς S.ς (fun j ↦ K.Cς * a.ε j) (S.v (y * Complex.I)).F.pairConfig ((S.v (y * Complex.I)).f X) := S.hv.component S.D S.hD y hy X (mem_componentsIn.2 ⟨hX, hXY⟩) hX
  have hf (z : ℂ) : (S.v z).f = (S.v Complex.I).f := (S.hv.fields z).1
  have hdef := hcomp.defined
  rw [hf] at hdef
  have hst : b ∈ (hXs.stageLocalSeq S.A.hL S.A.𝔫 0).layerBonds i hi := IsSmallOld.mem_layerBonds_stageLocalSeq_zero (hX := hXs) (hL := S.A.hL) (𝔫 := S.A.𝔫) (mem_inter.1 hb).1 (mem_inter.1 hb).2
  -- the pair is holomorphic along the family
  have hpair (d : Fin 4 × Site C.size) : AnalyticAt ℂ (fun z ↦ ((S.v z).F.pairConfig d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := by
    refine ((S.hv.analytic y hy).1 d.1 (d.2.cast S.Φ.D₀.size_eq_N0)).congr (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [(S.hv.pair z).1, Config.cast_apply_cast]
  have hVn (d : Fin 4 × Site (C.cellNum n)) (hd : d ∈ C.outerBonds n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X) (S.ℓ.treatedBox S.ops X)) : AnalyticAt ℂ (fun z ↦ (C.complexAverages (S.v z).F.pairConfig n d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := by
    have h₁ : AnalyticAt ℂ (fun z ↦ (C.complexAverage n S.ℓ.ord_le (S.v z).F.pairConfig d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) :=
      Scales.IsAverageDefined.analyticAt (U := fun z ↦ (S.v z).F.pairConfig) (hav d (mem_sdiff.1 hd).1) fun d' _ ↦ hpair d'
    refine h₁.congr (.of_forall fun z ↦ ?_)
    exact congrArg (fun W : Config N (C.cellNum n) ↦ (W d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)) (Scales.complexAverages_of_le (S := C.toScales) (S.v z).F.pairConfig (i := n) S.ℓ.ord_le).symm
  have key := (IsSmallOld.IsLabelDataDefined.analyticAt (hX := hXs) (hL := S.A.hL) (𝔫 := S.A.𝔫) (R := S.A.R X) (s := S.A.size) (z := S.A.centre.box X) (Z := S.A.centre.label X) (F := ((S.v Complex.I).f X).old.toComplex) (Vn := fun z : ℂ ↦ C.complexAverages (S.v z).F.pairConfig n)
    (B := fun _ ↦ ((S.v Complex.I).f X).box) (A := fun _ ↦ ((S.v Complex.I).f X).starForms S.ℓ X) (e₀ := (y : ℂ) * Complex.I) hbox hdef hVn (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const) (m := 0) (Nat.zero_le _)).1 i hi b hst
  refine key.congr (.of_forall fun z ↦ ?_)
  have hlab : (S.args z).labelData X = hXs.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v z).F.pairConfig n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n)) ((S.v z).f X).box ((S.v z).f X).old.toComplex)
      (((S.v z).f X).starForms S.ℓ X) 0 := dite_eq_left hX
  beta_reduce
  rw [S.pairLabelData_eq_labelData z hX hXY hi hb, hlab, hf z]

/-- **The constraint field of the third field is holomorphic along the family of an operation** (Core, `eq:third-constraint`, `prop:chain-membership`(iii)), for small couplings, at the bonds of the layers of the label which start in `Y₂`, if in the components in `Y₂` the box at the pair and the averages of the pair are defined. -/
theorem forSmall_analyticAt_thirdConstraint [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    (∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → (∃ ϑ : ℝ, (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v (y * Complex.I)).F.pairConfig n) ϑ) ∧
      ∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.IsAverageDefined n S.ℓ.ord_le (S.v (y * Complex.I)).F.pairConfig b) →
    ∀ (eW : ℕ) (hw : eW ≤ C.eM) (c : LBond (S.ℓ.toDomainSeq.reblock eW hw).toSeqDom), (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ S.Y₂ →
      AnalyticAt ℂ (fun z ↦ S.ℓ.thirdFieldRows hw S.ξ.treated (S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂) c) ((y : ℂ) * Complex.I) := by
  obtain ⟨c₀, hc₀, H⟩ := Label.exists_analyticAt_thirdFieldRows_of_moves G B.L
  obtain ⟨D₁, hD₁, Hnear⟩ := forSmall_isNearMoves B hc₀
  refine (Hnear.and (forSmall_analyticAt_gluedAverages B)).mono ?_
  intro K T f c' ϖ' a C n S ⟨Hnear, Hav⟩ L U₂ hU₂ y hy hbox eW hw c hc
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  obtain ⟨-, -, -, -, hY₂c, -, -⟩ := hg.outerStageDomains (D := S.D) (S.h𝒟 S.D S.hD).1
  refine H S.hCL (hw := hw) (𝒳 := S.ξ.treated) (E := ℂ) (V₀ := fun z ↦ S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.Y₂) (U₂ := fun z ↦ S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂) (e₀ := (y : ℂ) * Complex.I) (α := D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n)) c fun X hX hcX ↦ ?_
  have hXY : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := by
    refine CubeGrid.unionSites_mono (hY₂c X hX ⟨(C.pi S.n S.ℓ.ord_le).cubeOf ((C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock eW hw).lbondSite c)), mem_inter.2 ⟨?_, CubeGrid.mem_unionSites.1 hc⟩⟩)
    exact CubeGrid.mem_unionSites.1 (componentInterior_subset X (Scales.mem_bondsWithin.1 hcX).1)
  have hcℓ : (c.1.2.2, (S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ S.ℓ.toDomainSeq.layerBonds c.scale c.2.1 := (S.ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c
  have hcn : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hcℓ
  have hcI : C.bondCells c.2.1 (c.1.2.2, (S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) ⊆ S.ℓ.componentInterior X := C.bondCells_subset c.2.1 ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells c.2.1 S.ℓ.ord_le hcn)) (Scales.mem_bondsWithin.1 hcX).1 (Scales.mem_bondsWithin.1 hcX).2
  obtain ⟨⟨ϑ, hϑ⟩, hdef⟩ := hbox X hX hXY
  refine ⟨⟨S.A.centre.chain.labelData X, Hnear L U₂ hU₂ y hy X hX hXY c.scale c.2.1 (c.1.2.2, (S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) (mem_inter.2 ⟨hcℓ, hcX⟩)⟩, fun i hi b hb ↦ ?_⟩
  have hbI : b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X) := mem_inter.2 ⟨(mem_inter.1 hb).1, Scales.bondsWithin_mono hcI (mem_inter.1 hb).2⟩
  exact ⟨S.analyticAt_pairLabelData hy hX hXY hϑ hdef hi hbI, Hav L S.centre.oldField U₂ hU₂ y hy X hX hXY i hi b hbI⟩

end CoreLean.WilsonLoop

end
