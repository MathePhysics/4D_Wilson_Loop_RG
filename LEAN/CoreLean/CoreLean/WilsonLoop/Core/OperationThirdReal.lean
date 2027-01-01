module

public import CoreLean.WilsonLoop.Core.OperationLabelReal
public import CoreLean.WilsonLoop.Core.OperationThirdFamily
public import CoreLean.WilsonLoop.Core.PairFamilyReal
public import CoreLean.WilsonLoop.Core.PairSourceReal
public import CoreLean.WilsonLoop.Core.ThirdConstraintReal

/-!
# The third field of an operation is real at the real members of the family

Core, `prop:membership-operation`, its third field, with `prop:chain-membership`(iii) and `prop:parameter-field`(i): at the real members near zero, and for real parameters, the field `𝐇₁` has values in `𝔤`.

## Main statements

* `OperationFamily.SecondLink.eventually_config₂_mem_carrier`: the second configuration is real.
* `forSmall_eventually_gluedAverages_mem_carrier`: the averages of the glued configuration are real.
* `forSmall_eventually_thirdField_mem_lie`: **the third field is real**.

## References

* Core, `prop:membership-operation`, `prop:chain-membership`(iii), `prop:parameter-field`(i), `eq:third-constraint`, `eq:cut-source`.
-/

@[expose] public section

open Filter Finset Metric

open scoped Matrix.Norms.L2Operator Topology CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkFamilies WalkBridge Label Label.TermPieceChain SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The second configuration is real at the real members near zero** (Core, `prop:second-configuration`), on the bonds of its support in `Y₂`. -/
theorem OperationFamily.SecondLink.eventually_config₂_mem_carrier {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) :
    ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn S.setting₂.Y, S.config₂ x b.1 b.2 ∈ G.carrier := by
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := Complex.continuous_ofReal.tendsto' 0 _ (by rw [Complex.ofReal_zero, zero_mul])
  filter_upwards [hof.eventually (L.near 0 ⟨by norm_num, by norm_num⟩), L.real] with x hx hr b hb
  obtain ⟨h₁, h₂⟩ : b.2 ∈ S.setting₂.Y ∧ b.2 + unit _ b.1 ∈ S.setting₂.Y := mem_bondsIn.1 hb
  obtain ⟨h₃, h₄, -⟩ : (L.J x).config b.1 b.2 ∈ G.carrier ∧ L.y₂ x b.1 b.2 ∈ G.lie ∧ L.𝔄 x b.1 b.2 ∈ G.lie := hr.1 b (bondsIn_mono S.setting₂.Y_subset_X hb)
  have e : S.config₂ x b.1 b.2 = L.k₂ x b.2 * (expU ((Complex.I * (C.spacing 0 : ℂ)) • L.y₂ x b.1 b.2) * (L.J x).config b.1 b.2) * (L.k₂ x (b.2 + unit _ b.1))⁻¹ := hx.1.secondConfig.eq_gauge b hb
  rw [e, mul_smul, Complex.coe_smul]
  exact G.carrier.mul_mem (G.carrier.mul_mem (hr.2 b.2 h₁) (G.carrier.mul_mem (GaugeGroup.expU_I_smul_mem (G.smul_mem_lie h₄ (C.spacing 0))) h₃)) (G.carrier.inv_mem (hr.2 _ h₂))

/-- **The averages of the glued configuration are real at the real members near zero** (Core, `eq:third-constraint`, `prop:chain-membership`(iii)), on the bonds of the layers of the label in the components in `Y₂`, for small couplings: on the segment they are `e^{iB}V` with `B` in `𝔤ᶜ` and the data `V` of the centre, so the same holds near the segment, and at the real members they are unitary. -/
theorem forSmall_eventually_gluedAverages_mem_carrier [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ →
    ∀ᶠ x : ℝ in 𝓝 0, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ i (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X),
      C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ x) U₂) i b.1 b.2 ∈ G.carrier := by
  classical
  obtain ⟨D₁, -, Hnear⟩ : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ i (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X), S.ℓ.IsNearMoves (C.bondCells hi b) (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) (S.A.centre.chain.labelData X) (1 / 4) (D K * (a.ε n + S.Φ.ρ.ρ₀ n)) := forSmall_isNearMoves B (c₀ := 1 / 4) (by norm_num)
  refine (((Hnear.and (forSmall_eventually_gluedAverages_cases B)).and (forSmall_eventually_isAverageDefined_config₂ B)).and (forSmall_analyticAt_gluedAverages B)).mono ?_
  intro K T f c' ϖ' a C n S ⟨⟨⟨Hnear, Hcases⟩, Hdef⟩, Han⟩ L U₂ hU₂
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : G.LieInput := S.A.𝔫.cubeTest.hG
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := Complex.continuous_ofReal.tendsto' 0 _ (by rw [Complex.ofReal_zero, zero_mul])
  have hY : S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) ⊆ S.setting₂.Y := fun x hx ↦ by
    obtain ⟨h₁, h₂, h₃⟩ : x ∈ S.Y₂ ∧ x ∈ S.ℓ.chainOuterRegion S.ops S.ξ.treated ∧ x ∈ S.ℓ.linkSupport := ⟨(mem_inter.1 hx).1, mem_inter.1 (mem_inter.1 hx).2⟩
    exact mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨h₁, mem_compl.1 h₂⟩, h₃⟩
  refine (eventually_all_finset S.ξ.treated).2 fun X hX ↦ eventually_imp_distrib_left.2 fun hXY ↦ ?_
  have hi' : ∀ᶠ x : ℝ in 𝓝 0, ∀ i ∈ Set.Iic C.k, ∀ hi : i ≤ C.k, ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X),
      C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ x) U₂) i b.1 b.2 ∈ G.carrier := by
    refine (eventually_all_finite (Set.finite_Iic C.k)).2 fun i hi₀ ↦ ?_
    have hi : i ≤ C.k := hi₀
    have key : ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X), C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ x) U₂) i b.1 b.2 ∈ G.carrier := by
      refine (eventually_all_finset _).2 fun b hb ↦ ?_
      obtain h₁ | ⟨hW, hmeet, e⟩ := Hcases L S.centre.oldField U₂ hU₂ 0 h0 X hX hXY i hi b hb
      · filter_upwards [hof.eventually h₁] with x hx
        rw [hx]
        exact GField.isGField_toConfig _ b.1 b.2
      -- the average is `e^{iB}V` with `B` in `𝔤ᶜ` near the point
      obtain ⟨V, hV⟩ : ∃ V : (Matrix (Fin N) (Fin N) ℂ)ˣ, V = (S.A.centre.chain.labelData X).toComplex i b.1 b.2 := ⟨_, rfl⟩
      have hVG : V ∈ G.carrier := hV ▸ GField.isGField_toConfig _ b.1 b.2
      obtain ⟨M, hM⟩ : ∃ M : ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ z, M z = C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂) i b.1 b.2 := ⟨_, fun _ ↦ rfl⟩
      have hseg (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ∃ A ∈ G.lieC, ‖A‖ ≤ 1 / 4 ∧ M (t * Complex.I) = expU (Complex.I • A) * V := by
        have hmem : b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells hi b) := mem_inter.2 ⟨(mem_inter.1 hb).1, Scales.mem_bondsWithin.2 ⟨C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b⟩⟩
        obtain ⟨A, hA, hAn, hAe⟩ := (Hnear L U₂ hU₂ t ht X hX hXY i hi b hb).averages_move i hi b hmem
        exact ⟨A, hA, hAn, by rw [hM, hAe, hV]⟩
      have hMA : AnalyticAt ℂ (fun z ↦ (M z : Matrix (Fin N) (Fin N) ℂ)) (((0 : ℝ) : ℂ) * Complex.I) := by
        simp only [hM]
        exact Han L S.centre.oldField U₂ hU₂ 0 h0 X hX hXY i hi b hb
      have hQA : AnalyticAt ℂ (fun z ↦ (M z : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (((0 : ℝ) : ℂ) * Complex.I) := hMA.fun_mul analyticAt_const
      have hexp (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (h : M (t * Complex.I) = expU (Complex.I • A) * V) : (M (t * Complex.I) : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (Complex.I • A) := by
        rw [h, ← Units.val_mul, mul_inv_cancel_right, expU_val]
      have hQ₀ : ‖(M (((0 : ℝ) : ℂ) * Complex.I) : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
        obtain ⟨A, -, hAn, hAe⟩ := hseg 0 h0
        have h₂ : ‖((expU (Complex.I • A) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * ‖A‖ := CoreLean.norm_expU_I_smul_sub_one_le_two_mul (hAn.trans (by norm_num))
        rw [hexp A 0 hAe, ← expU_val]
        linarith only [h₂, hAn]
      have hlogA : AnalyticAt ℂ (fun z ↦ (-Complex.I) • LogM ((M z : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) (((0 : ℝ) : ℂ) * Complex.I) :=
        (AnalyticAt.comp_of_eq (g := (LogM : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)) (f := fun z ↦ (M z : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (x := ((0 : ℝ) : ℂ) * Complex.I) (analyticOnNhd_LogM _ hQ₀) hQA rfl).fun_const_smul (c := -Complex.I)
      have hlog : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), (-Complex.I) • LogM ((M z : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) ∈ G.lieC := by
        refine eventually_mem_lieC hG h0 hlogA fun t ht ↦ ?_
        obtain ⟨A, hA, hAn, hAe⟩ := hseg t ht
        have h₂ : ‖Complex.I • A‖ < Real.log 2 := by
          rw [norm_smul, Complex.norm_I, one_mul]
          linarith only [hAn, Real.log_two_gt_d9]
        rw [hexp A t hAe, LogM_exp h₂, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
        exact hA
      have hQn : ∀ᶠ z in 𝓝 (((0 : ℝ) : ℂ) * Complex.I), ‖(M z : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := (hQA.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const hQ₀
      filter_upwards [hof.eventually hlog, hof.eventually hQn, hof.eventually (Hdef L 0 h0), L.eventually_config₂_mem_carrier] with x hx₁ hx₂ hx₃ hx₄
      have hsup : M x ∈ G.carrier ⊔ G.complexified := by
        have h₂ : M x = expU (Complex.I • ((-Complex.I) • LogM ((M x : Matrix (Fin N) (Fin N) ℂ) * ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))) * V := by
          refine Units.ext ?_
          rw [Units.val_mul, expU_val, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, exp_LogM hx₂, Units.inv_mul_cancel_right]
        rw [h₂]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (GaugeGroup.expU_I_smul_mem_complexified hx₁)) (Subgroup.mem_sup_left hVG)
      have huni : ((C.complexAverage i hi (S.config₂ x) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Scales.IsAverageDefined.mem_unitaryGroup (hx₃ i hi b hmeet hW) fun d hd ↦ G.unitary _ (hx₄ d (bondsIn_mono (hW.trans hY) hd))
      rw [← hM]
      refine GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup hsup ?_
      rw [hM, e x]
      exact huni
    exact key.mono fun x hx _ b hb ↦ hx b hb
  exact hi'.mono fun x hx i hi b hb ↦ hx i hi hi b hb

/-- **The third field is real at the real members near zero and at real parameters** (Core, `prop:membership-operation`, its third field; `prop:chain-membership`(iii), `prop:parameter-field`(i)): there is `r_s > 0`, depending on `G` and `L` only, with the following property for small couplings. Let the glued pair at zero be the transform by `𝗄₂` of a configuration which is `e^{ia₀A}` with `a_h‖A‖ ≤ r_s` near the surface of `𝒲₂`, and let the boxes of the components in `Y₂` be real at the real members near zero.
Then for the real `x` near zero, every frame of the glued pair at `x` with the transformation `𝗄₂(x)`, and real parameters for which the field is defined with small data, the field `𝐇₁` has values in `𝔤`. -/
theorem forSmall_eventually_thirdField_mem_lie [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ rs > (0 : ℝ), ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ K.AreWalkNumbers 0 → ∀ L : S.SecondLink,
      (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
      (∃ tΛ : ℝ, S.ℓ.IsSecondBoxes (S.op n) S.ξ.treated S.D.Y₂ ((1 + K.ν.βd) / 2) tΛ S.centre.base.toConfig L.h₀ L.v₀ L.A₀) →
      (∃ Cb : ℝ, S.toOperationSetting.IsArgumentFamily Cb S.𝒟 S.Yp (S.v Complex.I).f S.p S.Pz S.Fz) →
      (∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∃ ϑ : ℝ, (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v 0).F.pairConfig n) ϑ) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ X, ∀ hX : X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ →
        (∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.IsAverageDefined n S.ℓ.ord_le (S.v x).F.pairConfig b ∧ C.complexAverages (S.v x).F.pairConfig n b.1 b.2 ∈ G.carrier) ∧
        ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL i hi, S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v x).F.pairConfig n) i b.1 b.2 ∈ G.carrier) →
      let U₂ : Config N C.size := (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig
      let V₀ : ℂ → ComplexData N C.toScales := fun z ↦ S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.Y₂
      let k : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ := fun z ↦ S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ L.v₀ (L.k₂ z)
      let U : ℂ → Config N C.size := fun z ↦ S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂
      let J : ℂ → Form1 N C.size := fun z ↦ S.ℓ.cutPairEntry S.ops S.ξ.treated S.A.𝔫.cubeTest.hG (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) (S.config₂ z) U₂ (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.config₂ z))
      ∀ W₀ : Config N C.size, U 0 = W₀.gauge (k 0) →
      (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), W₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) →
      ∀ᶠ x : ℝ in 𝓝 0, ∀ F : PairFrame N C.size, F.gauge = k x → F.pairConfig = U x → (∀ μ y, F.pairEntry (C.spacing 0 : ℂ) μ y = J x μ y) → (∀ μ y, F.config μ y ∈ G.complexified) →
        ∀ s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ, (∀ j i, (s j i).im = 0) →
        (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (Cubes.shrink 1 S.D.Y₂) →
        (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F 1
          (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))) (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ x) F.pairConfig) →
        ∀ μ y, S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ (pieceParameters S.D s).s₁ S.A.E.label (V₀ x) F μ y ∈ G.lie := by
  classical
  obtain ⟨rs, hrs, Hsrc⟩ : ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = B.L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc → ∀ {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, (∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) → ∀ {W₀ : Config N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, k x ∈ G.carrier) → (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2), W₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) → ∀ {U : ℂ → Config N C.size} {J : ℂ → Form1 N C.size} {z₀ : ℂ}, U z₀ = W₀.gauge k → (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)), ContinuousAt (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) → ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, ∀ μ : Fin 4, ∀ᶠ z in 𝓝 z₀, (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)), U z b.1 b.2 ∈ G.carrier) → J z μ x ∈ G.lie → piProj 𝔟.hG (h𝒳.smoothPairSource 𝔟 hL (U z) (J z) μ x) ∈ G.lie := Label.AreSmallOld.exists_eventually_smoothPairSource_mem_lie G (L := B.L) ((by norm_num : 3 ≤ 28).trans B.hL)
  obtain ⟨c₀, hc₀, Hrows⟩ : ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = B.L → ∀ {n : ℕ} {ℓ : Label C n} {eW : ℕ} {hw : eW ≤ C.eM} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {V₀ : ℂ → ComplexData N C.toScales} {U₂ : ℂ → Config N C.size} {e₀ : ℂ} {α : ℝ}, α ≤ c → ∀ c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom, (∀ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) → (∃ V : Data G C.toScales, ℓ.IsNearMoves (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')) (V₀ e₀) (U₂ e₀) V c α) ∧ ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')), AnalyticAt ℂ (fun e ↦ (V₀ e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ ∧ AnalyticAt ℂ (fun e ↦ (C.complexAverages (U₂ e) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀) → ∀ᶠ e in 𝓝 e₀, (∀ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) → ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')), V₀ e i b.1 b.2 ∈ G.carrier ∧ C.complexAverages (U₂ e) i b.1 b.2 ∈ G.carrier) → ℓ.thirdFieldRows hw 𝒳 (V₀ e) (U₂ e) c' ∈ G.lie := Label.exists_eventually_thirdFieldRows_mem_lie G B.L
  obtain ⟨D₁, hD₁, Hnear⟩ : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ → ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ i (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X), S.ℓ.IsNearMoves (C.bondCells hi b) (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) (S.A.centre.chain.labelData X) c₀ (D K * (a.ε n + S.Φ.ρ.ρ₀ n)) := forSmall_isNearMoves B hc₀
  obtain ⟨Cu, -, Hi⟩ : ∃ Cu : ℝ, 0 ≤ Cu ∧ ForSmallOperations B fun {_ _ _ _ _ _ _ n} S ↦ (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) → S.A.h𝒳.IsInnerRegular S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField (Cu * S.aStar) ∧ S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig := forSmall_innerConfig B
  refine ⟨rs, hrs, (((((Hnear.and (forSmall_sizes B (δ := fun K ↦ c₀ / (2 * D₁ K)) fun K ↦ div_pos hc₀ (mul_pos two_pos (hD₁ K)))).and Hi).and (forSmall_analyticAt_gluedAverages B)).and (forSmall_eventually_gluedAverages_mem_carrier B)).and ((forSmall_eventually_pairLabelData_mem_carrier B).and (OperationFamily.forSmall_constants B 0 one_pos))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨⟨⟨Hnear, _, hεn, hρn⟩, Hi⟩, Han⟩, HavR⟩, HlabR, hM, _, _⟩ hW L hreg ⟨tΛ, hbx⟩ ⟨Cb, hA⟩ hbox hreal U₂ V₀ k U J W₀ hU₀ hS
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero : (((0 : ℝ) : ℂ) * Complex.I) = 0 := by rw [Complex.ofReal_zero, zero_mul]
  have hof : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := Complex.continuous_ofReal.tendsto' 0 _ (by rw [Complex.ofReal_zero, zero_mul])
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have heMc : S.A.𝔫.toBoundaryParams.eMc = K.eMc := huse.eMc_eq
  have he₁ : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have hG : G.LieInput := S.A.𝔫.cubeTest.hG
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hY : ∀ X ∈ S.ξ.treated, (X ∩ S.D.Y₂).Nonempty → X ⊆ S.D.Y₂ := (S.hv.geometry.outerStageDomains (D := S.D) hpst).2.2.2.2.1
  have hAB : S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂ ⊆ Cubes.shrink 1 S.D.Y₂ := Label.labelFieldCentre_subset_shrink hY
  have hU₂ : S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ := (Hi hreg).2
  have hU₂G : ∀ μ y, U₂ μ y ∈ G.carrier := fun μ y ↦ GField.isGField_toConfig _ μ y
  have hWY : S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) = S.setting₂.Y := by
    change _ = (S.Y₂ \ S.ℓ.chainNbhd S.ops S.ξ.treated 2) ∩ S.ℓ.linkSupport
    ext z
    simp only [Label.chainOuterRegion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, _root_.and_assoc]
  have hα : D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) ≤ c₀ := by
    have h₁ : D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) ≤ D₁ K * (c₀ / (2 * D₁ K) + c₀ / (2 * D₁ K)) := mul_le_mul_of_nonneg_left (add_le_add hεn (hρn n le_rfl).1.2) (hD₁ K).le
    have h₂ : D₁ K * (c₀ / (2 * D₁ K) + c₀ / (2 * D₁ K)) = c₀ := by
      have h₃ : D₁ K ≠ 0 := (hD₁ K).ne'
      field_simp
      ring
    exact h₁.trans h₂.le
  -- the walks
  have hroom : (24 + 2 * (S.A.E.label.RW + 1)) * C.L ^ S.A.E.eW * C.L ≤ C.L ^ C.eM := by
    have hwb : K.Wc.walkBlock * B.L ≤ B.L ^ K.eMc := K.Wc.walkBlock_mul_le hW.blockSize
    refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos S.A.𝔫.toBoundaryParams.eMc_le_eM)
    rw [hsup.label.RW_eq, hsup.eW_eq, heMc, S.hCL]
    refine le_trans (Nat.mul_le_mul_right _ ?_) hwb
    rw [LocalisationWalkConstants.walkBlock]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (le_max_left _ _))
    calc 24 + 2 * (200 * B.L + 1) ≤ (20 + 2 * (200 * B.L)) * 2 := by omega
      _ ≤ (20 + 2 * (200 * B.L)) * B.L := Nat.mul_le_mul_left _ ((by norm_num : 2 ≤ 28).trans B.hL)
  -- the pairs are continuous at zero where they are read
  have hUA : ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.linkSupport ∪ S.ℓ.chainNbhd S.ops S.ξ.treated 2)), AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (((0 : ℝ) : ℂ) * Complex.I) := fun b hb ↦
    Label.AreSmallOld.analyticAt_cutPairConfig (c₂ := S.config₂) (U₂ := U₂) (fun d hd ↦ L.analyticAt_config₂ h0 (by rw [← hWY]; exact hd)) hb
  -- the pair and the transformation at the real members
  have hkR : ∀ᶠ x : ℝ in 𝓝 0, ∀ y, k x y ∈ G.carrier := L.real.mono fun x hx y ↦ by
    change (if y ∈ S.setting₂.Y then L.k₂ x y * (S.ℓ.secondFrameGauge (S.op n) S.ξ.treated S.D.Y₂ L.v₀ y)⁻¹ else 1) ∈ G.carrier
    split_ifs with hy
    · exact G.carrier.mul_mem (hx.2 y hy) (G.carrier.inv_mem (secondFrameGauge_mem hbx.gauge_mem y))
    · exact G.carrier.one_mem
  have hk₀ : ∀ y ∈ S.Y₂, k 0 y ∈ G.carrier := fun y _ ↦ by
    have h₁ : k ((0 : ℝ) : ℂ) y ∈ G.carrier := hkR.self_of_nhds y
    rwa [Complex.ofReal_zero] at h₁
  have hcR : ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), S.config₂ x b.1 b.2 ∈ G.carrier := L.eventually_config₂_mem_carrier.mono fun x hx b hb ↦ hx b (by rw [← hWY]; exact hb)
  -- the source at the real members
  have hsrc : ∀ᶠ x : ℝ in 𝓝 0, ∀ y ∈ S.Y₂, ∀ μ : Fin 4, (∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.linkSupport ∪ S.ℓ.chainNbhd S.ops S.ξ.treated 2)), U x b.1 b.2 ∈ G.carrier) → J x μ y ∈ G.lie →
      piProj S.A.𝔫.toBoundaryParams.hG (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U x) (J x) μ y) ∈ G.lie :=
    (eventually_all_finset S.Y₂).2 fun y hy ↦ eventually_all.2 fun μ ↦ hof.eventually (Hsrc S.hCL (h𝒳 := S.A.h𝒳) (𝔟 := S.A.𝔫.toBoundaryParams) (hL := S.A.hL) he₁ (Y₂ := S.D.Y₂) hY (W₀ := W₀) (k := k 0) hk₀ hS (U := U) (J := J) (z₀ := ((0 : ℝ) : ℂ) * Complex.I) (by rw [hzero]; exact hU₀) (fun b hb ↦ (hUA b hb).continuousAt) y hy μ)
  -- the constraint field at the real members
  have hrow : ∀ᶠ x : ℝ in 𝓝 0, ∀ c : LBond (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ S.Y₂ → S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ x) (U x) c ∈ G.lie := by
    refine eventually_all.2 fun c ↦ eventually_imp_distrib_left.2 fun hc ↦ ?_
    have hcℓ : (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ S.ℓ.toDomainSeq.layerBonds c.scale c.2.1 := (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).mem_layerBonds_lbondSite c
    have hcn : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hcℓ
    have hXY {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hcX : (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ C.bondsWithin c.scale c.2.1 (S.ℓ.componentInterior X)) : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := by
      refine CubeGrid.unionSites_mono (hY X hX ⟨(C.pi S.n S.ℓ.ord_le).cubeOf ((C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c)), mem_inter.2 ⟨?_, CubeGrid.mem_unionSites.1 hc⟩⟩)
      exact CubeGrid.mem_unionSites.1 (componentInterior_subset X (Scales.mem_bondsWithin.1 hcX).1)
    have hbI {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hcX : (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ C.bondsWithin c.scale c.2.1 (S.ℓ.componentInterior X)) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
        (hb : b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells c.2.1 (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c))) : b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X) := by
      have hcI : C.bondCells c.2.1 (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ⊆ S.ℓ.componentInterior X := C.bondCells_subset c.2.1 ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells c.2.1 S.ℓ.ord_le hcn)) (Scales.mem_bondsWithin.1 hcX).1 (Scales.mem_bondsWithin.1 hcX).2
      exact mem_inter.2 ⟨(mem_inter.1 hb).1, Scales.bondsWithin_mono hcI (mem_inter.1 hb).2⟩
    have h₁ : ∀ᶠ x : ℝ in 𝓝 0, (∀ X ∈ S.ξ.treated, (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) ∈ C.bondsWithin c.scale c.2.1 (S.ℓ.componentInterior X) →
        ∀ i hi, ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells c.2.1 (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c)), V₀ x i b.1 b.2 ∈ G.carrier ∧ C.complexAverages (U x) i b.1 b.2 ∈ G.carrier) →
        S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ x) (U x) c ∈ G.lie := hof.eventually (Hrows S.hCL (ℓ := S.ℓ) (hw := S.A.E.eW_le_eM) (𝒳 := S.ξ.treated) (V₀ := V₀) (U₂ := U) (e₀ := ((0 : ℝ) : ℂ) * Complex.I) (α := D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n)) hα c fun X hX hcX ↦
      ⟨⟨S.A.centre.chain.labelData X, Hnear L U₂ hU₂ 0 h0 X hX (hXY hX hcX) c.scale c.2.1 (c.1.2.2, (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite c) (mem_inter.2 ⟨hcℓ, hcX⟩)⟩, fun i hi b hb ↦ ?_⟩)
    · filter_upwards [h₁, HlabR L hbox hreal, HavR L U₂ hU₂] with x hx₁ hx₂ hx₃
      exact hx₁ fun X hX hcX i hi b hb ↦ ⟨hx₂ X hX (hXY hX hcX) i hi b (hbI hcX hb), hx₃ X hX (hXY hX hcX) i hi b (hbI hcX hb)⟩
    · obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, (S.A.h𝒳 X hX).BoxPairProperty S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v 0).F.pairConfig n) ϑ := hbox X hX (hXY hX hcX)
      have hdef : ∀ b ∈ C.bondsWithin n S.ℓ.ord_le ((C.pi S.n S.ℓ.ord_le).unionSites X), C.IsAverageDefined n S.ℓ.ord_le (S.v 0).F.pairConfig b := fun b hb ↦ by
        have h₂ : C.IsAverageDefined n S.ℓ.ord_le (S.v ((0 : ℝ) : ℂ)).F.pairConfig b := ((hreal.self_of_nhds X hX (hXY hX hcX)).1 b hb).1
        rwa [Complex.ofReal_zero] at h₂
      exact ⟨S.analyticAt_pairLabelData h0 hX (hXY hX hcX) (ϑ := ϑ) (by rw [hzero]; exact hϑ) (by rw [hzero]; exact hdef) hi (hbI hcX hb), Han L S.centre.oldField U₂ hU₂ 0 h0 X hX (hXY hX hcX) i hi b (hbI hcX hb)⟩
  filter_upwards [hkR, hcR, hsrc, hrow] with x hkx hcx hsx hrx F hFg hFc hFe hFm s hs hdef hsm μ y
  have hJF : F.pairEntry (C.spacing 0 : ℂ) = J x := funext fun μ ↦ funext fun y ↦ hFe μ y
  have hUx : ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.linkSupport ∪ S.ℓ.chainNbhd S.ops S.ξ.treated 2)), U x b.1 b.2 ∈ G.carrier := fun b hb ↦ Label.AreSmallOld.cutPairConfig_mem_carrier (c₂ := S.config₂ x) (U₂ := U₂) hcx hU₂G hb
  have hJx : ∀ b ∈ innerBondsIn S.Y₂, siteNbhd {b.2} 1 ⊆ S.ℓ.linkSupport ∪ S.ℓ.chainNbhd S.ops S.ξ.treated 2 → J x b.1 b.2 ∈ G.lie := fun b hb hbT ↦ Label.AreSmallOld.cutPairEntry_mem_lie hG (c₂ := S.config₂ x) (U₂ := U₂) hcx hU₂G hb hbT
  have hsub : (C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁) ⊆ S.Y₂ :=
    CubeGrid.unionSites_mono (hdef.parameters.fieldCubes_subset.trans (union_subset (hAB.trans (Cubes.shrink_subset 1 S.D.Y₂)) (Cubes.shrink_subset 1 S.D.Y₂)))
  have hsx' : ∀ μ, ∀ y ∈ S.Y₂, siteNbhd {y} 1 ⊆ S.ℓ.linkSupport ∪ S.ℓ.chainNbhd S.ops S.ξ.treated 2 → piProj hG (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U x) (J x) μ y) ∈ G.lie := fun μ y hy hyT ↦ by
    by_cases hb : (μ, y) ∈ innerBondsIn S.Y₂
    · exact hsx y hy μ hUx (hJx (μ, y) hb hyT)
    · have hyW : y ∉ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.ops.oldOrder n)) := fun h ↦ hb (by
        have h₁ : siteNbhd {y} (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.ops.oldOrder n) ⊆ S.Y₂ := S.A.h𝒳.siteNbhd_subset_unionSites S.A.𝔫.toBoundaryParams S.A.hL hY (mem_inter.2 ⟨hy, h⟩)
        have hρ : 1 ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.ops.oldOrder n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
        exact innerBondsIn_mono ((siteNbhd_mono subset_rfl hρ).trans h₁) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self y) μ))
      have e : S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL (U x) (J x) μ y = 0 := Label.AreSmallOld.pairSource_apply_eq_zero (h𝒳 := S.A.h𝒳) (𝔟 := S.A.𝔫.toBoundaryParams) (hL := S.A.hL) (U := U x) (J := J x) isChainCut_chainCutoff he₁ hyW μ
      rw [e, RelativeAverage.piProj_self hG (G.lie_subset_lieC G.zero_mem_lie)]
      exact G.zero_mem_lie
  refine DomainSeq.paramCubeSourceField_mem_lie_of_walkCubes (D := S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM) (E := S.A.E.label) (A₀ := S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (B := Cubes.shrink 1 S.D.Y₂) (s := (pieceParameters S.D s).s₁) (F := F)
    (𝔧 := S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))) (𝔟 := S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated (V₀ x) F.pairConfig) (T := S.ℓ.linkSupport ∪ S.ℓ.chainNbhd S.ops S.ξ.treated 2)
    (fun q hq r hr y hy ↦ (Label.AreSmallOld.siteNbhd_subset_linkSupport_of_mem_enl S.A.E hsup.label_domain hroom hq hr hy).trans subset_union_left)
    hsup.label.isReal hA.pairFunction.label hdef hFm (fun y ↦ ?_) (fun i _ ↦ ?_) hsm (fun y _ ↦ ?_) (fun b hb ↦ ?_) (fun b hb hbT ↦ ?_) (fun μ y hy hyT ↦ ?_) (fun c hc ↦ ?_) μ y
  · rw [hFg]
    exact GaugeGroup.complexified_le_lieCStabilizer hG (G.carrier_le_complexified (hkx y))
  · by_cases hi : i ∈ Cubes.shrink 1 S.D.Y₂
    · rw [show (pieceParameters S.D s).s₁ i = s 0 i from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact hs 0 i
    · rw [show (pieceParameters S.D s).s₁ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi]
      exact Complex.zero_im
  · rw [hFg]
    exact hkx y
  · rw [← F.gauge_inv_pairConfig b.1 b.2, hFc, hFg]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hkx _)) (hUx b (bondsIn_mono (inter_subset_inter_right hsub) hb))) (G.carrier.inv_mem (G.carrier.inv_mem (hkx _)))
  · rw [hJF]
    exact (hJx b (innerBondsIn_mono hsub hb) hbT).1
  · rw [hFc, hJF]
    exact hsx' μ y (hsub hy) hyT
  · rw [hFc]
    exact (hrx c (hsub hc)).1

end CoreLean.WilsonLoop

end
