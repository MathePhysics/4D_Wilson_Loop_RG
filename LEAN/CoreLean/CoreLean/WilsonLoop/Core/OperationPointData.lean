module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.OperationFieldAtTerm
public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.SecondClassSupport
public import CoreLean.WilsonLoop.Core.StepRelativeRate
public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground

/-!
# The data at a point of an operation

At a point of an operation (`StepFrame.IsOperationPoint`) the old data are regular, the tests of the boxes do not vanish at the new field, and the averages of the new background are the data of the last stage off the boxes.

## Main results

* `exists_complexAverages_rLabel_background`: the averages of the background of the new label are its data.
* `forSmall_dataThresholds`: the thresholds of the data are small for small couplings.
* `OperationSetting.isRegularData_chainOldData`, `OperationSetting.isBoxTested`: the regularity and the tests at a point.
* `forSmall_averages_operationBackground`: the averages of the new background in a treated component, off its box.

## References

* Core, `def:chain-members`, `lem:term-data`, `lem:box-tests`, `prop:box-background`, `prop:chain-real`, `lem:label-data-background`.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Cubes Label Label.TermPieceChain PairConcrete SequenceAverages SequenceIndex RetainedSmallField Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The averages of the background of the new label are its data** (Core, `def:chain-members`, the proof of `prop:chain-real`): there is `c > 0`, depending on `G`, `r`, and `L`, with the following property. Let the data `V''` be regular for the old sequence with the constant `α`, and let the field which is `V_n` at the boxes and `V''` elsewhere have plaquettes at most `α` in the treated components, with `α ≤ a^v_1` and `B₃α ≤ c`. Then the background of the new label at the data `𝖵^n` is the minimiser for them, and its averages are `𝖵^n` on the bonds of the layers of the new sequence in `W⁺ ∪ 𝒵`. -/
theorem exists_complexAverages_rLabel_background {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ (hL : 28 ≤ C.L) {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P) {K' : MinimiserConstants G 𝔟.r C.L}, 𝔟.IsOfMinimiser K' → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → n ≠ 0 →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ K'.a₁v → K'.B₃ * α ≤ c → ∀ {V : Data G C.toScales} {Vn : GField G (C.cellNum n)},
      IsRegularData 𝔟.hr (AreSmallOld.chainOldSeq hρ hL) ℓ.supportPlus (ℓ.chainOldData P ρ.treated 𝔟.hr V) α →
      (∀ X ∈ ρ.treated, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) α (ℓ.chainBoxData P ρ.treated (ℓ.chainOldData P ρ.treated 𝔟.hr V) Vn n)) →
      ℓ.EqOffTreatedBoxes P ρ.treated (ℓ.chainOldData P ρ.treated 𝔟.hr V) Vn →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (AreSmallOld.chainNewSeq hρ hL).layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.chainNewSupport ρ.treated) →
        C.complexAverages ((ℓ.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 (ρ.newData V Vn)).toConfig i b.1 b.2 = (ρ.newData (ℓ.chainOldData P ρ.treated 𝔟.hr V) Vn i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨c, hc, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔟} h𝔟r hL {ρ} hρ {K'} h𝔟 hK hn {α} hα hα₁ hαc {V Vn} hV hplaq hoff i hi b hb hbW ↦ ?_⟩
  subst h𝔟r
  obtain ⟨V', hV'⟩ : ∃ V' : Data G C.toScales, V' = ℓ.chainOldData P ρ.treated 𝔟.hr V := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : GField G C.size, U = (ℓ.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).backgroundField 𝔟.toCubeTestParams 𝔟.𝔱 (ρ.newData V Vn) := ⟨_, rfl⟩
  have hmem : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V' Vn := by
    rw [hU, hV']
    exact hρ.restrict_backgroundField_rLabel (𝔟 := 𝔟) (V := V) (Vn := Vn) hL hn
  rw [← hV'] at hV hplaq hoff ⊢
  rw [← hU]
  have HU : (AreSmallOld.chainNewSeq hρ hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K'.B₃ := (h𝔟.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hreg : IsRegularData 𝔟.hr (AreSmallOld.chainNewSeq hρ hL) (ℓ.chainNewSupport ρ.treated) (ρ.newData V' Vn) α := by
    rw [RChoice.newData_eq_chainBoxData hρ hoff]
    exact (AreSmallOld.isRegularData_chainBoxData hρ hL hV hplaq).mono (max_le le_rfl le_rfl)
  have hα₁' : α ≤ 𝔟.a₁v := by rwa [h𝔟.a₁v_eq]
  have hUreg : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U ∈ regularFields (AreSmallOld.chainNewSeq hρ hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG (K'.B₃ * α) := by
    rw [hmem, RChoice.chainNewMember, HU.measurableAxialMinimiser_eq]
    exact HU.axialMinimiser_mem_regularFields _ hα hα₁' hreg
  have hbW' : (C.cells i hi).centre b.2 ∈ ℓ.chainNewSupport ρ.treated ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.chainNewSupport ρ.treated := Scales.mem_bondsWithin.1 hbW
  have hcells : C.bondCells hi b ⊆ ℓ.chainNewSupport ρ.treated := HU.containsLayerBlocks i hi b hb hbW'.1 hbW'.2
  have hdata : fieldAverage C.toScales 𝔟.hr i hi ((SupportField.restrict (ℓ.chainNewSupport ρ.treated) U).extend U) b.1 b.2 = ρ.newData V' Vn i b.1 b.2 := by
    have h := (HU.isMinimal_measurableAxialMinimiser 𝔟.𝔱 (hreg.mono hα₁')).1.2 i hi b hb hbW'.1 hbW'.2
    rw [hmem]
    rwa [fieldAverage_apply_congr_of_bondCells C.toScales 𝔟.hr hi b (V' := (ρ.chainNewMember 𝔟 hL hρ V' Vn).extend U) fun μ x hx hx' ↦ ?_] at h
    have hb₁ : (μ, x) ∈ bondsIn (ℓ.chainNewSupport ρ.treated) := mem_bondsIn.2 ⟨hcells hx, hcells hx'⟩
    exact (SupportField.extend_of_mem _ _ hb₁).trans (SupportField.extend_of_mem _ _ hb₁).symm
  rw [Scales.complexAverages_of_le _ hi, ← hdata, ← havg hCL (AreSmallOld.chainNewSeq hρ hL) HU.two_mul_L_le 𝔟.hG (mul_nonneg K'.B₃_nonneg hα) hαc hUreg rfl U hi b
    (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1) hcells]

/-- **The same numbers of the minimiser** have the same bounds, and the constants of the boxes at one of them are those at the other. -/
theorem MinimiserConstants.IsSame.bounds {r r' : ℝ} {L L' : ℕ} {K' : MinimiserConstants G r' L'} {K : MinimiserConstants G r L} (h : K'.IsSame K) : K'.B₃ = K.B₃ ∧ K'.R₂ * K'.M₁ = K.R₂ * K.M₁ := by
  cases h
  exact ⟨rfl, rfl⟩

theorem MinimiserConstants.IsSame.isBoxGeneralConstants {r r' : ℝ} {L L' : ℕ} {K' : MinimiserConstants G r' L'} {K : MinimiserConstants G r L} (h : K'.IsSame K) {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) : K'.IsBoxGeneralConstants hr' hG eMc c₉ B₈ c₁₀ C₁₄ := by
  cases h
  exact hb

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The thresholds of the data are small** (Core, `def:admissible`, `lem:cascade-factor`): for small couplings `R_jε_j` and the thresholds `δ̄_j` of the cascade are at most `τ`. -/
theorem forSmall_dataThresholds (T : ThresholdData) {L : ℕ} (hL : 0 < L) {τ : ℝ} (hτ : 0 < τ) :
    ForSmall T fun a C ↦ C.L = L → ∀ j ≤ C.k, (C.R j : ℝ) * a.ε j ≤ τ ∧ T.admissibleConstants.cascadeThreshold C.L a.ĝ j ≤ τ := by
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hA₀ : 0 < T.A₀ := T.A₀_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |T.admissibleConstants.cascadeCoeff L * T.A₀| + 1 := ⟨_, rfl⟩
  have hA₁ : 0 < A := by rw [hA]; positivity
  obtain ⟨γ₅, hγ₅, hγ₁, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_radius_le (T.r + T.p₀) (div_pos hτ (mul_pos hL₀ hA₀))).and (eventually_radius_le (T.p₀ + T.admissibleConstants.cascadeExponent L) (div_pos hτ hA₁))))
  refine ⟨γ₅, hγ₅, hγ₁, fun γ hγ hγ5 {s C} hs hCL j hj ↦ ?_⟩
  have hx : 0 < s.ĝ j := hs.ĝ_pos j hj
  obtain ⟨h₁, h₂, h₃⟩ := H (s.ĝ j) hx ((hs.ĝ_le j hj).trans hγ5)
  have hR : (C.R j : ℝ) ≤ C.L * logInv (s.ĝ j) ^ T.r := hs.R_le hj h₁
  have hε : s.ε j = T.A₀ * s.ĝ j * logInv (s.ĝ j) ^ T.p₀ := hs.ε_eq j hj
  have hℓ : 0 < logInv (s.ĝ j) := one_pos.trans_le h₁
  have hg₁ : s.ĝ j < 1 := ((hs.ĝ_le j hj).trans hγ5).trans_lt hγ₁
  rw [← eq_exp_logInv hx] at h₂ h₃
  rw [hCL] at hR ⊢
  constructor
  · calc (C.R j : ℝ) * s.ε j ≤ L * logInv (s.ĝ j) ^ T.r * s.ε j := mul_le_mul_of_nonneg_right hR (by rw [hε]; exact mul_nonneg (mul_nonneg hA₀.le hx.le) (Real.rpow_nonneg hℓ.le _))
      _ = L * T.A₀ * (s.ĝ j * logInv (s.ĝ j) ^ (T.r + T.p₀)) := by rw [hε, Real.rpow_add hℓ]; ring
      _ ≤ τ := (le_div_iff₀' (mul_pos hL₀ hA₀)).1 h₂
  · have hlog : Real.log (s.ĝ j ^ (-2 : ℤ)) = logInv (s.ĝ j) := by
      rw [logInv, inv_pow, ← zpow_natCast, ← zpow_neg]
      rfl
    have h₀ : 0 ≤ s.ĝ j * logInv (s.ĝ j) ^ (T.p₀ + T.admissibleConstants.cascadeExponent L) := mul_nonneg hx.le (Real.rpow_nonneg hℓ.le _)
    calc T.admissibleConstants.cascadeThreshold L s.ĝ j = T.admissibleConstants.cascadeCoeff L * T.A₀ * (s.ĝ j * logInv (s.ĝ j) ^ (T.p₀ + T.admissibleConstants.cascadeExponent L)) := by
          rw [AdmissibleConstants.cascadeThreshold_eq_couplingThreshold (a := T.admissibleConstants) hx hg₁, couplingThreshold, hlog, mul_assoc]
          rfl
      _ ≤ A * (s.ĝ j * logInv (s.ĝ j) ^ (T.p₀ + T.admissibleConstants.cascadeExponent L)) := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith only [hA])) h₀
      _ ≤ τ := (le_div_iff₀' hA₁).1 h₃

namespace OperationSetting

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) {x : S.t.1.Field} {V : GField G (C.cellNum n)}

include S in
/-- **The old data at a point of the operation are regular** (Core, `lem:term-data`): the data of the label are so, and the indicators of the last stage do not vanish. -/
theorem isRegularData_chainOldData (hδ : ∀ j ≤ n, S.Φ.δd j ≤ 2 * S.aStar) (h : S.Φ.IsOperationPoint S.A.hL S.op S.μs S.t S.A.R S.ξ x V) :
    IsRegularData S.Φ.c.hr (S.A.h𝒳.chainOldSeq S.A.hL) S.t.1.label.supportPlus (S.t.1.label.chainOldData (S.op n).toOperationParams S.ξ.treated S.Φ.c.hr (S.t.1.data x)) (2 * S.aStar) := by
  have ha : (S.op n).aStar = S.aStar := S.hop.aStar_eq n
  have hn : 1 ≤ n := S.one_le.trans S.lt.le
  have hdat : IsRegularData S.Φ.c.hr S.t.1.label.toDomainSeq S.t.1.label.supportPlus (S.t.1.data x) (2 * S.aStar) := S.ht.regularLayers.dataRegular hn hδ x h.mem_history h.testFunction_ne_zero
  refine (Label.AreSmallOld.isRegularData_chainOldData S.A.h𝒳 S.A.hL (𝔫 := S.Φ.c.stageNumbers S.Φ.s.g) (W := S.t.1.label.supportPlus) subset_rfl (a := 2 * S.aStar) (a' := 2 * S.aStar) hdat fun X hX ↦ ?_).mono (max_le le_rfl le_rfl)
  have hN : (S.op n).oldOrder n + (S.op n).depth = n := by
    have h₁ : 1 ≤ (S.op n).oldOrder n := S.one_le
    simp only [OperationParams.oldOrder] at h₁ ⊢
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (S.op n).depth = m + 1 := ⟨(S.op n).depth - 1, by have h₁ : 1 ≤ (S.op n).depth := (S.op n).one_le_depth; omega⟩
  have hlt : (S.op n).oldOrder n + m < n := by omega
  have hp : (S.A.h𝒳 X hX).operationProduct S.A.hL (S.Φ.c.stageNumbers S.Φ.s.g) ((S.A.h𝒳 X hX).stageTestFactor S.A.hL (S.Φ.c.stageNumbers S.Φ.s.g)) (S.A.R X) S.μs.smallness (S.t.1.data x) (S.t.1.outerVariables x) ≠ 0 := CoreTerm.operationProduct_ne_zero_of_operationFactor_ne_zero (S.A.h𝒳 X hX) (h.stageTest_ne_zero X hX)
  rw [hm, ← ha]
  exact Label.IsSmallOld.isRegularData_stageData_succ_of_stageFactor_ne_zero (Label.IsSmallOld.stageFactor_ne_zero_of_operationProduct_ne_zero hp hlt)

include S in
/-- **The new field is the old one off the box of a component** (Core, `def:r-operation`). -/
theorem apply_eq_toBlock (h : S.Φ.IsOperationPoint S.A.hL S.op S.μs S.t S.A.R S.ξ x V) {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ S.t.1.label.regionBonds X) (hbox : b ∉ S.t.1.label.treatedBoxBonds (S.op n) X) : V b.1 b.2 = S.t.1.toBlock x b.1 b.2 := by
  refine h.eq_toBlock b fun X' hX' hb' ↦ hbox ?_
  have he : X' = X := Label.eq_of_mem_regionBonds (S.ξ.treated_subset hX') (S.ξ.treated_subset hX) (Label.IsSmallOld.treatedBoxBonds_subset_regionBonds (S.A.h𝒳 X' hX') hb') hb
  exact he ▸ hb'

include S in
/-- The field of the last stage is the block field, as the data of the term are averages. -/
theorem stageData_eq_toBlock (X : Finset (C.pi n S.t.1.label.ord_le).Idx) (x : S.t.1.Field) :
    S.t.1.label.stageData (S.op n).toOperationParams X S.Φ.c.hr (S.t.1.data x) (S.op n).depth n = S.t.1.toBlock x :=
  (congrFun ((S.averaged.hasAveragedData x).stageData_eq (S.op n).toOperationParams X (S.op n).depth) n).trans (S.averaged.data_self x)

include S in
/-- **The tests of the box do not vanish at the new field** (Core, `lem:box-tests`, the hypotheses of `prop:box-background`). -/
theorem isBoxTested (h : S.Φ.IsOperationPoint S.A.hL S.op S.μs S.t S.A.R S.ξ x V) {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) : S.t.1.label.IsBoxTested (S.op n) X (S.Φ.c.stageNumbers S.Φ.s.g) V := by
  have hbox : S.t.1.label.boxTestFactorAt (S.op n) X (S.Φ.c.stageNumbers S.Φ.s.g) (S.t.1.toBlock x) ≠ 0 := by
    rw [← S.stageData_eq_toBlock X x]
    exact CoreTerm.boxTestFactorAt_ne_zero_of_operationTestFactor_ne_zero (h.stageTest_ne_zero X hX)
  exact Label.RChoice.TreatsSmallOld.isBoxTested (ρ := S.ξ) S.A.h𝒳 hX (V₁ := S.t.1.toBlock x) (V₂ := S.t.1.toBlock x)
    (fun b hb hb' ↦ (S.apply_eq_toBlock h hX (Scales.bondsWithin_subset_bondsMeeting _ hb) hb').symm) hbox (fun b hb ↦ (h.eq_toBlock b hb).symm) (h.boxTest_ne_zero X hX)

end OperationSetting

/-- **The averages of the new background are the data of the label off the boxes** (Core, `def:chain-members`, the proof of `lem:label-data-background`): at a point of the operation the average `M^n(U_n)` is the datum `V^{(N)}` of the last stage on the bonds of `T^{(n)}` in a treated component with no end in its box. The data of the new label are regular there, since the tests of the stages and the cut-offs of the boxes do not vanish, and the background is the minimiser for these data. -/
theorem forSmall_averages_operationBackground [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ m₀ : ℕ, ∀ K : OperationConstants G B, m₀ ≤ K.eMc → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (x : S.t.1.Field) (V : GField G (C.cellNum n)), S.Φ.IsOperationPoint S.A.hL S.op S.μs S.t S.A.R S.ξ x V →
        ∀ X ∈ S.ξ.treated, ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X),
          C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2 = (S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr (S.t.1.data x) (S.op n).depth n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  obtain ⟨cv, hcv, havg⟩ := exists_complexAverages_rLabel_background (G := G) B.hr B.L
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂ + 1, fun K hm ↦ ?_⟩
  -- the constants of the boxes
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ ≤ B.L ^ B.Kₘ.R₂ := (Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le hL)).le
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ hm
  have hMc' : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := B.Kₘ.R₂_mul_M₁_le_pow ((Nat.le_succ _).trans hm)
  obtain ⟨c₁₀, C₁₄, hgen⟩ : ∃ c₁₀ C₁₄ : ℝ, B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ c₁₀ C₁₄ := box_general (G := G) B.hr B.hG B.Kₘ B.hKₘ K.eMc hMc' K.hfree
  obtain ⟨d, c₁₄, C₂₄, hd, hdc, -, -, -⟩ : ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧ B.Kₘ.IsBoxPairConstants B.hr B.hG B.Kd K.eMc K.c₉ K.B₈ c₁₀' c₁₄ C₂₄ := B.moved.exists_boxPairProperty hL B.hKₘ hMc K.hfree hgen
  have hB₃ : 0 < B.Kₘ.B₃ := B.Kₘ.B₃_pos
  have hB₈ : 0 ≤ K.B₈ := zero_le_one.trans K.hfree.one_le
  refine ⟨min (B.Kₘ.a₁v / 2) (cv / (2 * B.Kₘ.B₃)), lt_min (half_pos B.Kₘ.a₁v_pos) (div_pos hcv (by positivity)), fun aₛ haₛ haₛ' T f c ϖ hf hc hϖ h₁ h₂ h₃ ↦ ?_⟩
  have ha₁ : 2 * aₛ ≤ B.Kₘ.a₁v := by linarith only [haₛ'.trans (min_le_left _ _)]
  have ha₂ : B.Kₘ.B₃ * (2 * aₛ) ≤ cv := by
    have h : 2 * B.Kₘ.B₃ * aₛ ≤ cv := (le_div_iff₀' (by positivity : 0 < 2 * B.Kₘ.B₃)).1 (haₛ'.trans (min_le_right _ _))
    linarith only [h]
  -- the smallness of the couplings
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = M ^ 16 + M ^ 5 + (5 * K.B₈ * M ^ 6 + 8 * K.M₀) + 4 * (B.L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq₁ : 0 < M ^ 16 := by positivity
  have hq₂ : 0 < M ^ 5 := by positivity
  have hq₃ : 0 ≤ 5 * K.B₈ * M ^ 6 + 8 * K.M₀ := add_nonneg (by positivity) (mul_nonneg (by norm_num) K.hM₀)
  have hq₄ : 0 ≤ 4 * (B.L : ℝ) ^ 2 := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hq₁, hq₂, hq₃, hq₄]
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = min d (2 * aₛ) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm' ▸ lt_min hd (by linarith only [haₛ])
  have hmd : m ≤ c₁₀ := (hm' ▸ min_le_left _ _ : m ≤ d).trans hdc
  have hma : m ≤ 2 * aₛ := hm' ▸ min_le_right _ _
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {y e : ℝ} (hy : y ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * y ≤ m :=
    (mul_le_mul_of_nonneg_left hy he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and (forSmall_dataThresholds T hL₀ hτ)).mono fun a C hnum n S hSa x V h X hX b hb ↦ ?_
  obtain ⟨⟨hpos, hsm, -, -, hR⟩, hthr⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hn₀ : n ≠ 0 := Nat.ne_zero_of_lt S.lt
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  obtain ⟨e₃, e₂⟩ : S.Φ.c.minimiser.B₃ = B.Kₘ.B₃ ∧ S.Φ.c.minimiser.R₂ * S.Φ.c.minimiser.M₁ = B.Kₘ.R₂ * B.Kₘ.M₁ := S.hmin.isSame.bounds
  have e₁ : C.L * S.Φ.c.minimiser.R₂ * S.Φ.c.minimiser.M₁ = B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ∧ S.Φ.c.minimiser.a₁v = B.Kₘ.a₁v := S.hmin.isSame.numbers
  have hκ₀ : 0 < S.Φ.c.κs := S.hκs.1
  have hκ₁ : S.Φ.c.κs ≤ 1 / 4 := S.hκs.2
  have hεn : 0 < a.ε n := (hpos n hn).2.2.1
  have hε : a.ε n ≤ m / Q := (hsm n hn).2.1
  -- the data of the label are regular with the constant `2a_⋆`
  have hδ : ∀ j ≤ n, S.Φ.δd j ≤ 2 * S.aStar := fun j hj ↦ by
    have hj' : j ≤ C.k := hj.trans hn
    have h₄ : max (a.ε j) (T.admissibleConstants.cascadeThreshold C.L a.ĝ j) ≤ m / Q := max_le (hsm j hj').2.1 (hthr S.hCL j hj').2
    have h₅ : 0 ≤ max (a.ε j) (T.admissibleConstants.cascadeThreshold C.L a.ĝ j) := (hpos j hj').2.2.1.le.trans (le_max_left _ _)
    refine (S.hδd j hj').trans ?_
    change 2 * (C.L : ℝ) ^ 2 * (1 + S.Φ.c.κs) * max (a.ε j) (T.admissibleConstants.cascadeThreshold C.L a.ĝ j) ≤ 2 * S.aStar
    rw [S.hCL, hSa]
    rw [S.hCL] at h₄ h₅
    have h₆ : 2 * (B.L : ℝ) ^ 2 * (1 + S.Φ.c.κs) ≤ 4 * (B.L : ℝ) ^ 2 := by
      have h₇ : 2 * (B.L : ℝ) ^ 2 * (1 + S.Φ.c.κs) ≤ 2 * (B.L : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith only [hκ₁] : 1 + S.Φ.c.κs ≤ 2) (by positivity : 0 ≤ 2 * (B.L : ℝ) ^ 2)
      linarith only [h₇]
    exact (mul_le_mul_of_nonneg_right h₆ h₅).trans ((hle h₄ hq₄ (by linarith only [hQ, hq₁, hq₂, hq₃])).trans hma)
  have hold : IsRegularData S.Φ.c.hr (S.A.h𝒳.chainOldSeq S.A.hL) S.t.1.label.supportPlus (S.t.1.label.chainOldData (S.op n).toOperationParams S.ξ.treated S.Φ.c.hr (S.t.1.data x)) (2 * aₛ) := by
    rw [← hSa]
    exact S.isRegularData_chainOldData hδ h
  -- the new field is the old one off the boxes, and its plaquettes in the components are small
  have hoff : S.t.1.label.EqOffTreatedBoxes (S.op n).toOperationParams S.ξ.treated (S.t.1.label.chainOldData (S.op n).toOperationParams S.ξ.treated S.Φ.c.hr (S.t.1.data x)) V := fun b' hb' hbox ↦
    (h.eq_toBlock b' fun Y hY hbY ↦ hbox (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hY) hbY)).trans (S.averaged.chainOldData_eq S.A.h𝒳 x hb').symm
  have hplaq : ∀ Y ∈ S.ξ.treated, C.PlaqSmallOn n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites Y) (2 * aₛ)
      (S.t.1.label.chainBoxData (S.op n).toOperationParams S.ξ.treated (S.t.1.label.chainOldData (S.op n).toOperationParams S.ξ.treated S.Φ.c.hr (S.t.1.data x)) V n) := fun Y hY ↦ by
    have ht : S.t.1.label.IsBoxTested (S.op n) Y (S.Φ.c.stageNumbers S.Φ.s.g) V := S.isBoxTested h hY
    have hεe : (S.Φ.c.stageNumbers S.Φ.s.g).ε n = ENNReal.ofReal (a.ε n) := S.hε n hn
    have ht₂ : (S.Φ.c.stageNumbers S.Φ.s.g).cubeTest.testProduct n S.t.1.label.ord_le (S.Φ.c.stageNumbers S.Φ.s.g).κs (ENNReal.ofReal (a.ε n))
        ((C.pi n S.t.1.label.ord_le).unionSites Y ∩ (C.r n S.t.1.label.ord_le).unionSites (enlargeIter 4 ((C.r n S.t.1.label.ord_le).inner (S.t.1.label.Ω n)))) V ≠ 0 := by
      rw [← hεe]
      exact ht.testProduct_ne_zero
    have hp : C.PlaqSmallOn n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites Y) ((5 * K.B₈ * (C.M : ℝ) ^ 6 + 4 * (1 + S.Φ.c.κs) * (S.op n).M₀) * a.ε n) V := Label.IsSmallOld.plaqSmallOn_of_boxDensityCutoff_ne_zero (S.A.h𝒳 Y hY) (κ := S.Φ.c) (g := S.Φ.s.g) (by rw [e₂, S.hmin.eMc_eq, S.hCL]; exact hMc') (by rw [S.hmin.eMc_eq]; exact S.heMc)
      (by rw [S.hmin.eMc_eq]; exact S.hmin.isSame.isBoxGeneralConstants hgen) hκ₀ hκ₁ ((by norm_num : 7 ≤ 8).trans (hR n hn)) hεn hεe
      (by rw [hCM]; exact (hle hε hq₁.le (by linarith only [hQ, hq₂, hq₃, hq₄])).trans hmd)
      (by rw [hCM, mul_assoc]; exact (hle (hthr S.hCL n hn).1 hq₂.le (by linarith only [hQ, hq₁, hq₃, hq₄])).trans hmd)
      ht.boxTestFactorAt_ne_zero ht₂ (h.boxCutoff_ne_zero Y hY)
    refine (Scales.plaqSmallOn_congr fun b' hb' ↦ ?_).1 (hp.mono ?_)
    · obtain ⟨h₄, h₅⟩ := mem_bondsIn.1 hb'
      have hbY : b' ∈ C.bondsMeeting n S.t.1.label.ord_le (S.t.1.label.treatedRegion S.ξ.treated) := Scales.mem_bondsMeeting.2 (.inl (unionSites_subset_treatedRegion hY (CubeGrid.mem_pointsIn.1 h₄)))
      by_cases hbox : b' ∈ C.bondsMeeting n S.t.1.label.ord_le (S.t.1.label.treatedBoxRegion (S.op n).toOperationParams S.ξ.treated)
      · exact (Label.chainBoxData_self_of_mem hbox).symm
      · exact (hoff b' hbY hbox).trans (Label.chainBoxData_of_notMem S.t.1.label.ord_le hbox).symm
    · have h₆ : (S.op n).M₀ ≤ K.M₀ := (S.hop.M₀_eq n).trans_le S.hM₀.2
      have h₇ : 4 * (1 + S.Φ.c.κs) * (S.op n).M₀ ≤ 8 * K.M₀ := by
        have h₈ : (1 + S.Φ.c.κs) * (S.op n).M₀ ≤ 2 * K.M₀ := mul_le_mul (by linarith only [hκ₁] : 1 + S.Φ.c.κs ≤ 2) h₆ (S.hM₀.1.trans_eq (S.hop.M₀_eq n).symm) zero_le_two
        linarith only [h₈]
      have h₉ : 5 * K.B₈ * (C.M : ℝ) ^ 6 + 4 * (1 + S.Φ.c.κs) * (S.op n).M₀ ≤ 5 * K.B₈ * M ^ 6 + 8 * K.M₀ := by rw [hCM]; linarith only [h₇]
      exact (mul_le_mul_of_nonneg_right h₉ hεn.le).trans ((hle hε hq₃ (by linarith only [hQ, hq₁, hq₂, hq₄])).trans hma)
  -- the averages of the minimiser for the new data
  have hbX : b ∈ C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) := (Scales.mem_outerBonds.1 hb).1
  have hbox : b ∉ S.t.1.label.treatedBoxBonds (S.op n) X := (Scales.mem_outerBonds.1 hb).2
  have hMb : C.L * S.Φ.c.minimiser.R₂ * S.Φ.c.minimiser.M₁ ≤ C.L ^ S.Φ.c.eMc := by
    rw [e₁.1, S.hmin.eMc_eq, S.hCL]
    exact hMc
  have key : C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2 = (S.ξ.newData (S.t.1.label.chainOldData (S.op n).toOperationParams S.ξ.treated S.Φ.c.hr (S.t.1.data x)) V n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := havg S.hCL (𝔟 := S.Φ.c.boundaryParams) S.hmin.isSame.r_eq S.A.hL (ρ := S.ξ) S.A.h𝒳 (K' := S.Φ.c.minimiser)
    ⟨rfl, hMb⟩ (S.hmin.isMinimalOrbit B.hKₘ) hn₀ (α := 2 * aₛ) (by linarith only [haₛ]) (by rw [e₁.2]; exact ha₁) (by rw [e₃]; exact ha₂) (V := S.t.1.data x) (Vn := V) hold hplaq hoff n S.t.1.label.ord_le b
    (Label.AreSmallOld.mem_layerBonds_chainNewSeq S.A.h𝒳 S.A.hL hX hbX) (Scales.bondsWithin_mono ((unionSites_subset_treatedRegion hX).trans subset_union_right) hbX)
  refine key.trans (congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) ?_)
  rw [RChoice.newData_self_of_mem_bondsWithin hX hbX, S.apply_eq_toBlock h hX (Scales.bondsWithin_subset_bondsMeeting _ hbX) hbox]
  have hst : S.t.1.label.stageData (S.op n).toOperationParams X S.Φ.c.hr (S.t.1.data x) (S.op n).depth n = S.t.1.toBlock x := S.stageData_eq_toBlock X x
  rw [S.h𝔫]
  exact (congrFun (congrFun hst b.1) b.2).symm

end CoreLean.WilsonLoop

end
