module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.BareDensity
public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.BoxDensityBound
public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.HistoryRegularRelic
public import CoreLean.WilsonLoop.Core.ROperationNewTerm

/-!
# The support of the density of a component of the second class

Where the density of a component `X` of the second class does not vanish, the plaquette test of a cube of `𝗌_n` in `X^{∼-6}` is not passed with the factor one, and the plaquettes of `V_n` in `X` are at most `(5B₈M⁶ + 4(1 + κ_s)M₀)ε_n` (Core,
`BALABAN_CORE.tex`, the proof of `lem:second-class-factor`, step (2), "The field `V_n` in `X`").

* `Label.IsSmallOld.plaqSmallOn_of_boxDensityCutoff_ne_zero`: the plaquettes of a field at which the tests and the cut-offs of the box do not vanish.
* `ROperationData.toBlock_basePoint_eq_of_notMem_first`: the old field and the new one in a component of the second class off its box.
* `ROperationData.plaqSmallOn_of_bareDensity_ne_zero`: the bound on the support of the density.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The plaquettes of a field in the support of the cut-offs of the box** (Core, the proof of `lem:second-class-factor`, step (2)): the cut-offs are read in the gauge of the tree of the box, and neither the tests nor the plaquettes depend on
the gauge. -/
theorem Label.IsSmallOld.plaqSmallOn_of_boxDensityCutoff_ne_zero {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {P : ROperationParams} (hX : ℓ.IsSmallOld P.toOperationParams X) {κ : DensityConstants C G} {g : ℕ → ℝ}
    (hMc : κ.minimiser.R₂ * κ.minimiser.M₁ ≤ C.L ^ κ.eMc) (hM₂ : κ.eMc ≤ C.eM₂) {c₉ B₈ c₁₀ C₁₄ : ℝ} (hb : κ.minimiser.IsBoxGeneralConstants κ.hr κ.hG κ.eMc c₉ B₈ c₁₀ C₁₄)
    (hκ : 0 < (κ.stageNumbers g).κs) (hκ' : (κ.stageNumbers g).κs ≤ 1 / 4) (hR : 7 ≤ C.R n) {εn : ℝ} (hεn : 0 < εn) (hε : (κ.stageNumbers g).ε n = ENNReal.ofReal εn) (h₁ : (C.M : ℝ) ^ 16 * εn ≤ c₁₀) (h₂ : (C.M : ℝ) ^ 5 * C.R n * εn ≤ c₁₀)
    {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)} (hbox : ℓ.boxTestFactorAt P X (κ.stageNumbers g) V ≠ 0)
    (htest : (κ.stageNumbers g).cubeTest.testProduct n ℓ.ord_le (κ.stageNumbers g).κs (ENNReal.ofReal εn) ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites (enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0)
    (hcut : ℓ.boxDensityCutoff P X (κ.stageNumbers g) R s V ≠ 0) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ((5 * B₈ * (C.M : ℝ) ^ 6 + 4 * (1 + (κ.stageNumbers g).κs) * P.M₀) * εn) V := by
  obtain ⟨V', hV'⟩ : ∃ V', V' = ℓ.boxGauge P X R V • V := ⟨_, rfl⟩
  have hsupp : (κ.stageNumbers g).cubeTest.IsBoxWeightSupport (κ.stageNumbers g).𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) (κ.stageNumbers g).κs (P.M₀ * εn) V' := by
    rw [Label.boxDensityCutoff, ← hV'] at hcut
    have h3 : ℓ.IsBoxWeightDefined P X (κ.stageNumbers g) R s V' := Set.mem_of_indicator_ne_zero hcut
    rw [Label.boxWeightCutoffOn_of_isBoxWeightDefined h3, Label.boxWeightCutoff, hε, ENNReal.toReal_ofReal hεn.le] at hcut
    exact ⟨h3, hcut⟩
  have hbox' : ℓ.boxTestFactorAt P X (κ.stageNumbers g) V' ≠ 0 := by
    rwa [Label.boxTestFactorAt_congr_of_notMem hX (V' := V) fun b _ hb ↦ ?_]
    rw [hV']
    refine GaugeTransform.smul_apply_of_mem_trivialOff (Label.boxGauge_mem_trivialOff V) V (fun h ↦ hb ?_) fun h ↦ hb ?_
    · exact Scales.mem_bondsMeeting.2 (Or.inl (mem_pointsIn.1 h))
    · exact Scales.mem_bondsMeeting.2 (Or.inr (mem_pointsIn.1 h))
  rw [Label.boxTestFactorAt, hε, ENNReal.toReal_ofReal hεn.le] at hbox'
  have htest' : (κ.stageNumbers g).cubeTest.testProduct n ℓ.ord_le (κ.stageNumbers g).κs (ENNReal.ofReal εn) ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites (enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V' ≠ 0 := by
    rw [hV']
    exact (CubeTestParams.testProduct_gauge _ n ℓ.ord_le _ _ _ V _).trans_ne htest
  have hback := (box_background κ.hr κ.hG κ.minimiser κ.eMc hMc hb C rfl κ.heMc hM₂ (κ.stageNumbers g).𝔱 n ℓ _ X hX (κ.stageNumbers g).κs hκ hκ' hR εn hεn h₁ h₂ V' hbox' htest').2
  obtain ⟨x₀, ℓv, hℓ, hpts⟩ := hX.isFreeDataRegion.exists_pointsIn_eq_box
  have hdef : (κ.stageNumbers g).cubeTest.HasBoxBackground _ n _ _ _ _ (.ofSignedPerm R) V' := hback.hasBoxBackground hℓ hpts R.perm fun μ ↦ decide (R.sign μ = 1)
  have hsmall : C.PlaqSmallOn n _ _ _ ((κ.stageNumbers g).cubeTest.boxBackground _ n _ _ _ _ (.ofSignedPerm R) V') := hback.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)
  rw [← CubeTestParams.boxBackground_eq_of_hasBoxBackground hsupp.1.hasBoxBackground hdef] at hsmall
  have h4 := hsupp.plaqSmallOn hκ (mul_pos P.M₀_pos hεn) hsmall
  rw [hV', Scales.plaqSmallOn_smul_iff] at h4
  exact h4.mono (by ring_nf; rfl)

namespace DensityTerm.ComponentForm.ROperationData

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P} {hL : 28 ≤ C.L} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {c : DensityConstants C G} {ρ : t.label.RChoice} {w : f.RWeights P ρ}
  {F : f.RSpace P hL ρ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C (RPending f P ρ)} {Q : Set (f.RSpace P hL ρ)} {hQ : MeasurableSet Q}

omit [NeZero N] in
/-- **The old field in a component of the second class off its box** is the new one. -/
theorem toBlock_basePoint_eq_of_notMem_first (hρ : ρ.TreatsSmallOld P.toOperationParams) {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.treated) (hX1 : X ∉ ρ.first) (y : f.RSpace P hL ρ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ t.label.regionBonds X) (hbox : b ∉ t.label.treatedBoxBonds P X) : t.toBlock (D.basePoint y) b.1 b.2 = D.rBlock y b.1 b.2 := by
  have huniq : ∀ X' ∈ ρ.treated, b ∈ t.label.regionBonds X' → X' = X := fun X' hX' h ↦ Label.eq_of_mem_regionBonds (ρ.treated_subset hX') (ρ.treated_subset hX) h hb
  refine D.toBlock_fibrePoint_join_eq y _ (fun X' hX' h ↦ hbox ?_) fun X' hX' h ↦ ?_
  · rwa [← huniq X' hX' ((hρ X' hX').treatedBoxBonds_subset_regionBonds h)]
  · exact absurd (huniq X' (ρ.first_subset hX') (Label.mem_offBoxBonds.1 (Label.slabBonds_subset_offBoxBonds h)).1) fun h' ↦ hX1 (h' ▸ hX')

/-- **The field in a component of the second class where its density does not vanish** (Core, the proof of `lem:second-class-factor`, step (2)). -/
theorem plaqSmallOn_of_bareDensity_ne_zero (hρ : ρ.TreatsSmallOld P.toOperationParams) (hn : n ≠ 0) (hav : t.HasAveragedData c.hr) {Sp : DensitySpaces N C} {g : ℕ → ℝ} {s : ℝ} (hw : D.IsOperationWeights hL r (c.stageNumbers g) s w)
    (hMc : c.minimiser.R₂ * c.minimiser.M₁ ≤ C.L ^ c.eMc) (hM₂ : c.eMc ≤ C.eM₂) {c₉ B₈ c₁₀ C₁₄ : ℝ} (hb : c.minimiser.IsBoxGeneralConstants c.hr c.hG c.eMc c₉ B₈ c₁₀ C₁₄)
    (hκ : 0 < (c.stageNumbers g).κs) (hκ' : (c.stageNumbers g).κs ≤ 1 / 4) (hR : 7 ≤ C.R n) {εn : ℝ} (hεn : 0 < εn) (hε : (c.stageNumbers g).ε n = ENNReal.ofReal εn) (h₁ : (C.M : ℝ) ^ 16 * εn ≤ c₁₀) (h₂ : (C.M : ℝ) ^ 5 * C.R n * εn ≤ c₁₀)
    (X : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.largeComponents) (hX : X.1 ∈ ρ.treated) (hX1 : X.1 ∉ ρ.first) (y : f.RSpace P hL ρ)
    (h : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).bareDensity c Sp (D.rNewForm hL r c w F hF 𝒜 Q hQ) X y (y.2 X) ≠ 0) :
    t.label.componentTest X.1 (c.stageNumbers g).toHistoryTests (D.rBlock y) < 1 ∧
      C.PlaqSmallOn n t.label.ord_le ((C.pi n t.label.ord_le).unionSites X.1) ((5 * B₈ * (C.M : ℝ) ^ 6 + 4 * (1 + (c.stageNumbers g).κs) * P.M₀) * εn) (D.rBlock y) := by
  have hso := hρ X.1 hX
  have hrep : (D.rNewForm hL r c w F hF 𝒜 Q hQ).replace X y (y.2 X) = y := (D.rNewForm hL r c w F hF 𝒜 Q hQ).replace_self X y
  unfold CoreTerm.bareDensity at h
  rw [hrep] at h
  obtain ⟨hχ, h3⟩ := ite_ne_left_iff.1 h
  have h4 : (w.weight X (D.rBlock y) (y.2 X) : ℝ≥0∞) ≠ 0 := left_ne_zero_of_mul fun h0 ↦ h3 h0.symm
  have h5 : (w.weight X (D.rBlock y) (y.2 X) : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (ENNReal.coe_ne_zero.1 h4)
  rw [hw.second y X hX] at h5
  have h6 := right_ne_zero_of_mul h5
  have hop := right_ne_zero_of_mul h6
  have hcut := right_ne_zero_of_mul (left_ne_zero_of_mul h6)
  have hcomp := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h6))
  refine ⟨lt_of_le_of_ne (t.label.componentTest_mem_Icc X.1 _ _).2 fun h7 ↦ hcomp (by rw [h7, sub_self]), ?_⟩
  -- the test of the box
  have hbox := CoreTerm.boxTestFactorAt_ne_zero_of_operationTestFactor_ne_zero hop
  have hstage : t.label.stageData P.toOperationParams X.1 (c.stageNumbers g).cubeTest.hr (t.data (D.basePoint y)) P.depth n = t.toBlock (D.basePoint y) :=
    (congrFun ((hav.hasAveragedData (D.basePoint y)).stageData_eq P.toOperationParams X.1 P.depth) n).trans (hav.data_self _)
  rw [hstage, Label.boxTestFactorAt_congr_of_notMem hso fun b hb hb' ↦ toBlock_basePoint_eq_of_notMem_first hρ hX hX1 y (Scales.bondsWithin_subset_bondsMeeting _ hb) hb'] at hbox
  -- the tests of the cubes near the complement of the old region
  have htest : (c.stageNumbers g).cubeTest.testProduct n t.label.ord_le (c.stageNumbers g).κs (ENNReal.ofReal εn)
      ((C.pi n t.label.ord_le).unionSites X.1 ∩ (C.r n t.label.ord_le).unionSites (enlargeIter 4 ((C.r n t.label.ord_le).inner (t.label.Ω n)))) (D.rBlock y) ≠ 0 := by
    rw [← hε, ← HistoryTests.regionTest_of_ne_zero (c.stageNumbers g).toHistoryTests hn]
    refine (c.stageNumbers g).toHistoryTests.regionTest_ne_zero_of_inner_subset (inner_mono fun x hx ↦ mem_inter.2 ⟨hρ.inter_enlargeIter_Ω_subset_densityTestRegion (C.lt_L_mul_R_of_le_L hL n) hX hx, ?_⟩) (fun _ _ _ _ ↦ rfl) hχ
    exact Label.mem_testNbhd.2 ⟨x, (mem_inter.1 hx).1, by rw [dinf_self]; omega⟩
  exact hso.plaqSmallOn_of_boxDensityCutoff_ne_zero hMc hM₂ hb hκ hκ' hR hεn hε h₁ h₂ hbox htest hcut

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop

end
