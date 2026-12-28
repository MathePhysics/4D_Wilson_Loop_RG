module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSame
public import CoreLean.WilsonLoop.Core.StepExponentLink
public import CoreLean.WilsonLoop.Core.StepOldBackground
public import CoreLean.WilsonLoop.Core.SupportStepData
public import CoreLean.WilsonLoop.Core.LocalisedComparison

@[expose] public section

/-! # The two backgrounds of a step in the axial gauge

Core, the proof of `lem:step-term` and the remark before `prop:boundary-potentials`. The background `U_{n+1}` of a step and the background `U_n(A)` of the
old label at the field `V_n(A)` are both in the axial gauge of the old label, and their averages agree on the bonds of the layers of the old label outside
`Ω_{n+1}`. So the gauge transformation between `U_n(A)` and `e^{ia₀𝓗(A)}U_{n+1}` is the canonical one, and the boundary fields of the old steps have the same
local minimisers at the two backgrounds.

* `HistoryTests.BoundaryChangeStep.isAxialGauge_background`, `isAxialGauge_oldBackground`: the axial gauge.
* `HistoryTests.BoundaryChangeStep.inAxialGauge_oldField`: the same on the lattice of the sequence, relative to the background on the support.
* `HistoryTests.BoundaryChangeStep.fieldAverage_oldBackground_eq`: the averages.
* `HistoryTests.BoundaryChangeStep.localFields_oldBackground_eq`: the local values of the boundary fields. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks
open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit RetainedVariational SeqDom DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- Two fields in the axial gauge of a sequence are in the axial gauge of each other, on the lattice of a sequence equal to that of the first. -/
theorem inAxialGauge_of_isAxialGauge {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {T : SeqDom}
    (hT : T = D.toSeqDom) (e₀ : S.size = SequenceAverages.N0 T) {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {F F' : GField G S.size}
    (hF : D.IsAxialGauge (TransportRule.mean S hr hG) hr F) (hF' : D.IsAxialGauge (TransportRule.mean S hr hG) hr F') (hc : D.MeanChains hr F)
    (hc' : D.MeanChains hr F') : InAxialGauge T .mean (F.toConfig.cast e₀) (F'.toConfig.cast e₀) := by
  subst hT
  exact inAxialGauge_of_axialOnBlock _ _ _ (axialOnBlock_of_isAxialGauge_mean_of_meanChains hF hc) (axialOnBlock_of_isAxialGauge_mean_of_meanChains hF' hc')

namespace HistoryTests.BoundaryChangeStep

variable {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {eM₁ R₂ : ℕ}
  (S : H.BoundaryChangeStep eM₁ R₂ σ) {B₃ εBF cloc ε₁ : ℝ} {mc mw RW : ℕ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}

/-- **The minimal configuration of a step**: it is minimal for the data after the step, in the axial gauge, and regular with the constant `B₃ε₁`. -/
theorem background_facts (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n mc mw RW ΩD) :
    (SupportField.restrict S.W.sites S.background).extend (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background = S.background ∧
      IsMinimal H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v (Data.afterStep H.cubeTest.hr n hk S.V S.Vn)
        (SupportField.restrict S.W.sites S.background) ∧
      (ℓ.step σ S.hLR).toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr S.background ∧
      SupportField.restrict S.W.sites S.background ∈ regularFields (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG (B₃ * ε₁) := by
  have hbg : (SupportField.restrict S.W.sites S.background).extend (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background = S.background := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, SupportField.restrict_extend]
  have hbgX : SupportField.restrict S.W.sites S.background = axialMinimiser H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG
      (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.a₀v H.cubeTest.a₁v (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, SupportField.restrict_extend, h𝔱]
  obtain ⟨h1, h2, h3⟩ := Support.axialMinimiser_facts H.cubeTest.hr H.cubeTest.hG hst.two_le_R₂ hst.two_mul_L_le hst.minimalOrbit hst.isRegularData
    hst.nonneg hst.le_a₁v
  rw [← hbgX] at h1 h2 h3
  refine ⟨hbg, h1, ?_, h3⟩
  have h4 : (ℓ.step σ S.hLR).toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr
      ((SupportField.restrict S.W.sites S.background).extend (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background) := h2
  rwa [hbg] at h4

/-- **The background of the old label is in its axial gauge.** -/
theorem isAxialGauge_oldBackground (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) {A : S.unitBonds → LieSpace S.P.hG}
    (hWL : n ≠ 0 → ℓ.toDomainSeq.ContainsLayerBlocks ℓ.supportPlus) {B₃ : ℝ}
    (hO : n ≠ 0 → MinimalOrbit H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃) (ha₁ : 0 ≤ H.cubeTest.a₁v)
    (ha₀ : 0 ≤ H.cubeTest.a₀v) (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hreg : n ≠ 0 → IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus (S.fieldData A) H.cubeTest.a₁v) :
    ℓ.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr (S.oldBackground A) := by
  rcases eq_or_ne n 0 with hn | hn
  · intro x l hl
    have h1 := (mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)).1
    have h2 : ℓ.toDomainSeq.Ω (ℓ.toDomainSeq.toDomSeq.sc x) = ∅ := ℓ.Ω_of_lt _ (by omega)
    rw [h2] at h1
    exact absurd h1 (notMem_empty _)
  · rw [oldBackground, Label.backgroundField, Label.background_eq_axialMinimiser hn (hWL hn) (hO hn) ha₁ ha₀ hc, h𝔱]
    exact isAxialGaugeOn_axialMinimiser C.two_mul_L_le_mul_pow_eM (hWL hn) ℓ.containsΩOneBonds_supportPlus (hO hn) ha₁ (hreg hn)

/-- **The old background is in the axial gauge relative to the background of the step**, on the lattice of the sequence. -/
theorem inAxialGauge_oldField (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n mc mw RW ΩD)
    {B : Form1 N (nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n)}
    (hax : ℓ.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr (S.oldBackground (S.ofForm B)))
    (hX : SupportField.restrict S.W.sites (S.oldBackground (S.ofForm B)) ∈ regularFields ℓ.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v) :
    InAxialGauge (oldSeq S.seqDom n) .mean (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) (S.oldField B) := by
  obtain ⟨-, -, h1, h2⟩ := S.background_facts h𝔱 hst
  have hB0 : 0 ≤ B₃ * ε₁ := mul_nonneg (zero_le_one.trans hst.one_le_B₃) hst.nonneg
  have hΩ1 : (ℓ.step σ S.hLR).toDomainSeq.Ω 1 ⊆ S.W.sites := S.W.Ω_one_subset
  have hΩ : ∀ i, ℓ.toDomainSeq.Ω i ⊆ (ℓ.step σ S.hLR).toDomainSeq.Ω i := Label.Ω_subset_step_Ω ℓ σ S.hLR
  have hT : oldSeq S.seqDom n = ℓ.toDomainSeq.toSeqDom := ((ℓ.step σ S.hLR).toDomainSeq.oldSeq_toSeqDom n).trans
    (congrArg (fun D : DomainSeq C.toScales C.eM C.eM_le_mT 27 => D.toSeqDom) (Label.truncate_toDomainSeq_step ℓ σ S.hLR))
  -- the background on the support
  have h3 : (ℓ.step σ S.hLR).toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr S.supportBackground :=
    (isAxialGauge_congr hΩ1 fun b hb => ((S.supportBackground_apply (mem_bondsIn.1 hb).1 (mem_bondsIn.1 hb).2).symm : S.background b.1 b.2 = _)).1 h1
  have h4 : ∀ i, 1 ≤ i → i ≤ C.k → (ℓ.step σ S.hLR).toDomainSeq.HasSmallPlaquettes i S.supportBackground (B₃ * ε₁) := fun i hi hik =>
    HasSmallPlaquettes.of_mem_regularFields H.cubeTest.hG hB0 h2 1 hik (((ℓ.step σ S.hLR).toDomainSeq.Ω_anti hi).trans hΩ1)
  -- the old background
  have h5 : ∀ i, 1 ≤ i → i ≤ C.k → ℓ.toDomainSeq.HasSmallPlaquettes i (S.oldBackground (S.ofForm B)) H.cubeTest.a₀v := fun i hi hik => by
    have h := HasSmallPlaquettes.of_mem_regularFields H.cubeTest.hG hst.a₀v_nonneg hX (S.oldBackground (S.ofForm B)) hik
      ((ℓ.toDomainSeq.Ω_anti hi).trans ((hΩ 1).trans hΩ1))
    rwa [SupportField.extend_restrict] at h
  exact inAxialGauge_of_isAxialGauge hT (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (h3.mono hΩ) hax
    (meanChains_of_hasSmallPlaquettes hB0 hst.B₃_mul_le fun i hi hik => (h4 i hi hik).of_Ω_subset (hΩ i))
    (meanChains_of_hasSmallPlaquettes hst.a₀v_nonneg hst.a₀v_le h5)

/-- **The averages of the two backgrounds agree on the layers of the old label outside `Ω_{n+1}`**: on the support they are the data of the two problems,
which differ at the scale `n` in `Ω_{n+1}` only; off the support both configurations are the datum of the layer `0`. -/
theorem fieldAverage_oldBackground_eq (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n mc mw RW ΩD)
    {A : S.unitBonds → LieSpace S.P.hG} (hW : n ≠ 0 → S.W.sites = ℓ.supportPlus)
    (hX : SupportField.restrict S.W.sites (S.oldBackground A) ∈ fieldsWithData H.cubeTest.hr ℓ.toDomainSeq S.W.sites (S.fieldData A))
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.toDomainSeq.layerBonds j hj)
    (h₁ : (C.cells j hj).centre b.2 ∉ (ℓ.step σ S.hLR).Ω (n + 1)) (h₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∉ (ℓ.step σ S.hLR).Ω (n + 1)) :
    fieldAverage C.toScales H.cubeTest.hr j hj S.background b.1 b.2 = fieldAverage C.toScales H.cubeTest.hr j hj (S.oldBackground A) b.1 b.2 := by
  obtain ⟨hbg, ⟨⟨-, hUV⟩, -⟩, -, -⟩ := S.background_facts h𝔱 hst
  have hcol := S.W.supportCollar (hst.two_le_R₂.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  have hWc := supportCollar_iff.1 hcol
  have hΩ : ∀ i, ℓ.toDomainSeq.Ω i ⊆ (ℓ.step σ S.hLR).toDomainSeq.Ω i := Label.Ω_subset_step_Ω ℓ σ S.hLR
  have hΩ1 : ℓ.toDomainSeq.Ω 1 ⊆ S.W.sites := (hΩ 1).trans S.W.Ω_one_subset
  obtain ⟨hb1, hb2, hb3⟩ := ℓ.toDomainSeq.mem_layerBonds.1 hb
  have hjn : j ≤ n := by
    by_contra hlt
    have h6 : ℓ.toDomainSeq.Ω j = ∅ := ℓ.Ω_of_lt j (by omega)
    rw [h6] at hb1
    simp at hb1
  -- the bond is a bond of the layer of the new label
  have hb' : b ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds j hj := by
    refine (ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2 ⟨hb1.imp (fun h => hΩ j h) fun h => hΩ j h, ?_⟩
    rcases Nat.lt_or_ge j n with h | h
    · have hΩj : (ℓ.step σ S.hLR).toDomainSeq.Ω (j + 1) = ℓ.toDomainSeq.Ω (j + 1) := Label.step_Ω_of_ne σ S.hLR (by omega)
      rw [hΩj]
      exact ⟨hb2, hb3⟩
    · obtain rfl : j = n := le_antisymm hjn h
      exact ⟨h₁, h₂⟩
  -- the data of the two problems at the bond
  have hV : Data.afterStep H.cubeTest.hr n hk S.V S.Vn j b.1 b.2 = S.fieldData A j b.1 b.2 := by
    rcases Nat.lt_or_ge j n with h | h
    · rw [Data.afterStep_of_lt h, S.fieldData_of_ne A h.ne]
    · obtain rfl : j = n := le_antisymm hjn h
      have hbs : (b.1, b.2) ∉ C.stepBonds hk σ.region := fun h3 => by
        rw [Label.step_Ω_succ] at h₁ h₂
        exact (C.mem_stepBonds.1 h3).elim h₁ h₂
      rw [Data.afterStep_self, S.fieldData_self A, S.stepField_eq_blockField A, S.blockField_apply_of_notMem hbs]
  by_cases hin : (C.cells j hj).centre b.2 ∈ S.W.sites ∧ (C.cells j hj).centre (b.2 + unit _ b.1) ∈ S.W.sites
  · have hbl := S.W.containsLayerBlocks hst.two_mul_L_le (hst.two_le_R₂.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))) j hj b hb' hin.1 hin.2
    have e1 := hUV j hj b hb' hin.1 hin.2
    rw [hbg] at e1
    have e2 := hX j hj b hb hin.1 hin.2
    rw [fieldAverage_extend_congr H.cubeTest.hr _ (S.fieldData A).background (S.oldBackground A) hj b hbl, SupportField.extend_restrict] at e2
    rw [e1, e2, hV]
  · -- off the support the bond lies in the layer `0`
    have hj0 : j = 0 := by
      by_contra hj0
      refine hin ?_
      have hstep := (C.cells j hj).dinf_centre_add_unit_le b.2 b.1
      rw [C.cells_side j hj] at hstep
      rcases Nat.lt_or_ge j 2 with h | h
      · obtain rfl : j = 1 := by omega
        rw [pow_one] at hstep
        rcases hb1 with h3 | h3
        · exact ⟨hΩ1 h3, hWc _ _ (hΩ 1 h3) ((dinf_comm _ _).trans_le (hstep.trans (by show C.L ≤ 2 * C.L; omega)))⟩
        · exact ⟨hWc _ _ (hΩ 1 h3) (hstep.trans (by show C.L ≤ 2 * C.L; omega)), hΩ1 h3⟩
      · have h4 := (ℓ.toDomainSeq.bondCells_subset_Ω_pred C.two_mul_L_le_mul_pow_eM hj hb).trans ((ℓ.toDomainSeq.Ω_anti (by omega : 1 ≤ j - 1)).trans hΩ1)
        exact ⟨h4 (C.toScales.centre_mem_bondCells_left hj b), h4 (C.toScales.centre_mem_bondCells_right hj b)⟩
    subst hj0
    have hnot : (b.1, b.2.cast C.toScales.cellNum_zero) ∉ bondsIn S.W.sites := fun h => hin (by
      obtain ⟨h3, h4⟩ := mem_bondsIn.1 h
      have e₀ : (b.2.cast C.toScales.cellNum_zero).cast C.toScales.cellNum_zero.symm = b.2 := Site.cast_symm_cast _ _
      have e₁ : (C.cells 0 hj).centre b.2 = b.2.cast C.toScales.cellNum_zero :=
        (congrArg (C.cells 0 hj).centre e₀).symm.trans (C.toScales.centre_cells_zero_cast (b.2.cast C.toScales.cellNum_zero))
      have e₂ : (C.cells 0 hj).centre (b.2 + unit _ b.1) = b.2.cast C.toScales.cellNum_zero + unit _ b.1 :=
        (congrArg (fun z : Site (C.cellNum 0) => (C.cells 0 hj).centre (z + unit _ b.1)) e₀).symm.trans
          (C.toScales.centre_cells_zero_cast_add_unit (b.2.cast C.toScales.cellNum_zero) b.1)
      exact ⟨(congrArg (· ∈ S.W.sites) e₁).mpr h3, (congrArg (· ∈ S.W.sites) e₂).mpr h4⟩)
    rw [Scales.fieldAverage_zero_apply _ _ hj C.toScales.cellNum_zero, Scales.fieldAverage_zero_apply _ _ hj C.toScales.cellNum_zero]
    have hdat : ∀ V : Data G C.toScales, V.background b.1 (b.2.cast C.toScales.cellNum_zero) = V 0 b.1 b.2 := fun V => GField.cast_apply_cast ..
    rw [← hbg, SupportField.extend_of_notMem _ _ hnot, hdat, hV, ← hdat (S.fieldData A)]
    rcases eq_or_ne n 0 with hn | hn
    · rw [oldBackground, Label.backgroundField_of_ord_eq_zero _ _ hn]
    · rw [hW hn] at hnot
      rw [oldBackground, Label.backgroundField, SupportField.extend_of_notMem _ _ hnot]

/-- **The local values of the boundary fields agree at the two backgrounds** (Core, the remark before `prop:boundary-potentials`). -/
theorem localFields_oldBackground_eq (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n mc mw RW ΩD)
    {A : S.unitBonds → LieSpace S.P.hG} (hW : n ≠ 0 → S.W.sites = ℓ.supportPlus)
    (hX : SupportField.restrict S.W.sites (S.oldBackground A) ∈ fieldsWithData H.cubeTest.hr ℓ.toDomainSeq S.W.sites (S.fieldData A))
    (hRM : 2 * C.L ≤ 27 * C.L ^ S.P.eMc) (ha₁ : 0 ≤ S.P.a₁v) (ha₀ : 0 ≤ S.P.a₀v) (hc : S.P.a₀v ≤ regAvgSmallConst G S.P.r C.L)
    (hM₂ : (C.L + 9) * C.M₂ ≤ C.M) (f : ℓ.Formation) (hd : f.IsBoundaryDefined S.P S.background) (hd' : f.IsBoundaryDefined S.P (S.oldBackground A))
    {i : ℕ} {μ : Fin 4} {x : Site C.size} (hx : (μ, x) ∈ f.boundaryBonds i) :
    f.localFields S.P S.background i μ x = f.localFields S.P (S.oldBackground A) i μ x := by
  have hΛ : (ℓ.step σ S.hLR).Ω (n + 1) ⊆ ℓ.Λ n := by
    have h1 := (ℓ.step σ S.hLR).Ω_succ_subset_Λ n
    rwa [Label.step_Λ_of_ne σ S.hLR (by omega)] at h1
  have hav : ∀ (r' : ℝ) (hr' : G.IsLogRadius r'), r' = H.cubeTest.r → ∀ j (hj : j ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds j hj,
      (C.cells j hj).centre b.2 ∈ ((ℓ.step σ S.hLR).Ω (n + 1))ᶜ → (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ((ℓ.step σ S.hLR).Ω (n + 1))ᶜ →
        fieldAverage C.toScales hr' j hj S.background b.1 b.2 = fieldAverage C.toScales hr' j hj (S.oldBackground A) b.1 b.2 := by
    rintro _ hr' rfl j hj b hb h1 h2
    exact S.fieldAverage_oldBackground_eq h𝔱 hst hW hX hj hb (mem_compl.1 h1) (mem_compl.1 h2)
  exact f.localFields_eq hRM ha₁ ha₀ hc hM₂ (A := ((ℓ.step σ S.hLR).Ω (n + 1))ᶜ) (fun _ _ _ hy _ _ => mem_compl.2 fun h => hy (hΛ h))
    (hav _ S.P.hr S.r_eq) hd hd' hx (mem_compl.2 fun h => f.notMem_Λ_of_mem_boundaryBonds hM₂ hx (hΛ h))

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
