module

public import CoreLean.WilsonLoop.Core.ContinuedCurrent
public import CoreLean.WilsonLoop.Core.OperationTermData
public import CoreLean.WilsonLoop.Core.RealCentreZero

/-!
# The continued field near the old regions

Core, `lem:last-test-background`(i), `lem:third-gauge-regular`.

* `Label.backgroundField_apply_zero`: the background of a label is its datum in the layer `0`.
* `forSmall_oldPlaquettes`: the plaquettes of the old field of the real centre in the layer `0` of a treated component.
* `OperationFamily.IsReadingCutoff.continuedCentre_cases`: around a site the continued field is the gauge field of the argument, the third configuration, or the old field, or all sites lie in the outer reading set.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- A plaquette with its corners in a set reads the configuration on the bonds of the set. -/
theorem EqOnBondsIn.plaq_eq {m : ℕ} [NeZero m] {Q : Finset (Site m)} {U U' : Config N m} (h : EqOnBondsIn Q U U') {μ ν : Fin 4} {x : Site m} (hc : plaqCorners x μ ν ⊆ Q) : plaq U μ ν x = plaq U' μ ν x := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := plaqCorners_subset_iff.1 hc
  have h₃' : x + unit _ ν + unit _ μ ∈ Q := by rw [add_right_comm]; exact h₃
  rw [CoreLean.plaq_eq, CoreLean.plaq_eq, h (μ, x) (mem_bondsIn.2 ⟨h₀, h₁⟩), h (ν, x + unit _ μ) (mem_bondsIn.2 ⟨h₁, h₃⟩), h (μ, x + unit _ ν) (mem_bondsIn.2 ⟨h₂, h₃'⟩), h (ν, x) (mem_bondsIn.2 ⟨h₀, h₂⟩)]

/-- **The background of a label is its datum `V₀` in the layer `0`** (Core, `def:minimal`): on a bond of `W⁺` with no end in `Ω₁`, since the average of the order zero is the field itself. -/
theorem Label.backgroundField_apply_zero {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {B₃ : ℝ} (hn : n ≠ 0) (H : ℓ.toDomainSeq.MinimiserUniquenessHyp P.hr ℓ.supportPlus P.hG P.a₀v P.a₁v B₃)
    {V : Data G C.toScales} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ P.a₁v) (hV : IsRegularData P.hr ℓ.toDomainSeq ℓ.supportPlus V ε) {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus) (h₁ : b.2 ∉ ℓ.Ω 1) (h₂ : b.2 + unit _ b.1 ∉ ℓ.Ω 1) :
    (ℓ.backgroundField P 𝔱 V).toConfig b.1 b.2 = (V 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hmem : ℓ.background P 𝔱 V ∈ fieldsWithData P.hr ℓ.toDomainSeq ℓ.supportPlus V := by
    rw [background_of_ord_ne_zero P 𝔱 hn, H.measurableAxialMinimiser_eq]
    exact (H.axialMinimiser_mem_constraintSet 𝔱 hε₀ hε₁ hV).2
  have hl : ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)) ∈ ℓ.toDomainSeq.layerBonds 0 (Nat.zero_le _) := DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨h₁, h₂⟩
  obtain ⟨hb₁, hb₂⟩ : b.2 ∈ ℓ.supportPlus ∧ b.2 + unit _ b.1 ∈ ℓ.supportPlus := mem_bondsIn.1 hb
  have e₁ : (C.toScales.cells 0 (Nat.zero_le _)).centre ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)).2 = b.2 := C.toScales.centre_cells_zero_cast b.2
  have e₂ : (C.toScales.cells 0 (Nat.zero_le _)).centre (((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)).2 + unit _ ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)).1) = b.2 + unit _ b.1 := C.toScales.centre_cells_zero_cast_add_unit b.2 b.1
  have h : fieldAverage C.toScales P.hr 0 (Nat.zero_le _) (ℓ.backgroundField P 𝔱 V) b.1 (b.2.cast C.toScales.cellNum_zero.symm) = V 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) :=
    hmem 0 (Nat.zero_le _) (b.1, b.2.cast C.toScales.cellNum_zero.symm) hl (e₁.symm ▸ hb₁) (e₂.symm ▸ hb₂)
  rw [Scales.fieldAverage_zero_apply C.toScales P.hr (Nat.zero_le _) C.toScales.cellNum_zero, Site.cast_cast] at h
  rw [← h]
  rfl

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The old field of the real centre on the bonds of the finest lattice. -/
def OperationFamily.oldConfig (S : OperationFamily G K T f c ϖ a C n) : Config N C.size := fun μ x ↦ (S.centre.oldField 0 μ (x.cast C.toScales.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- **The plaquettes of the old field in the layer `0` of a treated component** (Core, `lem:last-test-background`(i), `prop:history-regular`): there the old field is the background of the term, up to a gauge transformation, and has the bounds of the term. -/
theorem forSmall_oldPlaquettes (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ S.HasCentreComponents → ∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ S.ℓ.supportPlus →
    (∀ z ∈ plaqCorners x μ ν, z ∉ S.ℓ.Ω 1 ∧ z ∈ S.ℓ.oldNbhd X S.old 0) → hs ((plaq S.oldConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ S.Φ.ρ.reg 0 / 64 := by
  refine ((forSmall_constants B 0 (c₀ := B.Kₘ.a₁v) B.Kₘ.a₁v_pos).and (forSmall_dataBound B (δ := fun K ↦ K.nb.ε) fun K ↦ K.hε.1)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨hMc, _, hεa⟩, hδd⟩ hcc X hX μ ν x hc hz
  obtain ⟨hX₁, hXY⟩ := Label.mem_componentsIn.1 hX
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hXs : (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := hXY.trans (hD₁.le.trans hD₁₂)
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have hmin := (hS.minimiserHyp_supportPlus S.ℓ).toMinimiserUniquenessHyp
  have hn : n ≠ 0 := by
    have h₁ := S.one_le
    have h₂ := S.lt
    omega
  obtain ⟨V₂, hV₂r, hV₂o, -, hV₂p⟩ := S.exists_termData hMc (ε := K.nb.ε) hεa hδd hcc hX₁ hXs
  have hx : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have hbond : EqOnBondsIn (plaqCorners x μ ν) S.oldConfig (S.ℓ.backgroundField S.A.𝔫.cubeTest S.A.𝔫.𝔱 V₂).toConfig := fun b hb ↦ by
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have h₀ := Label.backgroundField_apply_zero (𝔱 := S.A.𝔫.𝔱) hn hmin K.hε.1.le (hεa.trans_eq hS.a₁v_eq.symm) hV₂r (b := b) (mem_bondsIn.2 ⟨hc hb₁, hc hb₂⟩) (hz _ hb₁).1 (hz _ hb₂).1
    have hl : ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)) ∈ S.ℓ.toDomainSeq.layerBonds 0 (Nat.zero_le _) := DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨(hz _ hb₁).1, (hz _ hb₂).1⟩
    have hm : ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)) ∈ C.bondsMeeting 0 (Nat.zero_le _) (S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1) := by
      refine Scales.mem_bondsMeeting.2 (Or.inl ?_)
      have e₁ : (C.toScales.cells 0 (Nat.zero_le _)).centre ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)).2 = b.2 := C.toScales.centre_cells_zero_cast b.2
      rw [e₁]
      exact Label.oldNbhd_mono (Nat.zero_le 1) (hz _ hb₁).2
    have h₁ : V₂ 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) = S.centre.oldField 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) := hV₂o 0 (Nat.zero_le _) (b.1, b.2.cast C.toScales.cellNum_zero.symm) hl hm
    rw [h₀, h₁]
    rfl
  have h := hV₂p 0 (Nat.zero_le n) μ ν x (fun z hz' ↦ Finset.mem_inter.2 ⟨hc hz', (Finset.ext_iff.1 S.ℓ.toDomainSeq.Ω_zero z).2 (Finset.mem_univ z)⟩) fun h ↦ (hz x hx).1 (h hx)
  rw [coe_plaqDev, div_self (C.spacing_pos 0).ne', one_pow, mul_one] at h
  rw [hbond.plaq_eq Finset.Subset.rfl]
  have hlay := S.hlay 0 (Nat.zero_le n)
  have hl₀ : 0 ≤ S.Φ.lay n 0 := (CoreLean.hs_nonneg _).trans h
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hKr : 1 ≤ K.Kreg := by linarith only [K.hcur.2, hN₁]
  have hL₁ : (1 : ℝ) ≤ (B.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ 28 by norm_num).trans B.hL)
  have h₁ : 1 * S.Φ.lay n 0 ≤ K.Kreg * (B.L : ℝ) ^ 2 * S.Φ.lay n 0 := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hKr hL₁) hl₀
  linarith only [h, hlay, h₁]

/-- **The continued field around a site** (Core, `lem:third-gauge-regular`): on the sites of `W⁺` at distance at most one it is the gauge field of the argument, or the third configuration at sites near an old region in the reading neighbourhood, or the old field in the layer `0` of a treated component, or all these sites lie in the outer reading set. -/
theorem OperationFamily.IsReadingCutoff.continuedCentre_cases {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size)
    (hzero : ∀ b : Fin 4 × Site C.size, b ∈ bondsIn S.sites → b.2 ∉ S.ℓ.Ω 1 → b.2 + unit _ b.1 ∉ S.ℓ.Ω 1 →
      (b.2 ∉ S.oldSites → b.2 + unit _ b.1 ∉ S.oldSites → S.link.field.toConfig b.1 b.2 = S.centre.base.toConfig b.1 b.2) ∧
        (b.2 ∈ S.oldSites ∨ b.2 + unit _ b.1 ∈ S.oldSites → S.link.field.toConfig b.1 b.2 = (S.centre.oldField 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ)))
    {x : Site C.size} {Q : Finset (Site C.size)} (hQ : ∀ z ∈ Q, dinf z x ≤ 1) :
    EqOnBondsIn Q (S.continuedCentre χ g 𝔥) S.field ∨ (Q ⊆ S.near ∩ S.A.readingNbhd ∧ EqOnBondsIn Q (S.continuedCentre χ g 𝔥) S.link.field.toConfig) ∨
      (∃ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, (∀ z ∈ Q, z ∉ S.ℓ.Ω 1 ∧ z ∈ S.ℓ.oldNbhd X S.old 0) ∧ EqOnBondsIn Q (S.continuedCentre χ g 𝔥) S.oldConfig) ∨ Q ⊆ S.A.outerReadingSet := by
  obtain ⟨m, hm⟩ : ∃ m, m = C.L ^ S.A.𝔫.toBoundaryParams.eMc := ⟨_, rfl⟩
  have hm₁ : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ C.L_pos
  have hp : 1 ≤ C.L ^ S.old := Nat.one_le_pow _ _ C.L_pos
  have hmp : 1 ≤ m * C.L ^ S.old := Nat.mul_pos hm₁ hp
  have hmp' : C.L ^ S.old ≤ m * C.L ^ S.old := Nat.le_mul_of_pos_left _ hm₁
  have hML : 2 ≤ C.L ^ C.eM * C.L := by
    have h₁ : 28 ≤ C.L := S.A.hL
    have h₂ : 1 * C.L ≤ C.L ^ C.eM * C.L := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ C.L_pos)
    omega
  have hQ₂ {z w : Site C.size} (hz : z ∈ Q) (hw : w ∈ Q) : dinf z w ≤ 2 := by
    have h₁ := hQ z hz
    have h₂ := hQ w hw
    rw [dinf_comm] at h₂
    exact (dinf_triangle z x w).trans (by omega)
  -- where the cut-off vanishes and no site is old the field is that of the argument
  have hP {b : Fin 4 × Site C.size} (ho₁ : b.2 ∉ S.oldSites) (ho₂ : b.2 + unit _ b.1 ∉ S.oldSites) (hχ : (b.2 ∉ S.ℓ.Ω 1 ∧ b.2 + unit _ b.1 ∉ S.ℓ.Ω 1) ∨ (χ b.2 = 0 ∧ χ (b.2 + unit _ b.1) = 0)) : S.continuedCentre χ g 𝔥 b.1 b.2 = S.field b.1 b.2 := by
    unfold OperationFamily.continuedCentre
    by_cases hΩ : b.2 ∉ S.ℓ.Ω 1 ∧ b.2 + unit _ b.1 ∉ S.ℓ.Ω 1
    · rw [ite_eq_left hΩ, ite_eq_right (not_or.2 ⟨ho₁, ho₂⟩)]
    · obtain ⟨h₁, h₂⟩ := hχ.resolve_left hΩ
      rw [ite_eq_right hΩ, ite_eq_right (fun k ↦ zero_ne_one (h₁.symm.trans k.1))]
      have e₁ : S.readingGauge χ g b.2 = 1 := ite_eq_right fun k ↦ k.1 h₁
      have e₂ : S.readingGauge χ g (b.2 + unit _ b.1) = 1 := ite_eq_right fun k ↦ k.1 h₂
      change S.readingGauge χ g b.2 * (expU ((Complex.I * (C.spacing 0 : ℂ)) • (((χ b.2 : ℝ) : ℂ) • 𝔥 b.1 b.2)) * S.field b.1 b.2) * (S.readingGauge χ g (b.2 + unit _ b.1))⁻¹ = _
      rw [e₁, e₂, h₁, Complex.ofReal_zero, zero_smul, smul_zero, expU_zero, one_mul, one_mul, inv_one, mul_one]
  by_cases hnear : x ∈ siteNbhd S.nbhd (8 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)
  · rcases S.near_reading_or_far h hnear with ⟨X, hX₁, hX, hXr, hin⟩ | hfar
    · have hQX {z : Site C.size} (hz : z ∈ Q) : z ∈ (C.pi n S.ℓ.ord_le).unionSites X := hin z ((hQ z hz).trans (by omega))
      by_cases hΩ : ∃ y ∈ Q, y ∈ S.ℓ.Ω 1
      · obtain ⟨y, hy, hyΩ⟩ := hΩ
        have hQr : Q ⊆ S.A.readSites ∩ S.ℓ.support := fun z hz ↦ Finset.mem_inter.2 ⟨hXr (hQX hz), S.ℓ.mem_support_of_mem_Ω_one hyΩ ((hQ₂ hz hy).trans hML)⟩
        refine Or.inr (Or.inl ⟨fun z hz ↦ ?_, fun b hb ↦ h.continuedCentre_eqOn g 𝔥 hzero b (bondsIn_mono hQr hb)⟩)
        refine Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨S.readSites_inter_support_subset_sites (hQr hz), ?_⟩, h.mem_readingNbhd (y := z) (by rw [h.eq_one z (hQr hz)]; exact one_ne_zero) (by rw [dinf_self]; exact Nat.zero_le _) (Finset.mem_union_left _ (Finset.mem_inter.1 (hQr hz)).2)⟩
        obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hnear
        refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z x w).trans ?_⟩
        have h₁ := hQ z hz
        have e₁ : 8 * m * C.L ^ S.old = 8 * (m * C.L ^ S.old) := mul_assoc _ _ _
        have e₂ : 9 * m * C.L ^ S.old = 9 * (m * C.L ^ S.old) := mul_assoc _ _ _
        rw [← hm, e₁] at hxw
        rw [← hm, e₂]
        omega
      · have hQo : ∀ z ∈ Q, z ∉ S.ℓ.Ω 1 ∧ z ∈ S.ℓ.oldNbhd X S.old 0 := fun z hz ↦ by
          have h₁ : z ∉ S.ℓ.Ω 1 := fun k ↦ hΩ ⟨z, hz, k⟩
          exact ⟨h₁, (S.A.h𝒳 X hX₁).sdiff_Ω_one_subset_oldNbhd 0 (Finset.mem_sdiff.2 ⟨hQX hz, h₁⟩)⟩
        refine Or.inr (Or.inr (Or.inl ⟨X, hX, hQo, fun b hb ↦ ?_⟩))
        obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
        unfold OperationFamily.continuedCentre
        rw [ite_eq_left (⟨(hQo _ hb₁).1, (hQo _ hb₂).1⟩ : b.2 ∉ S.ℓ.Ω 1 ∧ b.2 + unit _ b.1 ∉ S.ℓ.Ω 1), ite_eq_left (Or.inl (Label.mem_chainNbhd.2 ⟨X, hX, Label.oldNbhd_mono (Nat.zero_le 1) (hQo _ hb₁).2⟩))]
        rfl
    · refine Or.inl fun b hb ↦ ?_
      obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
      obtain ⟨k₁, k₂⟩ := hfar b.2 ((hQ _ hb₁).trans (by norm_num))
      obtain ⟨k₃, k₄⟩ := hfar (b.2 + unit _ b.1) ((hQ _ hb₂).trans (by norm_num))
      exact hP k₂ k₄ (Or.inr ⟨k₁, k₃⟩)
  · -- away from the old regions no site is old
    have hfar {z w : Site C.size} (hz : z ∈ Q) (hw : w ∈ S.nbhd) : 8 * (m * C.L ^ S.old) < dinf z w + 1 := by
      by_contra hlt
      refine hnear (mem_siteNbhd.2 ⟨w, hw, (dinf_triangle x z w).trans ?_⟩)
      have h₁ := hQ z hz
      rw [dinf_comm] at h₁
      rw [← hm, mul_assoc]
      omega
    have hold {z : Site C.size} (hz : z ∈ Q) : z ∉ S.oldSites := fun k ↦ by
      obtain ⟨X, hX, hzX⟩ := Label.mem_chainNbhd.1 k
      have h₁ := hfar hz (w := z) (Label.mem_chainNbhd.2 ⟨X, (Label.mem_componentsIn.1 hX).1, Label.oldNbhd_mono (by norm_num) hzX⟩)
      rw [dinf_self] at h₁
      omega
    by_cases hΩ : ∃ y ∈ Q, y ∈ S.ℓ.Ω 1
    · obtain ⟨y, hy, hyΩ⟩ := hΩ
      by_cases hχ : ∃ w ∈ Q, χ w ≠ 0
      · obtain ⟨w, hw, hχw⟩ := hχ
        refine Or.inr (Or.inr (Or.inr fun z hz ↦ ?_))
        refine Finset.mem_sdiff.2 ⟨h.mem_readingNbhd hχw ((hQ₂ hz hw).trans (by norm_num)) (Finset.mem_union_left _ (S.ℓ.mem_support_of_mem_Ω_one hyΩ ((hQ₂ hz hy).trans hML))), fun k ↦ ?_⟩
        obtain ⟨v, hv, hzv⟩ := mem_siteNbhd.1 k
        have h₁ := hfar hz hv
        have e₂ : (4 * m + 1) * C.L ^ S.old = 4 * (m * C.L ^ S.old) + C.L ^ S.old := by ring
        change dinf z v ≤ (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 1) * C.L ^ S.old at hzv
        rw [← hm, e₂] at hzv
        omega
      · have hχ₀ {z : Site C.size} (hz : z ∈ Q) : χ z = 0 := by_contra fun k ↦ hχ ⟨z, hz, k⟩
        refine Or.inl fun b hb ↦ ?_
        obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
        exact hP (hold hb₁) (hold hb₂) (Or.inr ⟨hχ₀ hb₁, hχ₀ hb₂⟩)
    · refine Or.inl fun b hb ↦ ?_
      obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
      exact hP (hold hb₁) (hold hb₂) (Or.inl ⟨fun k ↦ hΩ ⟨_, hb₁, k⟩, fun k ↦ hΩ ⟨_, hb₂, k⟩⟩)

end CoreLean.WilsonLoop

end
