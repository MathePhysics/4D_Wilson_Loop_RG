module

public import CoreLean.WilsonLoop.Core.BodyDataRegular

/-!
# The regular data of the third link

Core, `lem:third-exists` ("The regular data"), `def:chain-pair`(i), (v): a plaquette of the data of the third link on a domain `Y₁` either has its blocks in the set `X^{∼-1}` of a treated component `X ⊆ Y₁`, where the data are those of the label in `X`, or its blocks do not meet the sets `X^{∼-2}`.
So the data are regular if those of the components are, and if the plaquettes of the second kind have the bound.

## Main statements

* `isRegularData_labelSeqOn_of_componentsIn`: the case distinction on a domain with several components; `exists_isRegularData_labelSeqOn_bodyDomain` is the case of the body of one component.
* `Label.AreSmallOld.isRegularData_thirdLink`: **the data of the third link are regular**, for a chain centred at any gauge field.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label

/-- **The blocks of a plaquette of a layer lie in every set with the collar which contains its corners** (Core, `lem:layer-bonds`(i), `lem:third-exists`). The case of a bond is `DomainSeq.HasCollar.containsPlaquetteBlocks`. -/
theorem DomainSeq.HasCollar.plaqCells_subset_of_plaqCornerSites_subset {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} (hW : D.HasCollar W) (hRM : 2 * S.L ≤ R * S.L ^ e) {j : ℕ} {hj : j ≤ S.k}
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) (hpW : DomainSeq.plaqCornerSites j hj p ⊆ W) {z : Site S.size} (hz : z ∈ DomainSeq.plaqCornerSites j hj p) (hzΩ : z ∈ D.Ω j) : S.plaqCells hj p ⊆ W := by
  cases j with
  | zero =>
    intro x hx
    have e₁ : (S.cells 0 hj).centre (x.cast S.cellNum_zero.symm) = x := S.centre_cells_zero_cast x
    have e₂ : (S.cells 0 hj).cubeOf x = x.cast S.cellNum_zero.symm := (congrArg (S.cells 0 hj).cubeOf e₁.symm).trans (CubeGrid.cubeOf_centre (g := S.cells 0 hj) _)
    have h₁ : (S.cells 0 hj).cubeOf x ∈ plaqCorners p.1 p.2.1 p.2.2 := Scales.mem_plaqCells.1 hx
    rw [e₂] at h₁
    have h₂ : (S.cells 0 hj).centre (x.cast S.cellNum_zero.symm) ∈ W := hpW (DomainSeq.centre_mem_plaqCornerSites_of_mem hj h₁)
    rwa [e₁] at h₂
  | succ i =>
    intro x hx
    obtain ⟨q, -, hq⟩ : ∃ q ∈ plaqCorners p.1 p.2.1 p.2.2, (S.cells (i + 1) hj).centre q = z := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites (y := p.1) (μ := p.2.1) (ν := p.2.2) hz
    have h₁ : (S.cells (i + 1) hj).centre ((S.cells (i + 1) hj).cubeOf x) ∈ DomainSeq.plaqCornerSites (i + 1) hj (p.1, p.2.1, p.2.2) := DomainSeq.centre_mem_plaqCornerSites_of_mem hj (Scales.mem_plaqCells.1 hx)
    have h₂ : (S.cells (i + 1) hj).centre q ∈ DomainSeq.plaqCornerSites (i + 1) hj (p.1, p.2.1, p.2.2) := by rw [hq]; exact hz
    have h₃ : (S.cells (i + 1) hj).centre q ∈ D.Ω (i + 1) := by rw [hq]; exact hzΩ
    exact hW.mem_of_touch hRM hj (q := q) h₃ (DomainSeq.touch_of_mem_plaqCornerSites (y := p.1) (μ := p.2.1) (ν := p.2.2) hp h₁ h₂)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The data on `Y₁` are regular if those of the components are** (Core, `lem:third-exists`, "The regular data"): let the data `V` agree, in the set `X^{∼-1}` of every component `X ⊆ Y₁` of `𝒳`, with data `V₀ X` which are regular on `X ∩ W⁺` with the constant `a`, and let the plaquettes of the data of the layers
with the corners in `Y₁ ∩ W'` whose blocks do not meet the sets `X^{∼-2}` be at most `a`. Then `V` is regular on `Y₁ ∩ W'` with the constant `a`, for every `W' ⊆ W⁺`. -/
theorem isRegularData_labelSeqOn_of_componentsIn {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) {n : ℕ} {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (hL : 28 ≤ C.L)
    {Y₁ W' : Finset (Site C.size)} (hW' : W' ⊆ ℓ.supportPlus) {V : Data G C.toScales} {V₀ : Finset (C.pi n ℓ.ord_le).Idx → Data G C.toScales} {a : ℝ}
    (h₀ : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)) (ℓ.componentSupport X) (V₀ X) a)
    (hin : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V i b.1 b.2 = V₀ X i b.1 b.2)
    (hout : ∀ j (hj : j ≤ C.k), ∀ p ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ Y₁ ∩ W' → (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ x ∈ C.plaqCells hj p, x ∉ ℓ.componentInterior X 2) →
      (plaqDev (dataPlaqField 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) V j hj) p : ℝ) ≤ a) :
    IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ W') V a := by
  classical
  intro j hj p hp hpY
  by_cases h : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ x ∈ C.plaqCells hj p, x ∉ ℓ.componentInterior X 2
  · exact hout j hj p hp hpY h
  push Not at h
  obtain ⟨X, hX, x, hx, hxI⟩ := h
  have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ := (mem_componentsIn.1 hX).2
  obtain ⟨hlt, ⟨x₀, -, hx₀⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjn : j ≤ n := (ℓ.labelSeqOn 𝔟 Y₁).le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hx₀
  have hcells : C.plaqCells hj p ⊆ ℓ.componentInterior X := fun y hy ↦
    mem_componentInterior_of_dinf_le hxI ((Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hx hy).trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos hjn)).trans (C.two_mul_pow_le_M_mul_R_mul_pow n n)))
  have hcorner {y : Site C.size} (hy : y ∈ DomainSeq.plaqCornerSites j hj p) : y ∈ ℓ.componentInterior X := hcells (C.plaqCornerSites_subset_plaqCells hj p hy)
  -- the domains of the label localised to `X` and to `Y₁` agree in `X^{∼-1}`
  have hΩ {y : Site C.size} (hy : y ∈ ℓ.componentInterior X) (i : ℕ) : y ∈ (ℓ.labelSeqOn 𝔟 Y₁).Ω i ↔ y ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).Ω i := by
    rcases le_or_gt i n with hi | hi
    · have hm := componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hi hy
      rw [labelSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hi, DomainSeq.localisedSeq_Ω_of_le hi, mem_inter, mem_inter]
      exact and_congr_right fun _ ↦ iff_of_true (minimalDomain_mono hXY i hm) hm
    · rw [labelSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt hi, DomainSeq.localisedSeq_Ω_of_lt hi]
  -- the data of the component, with the values of `V` in `X^{∼-1}`
  have HX := h𝔟.minimiserHyp_labelSeqOn (ℓ := ℓ) hK (𝔟.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites X))
  have hreg : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)) (ℓ.componentSupport X) (Data.piecewise (fun i hi ↦ C.bondsWithin i hi (ℓ.componentInterior X)) V (V₀ X)) a := by
    refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks ⟨fun i hi b hb _ _ ↦ ?_⟩ HX.two_mul_L_le (HX.hasCollar.containsPlaquetteBlocks HX.two_mul_L_le)).2 (h₀ X hX)
    by_cases hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
    · obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbI
      refine (Data.piecewise_apply_of_mem hi hbI).trans (hin X hX i hi b ?_ hbI)
      simpa only [DomainSeq.mem_layerBonds, hΩ hb₁, hΩ hb₂] using hb
    · exact Data.piecewise_apply_of_notMem hi hbI
  exact hreg.plaqDev_le_of_eqOn_plaqCells hp (fun y hy ↦ mem_componentSupport.2 ⟨componentInterior_subset X (hcorner hy), hW' (mem_inter.1 (hpY hy)).2⟩) (fun y hy ↦ hΩ (hcorner hy) j) (fun y hy ↦ (hΩ (hcorner hy) (j + 1)).2)
    fun i hi _ b hb ↦ (Data.piecewise_apply_of_mem hi (Scales.bondsWithin_mono hcells hb)).symm

/-- **The data of the third link are regular** (Core, `lem:third-exists`, "The regular data"), for a chain which is centred at any gauge field. Let the data of the label be regular with the constant `a` in the components `X ⊆ Y₁`, where they are the field `F` near the old region, and the averages of the gauge field
on the bonds with no end in `X^{∼-2}`. Away from these sets let the second configuration have the averages of the gauge field on the bonds of the layers of the label, and plaquettes of at most `α₂(a₀/a_j)²` in the layers. If `2L²α₂ ≤ a` and `L²α₂` is small, the data of the third link are regular on `Y₁ ∩ W'` with the constant `a`. -/
theorem Label.AreSmallOld.isRegularData_thirdLink {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y₁ W' : Finset (Site C.size)} (hW' : W' ⊆ ℓ.supportPlus) (hcol : (ℓ.labelSeqOn 𝔟 Y₁).HasCollar (Y₁ ∩ W')) (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc) {Z : ℓ.ChainCentre G} {a α₂ : ℝ}
    (hlabel : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)) (ℓ.componentSupport X) (Z.labelData X) a)
    (hold : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) → Z.oldField i b.1 b.2 = Z.labelData X i b.1 b.2)
    (hshell : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) → Z.labelData X i b.1 b.2 = Data.averages 𝔟.hr Z.base i b.1 b.2)
    (havg : ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (Y₁ ∩ W') → (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2)) → Data.averages 𝔟.hr Z.base i b.1 b.2 = Data.averages 𝔟.hr Z.field₂ i b.1 b.2)
    (hα : 0 ≤ α₂) (hαc : (C.L : ℝ) ^ 2 * α₂ ≤ regAvgSmallConst G 𝔟.r C.L) (hαa : 2 * ((C.L : ℝ) ^ 2 * α₂) ≤ a)
    (hplaq : ∀ j ≤ n, ∀ (x : Site C.size) (μ ν : Fin 4), plaqCorners x μ ν ⊆ Y₁ ∩ W' ∩ (ℓ.labelSeqOn 𝔟 Y₁).Ω j → (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, Disjoint (plaqCorners x μ ν) (ℓ.componentInterior X 2)) →
      (plaqDev Z.field₂ (x, μ, ν) : ℝ) ≤ α₂ * (C.spacing 0 / C.spacing j) ^ 2) :
    IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) (Y₁ ∩ W') (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data a := by
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  -- the data on the bonds of the layers of the label, and elsewhere
  have hdata {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) : (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data i b.1 b.2 = ℓ.gluedLabelData P 𝒳 Y₁ Z.oldField Z.labelData (Data.averages 𝔟.hr Z.base) i b.1 b.2 :=
    Data.piecewise_apply_of_mem hi hb
  have hdata' {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∉ ℓ.toDomainSeq.layerBonds i hi) : (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data i b.1 b.2 = Data.averages 𝔟.hr Z.field₂ i b.1 b.2 :=
    Data.piecewise_apply_of_notMem hi hb
  refine isRegularData_labelSeqOn_of_componentsIn h𝔟 hK hL hW' hlabel (fun X hX i hi b hb hbI ↦ ?_) fun j hj p hp hpY hpI ↦ ?_
  · -- inside a component
    have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ := (mem_componentsIn.1 hX).2
    have hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi := DomainSeq.mem_layerBonds_of_localisedSeq (ℓ.Ω_of_lt _ n.lt_succ_self) hb
      (Scales.bondsWithin_mono ((componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le le_rfl).trans (minimalDomain_mono hXY n)) hbI)
    rw [hdata hbℓ]
    by_cases hF : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1)
    · rw [gluedLabelData_of_mem_chainNbhd hF]
      exact hold X hX i hi b hbℓ hbI hF
    · exact h𝒳.gluedLabelData_of_mem_componentInterior hX hF hbI
  · -- away from the sets `X^{∼-2}` the data are the averages of the second configuration
    obtain ⟨hlt, ⟨z, hz, hzΩ⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
    have hcells : C.plaqCells hj p ⊆ Y₁ ∩ W' := hcol.plaqCells_subset_of_plaqCornerSites_subset hRM hlt.ne hpY hz hzΩ
    have hnot {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi (C.plaqCells hj p)) : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) := fun X hX h ↦ by
      obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
      exact (Scales.mem_bondsMeeting.1 h).elim (hpI X hX _ hb₁) (hpI X hX _ hb₂)
    have hE : ∀ i (hi : i ≤ C.k), i ≤ j → ∀ b ∈ C.bondsWithin i hi (C.plaqCells hj p), (ℓ.thirdLink P 𝒳 𝔟 Y₁ Z).data i b.1 b.2 = Data.averages 𝔟.hr Z.field₂ i b.1 b.2 := fun i hi _ b hb ↦ by
      by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
      · have hU := havg i hi b hbℓ (Scales.bondsWithin_mono hcells hb) (hnot hb)
        rw [hdata hbℓ]
        refine h𝒳.gluedLabelData_eq (fun hF ↦ ?_) (fun X hX hbI ↦ (hshell X hX i hi b hbℓ hbI (hnot hb X hX)).trans hU) fun _ ↦ hU
        have key {x : Site C.size} (hx : x ∈ ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) : ∃ X ∈ ℓ.componentsIn 𝒳 Y₁, x ∈ ℓ.componentInterior X 2 := by
          obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx
          exact ⟨X, hX, (h𝒳 X (mem_componentsIn.1 hX).1).oldNbhd_one_subset_componentInterior_two hxX⟩
        rcases Scales.mem_bondsMeeting.1 hF with h | h
        · obtain ⟨X, hX, hxX⟩ := key h
          exact absurd (Scales.mem_bondsMeeting.2 (.inl hxX)) (hnot hb X hX)
        · obtain ⟨X, hX, hxX⟩ := key h
          exact absurd (Scales.mem_bondsMeeting.2 (.inr hxX)) (hnot hb X hX)
      · exact hdata' hbℓ
    rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 (eqOnBondsIn_dataPlaqField_of_eqOn_plaqCells (hr := 𝔟.hr) (D := ℓ.labelSeqOn 𝔟 Y₁) hE)), dataPlaqField_averages]
    have hjn : j ≤ n := (ℓ.labelSeqOn 𝔟 Y₁).le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hzΩ
    have hdisj {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ C.plaqCells hj p) : ∀ X ∈ ℓ.componentsIn 𝒳 Y₁, Disjoint (plaqCorners x μ ν) (ℓ.componentInterior X 2) := fun X hX ↦ disjoint_left.2 fun y hy ↦ hpI X hX y (hx hy)
    cases j with
    | zero =>
      refine (plaqDev_fieldAverage_zero_le C.toScales 𝔟.hr (W := C.plaqCells hj p) (V := Z.field₂) (α := α₂) (fun x μ ν hx ↦ ?_) p (C.plaqCornerSites_subset_plaqCells hj p)).trans ?_
      · have h := hplaq 0 (Nat.zero_le n) x μ ν (subset_inter (hx.trans hcells) (by rw [DomainSeq.Ω_zero]; exact subset_univ _)) (hdisj hx)
        rwa [div_self (C.spacing_pos 0).ne', one_pow, mul_one] at h
      · have h := le_mul_of_one_le_left hα hL₁
        linarith only [h, hαa, hα]
    | succ i =>
      have hcellsΩ : C.plaqCells hj p ⊆ (ℓ.labelSeqOn 𝔟 Y₁).Ω i :=
        DomainSeq.plaqCells_subset_Ω_of_mem_Ω_succ (ℓ.labelSeqOn 𝔟 Y₁) hRM hj hlt.ne (C.plaqCornerSites_subset_plaqCells hj p hz) hzΩ
      refine (plaqDev_fieldAverage_le_two_mul_of_cells C.toScales 𝔟.hr hj (C.isUnion_plaqCells hj p) le_rfl (V := Z.field₂) (α := (C.L : ℝ) ^ 2 * α₂) (by positivity) hαc (fun x μ ν hx ↦ ?_) p (C.plaqCornerSites_subset_plaqCells hj p)).trans hαa
      refine (hplaq i ((Nat.le_succ i).trans hjn) x μ ν (subset_inter (hx.trans hcells) (hx.trans hcellsΩ)) (hdisj hx)).trans_eq ?_
      rw [← C.toScales.spacing_zero_div_succ_sq_mul i]
      ring

end CoreLean.WilsonLoop

end
