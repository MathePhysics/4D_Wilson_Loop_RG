module

public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.LinkStepAverages
public import CoreLean.WilsonLoop.Core.PlainOperationCut

@[expose] public section

/-!
# The averages on the layers which the cut of the components adds

Let `Y₁°` be a domain of a chain without the interiors of the treated components (Core, the proof of `lem:chain-far`). The sequence of the label localised to `Y₁°` has layers in the outer cubes of the components which the sequence localised to the domain does not have. On their bonds the averages of two fields in the axial gauge are close, if they are close on the layers of the localised sequence.

* `Label.AreSmallOld.mem_Ω_of_cut`: a bond of a new layer lies deep in a component, where the last domain of the label contains the cut domain.
* `Label.AreSmallOld.exists_isMoveOn_averages_plainCut`: **the averages on the layers of the cut domain**.

## References

* Core, `lem:chain-far`, "The domain of the third link", `cor:axial-straight`.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes AverageHolo SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (Site C.size)}

/-- **A bond of a layer which the cut adds lies deep in a component** (Core, the proof of `lem:chain-far`, "The cut bonds lie within `(4M_c + 1)a_n` of the sets `X⁻`"): its scale is smaller than `n`, and the points of the cut domain within `2a_n` of it lie in the last domain of the sequence of the label localised to `Y`. -/
theorem Label.AreSmallOld.mem_Ω_of_cut (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
    (hY : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).layerBonds i hi) (hn : b ∉ (ℓ.labelSeqOn 𝔟 Y).layerBonds i hi) :
    i < n ∧ ∀ w ∈ ℓ.plainCut 𝒳 Y, dinf ((C.cells i hi).centre b.2) w ≤ 2 * C.L ^ n → w ∈ (ℓ.labelSeqOn 𝔟 Y).Ω n := by
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hmono (j : ℕ) : (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).Ω j ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω j :=
    DomainSeq.localisedSeq_Ω_mono (D := ℓ.toDomainSeq) (D' := ℓ.toDomainSeq) (fun _ ↦ subset_rfl) sdiff_subset j
  obtain ⟨h₁, h₂, h₃⟩ := (DomainSeq.mem_layerBonds _).1 hb
  obtain ⟨z, hz, hzY, hzc⟩ : ∃ z : Site C.size, dinf ((C.cells i hi).centre b.2) z ≤ C.L ^ n ∧ z ∈ (ℓ.labelSeqOn 𝔟 Y).Ω (i + 1) ∧ z ∉ (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).Ω (i + 1) := by
    by_contra h
    push Not at h
    refine hn ((DomainSeq.mem_layerBonds _).2 ⟨h₁.imp (fun h' ↦ hmono i h') (fun h' ↦ hmono i h'), fun h' ↦ h₂ (h _ (by simp) h'), fun h' ↦ h₃ (h _ ?_ h')⟩)
    exact ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans (Nat.pow_le_pow_right C.L_pos hin)
  have hin' : i + 1 ≤ n := by
    by_contra h
    rw [Label.labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt (not_le.1 h)] at hzY
    exact Finset.notMem_empty z hzY
  refine ⟨hin', fun w hw hwd ↦ ?_⟩
  simp only [Label.labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hin', mem_inter] at hzY hzc
  -- a deleted point near the bond
  have hnd : ¬ DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ (i + 1)) (Y \ ℓ.plainCut 𝒳 Y) {z} := fun h ↦
    hzc ⟨hzY.1, subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 hzY.2) h (mem_singleton_self z)⟩
  obtain ⟨y, hy, hyz⟩ : ∃ y ∈ Y \ ℓ.plainCut 𝒳 Y, dinf y z ≤ minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ (i + 1) := exists_dinf_le_of_not_distGE hnd
  obtain ⟨hyY, hycut⟩ := mem_sdiff.1 hy
  have hyU : y ∈ 𝒳.biUnion fun X ↦ (C.pi n ℓ.ord_le).unionSites (shrink 1 X) := by_contra fun h ↦ hycut (mem_sdiff.2 ⟨hyY, h⟩)
  obtain ⟨X, hX, hyX⟩ := mem_biUnion.1 hyU
  have hyX' : y ∈ (C.pi n ℓ.ord_le).unionSites X := CubeGrid.unionSites_mono (shrink_subset 1 X) hyX
  have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y := hY X hX ⟨y, mem_inter.2 ⟨hyX', hyY⟩⟩
  have hsep : DistGE (1 * (C.pi n ℓ.ord_le).side) ((C.pi n ℓ.ord_le).unionSites (shrink 1 X)) ((C.pi n ℓ.ord_le).unionSites X)ᶜ := CubeGrid.distGE_unionSites_shrink (C.pi n ℓ.ord_le) X 1
  -- the distances
  have hm : 12 * C.L ^ 𝔟.eMc * C.L ^ n ≤ (C.pi n ℓ.ord_le).side := 𝔟.twelve_mul_le_pi_side hL ℓ.ord_le
  have hd₁ : minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ (i + 1) ≤ 4 * C.L ^ 𝔟.eMc * C.L ^ (i + 1) := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le (i + 1)
  have hdn : minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ n ≤ 4 * C.L ^ 𝔟.eMc * C.L ^ n := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
  have hs : 4 * C.L ^ 𝔟.eMc * C.L ^ (i + 1) ≤ 4 * C.L ^ 𝔟.eMc * C.L ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hin')
  have hl : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos 𝔟.eMc)
  have hyw : dinf y w ≤ 7 * (C.L ^ 𝔟.eMc * C.L ^ n) := by
    have t₁ := dinf_triangle y z w
    have t₂ := dinf_triangle z ((C.cells i hi).centre b.2) w
    rw [dinf_comm z ((C.cells i hi).centre b.2)] at t₂
    simp only [mul_assoc] at hd₁ hs
    omega
  have hfar (v : Site C.size) (hv : v ∈ ((C.pi n ℓ.ord_le).unionSites X)ᶜ) : 5 * (C.L ^ 𝔟.eMc * C.L ^ n) + 1 ≤ dinf v w := by
    have t₁ := hsep y hyX v hv
    have t₂ := dinf_triangle y w v
    rw [dinf_comm w v] at t₂
    have hp : 0 < C.L ^ 𝔟.eMc * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    simp only [mul_assoc] at hm
    omega
  have hwX : w ∈ (C.pi n ℓ.ord_le).unionSites X := by
    by_contra h
    have := hfar w (mem_compl.2 h)
    rw [dinf_self] at this
    omega
  rw [Label.labelSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  refine mem_inter.2 ⟨?_, minimalDomain_mono hXY n (subset_minimalDomain_of_distGE (by have := 𝔟.heMc; have := ℓ.ord_le; omega) (A := {w}) (fun v hv u hu ↦ ?_) (mem_singleton_self w))⟩
  · by_contra h
    have h₂ : w ∈ ℓ.componentInterior X 2 := (h𝒳 X hX).unionSites_sdiff_Ω_eq_componentInterior_two.subset (mem_sdiff.2 ⟨hwX, h⟩)
    exact (mem_sdiff.1 hw).2 (mem_biUnion.2 ⟨X, hX, CubeGrid.unionSites_mono (shrink_anti_left one_le_two X) (Label.componentInterior_subset_unionSites_shrink X h₂)⟩)
  · rw [mem_singleton.1 hu]
    have h := hfar v hv
    simp only [mul_assoc] at hdn
    omega

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **The averages on the layers of the cut domain** (Core, the proof of `lem:chain-far`, "The domain of the third link", with `cor:axial-straight`): there are `c > 0` and `A ≥ 1`, depending on `G`, `r_G`, and `L` only, with the following property. Let `U` and `F` be in the axial gauge, `U` with plaquettes of at most `α` in the units of the label on the cut domain and `F` regular with `α` on the whole domain. If the averages of `F` are within `δ` of those of `U` on the bonds of the localised sequence in the cut domain, they are moves of those of `U` by at most `A(α + δ)` on the layers of the sequence localised to the cut domain. -/
theorem Label.exists_isMoveOn_averages_plainCut (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃C : CubeSystem⦄, C.L = L → ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄, ℓ.AreSmallOld P 𝒳 → 28 ≤ C.L → ∀ (𝔟 : BoundaryParams C G) ⦃Y T : Finset (Site C.size)⦄,
      2 * C.L ≤ 27 * C.L ^ 𝔟.eMc → (C.cells n ℓ.ord_le).IsUnion Y → (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y) → ℓ.Ω 1 ⊆ T →
      (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).ContainsLayerBlocks (ℓ.plainCut 𝒳 Y ∩ T) →
      ∀ ⦃U F : GField G C.size⦄ ⦃α δ : ℝ⦄, 0 ≤ α → 0 ≤ δ → α + δ ≤ c → ℓ.toDomainSeq.PlaqDevLE (ℓ.plainCut 𝒳 Y ∩ T) α U → restrict (Y ∩ T) F ∈ regularFields (ℓ.labelSeqOn 𝔟 Y) (Y ∩ T) hG α →
      (∀ x ∈ ℓ.plainCut 𝒳 Y ∩ T, ∀ m < (ℓ.labelSeqOn 𝔟 Y).toDomSeq.sc x, (TransportRule.mean C.toScales hr hG).chainStep hr U m x = 1) →
      (∀ x ∈ ℓ.plainCut 𝒳 Y ∩ T, ∀ m < (ℓ.labelSeqOn 𝔟 Y).toDomSeq.sc x, (TransportRule.mean C.toScales hr hG).chainStep hr F m x = 1) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.labelSeqOn 𝔟 Y).layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.plainCut 𝒳 Y ∩ T) → bondDeviation (fieldAverage C.toScales hr i hi F) (fieldAverage C.toScales hr i hi U) b ≤ ENNReal.ofReal δ) →
      ∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).layerBonds i hi ∩ C.bondsWithin i hi (ℓ.plainCut 𝒳 Y ∩ T)) ((Data.averages hr U).toComplex i) (A * (α + δ)) (C.complexAverages F.toConfig i) := by
  obtain ⟨Cs, hCs, cs, hcs, H₁⟩ := exists_bondDeviation_fieldAverage_le_of_chainStep_eq_one (N := N) (G := G) hr hG
  obtain ⟨c₂, hc₂, H₂⟩ := DomainSeq.exists_averagesAgree_of_mem_regularFields (N := N) (G := G) hr L
  have hrp : 0 < r := hr.pos
  have hCs₀ : 0 < 2 * Cs + 1 := by linarith only [hCs]
  refine ⟨min (min cs c₂) (r / (2 * Cs + 1)), 2 * (2 * Cs + 1), lt_min (lt_min hcs hc₂) (div_pos hrp hCs₀), by linarith only [hCs], ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔟 Y T hRM hYu hY hT hcont U F α δ hα hδ hαδ hU hF hax hax' hlay i hi b hb
  obtain ⟨hbl, hbW⟩ := mem_inter.1 hb
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hαs : α ≤ cs := by linarith only [hαδ.trans ((min_le_left _ _).trans (min_le_left _ _)), hδ]
  have hα₂ : α ≤ c₂ := by linarith only [hαδ.trans ((min_le_left _ _).trans (min_le_right _ _)), hδ]
  have hαr : (2 * Cs + 1) * (α + δ) ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hCs₀).1 (hαδ.trans (min_le_right _ _))
  have hCα : 0 ≤ Cs * α := mul_nonneg (by linarith only [hCs]) hα
  have hCδ : 0 ≤ Cs * δ := mul_nonneg (by linarith only [hCs]) hδ
  have hmono (j : ℕ) : (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).Ω j ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω j :=
    DomainSeq.localisedSeq_Ω_mono (D := ℓ.toDomainSeq) (D' := ℓ.toDomainSeq) (fun _ ↦ subset_rfl) sdiff_subset j
  have hWW : ℓ.plainCut 𝒳 Y ∩ T ⊆ Y ∩ T := inter_subset_inter_right sdiff_subset
  have hcutu : (C.cells n ℓ.ord_le).IsUnion (ℓ.plainCut 𝒳 Y) := Label.plainCut_isUnion (g := C.cells n ℓ.ord_le) (by rw [C.pi_side]; exact Dvd.intro_left C.M rfl) hYu
  -- the deviation of the averages
  have key : bondDeviation (fieldAverage C.toScales hr i hi F) (fieldAverage C.toScales hr i hi U) b ≤ ENNReal.ofReal ((2 * Cs + 1) * (α + δ)) := by
    by_cases hbY : b ∈ (ℓ.labelSeqOn 𝔟 Y).layerBonds i hi
    · exact (hlay i hi b hbY hbW).trans (ENNReal.ofReal_le_ofReal (by linarith only [hCα, hCδ, hα, hδ]))
    obtain ⟨hin, hΩ⟩ := h𝒳.mem_Ω_of_cut hL 𝔟 hY hbl hbY
    -- the two cells of the order `n`
    obtain ⟨g, hg⟩ : ∃ g : CubeGrid C.size, g = C.cells n ℓ.ord_le := ⟨_, rfl⟩
    have hside : g.side = C.L ^ n := by rw [hg]; rfl
    obtain ⟨R, hR⟩ : ∃ R : Finset (Site C.size), R = g.sites (g.cubeOf ((C.cells i hi).centre b.2)) ∪ g.sites (g.cubeOf ((C.cells i hi).centre (b.2 + unit _ b.1))) := ⟨_, rfl⟩
    have hRu : (C.cells n ℓ.ord_le).IsUnion R := by
      rw [hR, ← hg]
      exact (CubeGrid.isUnion_sites _).union (CubeGrid.isUnion_sites _)
    have hRcut : R ⊆ ℓ.plainCut 𝒳 Y := by
      rw [hR, hg]
      exact union_subset (hcutu _ (mem_inter.1 hb₁).1) (hcutu _ (mem_inter.1 hb₂).1)
    have hRd (w : Site C.size) (hw : w ∈ R) : dinf ((C.cells i hi).centre b.2) w ≤ 2 * C.L ^ n := by
      rw [hR] at hw
      rcases mem_union.1 hw with h | h
      · have h' := CubeGrid.dinf_le_side_sub_one (CubeGrid.mem_sites.1 h).symm
        rw [hside] at h'
        omega
      · have h' := CubeGrid.dinf_le_side_sub_one (CubeGrid.mem_sites.1 h).symm
        have h'' : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ n := ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans (Nat.pow_le_pow_right C.L_pos hin.le)
        have t := dinf_triangle ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) w
        rw [hside] at h'
        omega
    have hRΩ : R ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω n := fun w hw ↦ hΩ w (hRcut hw) (hRd w hw)
    have hRℓ : R ⊆ ℓ.Ω n := hRΩ.trans (DomainSeq.localisedSeq_Ω_subset (D := ℓ.toDomainSeq) n)
    have hRT : R ⊆ T := hRℓ.trans ((ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hin)).trans hT)
    have hRW : R ⊆ ℓ.plainCut 𝒳 Y ∩ T := subset_inter hRcut hRT
    have hsc (x : Site C.size) (hx : x ∈ R) (m : ℕ) (hm : m < n) : m < (ℓ.labelSeqOn 𝔟 Y).toDomSeq.sc x :=
      hm.trans_le (((ℓ.labelSeqOn 𝔟 Y).toDomSeq.mem_iff x n).1 ((ℓ.labelSeqOn 𝔟 Y).mem_toDomSeq_Ω.2 (hRΩ hx)))
    have hFp : (ℓ.labelSeqOn 𝔟 Y).PlaqDevLE (Y ∩ T) α F := ((restrict_mem_regularFields_iff (D := ℓ.labelSeqOn 𝔟 Y) (W := Y ∩ T) (hG := hG) (α := α) F).1 hF).1
    have h := H₁ (S := C.toScales) .mean (j := n) ℓ.ord_le (R := R) hRu F U (α := α) (α' := α) hα hαs hα hαs
      (fun x ν ρ hx ↦ hFp.plaqDev_le hα ℓ.ord_le (hx.trans (subset_inter (hRW.trans hWW) hRΩ)))
      (fun x ν ρ hx ↦ hU.plaqDev_le hα ℓ.ord_le (hx.trans (subset_inter hRW hRℓ)))
      (fun x hx m hm ↦ hax' x (hRW hx) m (hsc x hx m hm)) (fun x hx m hm ↦ hax x (hRW hx) m (hsc x hx m hm)) (d := ENNReal.ofReal δ) (fun c hc ↦ ?_) (i := i) hin.le b ?_ ?_
    · refine h.trans ?_
      rw [← ENNReal.ofReal_add hCα hδ, ← ENNReal.ofReal_add (add_nonneg hCα hδ) hCα]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hCα, hCδ, hα, hδ])
    · obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
      have hc₁' := CubeGrid.mem_pointsIn.1 hc₁
      have hc₂' := CubeGrid.mem_pointsIn.1 hc₂
      refine hlay n ℓ.ord_le c ((DomainSeq.mem_layerBonds _).2 ⟨.inl (hRΩ hc₁'), ?_, ?_⟩) (Scales.mem_bondsWithin.2 ⟨hRW hc₁', hRW hc₂'⟩)
      · rw [Label.labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
        exact Finset.notMem_empty _
      · rw [Label.labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
        exact Finset.notMem_empty _
    · rw [hR]
      exact mem_union_left _ (CubeGrid.mem_sites.2 rfl)
    · rw [hR]
      exact mem_union_right _ (CubeGrid.mem_sites.2 rfl)
  -- the move
  have hag : (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).AveragesAgree hr (ℓ.plainCut 𝒳 Y ∩ T) F :=
    H₂ (S := C.toScales) hCL (ℓ.labelSeqOn 𝔟 Y) (D' := ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)) hRM hα hα₂ hF fun j hj c hc hcW ↦ by
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hcW
      exact ⟨Scales.mem_bondsMeeting.2 (((DomainSeq.mem_layerBonds _).1 hc).1.imp (fun h ↦ hmono j h) (fun h ↦ hmono j h)), (hcont j hj c hc h₁ h₂).trans hWW⟩
  obtain ⟨B, hB, hVB⟩ : ∃ B : GaugeGroup.LieSpace hG, ‖GaugeGroup.LieSpace.val B‖ ≤ 2 * ((2 * Cs + 1) * (α + δ)) ∧ fieldAverage C.toScales hr i hi F b.1 b.2 = GaugeGroup.LieSpace.expChart B * fieldAverage C.toScales hr i hi U b.1 b.2 :=
    exists_eq_expChart_mul_of_bondDeviation_le hr hG (mul_nonneg hCs₀.le (add_nonneg hα hδ)) hαr key
  refine ⟨GaugeGroup.LieSpace.val B, G.lie_subset_lieC (GaugeGroup.LieSpace.val_mem B), hB.trans_eq (by ring), ?_⟩
  rw [Scales.complexAverages_of_le (S := C.toScales) F.toConfig hi, hag i hi b hbl hbW, hVB, Data.toComplex_apply, Data.averages_apply_of_le hr U hi]
  rfl

end CoreLean.WilsonLoop

end
