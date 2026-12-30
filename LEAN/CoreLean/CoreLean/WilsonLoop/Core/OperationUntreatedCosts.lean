module

public import CoreLean.WilsonLoop.Core.LabelNumbers
public import CoreLean.WilsonLoop.Core.OperationRelicSupport
public import CoreLean.WilsonLoop.Core.RelativeFactor
public import CoreLean.WilsonLoop.Core.ROperationNewTerm

/-!
# An untreated component after an operation

An operation changes the label and the data in the components which it treats only, and these are far from the other components.  So the costs of the relative factor of an untreated component and its
minimal configurations are the old ones (Core, `BALABAN_CORE.tex`, the proofs of `lem:untreated-factor` and `lem:second-class-factor`).

* `Label.RChoice.TreatsSmallOld.notMem_region_of_near`: the sites within seven cubes of an untreated component lie in no treated component.
* `Label.componentConfigs_rLabel_subset`: the configurations of the component at the new data are configurations at the old data.
* `ROperationData.numbersCost_rNewTerm`, `boundaryCost_rNewTerm`, `cellCost_rNewTerm`: the three costs.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- A site of an enlargement of a set lies near the set. -/
theorem CubeGrid.exists_dinf_le_of_mem_enlargeSites {m : ℕ} [NeZero m] {g : CubeGrid m} {k : ℕ} {S : Finset (Site m)} {x : Site m} (hx : x ∈ g.enlargeSites k S) :
    ∃ y ∈ S, dinf x y ≤ (k + 1) * g.side := by
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hx)
  obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
  exact ⟨y, hy, dinf_le_of_near hcx.symm⟩

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice} {hLR : 27 < C.L * C.R n} {x : Site C.size}

/-- **The sites within seven cubes of an untreated component lie in no treated component.** -/
theorem RChoice.TreatsSmallOld.notMem_region_of_near (hρ : ρ.TreatsSmallOld P) (hP : 8 ≤ P.width) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated)
    {y : Site C.size} (hy : y ∈ (C.pi n ℓ.ord_le).unionSites Y) (h : dinf x y ≤ 7 * (C.r n ℓ.ord_le).side) : x ∉ ρ.region :=
  hρ.notMem_region_of_dinf_le hY hYt hy (h.trans (Nat.mul_le_mul_right _ (by omega)))

theorem RChoice.mem_rLabel_Ω_iff (hx : x ∉ ρ.region) {j : ℕ} : x ∈ (ℓ.rLabel ρ hLR).Ω j ↔ x ∈ ℓ.Ω j := by
  have h := Finset.ext_iff.1 (rLabel_agreeIn ρ hLR j).1 x
  simpa [hx] using h

theorem RChoice.mem_rLabel_Λ_iff (hx : x ∉ ρ.region) {j : ℕ} : x ∈ (ℓ.rLabel ρ hLR).Λ j ↔ x ∈ ℓ.Λ j := by
  have h := Finset.ext_iff.1 (rLabel_agreeIn ρ hLR j).2.1 x
  simpa [hx] using h

/-- The regions of large fields in an untreated component are the old ones. -/
theorem RChoice.TreatsSmallOld.Z_rLabel_inter (hρ : ρ.TreatsSmallOld P) (hP : 8 ≤ P.width) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated)
    {S : Finset (Site C.size)} (hS : S ⊆ (C.pi n ℓ.ord_le).unionSites Y) (j : ℕ) : (ℓ.rLabel ρ hLR).Z j ∩ S = ℓ.Z j ∩ S := by
  ext x
  rw [mem_inter, mem_inter]
  refine and_congr_left fun hx ↦ ?_
  rw [Z, Z, mem_compl, mem_compl, RChoice.mem_rLabel_Λ_iff (hρ.notMem_region_of_near hP hY hYt (hS hx) (by simp))]

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data of an untreated component after an operation are the old ones** (Core, `def:r-operation`(ii)), on the bonds of the layers with an end in the component. -/
theorem IsComponentData.of_rLabel (hρ : ρ.TreatsSmallOld P) (hP : 8 ≤ P.width) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) {V V' : Data G C.toScales} {Vn : GField G (C.cellNum n)}
    (hVV' : (ℓ.rLabel ρ hLR).IsComponentData Y (ρ.newData V Vn) V') : ℓ.IsComponentData Y V V' := by
  intro k hk b hb
  obtain ⟨hb1, hb2⟩ := mem_inter.1 hb
  have hside : (C.cells k (hk.trans ℓ.ord_le)).side ≤ (C.r n ℓ.ord_le).side :=
    Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos ((C.cells_side_dvd_r _).trans (C.r_side_dvd_r_of_le hk ℓ.ord_le))
  have hends : (C.cells k (hk.trans ℓ.ord_le)).centre b.2 ∉ ρ.region ∧ (C.cells k (hk.trans ℓ.ord_le)).centre (b.2 + unit _ b.1) ∉ ρ.region := by
    have h1 : dinf _ _ ≤ (C.r n ℓ.ord_le).side := ((C.cells k (hk.trans ℓ.ord_le)).dinf_centre_add_unit_le b.2 b.1).trans hside
    have h2 : (C.r n ℓ.ord_le).side ≤ 7 * (C.r n ℓ.ord_le).side := Nat.le_mul_of_pos_left _ (by norm_num)
    rcases Scales.mem_bondsMeeting.1 hb2 with h | h
    · exact ⟨hρ.notMem_region_of_near hP hY hYt h (by simp), hρ.notMem_region_of_near hP hY hYt h ((dinf_comm _ _).trans_le (h1.trans h2))⟩
    · exact ⟨hρ.notMem_region_of_near hP hY hYt h (h1.trans h2), hρ.notMem_region_of_near hP hY hYt h (by simp)⟩
  have hb1' : b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds k (hk.trans ℓ.ord_le) := by
    rw [DomainSeq.mem_layerBonds] at hb1 ⊢
    change ((_ ∈ (ℓ.rLabel ρ hLR).Ω k) ∨ (_ ∈ (ℓ.rLabel ρ hLR).Ω k)) ∧ _ ∉ (ℓ.rLabel ρ hLR).Ω (k + 1) ∧ _ ∉ (ℓ.rLabel ρ hLR).Ω (k + 1)
    rw [RChoice.mem_rLabel_Ω_iff hends.1, RChoice.mem_rLabel_Ω_iff hends.2, RChoice.mem_rLabel_Ω_iff hends.1, RChoice.mem_rLabel_Ω_iff hends.2]
    exact hb1
  refine (hVV' k hk b (mem_inter.2 ⟨hb1', hb2⟩)).trans ?_
  rcases eq_or_ne k n with rfl | hkn
  · refine RChoice.newData_self_of_notMem fun h ↦ ?_
    exact (Scales.mem_bondsMeeting.1 h).elim hends.1 hends.2
  · rw [RChoice.newData_of_ne hkn]

/-- **The configurations of an untreated component after the operation** are configurations at the old data. -/
theorem componentConfigs_rLabel_subset (hρ : ρ.TreatsSmallOld P) (hP : 8 ≤ P.width) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated)
    {c : DensityConstants C G} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} (V : Data G C.toScales) (Vn : GField G (C.cellNum n)) :
    (ℓ.rLabel ρ hLR).componentConfigs Y c heM₁ a (ρ.newData V Vn) ⊆ ℓ.componentConfigs Y c heM₁ a V := by
  rintro U ⟨e, he, D, W, V', U', hMc, hW, hD, hV', hVV', hU', hax, rfl⟩
  have hnb : ∀ x ∈ ℓ.componentNbhd Y 1, x ∉ ρ.region := fun x hx ↦ by
    obtain ⟨y, hy, h⟩ := exists_dinf_le_of_mem_enlargeSites hx
    exact hρ.notMem_region_of_near hP hY hYt hy (h.trans (Nat.mul_le_mul_right _ (by norm_num)))
  refine mem_componentConfigs hMc W (Subset.trans ?_ hW) (fun j ↦ ?_) hV' (IsComponentData.of_rLabel hρ hP hY hYt hVV') hU' hax
  · -- the support does not decrease
    refine inter_subset_inter Subset.rfl ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [(ℓ.rLabel ρ hLR).supportPlus_of_ord_eq_zero h0]
      exact fun x _ ↦ mem_univ x
    · rw [ℓ.supportPlus_of_one_le h0, (ℓ.rLabel ρ hLR).supportPlus_of_one_le h0, rLabel_Ω_of_le _ _ h0]
      exact unionSites_mono (enlargeIter_mono (inner_mono subset_union_left) 2)
  · refine (hD j).trans ?_
    ext x
    rw [mem_inter, mem_inter]
    exact and_congr_left fun hx ↦ RChoice.mem_rLabel_Ω_iff (hLR := hLR) (hnb x hx)

end Label

/-! ### The costs -/

namespace DensityTerm.ComponentForm.ROperationData

open CoreTerm

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
  {hL : 28 ≤ C.L} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {c : DensityConstants C G} {ρ : t.label.RChoice} {w : f.RWeights P ρ} {F : f.RSpace P hL ρ → ℂ} {hF : Measurable F}
  {𝒜 : TermAction N C (RPending f P ρ)} {Q : Set (f.RSpace P hL ρ)} {hQ : MeasurableSet Q} (hρ : ρ.TreatsSmallOld P.toOperationParams) (hP : 8 ≤ P.width)
  {Y : Finset (C.pi n t.label.ord_le).Idx} (hY : Y ∈ t.label.largeComponents) (hYt : Y ∉ ρ.treated)
include hρ hP hY hYt

/-- **The cost of the boundary terms** of an untreated component is the old one. -/
theorem boundaryCost_rNewTerm : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).boundaryCost c ((C.pi n t.label.ord_le).unionSites Y) = t.boundaryCost c ((C.pi n t.label.ord_le).unionSites Y) := by
  unfold boundaryCost
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  have h : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Z (j + 1) ∩ (C.pi n t.label.ord_le).unionSites Y = t.label.Z (j + 1) ∩ (C.pi n t.label.ord_le).unionSites Y :=
    hρ.Z_rLabel_inter (hLR := C.lt_L_mul_R_of_le_L hL n) hP hY hYt Subset.rfl _
  rw [h]

/-- The points of the layers near an untreated component are the old ones. -/
theorem layerCount_rNewTerm (i : ℕ) (hi : i ≤ n) {S : Finset (Site C.size)} (hS : S ⊆ (C.pi n t.label.ord_le).unionSites Y) :
    (D.rNewTerm hL r c w F hF 𝒜 Q hQ).layerCount i (hi.trans t.label.ord_le) S = t.layerCount i (hi.trans t.label.ord_le) S := by
  unfold layerCount
  refine congrArg card (Finset.ext fun z ↦ ?_)
  rw [mem_filter, mem_filter]
  refine and_congr_left fun h ↦ ?_
  obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 h
  have hside : (C.cells i (hi.trans t.label.ord_le)).side ≤ (C.r n t.label.ord_le).side :=
    Nat.le_of_dvd (C.r n t.label.ord_le).side_pos ((C.cells_side_dvd_r _).trans (C.r_side_dvd_r_of_le hi t.label.ord_le))
  have hzx : dinf ((C.cells i (hi.trans t.label.ord_le)).centre z) x ≤ 7 * (C.r n t.label.ord_le).side := by
    have h1 := dinf_le_of_near (g := C.cells i (hi.trans t.label.ord_le)) (r := 0) (x := (C.cells i (hi.trans t.label.ord_le)).centre z) (y := x) (by
      rw [cubeOf_centre, mem_singleton.1 (mem_unionSites.1 hx)]
      exact near_refl _ _)
    omega
  have hz := hρ.notMem_region_of_near hP hY hYt (hS hxS) hzx
  rw [mem_pointsIn, mem_pointsIn, mem_sdiff, mem_sdiff]
  exact and_congr (Label.RChoice.mem_rLabel_Ω_iff (hLR := C.lt_L_mul_R_of_le_L hL n) hz) (not_congr (Label.RChoice.mem_rLabel_Ω_iff (hLR := C.lt_L_mul_R_of_le_L hL n) hz))

/-- **The cost of the cells** of an untreated component is the old one. -/
theorem cellCost_rNewTerm (E₁ β' : ℝ) (ĝ : ℕ → ℝ) : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).cellCost c ((C.pi n t.label.ord_le).unionSites Y) E₁ β' ĝ =
    t.cellCost c ((C.pi n t.label.ord_le).unionSites Y) E₁ β' ĝ := by
  unfold cellCost
  refine congrArg₂ (· + ·) (congrArg _ (sum_congr rfl fun j _ ↦ ?_)) (congrArg _ (sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_))
  · exact congrArg (fun m : ℕ ↦ _ * (m : ℝ)) (layerCount_rNewTerm hρ hP hY hYt _ j.2 Subset.rfl)
  · have h : (C.pi n t.label.ord_le).unionSites Y ∩ ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Λ (l + 1) \ (C.r (l + 1) (t.label.succ_le_k l)).shrinkSites ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Λ (l + 1)) 1) =
        (C.pi n t.label.ord_le).unionSites Y ∩ (t.label.Λ (l + 1) \ (C.r (l + 1) (t.label.succ_le_k l)).shrinkSites (t.label.Λ (l + 1)) 1) := by
      ext x
      simp only [mem_inter, mem_sdiff]
      refine and_congr_right fun hx ↦ ?_
      have hside : (C.r (l + 1) (t.label.succ_le_k l)).side ≤ (C.r n t.label.ord_le).side := Nat.le_of_dvd (C.r n t.label.ord_le).side_pos (C.r_side_dvd_r_of_le l.2 t.label.ord_le)
      have hnear : ∀ d, Near 1 ((C.r (l + 1) (t.label.succ_le_k l)).cubeOf x) d → ∀ z ∈ (C.r (l + 1) (t.label.succ_le_k l)).sites d, z ∉ ρ.region := fun d hd z hz ↦ by
        have h1 := dinf_le_of_near (g := C.r (l + 1) (t.label.succ_le_k l)) (r := 1) (x := z) (y := x) (by rw [mem_sites.1 hz]; exact hd.symm)
        exact hρ.notMem_region_of_near hP hY hYt hx (by omega)
      refine and_congr (Label.RChoice.mem_rLabel_Λ_iff (hLR := C.lt_L_mul_R_of_le_L hL n) (hnear _ (near_refl _ _) x (mem_sites.2 rfl))) (not_congr ?_)
      simp only [shrinkSites, mem_unionSites, mem_shrink, mem_inner]
      exact forall₂_congr fun d hd ↦ forall₂_congr fun z hz ↦ Label.RChoice.mem_rLabel_Λ_iff (hLR := C.lt_L_mul_R_of_le_L hL n) (hnear d hd z hz)
    rw [h]
    exact congrArg (fun m : ℕ ↦ (m : ℝ)) (layerCount_rNewTerm hρ hP hY hYt _ j.2 inter_subset_left)

omit [NeZero N] [CompactSpace G.carrier] hρ hP hY hYt in
/-- The sites of `□^{∼1}` lie within `2s` of the sites of `□`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.HistorySlot.dinf_le_of_mem_nbhd_one {i : ℕ} (hi : i + 1 ≤ C.k) {q : (C.s (i + 1) hi).Idx} {x : Site C.size}
    (hx : x ∈ (CubeSystem.HistorySlot.last hi q).nbhd 1) : ∃ y ∈ (C.s (i + 1) hi).sites q, dinf x y ≤ 2 * (C.s (i + 1) hi).side := by
  obtain ⟨(m : (C.m (i + 1) hi).Idx), hm, hmx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hx)
  have hd := C.m_side_dvd_s hi
  refine ⟨(C.m (i + 1) hi).centre m, ?_, ?_⟩
  · have h1 : (C.m (i + 1) hi).centre m ∈ (C.m (i + 1) hi).unionSites (CubeGrid.refine (C.m (i + 1) hi) (C.s (i + 1) hi) {q}) :=
      mem_unionSites.2 (by rwa [cubeOf_centre])
    rwa [unionSites_refine hd, unionSites_singleton] at h1
  · have h1 := dinf_le_of_near (g := C.m (i + 1) hi) (r := 1) (x := x) (y := (C.m (i + 1) hi).centre m) (by rw [cubeOf_centre]; exact hmx.symm)
    have h2 := Nat.le_of_dvd (C.s (i + 1) hi).side_pos hd
    omega

/-- **The number of a cube near an untreated component** is the old one, if the old label has no relic regions of the order of the operation. -/
theorem constantAt_rNewTerm (hrel : ∀ q ∈ t.label.relics, q.1 < n) (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ) (j : Fin n) (q : (C.s (j + 1) (t.label.succ_le_k j)).Idx)
    (hq : ¬ Disjoint ((C.s (j + 1) (t.label.succ_le_k j)).unionSites (enlarge {q})) ((C.pi n t.label.ord_le).unionSites Y)) :
    (D.rNewTerm hL r c w F hF 𝒜 Q hQ).constantAt c g op γr j q = t.constantAt c g op γr j q := by
  classical
  obtain ⟨y, hyq, hyY⟩ := not_disjoint_iff.1 hq
  have hside : (C.s (j + 1) (t.label.succ_le_k j)).side ≤ (C.r n t.label.ord_le).side :=
    Nat.le_of_dvd (C.r n t.label.ord_le).side_pos ((C.s_side_dvd_r _).trans (C.r_side_dvd_r_of_le j.2 t.label.ord_le))
  have hcell : (C.cells (j + 1) (t.label.succ_le_k j)).side ≤ (C.r n t.label.ord_le).side :=
    Nat.le_of_dvd (C.r n t.label.ord_le).side_pos ((C.cells_side_dvd_r _).trans (C.r_side_dvd_r_of_le j.2 t.label.ord_le))
  -- the sites within four cubes of `□` lie in no treated component
  have hfar : ∀ x, ∀ z ∈ (C.s (j + 1) (t.label.succ_le_k j)).sites q, dinf x z ≤ 2 * (C.r n t.label.ord_le).side → x ∉ ρ.region := fun x z hz hxz ↦ by
    obtain ⟨q', hq', hnear⟩ := mem_enlarge.1 (mem_unionSites.1 hyq)
    rw [mem_singleton.1 hq'] at hnear
    have h1 := dinf_le_of_near (g := C.s (j + 1) (t.label.succ_le_k j)) (r := 1) (x := z) (y := y) (by rw [mem_sites.1 hz]; exact hnear)
    have h2 := dinf_triangle x z y
    exact hρ.notMem_region_of_near hP hY hYt hyY (by omega)
  have hΩ : ∀ {x}, x ∉ ρ.region → (x ∈ (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Ω (j + 1) ↔ x ∈ t.label.Ω (j + 1)) := fun hx ↦
    Label.RChoice.mem_rLabel_Ω_iff (hLR := C.lt_L_mul_R_of_le_L hL n) hx
  have hfill : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.filledΛ (j + 1) = t.label.filledΛ (j + 1) ∪ ρ.region :=
    Label.filledΛ_rLabel ρ (C.lt_L_mul_R_of_le_L hL n) j.2
  have hnb : ∀ x ∈ (CubeSystem.HistorySlot.last (t.label.succ_le_k j) q).nbhd 1, x ∉ ρ.region := fun x hx ↦ by
    obtain ⟨z, hz, hxz⟩ := CubeSystem.HistorySlot.dinf_le_of_mem_nbhd_one _ hx
    exact hfar x z hz (hxz.trans (Nat.mul_le_mul_left _ hside))
  unfold constantAt
  refine congrArg₂ (· - ·) ?_ ?_
  · -- the number of the step
    change stepNumber c g γr _ q _ ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.filledΛ (j + 1)) = stepNumber c g γr _ q _ (t.label.filledΛ (j + 1))
    unfold stepNumber
    refine congrArg₂ (· - ·) (stepConstantAt_congr c.hG (t.label.succ_le_k j) _ _ _ _ ((Label.isUnion_Ω _ _ j.2).of_dvd (C.cells_side_dvd_pi _)) ((t.label.isUnion_Ω _ j.2).of_dvd (C.cells_side_dvd_pi _))
      ((Label.isUnion_filledΛ _ j.2).of_dvd (C.cells_side_dvd_pi _)) ((t.label.isUnion_filledΛ j.2).of_dvd (C.cells_side_dvd_pi _)) (fun x hx ↦ hΩ (hnb x hx)) fun x hx ↦ ?_) ?_
    · rw [hfill, mem_union]
      exact or_iff_left (hnb x hx)
    · refine congrArg (fun m : ℕ ↦ _ * (m : ℝ)) (congrArg card (Finset.ext fun e ↦ ?_))
      rw [mem_filter, mem_filter]
      refine and_congr_left fun he ↦ ?_
      have h1 : (C.cells (j + 1) (t.label.succ_le_k j)).centre e.2 ∈ (C.s (j + 1) (t.label.succ_le_k j)).sites q := mem_sites.2 he
      have h2 := (C.cells (j + 1) (t.label.succ_le_k j)).dinf_centre_add_unit_le e.2 e.1
      rw [Scales.mem_bondsMeeting, Scales.mem_bondsMeeting]
      exact or_congr (hΩ (hfar _ _ h1 (by simp))) (hΩ (hfar _ _ h1 ((dinf_comm _ _).trans_le (h2.trans (hcell.trans (Nat.le_mul_of_pos_left _ two_pos))))))
  · -- the shares of the relic regions
    have hz := (C.s (j + 1) (t.label.succ_le_k j)).mem_sites.2 ((C.s (j + 1) (t.label.succ_le_k j)).cubeOf_centre q)
    have hz' : (C.s (j + 1) (t.label.succ_le_k j)).centre q ∉ ρ.region := hfar _ _ hz (by simp)
    refine sum_congr (Finset.ext fun p ↦ ?_) fun p hp ↦ ?_
    · rw [mem_filter, mem_filter, Label.mem_relicsAt, Label.mem_relicsAt]
      refine and_congr_left fun hqp ↦ and_congr_left fun _ ↦ ?_
      have hzp := hqp (by rwa [unionSites_singleton])
      refine (Label.mem_rLabel_relics ρ (C.lt_L_mul_R_of_le_L hL n)).trans ⟨?_, fun h ↦ .inr ⟨h, fun h' ↦ hz' (h' hzp)⟩⟩
      rintro (⟨X, hX, rfl⟩ | h)
      · exact absurd (ρ.unionSites_subset_region (mem_sdiff.1 hX).1 hzp) hz'
      · exact h.1
    · obtain ⟨hp1, hp2⟩ := Label.mem_relicsAt.1 (mem_filter.1 hp).1
      have hlt : p.1 ≠ n := (hrel p hp1).ne
      refine congrArg (· / _) ?_
      change Label.Formation.boxConstant op (c.stageNumbers g) c.hG (.operation t.formation ρ _) p = _
      rw [Label.Formation.boxConstant, ite_eq_right hlt]

/-- **The cost of the numbers** of an untreated component is the old one. -/
theorem numbersCost_rNewTerm (hrel : ∀ q ∈ t.label.relics, q.1 < n) (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ) :
    (D.rNewTerm hL r c w F hF 𝒜 Q hQ).numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites Y) = t.numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites Y) := by
  unfold numbersCost
  refine sum_congr rfl fun j _ ↦ ?_
  have h : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Z (j + 1) ∩ (C.pi n t.label.ord_le).unionSites Y = t.label.Z (j + 1) ∩ (C.pi n t.label.ord_le).unionSites Y :=
    hρ.Z_rLabel_inter (hLR := C.lt_L_mul_R_of_le_L hL n) hP hY hYt Subset.rfl _
  rw [h]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [constantAt_rNewTerm hρ hP hY hYt hrel g op γr j q fun h' ↦ (mem_filter.1 hq).2 (h'.mono_right inter_subset_right)]

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop

end
