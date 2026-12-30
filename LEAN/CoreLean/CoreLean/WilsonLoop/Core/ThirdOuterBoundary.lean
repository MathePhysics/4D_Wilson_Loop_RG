module

public import CoreLean.WilsonLoop.Core.ChainSecondOuter
public import CoreLean.WilsonLoop.Core.GaugedMoveAverage
public import CoreLean.WilsonLoop.Core.MovedAverageBond
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.ThirdOuterDomains

/-!
# The data of the third link on the boundary bonds

Core, the proof of `prop:third-configuration`, "Boundary bonds": on a bond of the layer `i` of the sequence `D'` of `Y₁ ∖ 𝒲₂` which is not a bond of the same layer of the label and has an end next to the complement of `Y₁`, the datum of the third link is the average of the gauged move
`𝒢(𝐇₁; c₂)` of the sequence of the label.  It is the average of `c₂`, transformed by the transformation of this gauged move, up to a factor `e^{iY}` with `Y` of the size of `𝐇₁` near the boundary.

* `Label.AreSmallOld.mem_boundarySites_thirdSetting`: the sites next to a boundary bond lie in the boundary region;
* `Label.AreSmallOld.exists_linkData_boundaryBonds`: **the data on the boundary bonds**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

omit [CompactSpace G.carrier] in
/-- **A boundary bond of the third link has an end in `Ω_{i+1}`** (Core, the proof of `lem:second-sequence`, "The bonds"): it is not a bond of the layer `i` of the label. -/
theorem exists_end_mem_Ω_of_mem_boundaryBonds {Y₁ : Finset (Site C.size)} (hb : b ∈ (h𝒳.thirdSetting 𝔟 hL Y₁).boundaryBonds n Y₁ i hi) : b ∈ C.bondsMeeting i hi (ℓ.toDomainSeq.Ω (i + 1)) := by
  obtain ⟨hb', hbD⟩ := mem_sdiff.1 (mem_inter.1 hb).1
  rw [DomainSeq.mem_layerBonds] at hb' hbD
  by_contra h
  rw [Scales.mem_bondsMeeting, not_or] at h
  exact hbD ⟨hb'.1.imp ((h𝒳.thirdSetting 𝔟 hL Y₁).Ω_subset i ·) ((h𝒳.thirdSetting 𝔟 hL Y₁).Ω_subset i ·), h.1, h.2⟩

omit [CompactSpace G.carrier] in
/-- **The sites near a boundary bond of the third link** (Core, the proof of `prop:third-configuration`): the sites of `Y₁` within `a_n` of the blocks of a boundary bond lie in the set `S_∂`. -/
theorem mem_boundarySites_thirdSetting {Y₁ : Finset (Site C.size)} (he : 1 ≤ 𝔟.eMc) (hn : P.oldOrder n < n) (hYX : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    (hb : b ∈ (h𝒳.thirdSetting 𝔟 hL Y₁).boundaryBonds n Y₁ i hi) (hbY : b ∈ C.bondsWithin i hi Y₁) {x z : Site C.size} (hx : x ∈ C.bondCells hi b)
    (hzx : dinf z x ≤ C.L ^ n) (hz : z ∈ Y₁) : z ∈ (h𝒳.thirdSetting 𝔟 hL Y₁).boundarySites n Y₁ := by
  have hbD := mem_sdiff.1 (mem_inter.1 hb).1
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self) hbD.1
  have hLin : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
  -- a bond near `𝒲₂` meets a box, and no box is near `S_∂`
  have hfar : b ∉ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) ((4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n)) := fun h ↦ by
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 (Scales.mem_bondsWithin.1 h).1
    have hbox : (C.cells i hi).centre b.2 ∈ ℓ.treatedBoxRegion P 𝒳 := h𝒳.chainReducedRegion_subset_treatedBoxRegion (by
      by_contra hr
      have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion w hw _ (mem_compl.2 hr)
      rw [dinf_comm] at h₁
      have h₂ : C.L ^ P.oldOrder n ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hn.le
      have h₃ : 28 * C.L ^ 𝔟.eMc ≤ C.M := calc
        28 * C.L ^ 𝔟.eMc ≤ C.L * C.L ^ 𝔟.eMc := Nat.mul_le_mul_right _ hL
        _ = C.L ^ (𝔟.eMc + 1) := (pow_succ' _ _).symm
        _ ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)
      have h₄ : (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n ≤ (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n := Nat.mul_le_mul_left _ h₂
      have h₅ : (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ n < 3 * (C.M * C.L ^ n) := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by have := pow_pos C.L_pos 𝔟.eMc; omega) (pow_pos C.L_pos _)
      omega)
    obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 hbox
    have hXY := hYX X hX ⟨_, mem_inter.2 ⟨(h𝒳 X hX).treatedBox_subset_unionSites hxX, (Scales.mem_bondsWithin.1 hbY).1⟩⟩
    have hnot {y : Site (C.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) : (C.cells i hi).centre y ∉ (h𝒳.thirdSetting 𝔟 hL Y₁).boundarySites n Y₁ := fun hz ↦ by
      obtain ⟨w', hw', hzw⟩ := mem_siteNbhd.1 (mem_inter.1 hz).2
      have h₁ := (h𝒳 X hX).distGE_treatedBox_compl_inter_Z _ hxX w' (mem_compl.2 fun h ↦ mem_compl.1 hw' (hXY (mem_inter.1 h).2))
      have h₂ := 𝔟.sq_mul_le_pi_side hL ℓ.ord_le
      rw [CubeSystem.pi_side, mul_assoc] at h₂
      have h₃ := (dinf_triangle _ ((C.cells i hi).centre y) w').trans (add_le_add (C.dinf_centre_le_of_mem_bondCells (C.centre_mem_bondCells_left hi b) hy) hzw)
      have h₄ : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
      have h₅ : 0 < C.L ^ n := pow_pos C.L_pos _
      rw [mul_assoc] at h₃
      change 6 * (C.M * C.L ^ n) ≤ _ at h₁
      omega
    exact (Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2).elim (hnot (.inl rfl)) (hnot (.inr rfl))
  refine mem_inter.2 ⟨mem_inter.2 ⟨(C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hz, subset_siteNbhd _ 1 hz⟩, ?_⟩
  obtain ⟨y, hy, hyY⟩ := (Label.AreSmallOld.exists_end_or_mem_bondsWithin_commonSeqOn h𝒳 𝔟 hL hbD.1 hbD.2).resolve_right fun ⟨_, h⟩ ↦ hfar h
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hyY
  have h₁ := C.dinf_centre_le_of_mem_bondCells hx hy
  have h₃ : 28 * C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.mul_le_mul_right _ (hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he) _))
  refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z x w).trans ((add_le_add hzx (dinf_triangle x ((C.cells i hi).centre y) w)).trans ?_)⟩
  rw [mul_assoc] at hyw ⊢
  omega

/-- **The data of the third link on the boundary bonds** (Core, the proof of `prop:third-configuration`, "Boundary bonds"; `lem:gauged-covariance`): there are `ρ > 0` and `C > 0`, depending on `G` and `L` only, with the following property.  Let `Y₁` be a union of cells of the order `n` which
contains the components of `𝒳` which it meets, `b` a boundary bond in `Y₁`, and let the configuration `W` (the second one) and the form `H` (the form `𝐇₁`) have on the sets `T` in the boundary region `S_∂` which lie within `2a(y)` of an end `y` of `b`, `a(y)` the unit of the label, the property `IsComplexMoveOn` for `t ≤ ρ`, in every unit `a_j` which is at most the unit of the label at the sites of `T`.  Then the datum of the
third link on `b` is `e^{iY}` times the average of `W`, transformed by the transformation `g` of `𝒢(H; W)`, with `Y` in `𝔤^c`, `‖Y‖ ≤ Ct`, and `g` is at the ends `e^{iλ}` with `λ` in `𝔤^c`, `‖λ‖ ≤ Ct`. -/
theorem exists_linkData_boundaryBonds [NeZero N] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {Y₁ : Finset (Site C.size)}, 1 ≤ 𝔟.eMc →
      P.oldOrder n < n → (C.cells n ℓ.ord_le).IsUnion Y₁ → (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) → ∀ {U : GField G C.size} {A H : Form1 N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : Config N C.size} {t : ℝ}, 0 ≤ t → t ≤ ρ →
      ∀ {V : ComplexData N C.toScales} {i : ℕ} {hi : i ≤ C.k}, ∀ b ∈ (h𝒳.thirdSetting 𝔟 hL Y₁).boundaryBonds n Y₁ i hi, b ∈ C.bondsWithin i hi Y₁ →
      (∀ T ⊆ (h𝒳.thirdSetting 𝔟 hL Y₁).boundarySites n Y₁, (∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ T ⊆ siteNbhd {(C.cells i hi).centre y} (2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc ((C.cells i hi).centre y))) →
        ∀ j, (∀ x ∈ T, j ≤ ℓ.toDomainSeq.toDomSeq.sc x) → IsComplexMoveOn G ρ t (C.spacing j) T U A H k W) →
      (∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) → ∃ l ∈ G.lieC, ‖l‖ ≤ K * t ∧ ℓ.toDomainSeq.moveGauge H W ((C.cells i hi).centre y) = expU (Complex.I • l)) ∧
        ∃ Z ∈ G.lieC, ‖Z‖ ≤ K * t ∧ ℓ.toDomainSeq.linkData V H W i b.1 b.2 = expU (Complex.I • Z) * (C.complexAverages W i).gauge (fun y ↦ ℓ.toDomainSeq.moveGauge H W ((C.cells i hi).centre y)) b.1 b.2 := by
  obtain ⟨ρ₁, K₁, hρ₁, hK₁, H₁⟩ := DomainSeq.exists_moveGauge_eq_expU hG L
  obtain ⟨ρ₂, K₂, hρ₂, hK₂, H₂⟩ := DomainSeq.exists_complexAverage_gaugedMove_eq hG L
  refine ⟨min (min ρ₁ ρ₂) (1 / (8 * K₁)), max K₁ K₂, by positivity, lt_max_of_lt_left hK₁, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 𝔟 hL Y₁ heMc hn hYu hYX U A H k W t ht htρ V i hi b hb hbY hW
  have hbD := mem_sdiff.1 (mem_inter.1 hb).1
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := le_rfl) (hR := le_rfl) n.lt_succ_self) hbD.1
  obtain ⟨hρ', hρ₃⟩ := le_min_iff.1 htρ
  obtain ⟨htρ₁, htρ₂⟩ := le_min_iff.1 hρ'
  have hLe : 2 * C.L ≤ 27 * C.L ^ C.eM := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  have hmono {T : Finset (Site C.size)} {a ρ' : ℝ} (hρ : min (min ρ₁ ρ₂) (1 / (8 * K₁)) ≤ ρ') (h : IsComplexMoveOn G (min (min ρ₁ ρ₂) (1 / (8 * K₁))) t a T U A H k W) : IsComplexMoveOn G ρ' t a T U A H k W :=
    { h with
      plaq_le := fun q hq ↦ (h.plaq_le q hq).trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))
      base_le := fun d hd ↦ ⟨(h.base_le d hd).1, (h.base_le d hd).2.trans hρ⟩ }
  obtain ⟨hy₁, hy₂⟩ := Scales.mem_bondsWithin.1 hbY
  -- the blocks of the bond
  have hcells : C.bondCells hi b ⊆ Y₁ := Scales.bondCells_subset _ hi (hYu.of_dvd (C.cells_side_dvd_cells hi ℓ.ord_le hin)) hy₁ hy₂
  have hΩ : C.bondCells hi b ⊆ ℓ.toDomainSeq.Ω i := DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting hLe hi (Nat.le_succ i) (exists_end_mem_Ω_of_mem_boundaryBonds hb)
  have hblock := hW (C.bondCells hi b) (fun z hz ↦ mem_boundarySites_thirdSetting heMc hn hYX hb hbY hz (by rw [dinf_self]; exact Nat.zero_le _) (hcells hz)) ⟨b.2, .inl rfl, fun z hz ↦ mem_siteNbhd.2 ⟨_, mem_singleton_self _, (C.dinf_centre_le_of_mem_bondCells hz (.inl rfl)).trans
    ((by omega : _ ≤ 2 * C.L ^ i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos ((ℓ.le_sc_iff).2 (hΩ (C.centre_mem_bondCells_left hi b))))))⟩⟩ i fun x hx ↦ (ℓ.le_sc_iff).2 (hΩ hx)
  -- the cells of the label at the two ends
  have hend : ∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) → ∃ l ∈ G.lieC, ‖l‖ ≤ K₁ * t ∧ ℓ.toDomainSeq.moveGauge H W ((C.cells i hi).centre y) = expU (Complex.I • l) := by
    intro y hy
    obtain ⟨z, hz⟩ : ∃ z, z = (C.cells i hi).centre y := ⟨_, rfl⟩
    rw [← hz]
    have hzb : z ∈ C.bondCells hi b := by
      rw [hz]
      rcases hy with rfl | rfl
      exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
    have hsc : ℓ.toDomainSeq.toDomSeq.sc z ≤ n := DomainSeq.sc_le_of_notMem (fun h ↦ by rw [show ℓ.toDomainSeq.Ω (n + 1) = ∅ from ℓ.Ω_of_lt _ n.lt_succ_self] at h; exact notMem_empty _ h)
    have hj := ℓ.toDomainSeq.toDomSeq.sc_le z
    have hzc : z ∈ (C.cells _ hj).sites ((C.cells _ hj).cubeOf z) := CubeGrid.mem_sites.2 rfl
    refine H₁ hCL (by omega) C.two_le_mT ℓ.toDomainSeq hLe ht htρ₁ hzc rfl (hmono ((min_le_left _ _).trans (min_le_left _ _)) (hW _ (fun x hx ↦ ?_) ⟨y, hy, fun x hx ↦ ?_⟩ _ fun x hx ↦ ?_))
    · refine mem_boundarySites_thirdSetting heMc hn hYX hb hbY hzb ?_ ((hYu.of_dvd (C.cells_side_dvd_cells hj ℓ.ord_le hsc)) z (hcells hzb) hx)
      exact ((dinf_le_side_sub_one_of_mem_sites hx hzc).trans (Nat.sub_le _ 1)).trans (Nat.pow_le_pow_right C.L_pos hsc)
    · rw [← hz]
      exact mem_siteNbhd.2 ⟨z, mem_singleton_self z, ((dinf_le_side_sub_one_of_mem_sites hx hzc).trans (Nat.sub_le _ 1)).trans (Nat.le_mul_of_pos_left _ two_pos)⟩
    · exact (ℓ.le_sc_iff).2 (ℓ.toDomainSeq.isUnion_cells hj z ((ℓ.le_sc_iff).1 le_rfl) hx)
  have hKt : K₁ * t ≤ 1 / 8 := by have := (le_div_iff₀ (by positivity)).1 hρ₃; linarith
  obtain ⟨l, hl, hln, e⟩ := hend b.2 (.inl rfl)
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · obtain ⟨l, hl, hln, e⟩ := hend y hy
    exact ⟨l, hl, hln.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht), e⟩
  obtain ⟨Z, hZ, hZn, e'⟩ := H₂ hCL C.two_le_mT ℓ.toDomainSeq ht htρ₂ (hmono ((min_le_left _ _).trans (min_le_right _ _)) hblock) (by rw [e]; exact (le_sup_left : G.complexified ≤ _) (Subgroup.subset_closure ⟨l, hl, rfl⟩)) fun X ↦ by
    rw [e]
    simpa using norm_Ad_expU_mul_le (N := N) (V := 1) (hln.trans hKt) (by simp) X
  refine ⟨Z, hZ, hZn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht), ?_⟩
  have hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi := hbD.2
  rw [DomainSeq.linkData_of_notMem hi hbℓ, Scales.complexAverages_of_le _ hi]
  exact e'

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
