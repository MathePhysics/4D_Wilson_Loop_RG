module

public import CoreLean.WilsonLoop.Core.ChainFirstSetting
public import CoreLean.WilsonLoop.Core.ChainLinkMap
public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.HoleSetting
public import CoreLean.WilsonLoop.Core.SupportReach

/-!
# A link of a chain

The boundary bonds of the two settings of `lem:chain-link`, the localised sequence of a union `Y°` of cubes and its refinement on `Y° ∖ 𝒲`, have the geometry `IsLinkGeometry`.  Every boundary bond has an end next to the complement of `Y°`, and the block of the given sequence at a site of the support lies in
the support, as the set `𝒲` is at a distance from the domains `Ω_i` with `i > h`.  With `exists_hasChainLink` this proves the lemma.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.isLinkGeometry_of_exists_end`: the geometry from the position of one end.
* `CoreLean.WilsonLoop.LocalisedSetting.IsHoleRefinement.isLinkGeometry`, `CoreLean.WilsonLoop.DomainSeq.isLinkGeometry_localisedSetting`: the two settings.
* `CoreLean.WilsonLoop.exists_chainLink`: **`lem:chain-link`**.

## References

* Core `lem:chain-link`, the example after (G2).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks SequenceIndex

/-- **The sites within `m` sides of a union of cubes are a union of cubes.** -/
theorem CubeGrid.IsUnion.siteNbhd_mul_side {n : ℕ} [NeZero n] {g : CubeGrid n} {A : Finset (Site n)} (hA : g.IsUnion A) (m : ℕ) : g.IsUnion (siteNbhd A (m * g.side)) := fun x hx x' hx' ↦ by
  obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
  have h₁ : Cubes.Near m (g.cubeOf x') (g.cubeOf z) := by
    rw [CubeGrid.mem_sites.1 hx']
    exact CubeGrid.near_of_dinf_le_mul_side hxz
  obtain ⟨z', hz', hxz'⟩ := g.exists_cubeOf_eq_dinf_le h₁
  exact mem_siteNbhd.2 ⟨z', hA z hz (CubeGrid.mem_sites.2 hz'), hxz'⟩

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- Two sites with the same point of the determining set lie in the same cell of their scale, at a distance less than its side. -/
theorem DomainSeq.cubeOf_eq_of_bc_eq {D : DomainSeq S e he R} {z z' : Site S.size} {j : ℕ} (hj : j ≤ S.k) (hz : D.toDomSeq.sc z = j) (h : bc D.toDomSeq z' = bc D.toDomSeq z) :
    (S.cells j hj).cubeOf z' = (S.cells j hj).cubeOf z ∧ dinf z z' ≤ S.L ^ j := by
  have hz' : D.toDomSeq.sc z' = j := by rw [← sc_bc D.toDomSeq z', h, sc_bc, hz]
  have h₁ : (S.cells j hj).cubeOf z' = (S.cells j hj).cubeOf z := by
    have h₂ := h
    rw [DomainSeq.bc_eq_centre_of_sc_eq D hz' hj, DomainSeq.bc_eq_centre_of_sc_eq D hz hj] at h₂
    have h₃ := congrArg (S.cells j hj).cubeOf h₂
    rwa [CubeGrid.cubeOf_centre, CubeGrid.cubeOf_centre] at h₃
  refine ⟨h₁, ?_⟩
  have h₂ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hj z
  have h₃ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hj z'
  rw [h₁, dinf_comm] at h₃
  have h₄ := dinf_triangle z ((S.cells j hj).centre ((S.cells j hj).cubeOf z)) z'
  omega

namespace LocalisedSetting

/-- **The geometry of the boundary bonds** (Core, `lem:chain-link`): it holds if the blocks of the given sequence at the sites of the support lie in the support, and if every boundary bond has an end `y` in `Ω_{i+1}`, `i` its scale, which is not in the domain `Ω_{i+1}(Y°)` of the minimal sequence. -/
theorem isLinkGeometry_of_exists_end [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ e') (hRM₁ : 2 * S.L ≤ R' * S.L ^ e') (hn : n ≤ S.k)
    (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hD : 𝔖.D.Ω (n + 1) = ∅) (hD' : 𝔖.D'.Ω (n + 1) = ∅) (hY : 𝔖.Y ⊆ Y₀) (hY₀ : (S.cells n hn).IsUnion Y₀) (hblock : ∀ z ∈ 𝔖.Y, ∀ z', bc 𝔖.D.toDomSeq z' = bc 𝔖.D.toDomSeq z → z' ∈ 𝔖.Y)
    (hend : ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi, ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (S.cells i hi).centre y ∈ 𝔖.D.Ω (i + 1) ∧ (S.cells i hi).centre y ∉ minimalDomain S e' M₁ Y₀ (i + 1)) :
    𝔖.IsLinkGeometry M₁ n Y₀ := by
  have hcells (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : S.bondCells hi b ⊆ 𝔖.Y :=
    hcol.bondCells_subset_of_mem_layerBonds (D' := 𝔖.D') hRM₁ (fun _ ↦ subset_rfl) hb hbY
  have hM : 1 ≤ S.L ^ e' := Nat.one_le_pow _ _ S.L_pos
  -- the end near the complement of `Y°`
  have hnear (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi) : i + 1 ≤ n ∧ ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (S.cells i hi).centre y ∉ minimalΩ S e' M₁ Y₀ n n ∧
      ∃ z ∈ Y₀ᶜ, dinf z ((S.cells i hi).centre y) ≤ 4 * S.L ^ e' * S.L ^ n := by
    obtain ⟨y, hy, hyΩ, hym⟩ := hend i hi b hb
    have hin : i + 1 ≤ n := DomainSeq.le_of_mem_Ω hD hyΩ
    obtain ⟨z, hz, hzy⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (p := n) hL hM₁ hin (by omega) hym
    refine ⟨hin, y, hy, fun h ↦ hym ?_, z, hz, hzy⟩
    rw [minimalΩ_of_le le_rfl] at h
    exact minimalDomain_anti hin h
  have hends {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} {y y' : Site (S.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) (hy' : y' = b.2 ∨ y' = b.2 + unit _ b.1) : dinf ((S.cells i hi).centre y') ((S.cells i hi).centre y) ≤ S.L ^ i := by
    have h₁ := ((S.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans_eq (Scales.cells_side i hi)
    rcases hy' with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (dinf_self _).trans_le (Nat.zero_le _)
    · exact h₁
    · exact (dinf_comm _ _).trans_le h₁
    · exact (dinf_self _).trans_le (Nat.zero_le _)
  have hcell {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} {y : Site (S.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) {x : Site S.size} (hx : x ∈ S.bondCells hi b) : dinf x ((S.cells i hi).centre y) ≤ 2 * S.L ^ i := by
    obtain ⟨y', hy', hxy'⟩ : ∃ y', (y' = b.2 ∨ y' = b.2 + unit _ b.1) ∧ (S.cells i hi).cubeOf x = y' := (S.mem_bondCells.1 hx).elim (fun h ↦ ⟨_, .inl rfl, h⟩) fun h ↦ ⟨_, .inr rfl, h⟩
    have h₁ := hends hi hy hy'
    have h₂ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hi x
    rw [hxy'] at h₂
    have h₃ := dinf_triangle x ((S.cells i hi).centre y') ((S.cells i hi).centre y)
    omega
  have hsum : 4 * S.L ^ e' * S.L ^ n + 2 * S.L ^ n ≤ 6 * S.L ^ e' * S.L ^ n := by
    have h₁ : 2 * S.L ^ n ≤ 2 * S.L ^ e' * S.L ^ n := Nat.mul_le_mul_right _ (by omega)
    have h₂ : 6 * S.L ^ e' * S.L ^ n = 4 * S.L ^ e' * S.L ^ n + 2 * S.L ^ e' * S.L ^ n := by ring
    omega
  refine ⟨hcells, fun i hi b hb hbY x hx ↦ ?_, fun i hi b hb z hz hbz z' hz' ↦ ⟨hblock z hz z' hz', ?_⟩, fun i hi b hb hbY ↦ ?_⟩
  · obtain ⟨hin, y, hy, hym, z, hz, hzy⟩ := hnear i hi b hb
    have hpow : S.L ^ i ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos (by omega)
    have h₁ := hcell hi hy hx
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hyY : (S.cells i hi).centre y ∈ Y₀ := by
      rcases hy with rfl | rfl
      exacts [hY hbY'.1, hY hbY'.2]
    refine Finset.mem_inter.2 ⟨mem_siteNbhd.2 ⟨_, Finset.mem_sdiff.2 ⟨hyY, hym⟩, h₁.trans (Nat.mul_le_mul_left 2 hpow)⟩, mem_siteNbhd.2 ⟨z, hz, ?_⟩⟩
    have h₂ := dinf_triangle x ((S.cells i hi).centre y) z
    rw [dinf_comm ((S.cells i hi).centre y) z] at h₂
    omega
  · obtain ⟨hin, y, hy, -, w, hw, hwy⟩ := hnear i hi b hb
    have hpow : S.L ^ i ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos (by omega)
    have hj : 𝔖.D.toDomSeq.sc z ≤ n := by
      by_contra! hlt
      have h₁ := 𝔖.D.Ω_anti (Nat.succ_le_of_lt hlt) (𝔖.D.toDomSeq.mem_sc z)
      rw [Nat.succ_eq_add_one, hD] at h₁
      exact Finset.notMem_empty _ h₁
    have hpow' : S.L ^ 𝔖.D.toDomSeq.sc z ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos hj
    have h₁ := (DomainSeq.cubeOf_eq_of_bc_eq (𝔖.D.toDomSeq.sc_le z) rfl hz').2
    have h₂ : dinf z ((S.cells i hi).centre y) ≤ S.L ^ i := by
      obtain ⟨y', hy', hzy'⟩ : ∃ y', (y' = b.2 ∨ y' = b.2 + unit _ b.1) ∧ (S.cells i hi).centre y' = z := hbz.elim (fun h ↦ ⟨_, .inl rfl, h⟩) fun h ↦ ⟨_, .inr rfl, h⟩
      rw [← hzy']
      exact hends hi hy hy'
    refine mem_siteNbhd.2 ⟨w, hw, ?_⟩
    have h₄ := dinf_triangle z' z w
    have h₅ := dinf_triangle z ((S.cells i hi).centre y) w
    rw [dinf_comm z' z] at h₄
    rw [dinf_comm ((S.cells i hi).centre y) w] at h₅
    omega
  · have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds hD' hb
    have h₁ := hY₀.compl.siteNbhd_mul_side (6 * S.L ^ e')
    rw [Scales.cells_side] at h₁
    exact h₁.of_dvd (Scales.cells_side_dvd_cells hi hn hin)

end LocalisedSetting

/-- **The geometry of the boundary bonds of a localised sequence** (Core, `lem:chain-link`), for a union `Y°` of cells of the scale `n` and a part `Y` of it which contains the sites within `M_c a_i` of `Ω_i`, `i ≥ 1`. -/
theorem DomainSeq.isLinkGeometry_localisedSetting {D : DomainSeq S e he R} {eMc M₁ : ℕ} {Y₀ : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {n : ℕ} {hn : n ≤ S.k} {hD : D.Ω (n + 1) = ∅} {g : CubeGrid S.size}
    {hg : 2 * S.L ^ n ≤ g.side} {Y X : Finset (Site S.size)} {hQ : ∀ x ∈ Y, D.unitCube x ⊆ X} (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc) (hRM₁ : 2 * S.L ≤ 27 * S.L ^ eMc)
    (hcol : (D.localisedSeq eMc M₁ Y₀ heMc heMc_le hR n hn).HasCollar Y) (hY : Y ⊆ Y₀) (hY₀ : (S.cells n hn).IsUnion Y₀) (hmem : ∀ i, 1 ≤ i → ∀ x ∈ D.Ω i, ∀ y ∈ Y₀, dinf y x ≤ S.L ^ eMc * S.L ^ i → y ∈ Y) :
    ((D.localisedSetting eMc M₁ Y₀ heMc heMc_le hR n hn hD g hg).withSets Y X hQ).IsLinkGeometry M₁ n Y₀ := by
  refine LocalisedSetting.isLinkGeometry_of_exists_end hL hM₁ hRM₁ hn hcol hD (DomainSeq.localisedSeq_Ω_of_lt (heMc_le := heMc_le) (hR := hR) n.lt_succ_self) hY hY₀ (fun z hz z' hz' ↦ ?_) fun i hi b hb ↦ ?_
  · change bc D.toDomSeq z' = bc D.toDomSeq z at hz'
    change z ∈ Y at hz
    obtain ⟨j, hj⟩ : ∃ j, D.toDomSeq.sc z = j := ⟨_, rfl⟩
    have hjk : j ≤ S.k := hj ▸ D.toDomSeq.sc_le z
    obtain ⟨h₁, h₂⟩ := DomainSeq.cubeOf_eq_of_bc_eq hjk hj hz'
    have hzj : z ∈ D.Ω j := hj ▸ D.toDomSeq.mem_sc z
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · have h₃ : z' = z := by
        have h₄ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hjk z
        have h₅ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hjk z'
        rw [pow_zero] at h₄ h₅
        rw [dinf_eq_zero.1 (by omega : dinf z' ((S.cells 0 hjk).centre ((S.cells 0 hjk).cubeOf z')) = 0), h₁, ← dinf_eq_zero.1 (by omega : dinf z ((S.cells 0 hjk).centre ((S.cells 0 hjk).cubeOf z)) = 0)]
      rw [h₃]; exact hz
    · have hjn : j ≤ n := by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
        exact DomainSeq.le_of_mem_Ω hD hzj
      refine hmem j hj₀ z hzj z' ((hY₀.of_dvd (Scales.cells_side_dvd_cells hjk hn hjn)) z (hY hz) (CubeGrid.mem_sites.2 h₁)) ?_
      rw [dinf_comm]
      exact h₂.trans (Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _))
  · obtain ⟨hb', hbD⟩ := Finset.mem_sdiff.1 (Finset.mem_inter.1 hb).1
    obtain ⟨-, y, hy, hyΩ, hym⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (heMc_le := heMc_le) (hR := hR) hD hb' hbD
    exact ⟨y, hy, hyΩ, hym⟩

/-- **The geometry of the boundary bonds of the refinement on `Y° ∖ 𝒲`** (Core, `lem:chain-link` with the example after (G2)), for `M ≥ 12M_c`. -/
theorem LocalisedSetting.IsHoleRefinement.isLinkGeometry [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {M₁ n h : ℕ} {g : CubeGrid S.size} {Y₀ W : Finset (Site S.size)} (H : 𝔖.IsHoleRefinement M₁ n g Y₀ h W) (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ e')
    (hLe' : S.L ≤ S.L ^ e') (hRM₁ : 2 * S.L ≤ R' * S.L ^ e') (hn : n ≤ S.k) (hcol : 𝔖.D'.HasCollar 𝔖.Y) (hY₀ : (S.cells n hn).IsUnion Y₀) (hg : 12 * S.L ^ e' * S.L ^ n ≤ g.side) : 𝔖.IsLinkGeometry M₁ n Y₀ := by
  have hD' : 𝔖.D'.Ω (n + 1) = ∅ := by rw [H.Ω_eq, H.Ω_succ, Finset.empty_inter, Finset.empty_inter]
  have hhn := H.lt.le
  refine LocalisedSetting.isLinkGeometry_of_exists_end hL hM₁ hRM₁ hn hcol H.Ω_succ hD' (H.Y_subset.trans Finset.sdiff_subset) hY₀ (fun z hz z' hz' ↦ ?_) fun i hi b hb ↦ ?_
  · obtain ⟨hzY, hzW⟩ := Finset.mem_sdiff.1 (H.Y_subset hz)
    obtain ⟨j, hj⟩ : ∃ j, 𝔖.D.toDomSeq.sc z = j := ⟨_, rfl⟩
    have hjk : j ≤ S.k := hj ▸ 𝔖.D.toDomSeq.sc_le z
    obtain ⟨h₁, h₂⟩ := DomainSeq.cubeOf_eq_of_bc_eq hjk hj hz'
    have hzj : z ∈ 𝔖.D.Ω j := hj ▸ 𝔖.D.toDomSeq.mem_sc z
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · have h₃ : z' = z := by
        have h₄ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hjk z
        have h₅ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hjk z'
        rw [pow_zero] at h₄ h₅
        rw [dinf_eq_zero.1 (by omega : dinf z' ((S.cells 0 hjk).centre ((S.cells 0 hjk).cubeOf z')) = 0), h₁, ← dinf_eq_zero.1 (by omega : dinf z ((S.cells 0 hjk).centre ((S.cells 0 hjk).cubeOf z)) = 0)]
      rw [h₃]; exact hz
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    have hjn : l + 1 ≤ n := DomainSeq.le_of_mem_Ω H.Ω_succ hzj
    have hz'Y : z' ∈ Y₀ := (hY₀.of_dvd (Scales.cells_side_dvd_cells hjk hn hjn)) z hzY (CubeGrid.mem_sites.2 h₁)
    refine H.mem_Y (l + 1) (Nat.succ_pos l) z hzj z' (Finset.mem_sdiff.2 ⟨hz'Y, fun hz'W ↦ ?_⟩) ?_
    swap
    · rw [dinf_comm]
      exact h₂.trans (Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _))
    rcases Nat.lt_or_ge l h with hlh | hhl
    · -- a cell of a scale at most `h` lies in `𝒲` or misses it
      obtain ⟨gW, hdiv, -, -, ⟨Q, hQ, -⟩, -⟩ := H.exists_grid
      have hWu : gW.IsUnion W := by rw [← hQ]; exact gW.isUnion_unionSites Q
      have hdvd : (S.cells (l + 1) hjk).side ∣ gW.side := by
        rw [Scales.cells_side]
        exact ((pow_dvd_pow S.L (Nat.succ_le_of_lt hlh)).trans (Dvd.intro_left _ rfl)).trans hdiv
      exact hzW ((hWu.of_dvd hdvd) z' hz'W (CubeGrid.mem_sites.2 h₁.symm))
    · -- a domain of a larger scale is at a distance from `𝒲`
      have h₃ := H.distGE l hhl (by omega) z hzj z' hz'W
      have h₄ : S.L ^ (l + 1) ≤ 27 * S.L ^ (l - h) * S.L ^ e' * S.L ^ h := by
        have h₅ : S.L ^ (l + 1) = S.L ^ (l - h) * S.L * S.L ^ h := by
          rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hhl, pow_succ]
        rw [h₅, mul_assoc 27]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hLe').trans (Nat.le_mul_of_pos_left _ (by norm_num)))
      have h₅ : (4 + 27 * S.L ^ (l - h)) * S.L ^ e' * S.L ^ h = 4 * S.L ^ e' * S.L ^ h + 27 * S.L ^ (l - h) * S.L ^ e' * S.L ^ h := by ring
      have h₆ : dinf z z' ≤ 27 * S.L ^ (l - h) * S.L ^ e' * S.L ^ h := h₂.trans h₄
      rw [h₅] at h₃
      generalize 27 * S.L ^ (l - h) * S.L ^ e' * S.L ^ h = u at h₃ h₆
      generalize 4 * S.L ^ e' * S.L ^ h = v at h₃
      omega
  · obtain ⟨hbS, hbm⟩ := Finset.mem_inter.1 hb
    obtain ⟨hb', hbD⟩ := Finset.mem_sdiff.1 hbS
    obtain ⟨y, hy, hyΩ, hyD'⟩ := DomainSeq.exists_end_mem_sdiff_of_notMem_layerBonds (𝔖.Ω_subset i) hb' hbD
    refine ⟨y, hy, hyΩ, fun hym ↦ ?_⟩
    have hin : i + 1 ≤ n := DomainSeq.le_of_mem_Ω H.Ω_succ hyΩ
    have hyY : (S.cells i hi).centre y ∈ Y₀ := minimalDomain_subset (Nat.succ_pos i) hym
    -- otherwise the end lies next to `𝒲`
    have hyW : (S.cells i hi).centre y ∉ minimalDomain S e' M₁ Wᶜ (min (i + 1) h) := fun h' ↦ hyD' (by
      rw [H.Ω_eq, minimalΩ_of_le hin, minimalΩ_of_le (min_le_right _ _)]
      exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hyΩ, hym⟩, h'⟩)
    obtain ⟨w, hw, hwy⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (p := h) hL hM₁ (min_le_right _ _) (by have := min_le_right (i + 1) h; omega) hyW
    rw [compl_compl] at hw
    obtain ⟨p, hp, hpS⟩ : ∃ p, (p = b.2 ∨ p = b.2 + unit _ b.1) ∧ (S.cells i hi).centre p ∈ siteNbhd Y₀ᶜ (6 * S.L ^ e' * S.L ^ n) :=
      (Scales.mem_bondsMeeting.1 hbm).elim (fun h' ↦ ⟨_, .inl rfl, (Finset.mem_inter.1 h').2⟩) fun h' ↦ ⟨_, .inr rfl, (Finset.mem_inter.1 h').2⟩
    obtain ⟨z, hz, hpz⟩ := mem_siteNbhd.1 hpS
    have hd := ((S.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans_eq (Scales.cells_side i hi)
    have hpow : S.L ^ i ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos (by omega)
    have hpy : dinf ((S.cells i hi).centre p) ((S.cells i hi).centre y) ≤ S.L ^ n := by
      rcases hp with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (dinf_self _).trans_le (Nat.zero_le _)
      · exact hd.trans hpow
      · exact (dinf_comm _ _).trans_le (hd.trans hpow)
      · exact (dinf_self _).trans_le (Nat.zero_le _)
    have h₁ := H.lt_add_of_mem (x := (S.cells i hi).centre y) hw hz hyY
    have h₂ := dinf_triangle z ((S.cells i hi).centre p) ((S.cells i hi).centre y)
    rw [dinf_comm z ((S.cells i hi).centre p)] at h₂
    have h₃ : 4 * S.L ^ e' * S.L ^ h ≤ 4 * S.L ^ e' * S.L ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos hhn)
    have h₄ : S.L ^ n ≤ S.L ^ e' * S.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _)
    rw [dinf_self] at h₁
    simp only [mul_assoc] at h₁ h₂ h₃ h₄ hg hpz hwy
    omega

/-- **`lem:chain-link`** (Core, a link of a chain): for the numbers `K` of `thm:minimiser`, the numbers `ν`, and every number `ϑ_col > 0`, the conclusions hold if the block size `M_c = L^{eMc}` of the localised sequences is at least a number which depends on `K` and `L` only. -/
theorem exists_chainLink {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} (hL : 11 ≤ L) {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate) : ∃ e₀ : ℕ, ∀ eMc, e₀ ≤ eMc → ∀ {ϑcol : ℝ}, 0 < ϑcol → K.ChainLink hr hG eMc ν ϑcol := by
  have hL₁ : 1 < L := by omega
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℕ, L * K.R₂ * L ^ K.eM₁ ≤ L ^ e₀ := (pow_unbounded_of_one_lt (L * K.R₂ * L ^ K.eM₁) hL₁).imp fun _ h ↦ h.le
  refine ⟨e₀, fun eMc heMc₀ ϑcol hϑcol ↦ ?_⟩
  obtain ⟨ϑf, ϑ, Cl, hϑf, hϑ, hCl, hlink⟩ := LocalisedSetting.exists_hasChainLink (hr := hr) (hG := hG) (by omega : 3 ≤ L) hK hν₀ hν₁ hνr hνb hδ hϑcol
  have hbig : L * K.R₂ * L ^ K.eM₁ ≤ L ^ eMc := he₀.trans (Nat.pow_le_pow_right (by omega) heMc₀)
  have hR₂ : 21 * L ≤ K.R₂ := K.twentyOne_mul_le_R₂
  have hR₂M : K.R₂ * L ^ K.eM₁ ≤ L ^ eMc := by
    refine le_trans ?_ hbig
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hM₁ : K.M₁ ≤ L ^ eMc := (Nat.le_mul_of_pos_left _ (by omega)).trans hR₂M
  have heK : K.eM₁ ≤ eMc := (Nat.pow_le_pow_iff_right hL₁).1 hM₁
  have he₂ : 2 ≤ eMc := K.two_le_eM₁.trans heK
  have hLsq : L * L ≤ L ^ eMc := by
    rw [← sq]; exact Nat.pow_le_pow_right (by omega) he₂
  have hLe : L ≤ L ^ eMc := (Nat.le_mul_of_pos_left _ (by omega)).trans hLsq
  have h10 : 10 * L ^ K.eM₁ < L ^ eMc := by
    refine lt_of_lt_of_le ?_ hR₂M
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
  have hRM₁ : 2 * L ≤ 27 * L ^ eMc := by omega
  have hRM' : (2 * L + 1) * L ≤ 27 * L ^ eMc := by
    have h₁ : (2 * L + 1) * L = 2 * (L * L) + L := by ring
    omega
  refine ⟨ϑf, ϑ, Cl, hϑ, hϑf, hCl, ?_, ?_⟩
  · intro S hSL e R _ he D heMc heMc_le hR n hn hn1 hD eM heM heM' hM12 hg Y₀ hY₀ Y X hQ hY hmem hX hsupp
    subst hSL
    obtain ⟨heM₁, hsupp⟩ := hsupp
    have hY₀u : (S.cells n hn).IsUnion Y₀ := by
      obtain ⟨T, -, rfl⟩ := CubeGrid.mem_nonemptyUnions.1 hY₀
      exact ((S.grid (eM + n) heM).isUnion_unionSites T).of_dvd (by rw [S.grid_side, Scales.cells_side]; exact pow_dvd_pow S.L (by omega))
    have hmT : S.L ^ eMc ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.L_pos heMc
    have hfit : K.Fits ((D.localisedSetting eMc K.M₁ Y₀ heMc heMc_le hR n hn hD (S.grid (eM + n) heM) hg).withSets Y X hQ).D' := ⟨rfl, heK, hR₂M.trans (Nat.le_mul_of_pos_left _ (by norm_num)), h10.trans_le hmT⟩
    have H := hK.minimiserHyp hfit hsupp.toSupport
    have hRM : 2 * S.L ≤ R * S.L ^ e := (hRM₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos heMc_le))).trans (Nat.mul_le_mul_right _ hR)
    refine hlink (𝔖 := (D.localisedSetting eMc K.M₁ Y₀ heMc heMc_le hR n hn hD (S.grid (eM + n) heM) hg).withSets Y X hQ) hL (he₂.trans heMc) hRM hRM' hfit hsupp
      (DomainSeq.isLinkGeometry_localisedSetting hL hM₁ hRM₁ H.hasCollar hY hY₀u hmem) hD fun x hx z hz ↦ ?_
    refine hX 0 x hx (by rw [D.Ω_zero]; exact Finset.mem_univ x) z ?_
    rw [pow_zero, mul_one]
    omega
  · intro S hSL e R _ he heMc 𝔖 heMc_le hR n hn hn1 eM heM heM' hM12 Y₀ h W href hsupp
    subst hSL
    obtain ⟨heM₁, hsupp⟩ := hsupp
    have hY₀u : (S.cells n hn).IsUnion Y₀ := by
      obtain ⟨T, -, rfl⟩ := CubeGrid.mem_nonemptyUnions.1 href.mem_unions
      exact ((S.grid (eM + n) heM).isUnion_unionSites T).of_dvd (by rw [S.grid_side, Scales.cells_side]; exact pow_dvd_pow S.L (by omega))
    have hmT : S.L ^ eMc ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.L_pos heMc
    have hfit : K.Fits 𝔖.D' := ⟨rfl, heK, hR₂M.trans (Nat.le_mul_of_pos_left _ (by norm_num)), h10.trans_le hmT⟩
    have H := hK.minimiserHyp hfit hsupp.toSupport
    have hRM : 2 * S.L ≤ R * S.L ^ e := (hRM₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos heMc_le))).trans (Nat.mul_le_mul_right _ hR)
    have hg' : 12 * S.L ^ eMc * S.L ^ n ≤ (S.grid (eM + n) heM).side := by
      rw [S.grid_side, pow_add]
      exact Nat.mul_le_mul_right _ hM12
    refine hlink (𝔖 := 𝔖) hL (he₂.trans heMc) hRM hRM' hfit hsupp (href.isLinkGeometry hL hM₁ hLe hRM₁ hn H.hasCollar hY₀u hg') href.Ω_succ fun x hx z hz ↦ ?_
    refine href.mem_X 0 x hx (by rw [𝔖.D.Ω_zero]; exact Finset.mem_univ x) z ?_
    rw [pow_zero, mul_one]
    omega

end CoreLean.WilsonLoop

end

end
