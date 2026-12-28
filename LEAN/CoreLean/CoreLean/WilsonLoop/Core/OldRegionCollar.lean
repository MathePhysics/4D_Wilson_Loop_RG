module

public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.OldRegionDistance
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceBall
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary
public import CoreLean.WilsonLoop.Core.StageBoundaryRegion
public import CoreLean.WilsonLoop.Core.StageDeviation

/-!
# The first sequence of the stages near the old region

Near the old region `W_h` of a small and old component the localised sequence of the stage `0`,
`{Ω^{(0)}_i ∩ Ω_i(X)}`, has the layers `i ≤ h` of the label in `W_h`, and the layer `h` only
between `W_h` and the complement of `W_h^{∼8}`.  So `W_h^{∼1}` is a region with a collar in one
layer, as Step A of `prop:wilson-local-complex` needs it.  This file has the layers, the bonds of
the layers near `W_h` with their number, and the weighted distances.

## Main statements

* `CubeSystem.InCube.card_pointsIn_le`: the points of the lattice `T^{(i)}` in a set in a cube.

The others are in the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`.

* `sc_stageLocalSeq_zero_le`, `sc_stageLocalSeq_zero_eq`: the layers in `W_h^{∼8}`.
* `eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero`: the bonds of the layers near `W_h` with no end
  in `W_h^{∼1}` belong to the layer `h`.
* `CubeSystem.InCube.card_pointsIn_le`: the points of the lattice `T^{(i)}` in a set in a cube.
* `card_oldCollarBonds_le`: at most `4 (100 L M R_{h+1})⁴` bonds of the layer `h` start in
  `W_h^{∼7}`.
* `mul_le_siteDist_of_notMem_oldNbhd`: `r L M R_{h+1} ≤ d(x, y)` for `x ∈ W_h^{∼k}` and
  `y ∉ W_h^{∼(k+r)}`, `k + r ≤ 8`.
* `exists_distance_sum_exp_le`: the sum over the bonds which start outside of `W_h^{∼7}`, seen from
  `W_h^{∼3}`, is exponentially small in `L M R_{h+1}`.

## References

* Core, `def:successive-sequences`, `def:treated-components`(iii), `lem:layer-bonds`,
  `lem:distance`, `prop:wilson-local-complex` (Step A).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The number of the bonds of a layer in a set -/

/-- **A union of cubes of the side `s` has `s⁴` sites for every cube.** -/
theorem CubeGrid.IsUnion.card_pointsIn_mul {m : ℕ} [NeZero m] {g : CubeGrid m} {A : Finset (Site m)}
    (hA : g.IsUnion A) : #(g.pointsIn A) * g.side ^ 4 = #A := by
  conv_rhs => rw [← hA.unionSites_inner]
  rw [CubeGrid.card_unionSites, hA.card_pointsIn dvd_rfl, Nat.div_self g.side_pos, one_pow, mul_one]

/-- **The points of a lattice in a set in a cube** (Core, `lem:component-cost`, `prop:wilson-terms`,
step (0)): a union of cells of `T^{(i)}` in a cube of the side `w M R_j a_j` has at most
`(w L M R_m)⁴` points of `T^{(i)}`, for `m ≤ j ≤ i + 1`. -/
theorem CubeSystem.InCube.card_pointsIn_le {C : CubeSystem} {i j m w : ℕ} {A : Finset (Site C.size)}
    (h : C.InCube j w A) (hi : i ≤ C.k) (hA : (C.cells i hi).IsUnion A) (hmj : m ≤ j)
    (hji : j ≤ i + 1) :
    (#((C.cells i hi).pointsIn A) : ℝ) ≤ (w * (C.L * C.M * C.R m) : ℝ) ^ 4 := by
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  refine le_of_eq_of_le ?_ (h.card_mul_le hmj hji)
  rw [← hA.card_pointsIn_mul, Scales.spacing_div_spacing, Scales.cells_side, Nat.cast_zero,
    zero_sub, zpow_neg, zpow_natCast]
  push_cast
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one]

/-- **The number of bonds of one layer with the first end in a set**: at most four for every point
of the lattice `T^{(j)}` in the set. -/
theorem DomainSeq.card_lbond_scale_eq_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) {j : ℕ} (hj : j ≤ S.k) {A : Finset (Site S.size)}
    {T : Finset (LBond D.toSeqDom)} (hT : ∀ c ∈ T, c.scale = j ∧ D.lbondCentre c ∈ A) :
    #T ≤ 4 * #((S.cells j hj).pointsIn A) := by
  classical
  have hinj : Set.InjOn (fun c : LBond D.toSeqDom ↦ (c.1.2.2, D.lbondCentre c)) (T : Set _) := by
    intro c hc c' hc' h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    refine Subtype.ext (Prod.ext ((hT c hc).1.trans (hT c' hc').1.symm) (Prod.ext ?_ h₁))
    rw [← D.emb_centre_lbondSite c, ← D.emb_centre_lbondSite c']
    exact congrArg S.emb h₂
  have hmaps : ∀ c ∈ T, (c.1.2.2, D.lbondCentre c) ∈
      (univ : Finset (Fin 4)) ×ˢ ((S.cells j hj).pointsIn A).image (S.cells j hj).centre := by
    intro c hc
    obtain ⟨rfl, h⟩ := hT c hc
    exact mem_product.2 ⟨mem_univ _, mem_image.2 ⟨D.lbondSite c, CubeGrid.mem_pointsIn.2 h, rfl⟩⟩
  have h₁ := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_univ, Fintype.card_fin] at h₁
  exact h₁.trans (Nat.mul_le_mul_left _ card_image_le)

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-! ### The neighbourhoods of the old region -/

include hL in
/-- `28 a_{h+1} ≤ M R_{h+1} a_{h+1}`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.mul_pow_le_M_mul_R_mul_pow (j : ℕ) :
    28 * C.L ^ j ≤ C.M * C.R j * C.L ^ j :=
  Nat.mul_le_mul_right _ ((hL.trans C.L_le_M).trans
    (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))

include hX in
/-- **`W_h^{∼k}`, `k ≤ 10`, has at most `(100 L M R_{h+1})⁴` blocks of the side `a_h`** (Core, the
number `N_h` of `prop:wilson-local-complex`), with the volume in the unit `a_h`. -/
theorem card_oldNbhd_mul_le {k : ℕ} (hk : k ≤ 10) :
    (#(ℓ.oldNbhd X (P.oldOrder n) k) : ℝ) * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 4 ≤
      (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  have h := hX.inCube_inter (P.oldOrder n + 1) (Nat.le_succ _) hX.oldOrder_lt
  rw [hX.Z_inter _ le_rfl hX.oldOrder_lt] at h
  exact_mod_cast (h.mono (oldNbhd_mono hk)).card_mul_le le_rfl le_rfl

include hX in
/-- **`W_h^{∼k}`, `k ≤ 10`, has at most `(100 L M R_{h+1})⁴` points of the lattice `T^{(h)}`**. -/
theorem card_pointsIn_oldNbhd_le {k : ℕ} (hk : k ≤ 10) (hhk : P.oldOrder n ≤ C.k) :
    (#((C.cells _ hhk).pointsIn (ℓ.oldNbhd X (P.oldOrder n) k)) : ℝ) ≤
      (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  have hU : (C.cells _ hhk).IsUnion (ℓ.oldNbhd X (P.oldOrder n) k) :=
    (isUnion_oldNbhd hX.oldOrder_lt k).of_dvd ((C.cells_side_dvd_r hhk).trans
      (C.r_side_dvd_r_of_le (Nat.le_succ _) _))
  have h := hX.inCube_inter (P.oldOrder n + 1) (Nat.le_succ _) hX.oldOrder_lt
  rw [hX.Z_inter _ le_rfl hX.oldOrder_lt] at h
  exact_mod_cast (h.mono (oldNbhd_mono hk)).card_pointsIn_le hhk hU le_rfl le_rfl

/-! ### The layers of the stage `0` -/

/-- The domains of the localised sequence of the stage `0` lie in those of the label. -/
theorem stageLocalSeq_zero_Ω_subset (i : ℕ) : (hX.stageLocalSeq hL 𝔫 0).Ω i ⊆ ℓ.Ω i := fun x hx ↦ by
  have h := DomainSeq.localisedSeq_Ω_subset _ hx
  rwa [stageSeq_Ω, stageΩ_zero] at h

/-- **`W_j^{∼8}` does not meet the domains of an index above `j`**, for `h ≤ j < n`. -/
theorem notMem_stageLocalSeq_zero_Ω {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X j 8) : x ∉ (hX.stageLocalSeq hL 𝔫 0).Ω (j + 1) := fun h ↦ by
  rw [← hX.sdiff_Ω j hj hjn] at hx
  exact (mem_sdiff.1 hx).2 (hX.stageLocalSeq_zero_Ω_subset hL 𝔫 _ h)

/-- **The layers of the stage `0` in `W_h^{∼8}`** have indices of at most `h`. -/
theorem sc_stageLocalSeq_zero_le {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 8) :
    (hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x ≤ P.oldOrder n :=
  (hX.stageLocalSeq hL 𝔫 0).sc_le_of_notMem
    (hX.notMem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt hx)

/-- **`W_j^{∼9} \ W_j` lies in the domain of the index `j` of the stage `0`**, for `h ≤ j < n`. -/
theorem mem_stageLocalSeq_zero_Ω {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X j 9) (hx₀ : x ∉ ℓ.oldNbhd X j 0) :
    x ∈ (hX.stageLocalSeq hL 𝔫 0).Ω j := by
  have hxX := hX.oldNbhd_subset_unionSites hj hjn (by norm_num) hx
  refine (hX.mem_stageLocalSeq_Ω hL 𝔫 hjn.le).2 ⟨?_, minimalDomain_anti (Nat.le_succ j)
    (hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le 𝔫.eMc_add_two_le hj hjn le_rfl hx)⟩
  rw [stageΩ_zero]
  by_contra h
  exact hx₀ (inter_Z_subset_oldNbhd hjn 0
    (mem_inter.2 ⟨ℓ.compl_Ω_subset_Z _ (mem_compl.2 h), hxX⟩))

/-- **Between `W_h` and the complement of `W_h^{∼8}` the stage `0` has the layer `h` only.** -/
theorem sc_stageLocalSeq_zero_eq {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 8)
    (hx₀ : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) :
    (hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x = P.oldOrder n :=
  (hX.sc_stageLocalSeq_zero_le hL 𝔫 hx).antisymm
    (((hX.stageLocalSeq hL 𝔫 0).toDomSeq.mem_iff x _).1
      (hX.mem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt (oldNbhd_mono (by norm_num) hx) hx₀))

/-- The centre of the block of a site of `W_h^{∼k}` lies in `W_h^{∼(k+1)}`, for `k ≤ 8`. -/
theorem bc_stageLocalSeq_zero_mem_oldNbhd {k : ℕ} (hk : k ≤ 8) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) k) :
    SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 0).toDomSeq x ∈
      ℓ.oldNbhd X (P.oldOrder n) (k + 1) := by
  refine Label.mem_oldNbhd_succ_of_dinf_le hX.oldOrder_lt hx ?_
  have h₁ := SmallFieldBlocks.dinf_bc_lt (S := (hX.stageLocalSeq hL 𝔫 0).toDomSeq) x
  have h₂ : C.L ^ (hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc x ≤ C.L ^ (P.oldOrder n + 1) :=
    Nat.pow_le_pow_right C.L_pos
      ((hX.sc_stageLocalSeq_zero_le hL 𝔫 (oldNbhd_mono hk hx)).trans (Nat.le_succ _))
  have h₃ := C.mul_pow_le_M_mul_R_mul_pow hL (P.oldOrder n + 1)
  change Blocks.dinf _ _ < C.L ^ _ at h₁
  omega

/-! ### The bonds of the layers near the old region -/

/-- **A bond of the layers of the stage `0` whose blocks meet `W_h^{∼k}`, `k ≤ 8`, has an end
there**: the neighbourhood is a union of blocks of the scale of the bond. -/
theorem mem_bondsMeeting_oldNbhd_of_mem_bondCells {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi) {k : ℕ}
    (hk : k ≤ 8) {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) k)
    (hxb : x ∈ C.bondCells hi b) : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) k) := by
  have h𝔫 : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc := 𝔫.two_mul_L_le_mul_pow_eMc
  have h1 := (hX.stageLocalSeq hL 𝔫 0).bondCells_subset_Ω_pred h𝔫 hi hb hxb
  have hih : i ≤ P.oldOrder n + 1 := by
    by_contra h
    exact hX.notMem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt (oldNbhd_mono hk hx)
      ((hX.stageLocalSeq hL 𝔫 0).Ω_anti (by omega) h1)
  have hU : (C.cells i hi).IsUnion (ℓ.oldNbhd X (P.oldOrder n) k) :=
    (isUnion_oldNbhd hX.oldOrder_lt k).of_dvd ((C.cells_side_dvd_r hi).trans
      (C.r_side_dvd_r_of_le hih _))
  refine Scales.mem_bondsMeeting.2 ((Scales.mem_bondCells.1 hxb).imp (fun h ↦ ?_) fun h ↦ ?_)
  all_goals
    exact hU x hx (CubeGrid.mem_sites.2
      ((CubeGrid.cubeOf_centre (g := C.cells i hi) _).trans h.symm))

/-- **The bonds of the layers of the stage `0` near the old region** (Core, `lem:layer-bonds`): one
which starts in `W_h^{∼7}` and has no end in `W_h^{∼1}` belongs to the layer `h`. -/
theorem eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi)
    (hb₇ : (C.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 7)
    (hb₁ : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) : i = P.oldOrder n := by
  have h𝔫 : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc := 𝔫.two_mul_L_le_mul_pow_eMc
  have hh := hX.oldOrder_lt
  set D := hX.stageLocalSeq hL 𝔫 0 with hD
  obtain ⟨hΩ, hΩ₁, -⟩ := D.mem_layerBonds.1 hb
  have h₈ := oldNbhd_mono (by norm_num : 7 ≤ 8) hb₇
  have hno := hX.notMem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hh h₈
  refine le_antisymm ?_ ?_
  · by_contra hlt
    obtain h | h := (Nat.succ_le_of_lt (not_le.1 hlt)).eq_or_lt
    · subst h
      obtain h | h := hΩ
      · exact hno h
      · refine hX.notMem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hh
          (Label.mem_oldNbhd_succ_of_dinf_le hh hb₇ ?_) h
        have h₃ := C.mul_pow_le_M_mul_R_mul_pow hL (P.oldOrder n + 1)
        have h₄ := (C.cells _ hi).dinf_centre_add_unit_le b.2 b.1
        exact h₄.trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans h₃)
    · exact hno (D.Ω_anti (by omega) (D.bondCells_subset_Ω_pred h𝔫 hi hb
        (C.centre_mem_bondCells_left _ b)))
  · by_contra hlt
    refine hΩ₁ (D.Ω_anti (by omega) (hX.mem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hh
      (oldNbhd_mono (by norm_num) hb₇) fun h ↦ hb₁ (Scales.mem_bondsMeeting.2 (.inl
        (oldNbhd_mono (by norm_num) h)))))

open Classical in
/-- **The bonds of the layer `h` of the stage `0` which start in `W_h^{∼7}`** (Core,
`prop:wilson-local-complex`, Step A: the bonds near the old region on which the data depend on the
averages). -/
def oldCollarBonds : Finset (LBond (hX.stageLocalSeq hL 𝔫 0).toSeqDom) :=
  {c | c.scale = P.oldOrder n ∧
    (hX.stageLocalSeq hL 𝔫 0).lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 7}

theorem mem_oldCollarBonds {c : LBond (hX.stageLocalSeq hL 𝔫 0).toSeqDom} :
    c ∈ hX.oldCollarBonds hL 𝔫 ↔ c.scale = P.oldOrder n ∧
      (hX.stageLocalSeq hL 𝔫 0).lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 7 := by
  simp [oldCollarBonds]

/-- **At most `4 (100 L M R_{h+1})⁴` bonds of the layer `h` start in `W_h^{∼7}`** (Core, the number
`N_h` of `prop:wilson-local-complex`, Step A). -/
theorem card_oldCollarBonds_le : (#(hX.oldCollarBonds hL 𝔫) : ℝ) ≤
    4 * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  have hh := hX.oldOrder_lt
  have h₁ := (hX.stageLocalSeq hL 𝔫 0).card_lbond_scale_eq_le (hh.le.trans ℓ.ord_le)
    (T := hX.oldCollarBonds hL 𝔫) fun c hc ↦ (hX.mem_oldCollarBonds hL 𝔫).1 hc
  exact (Nat.cast_le.2 h₁).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left (hX.card_pointsIn_oldNbhd_le (by norm_num) _) (by norm_num))

/-! ### The weighted distance -/

/-- **The weighted distance across the layers of cubes about the old region** (Core,
`lem:distance`): `r L M R_{h+1} ≤ d(x, y)` for `x ∈ W_h^{∼k}` and `y ∉ W_h^{∼(k+r)}`, `k + r ≤ 8`,
as only the layers `i ≤ h` lie between them. -/
theorem mul_le_siteDist_of_notMem_oldNbhd {k r : ℕ} (hkr : k + r ≤ 8) {x y : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) k) (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) (k + r)) :
    (r * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ≤ (hX.stageLocalSeq hL 𝔫 0).siteDist x y := by
  have hh := hX.oldOrder_lt
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · simpa using DomainSeq.siteDist_nonneg _ x y
  have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) hh k r
  have hpos : 0 < r * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) :=
    Nat.mul_pos hr (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _))
      (C.mul_pow_le_M_mul_R_mul_pow hL _))
  have key := (hX.stageLocalSeq hL 𝔫 0).div_pow_le_siteDist_of_ball (m := P.oldOrder n)
    (r := r * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1))) (x := y) (y := x)
    (fun w hw ↦ hX.notMem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hh (oldNbhd_mono hkr (by
      by_contra h
      have := hd x hx w (mem_compl.2 h)
      omega)))
    (by
      have := hd x hx y (mem_compl.2 hy)
      rw [Blocks.dinf_comm]
      omega)
  rw [DomainSeq.siteDist_comm]
  refine le_of_eq_of_le ?_ key
  have hL₀ : (C.L : ℝ) ^ P.oldOrder n ≠ 0 := by
    have : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    positivity
  push_cast
  rw [pow_succ, eq_div_iff hL₀]
  ring

/-- **The bonds of the layers far from the old region** (Core, `prop:wilson-local-complex`, Step A,
"the exponential gives `ω`"): there are numbers `d(c) ≥ 0`, at most the weighted distances of the
bond `c` from the sites of `W_h^{∼3}`, with
`∑_c e^{-δ d(c)} ≤ 8 c₁(½, δ) e^{4δ} (100 L M R_{h+1})⁴ e^{-(3/2) δ L M R_{h+1}}`,
the sum over the bonds of the layers which start outside `W_h^{∼7}`.  A path from `W_h^{∼3}` to such
a bond crosses the layer `h`, where `W_h^{∼3}` has at most `(100 L M R_{h+1})⁴` blocks; the layers
inside `W_h` do not enter. -/
theorem exists_distance_sum_exp_le :
    ∃ d : LBond (hX.stageLocalSeq hL 𝔫 0).toSeqDom → ℝ, (∀ c, 0 ≤ d c) ∧
      (∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 3, ∀ c,
        (hX.stageLocalSeq hL 𝔫 0).lbondCentre c ∉ ℓ.oldNbhd X (P.oldOrder n) 7 →
          d c ≤ (hX.stageLocalSeq hL 𝔫 0).siteDist x ((hX.stageLocalSeq hL 𝔫 0).lbondCentre c)) ∧
      ∀ {δ : ℝ}, 0 < δ →
        summationR1 C.L (1 / 2) δ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) →
        ∀ s : Finset (LBond (hX.stageLocalSeq hL 𝔫 0).toSeqDom),
        (∀ c ∈ s, (hX.stageLocalSeq hL 𝔫 0).lbondCentre c ∉ ℓ.oldNbhd X (P.oldOrder n) 7) →
        ∑ c ∈ s, Real.exp (-(δ * d c)) ≤ 8 * summationC1 C.L (1 / 2) δ * Real.exp (4 * δ) *
          (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
            Real.exp (-(δ * (3 * (C.L * C.M * C.R (P.oldOrder n + 1))) / 2)) := by
  classical
  have hh := hX.oldOrder_lt
  have hk : P.oldOrder n ≤ C.k := hh.le.trans ℓ.ord_le
  set D := hX.stageLocalSeq hL 𝔫 0 with hD
  have hU : (C.cells _ hk).IsUnion (ℓ.oldNbhd X (P.oldOrder n) 3) :=
    (isUnion_oldNbhd hh 3).of_dvd ((C.cells_side_dvd_r hk).trans
      (C.r_side_dvd_r_of_le (Nat.le_succ _) _))
  -- the centres of the blocks of `W_h^{∼3} \ W_h`
  set Z : Finset (Site C.size) :=
    (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 0).image
      (SmallFieldBlocks.bc D.toDomSeq) with hZ
  obtain ⟨d, hd₀, hd, hsum⟩ := D.exists_distance_sum_exp_le (A := (ℓ.oldNbhd X (P.oldOrder n) 3)ᶜ)
    (Z := Z) (by
      rw [compl_compl]
      exact (hX.inter_Z_nonempty le_rfl hh.le).mono (inter_Z_subset_oldNbhd hh 3))
    (fun z hz ↦ by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem _ (mem_univ x))
    (fun v hv ⟨u, hu, huv⟩ ↦ mem_image_of_mem _ (mem_sdiff.2 ⟨notMem_compl.1 hv, fun hv₀ ↦
      mem_compl.1 hu (oldNbhd_mono (by norm_num : 1 ≤ 3)
        (Label.mem_oldNbhd_succ_of_dinf_le_two_mul hh hv₀ (by
          rw [Blocks.dinf_comm]
          exact huv.trans (Nat.mul_pos two_pos (pow_pos C.L_pos _)))))⟩))
  have hcard : (#Z : ℝ) ≤ (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
    refine (Nat.cast_le.2 (card_le_card (t := ((C.cells _ hk).pointsIn
      (ℓ.oldNbhd X (P.oldOrder n) 3)).image (C.cells _ hk).centre) fun z hz ↦ ?_)).trans
        ((Nat.cast_le.2 card_image_le).trans (hX.card_pointsIn_oldNbhd_le (by norm_num) hk))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨hx₃, hx₀⟩ := mem_sdiff.1 hx
    have hbc : SmallFieldBlocks.bc D.toDomSeq x =
        (C.cells _ hk).centre ((C.cells _ hk).cubeOf x) := by
      rw [Scales.centre_cubeOf_cells, SmallFieldBlocks.bc,
        hX.sc_stageLocalSeq_zero_eq hL 𝔫 (oldNbhd_mono (by norm_num) hx₃) hx₀]
      rfl
    rw [hbc]
    refine mem_image_of_mem _ (CubeGrid.mem_pointsIn.2 (hU x hx₃ (CubeGrid.mem_sites.2 ?_)))
    rw [CubeGrid.cubeOf_centre]
  have hout {c : LBond D.toSeqDom} (hc : D.lbondCentre c ∉ ℓ.oldNbhd X (P.oldOrder n) 7) :
      D.lbondCentre c ∈ (ℓ.oldNbhd X (P.oldOrder n) 3)ᶜ :=
    mem_compl.2 fun h ↦ hc (oldNbhd_mono (by norm_num) h)
  refine ⟨d, hd₀, fun x hx c hc ↦ hd x (by simpa using hx) c (hout hc),
    fun {δ} hδ hr s hs ↦ ?_⟩
  refine (hsum hδ (by have := 𝔫.two_mul_L_le_mul_pow_eMc; omega) hr s (fun c hc ↦ hout (hs c hc))
    (ρ := 3 * (C.L * C.M * C.R (P.oldOrder n + 1))) fun c hc z hz ↦ ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have h := hX.mul_le_siteDist_of_notMem_oldNbhd hL 𝔫 (k := 4) (r := 3) (by norm_num)
      (hX.bc_stageLocalSeq_zero_mem_oldNbhd hL 𝔫 (by norm_num) (mem_sdiff.1 hx).1) (hs c hc)
    exact_mod_cast h
  · have := summationC1_nonneg C.L (1 / 2) δ
    gcongr

end Label.IsSmallOld

end CoreLean.WilsonLoop
