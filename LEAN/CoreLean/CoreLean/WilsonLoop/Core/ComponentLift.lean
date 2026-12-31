module

public import CoreLean.WilsonLoop.Core.ShortBox
public import CoreLean.WilsonLoop.Core.SmallOldComponents
public import CoreLean.WilsonLoop.Core.StepLift

/-!
# The small and old components of run B at a shared scale are the lifts of those of run A

[WL] (`sec:two-runs`) compares run A, with the cube system `C`, and run B, with a cube system `C'`
of one more step (`CubeSystem.IsShift`).  For labels which agree at the shared scales
(`Label.AgreeShifted`), the regions of large fields of run B at the scale `j + 1` are the
preimages under the blocking of those of run A at the scale `j ≥ 1`, and the grids of run B are the
lifts of those of run A (`Core/GridLift.lean`).  So the components of `Z_{n+1}` of run B are the
lifts of the components of `Z_n` of run A, and, where the operation of run A is active, a
component of run B is small and old (Core `def:treated-components`(i)–(iii), (v)) iff it is the
lift of a small and old component of run A: the conditions read the sets of the label at the
scales `h ≤ j ≤ n`, `h ≥ 1`, which are shared, the grids of these scales, and the depth and the
width of the operation, which are the same.

## Main statements

* `isBox_blockPreimage_iff`, `inShortBox_blockPreimage_iff`: the preimage under the blocking
  reflects the products of intervals and the short boxes.
* `CubeSystem.IsShift.inCube_succ_blockPreimage_iff`: the cubes of side `w M R_j a_j`
  (`def:treated-components`(i), (ii)) of the two runs correspond.
* `CubeSystem.IsShift.isActive_succ`, `OperationParams.IsActive.oldOrder_succ`: where the operation
  of run A is active, so is that of run B with the same data, and its old order is `h + 1`;
  `OperationParams.IsActive.forall_oldOrder_succ_iff`: so the conditions on the scales from the old
  order on correspond.
* `Label.AgreeShifted.largeComponents_eq_map`: the components of `Z_{n+1}` of run B are the lifts
  of the components of `Z_n` of run A.
* `Label.AgreeShifted.oldNbhd_map`: the sets `W_j^{∼k}` of `def:treated-components`(iii)
  correspond.
* `Label.AgreeShifted.isSmallOld_map_iff`, `Label.AgreeShifted.smallOldComponents_eq_map`: **the
  small and old components of run B are the lifts of those of run A.**

## Implementation notes

Nothing here reads the label of run B at the scale `1` of its extra step: the conditions of
`def:treated-components` read the scales `j ≥ h + 1 ≥ 2` of run B, and `Label.AgreeShifted`
relates the scales `j + 1 ≥ 2` of run B to the scales `j ≥ 1` of run A.

## References

* Core `def:treated-components`; [WL] `sec:two-runs`, `lem:shared-parameters`;
  Supplement `S-lem:matched-terms`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The preimages under the blocking -/

section Blocking

variable {n m s : ℕ} [NeZero n] [NeZero m] (h : s * m = n) (hs : Odd s)
include h hs

/-- **The preimage under the blocking of a set is a product of intervals iff the set is**
(`CubeGrid.isBox_unionSites_iff`). -/
theorem isBox_blockPreimage_iff {Y : Finset (Site m)} : IsBox (blockPreimage s n Y) ↔ IsBox Y :=
  isBox_unionSites_iff (g := ofMul s m hs h)

end Blocking

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **A union of cubes lies in a short box iff its set of cubes does**: a box of cubes with fewer
cubes per side than the grid has is a box of sites shorter than the torus. -/
theorem inShortBox_unionSites_iff {Y : Finset g.Idx} :
    InShortBox (g.unionSites Y) ↔ InShortBox Y := by
  refine ⟨inShortBox_of_inShortBox_unionSites, fun ⟨c, l, hl, hY⟩ ↦ ?_⟩
  refine (inShortBox_unionSites_box c fun μ ↦ ?_).mono (unionSites_mono hY)
  calc g.side * l μ < g.side * g.num := Nat.mul_lt_mul_of_pos_left (hl μ) g.side_pos
    _ = n := g.side_mul_num

end CubeGrid

/-- **The preimage under the blocking of a set lies in a short box iff the set does.** -/
theorem inShortBox_blockPreimage_iff {n m s : ℕ} [NeZero n] [NeZero m] (h : s * m = n) (hs : Odd s)
    {Y : Finset (Site m)} : InShortBox (blockPreimage s n Y) ↔ InShortBox Y :=
  inShortBox_unionSites_iff (g := ofMul s m hs h)

/-! ### The data of the operation in the two runs -/

namespace CubeSystem

variable {C C' : CubeSystem} (hC : C.IsShift C')
include hC

/-- The condition `27 < L R_{j+1}` of the operation of run B at the shared scale `j` is that of
run A. -/
theorem IsShift.lt_L_mul_R_succ {j : ℕ} (h : 27 < C.L * C.R j) : 27 < C'.L * C'.R (j + 1) := by
  rwa [hC.L_eq, hC.R_succ]

/-- **The cubes of side `w M R_j a_j` of the two runs correspond** (Core,
`def:treated-components`(i), (ii)): the preimage of a set lies in a cube of side
`w M R_{j+1} a_{j+1}` of run B which is a union of cubes of `𝗋_{j+1}` iff the set lies in a cube of
side `w M R_j a_j` of run A which is a union of cubes of `𝗋_j`. -/
theorem IsShift.inCube_succ_blockPreimage_iff {j w : ℕ} {A : Finset (Site C.size)} :
    C'.InCube (j + 1) w (blockPreimage C.L C'.size A) ↔ C.InCube j w A := by
  constructor
  · rintro ⟨hj', c', hc'⟩
    have hj : j ≤ C.k := by have := hC.k_eq; omega
    obtain ⟨c, rfl⟩ := (hC.isLift_r hj hj').cubeEquiv.surjective c'
    rw [(hC.isLift_r hj hj').box_cubeEquiv, (hC.isLift_r hj hj').unionSites_map,
      hC.blockPreimage_subset_blockPreimage_iff] at hc'
    exact ⟨hj, c, hc'⟩
  · rintro ⟨hj, c, hc⟩
    have hj' : j + 1 ≤ C'.k := by have := hC.k_eq; omega
    refine ⟨hj', (hC.isLift_r hj hj').cubeEquiv c, ?_⟩
    rwa [(hC.isLift_r hj hj').box_cubeEquiv, (hC.isLift_r hj hj').unionSites_map,
      hC.blockPreimage_subset_blockPreimage_iff]

variable {P : OperationParams} {n : ℕ}

/-- **Where the operation of run A is active, so is that of run B with the same data, one scale
up** (Core `def:treated-components`, the last sentence): the start depths are the same, since
`L` and the cube sizes at the shared scales are the same. -/
theorem IsShift.isActive_succ (ha : P.IsActive C n) : P.IsActive C' (n + 1) := by
  have := ha.depth_lt
  obtain ⟨h1, N₀, h2, h3, h4⟩ := ha
  refine ⟨by unfold OperationParams.oldOrder at *; omega, N₀, h2, h3, ?_⟩
  rw [hC.L_eq, show n + 1 - N₀ + 1 = n - N₀ + 1 + 1 by omega, hC.R_succ, h4]

end CubeSystem

/-- **The old order of run B is that of run A plus one** where the operation of run A is
active. -/
theorem OperationParams.IsActive.oldOrder_succ {P : OperationParams} {C : CubeSystem} {n : ℕ}
    (ha : P.IsActive C n) : P.oldOrder (n + 1) = P.oldOrder n + 1 := by
  have := ha.depth_lt
  unfold OperationParams.oldOrder
  omega

/-- **A condition on the scales from the old order of run B on is a condition on the scales from
the old order of run A on**, read one scale up, where the operation of run A is active
(`OperationParams.IsActive.oldOrder_succ`). -/
theorem OperationParams.IsActive.forall_oldOrder_succ_iff {P : OperationParams} {C : CubeSystem}
    {n : ℕ} (ha : P.IsActive C n) {p' p : ℕ → Prop}
    (hp : ∀ i, P.oldOrder n ≤ i → (p' (i + 1) ↔ p i)) :
    (∀ j, P.oldOrder (n + 1) ≤ j → p' j) ↔ ∀ i, P.oldOrder n ≤ i → p i := by
  rw [ha.oldOrder_succ]
  refine ⟨fun H i hi ↦ (hp i hi).1 (H _ (by omega)), fun H j hj ↦ ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact (hp i (by omega)).2 (H i (by omega))

/-! ### The components and the sets `W_j` -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}
  (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ')
include hC h

/-- **The components of `Z_{n+1}` of run B are the lifts of the components of `Z_n` of run A**,
`n ≥ 1`. -/
theorem AgreeShifted.largeComponents_eq_map (hn : 1 ≤ n) :
    ℓ'.largeComponents =
      ℓ.largeComponents.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.toEmbedding
    := by
  rw [largeComponents, largeComponents, h.largeCubes_succ_of_one_le hC hn ℓ.ord_le ℓ'.ord_le,
    touchComponents_map_castEquiv]

variable (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The set `W_{j+1}` of the lift of a component of run A is the lift of its set `W_j`**, at the
shared scales `j ≥ 1` (`def:treated-components`(iii)). -/
theorem AgreeShifted.oldCubes_map {j : ℕ} (hj1 : 1 ≤ j) (hj : j < n) :
    ℓ'.oldCubes (X.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.toEmbedding)
        (Nat.succ_lt_succ hj) =
      (ℓ.oldCubes X hj).map
        (hC.isLift_r (j := j + 1) (hj.trans_le ℓ.ord_le) (Nat.succ_lt_succ hj |>.trans_le
          ℓ'.ord_le)).cubeEquiv.toEmbedding := by
  have hπ := hC.isLift_pi (hj.le.trans ℓ.ord_le) (Nat.succ_le_succ (hj.le.trans ℓ.ord_le) |>.trans
    (by have := hC.k_eq; omega))
  rw [oldCubes, oldCubes, h.largeCubes_succ_of_one_le hC hj1 (hj.le.trans ℓ.ord_le),
    hπ.refine_map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le), ← Finset.map_inter, hπ.meet_map]

/-- **The set `W_{j+1}^{∼k}` of the lift of a component of run A is the preimage of its set
`W_j^{∼k}`**, at the shared scales `j ≥ 1` (`def:treated-components`(iii)). -/
theorem AgreeShifted.oldNbhd_map {j : ℕ} (hj1 : 1 ≤ j) (k : ℕ) :
    ℓ'.oldNbhd (X.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.toEmbedding) (j + 1) k =
      blockPreimage C.L C'.size (ℓ.oldNbhd X j k) := by
  by_cases hj : j < n
  · rw [oldNbhd_of_lt (Nat.succ_lt_succ hj), oldNbhd_of_lt hj, h.oldCubes_map hC X hj1 hj,
      enlargeIter_map_castEquiv, (hC.isLift_r (j := j + 1) _ _).unionSites_map]
  · simp only [oldNbhd, hj, show ¬j + 1 < n + 1 by omega, ↓reduceDIte, blockPreimage_empty]

/-! ### The small and old components -/

variable {P : OperationParams}

/-- **A component of run B is small and old iff it is the lift of a small and old component of run
A** (Core `def:treated-components`(i)–(iii), (v)), where the operation of run A is active: the old
order of run B is `h + 1` (`OperationParams.IsActive.oldOrder_succ`), and each condition at the
scale `j + 1` of run B is the condition at the scale `j ≥ h ≥ 1` of run A for the preimages under
the blocking (`AgreeShifted.oldNbhd_map`, `IsShift.inCube_succ_blockPreimage_iff`,
`isBox_blockPreimage_iff`, `inShortBox_blockPreimage_iff`), the freeness (v) being read on the
lifts of the cubes (`CubeGrid.IsLift.cover_map`). -/
theorem AgreeShifted.isSmallOld_map_iff (ha : P.IsActive C n) :
    ℓ'.IsSmallOld P (X.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.toEmbedding) ↔
      ℓ.IsSmallOld P X := by
  have hπ := hC.isLift_pi ℓ.ord_le ℓ'.ord_le
  have hr := hC.isLift_r ℓ.ord_le ℓ'.ord_le
  have hs := hC.size_eq.symm
  have h1 := ha.one_le_oldOrder
  have hn1 : 1 ≤ n := h1.trans (P.oldOrder_le n)
  have hX := hπ.unionSites_map X
  have hmem : ∀ Y, Y.map hπ.cubeEquiv.toEmbedding ∈ ℓ'.largeComponents ↔ Y ∈ ℓ.largeComponents :=
    fun Y ↦ by rw [h.largeComponents_eq_map hC hn1]; exact mem_map' _
  -- the conditions (i)–(iii), (v) one by one
  have hbox : (∀ j, P.oldOrder (n + 1) ≤ j → j ≤ n + 1 →
      IsBox (ℓ'.Z j ∩ (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding))) ↔
      ∀ j, P.oldOrder n ≤ j → j ≤ n → IsBox (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X) := by
    refine ha.forall_oldOrder_succ_iff fun i hi ↦ ?_
    rw [h.Z_succ (h1.trans hi), hX, ← blockPreimage_inter, isBox_blockPreimage_iff hs C.odd_L,
      Nat.add_le_add_iff_right]
  have hcube : (∀ j, P.oldOrder (n + 1) ≤ j → j ≤ n + 1 → C'.InCube j 100
      (ℓ'.Z j ∩ (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding))) ↔
      ∀ j, P.oldOrder n ≤ j → j ≤ n → C.InCube j 100 (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X) := by
    refine ha.forall_oldOrder_succ_iff fun i hi ↦ ?_
    rw [h.Z_succ (h1.trans hi), hX, ← blockPreimage_inter, hC.inCube_succ_blockPreimage_iff,
      Nat.add_le_add_iff_right]
  have hΩ : (∀ j, P.oldOrder (n + 1) ≤ j → j < n + 1 →
      (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding) \ ℓ'.Ω (j + 1) =
        ℓ'.oldNbhd (X.map hπ.cubeEquiv.toEmbedding) j 8) ↔
      ∀ j, P.oldOrder n ≤ j → j < n →
        (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1) = ℓ.oldNbhd X j 8 := by
    refine ha.forall_oldOrder_succ_iff fun i hi ↦ ?_
    rw [h.Ω_succ (i + 1) (by omega), hX, ← blockPreimage_sdiff, h.oldNbhd_map hC X (h1.trans hi),
      hC.blockPreimage_inj, Nat.add_lt_add_iff_right]
  have hZ : (∀ j, P.oldOrder (n + 1) ≤ j → j < n + 1 →
      ℓ'.Z (j + 1) ∩ (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding) =
        ℓ'.oldNbhd (X.map hπ.cubeEquiv.toEmbedding) j 10) ↔
      ∀ j, P.oldOrder n ≤ j → j < n →
        ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X = ℓ.oldNbhd X j 10 := by
    refine ha.forall_oldOrder_succ_iff fun i hi ↦ ?_
    rw [h.Z_succ (by omega : 1 ≤ i + 1), hX, ← blockPreimage_inter,
      h.oldNbhd_map hC X (h1.trans hi), hC.blockPreimage_inj, Nat.add_lt_add_iff_right]
  have hS : (∀ j, P.oldOrder (n + 1) ≤ j → ∀ hj : j < n + 1,
      ℓ'.S (j + 1) ∩ (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding) =
        (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding) ∩
          (ℓ'.Ω (j + 1) \ (C'.r (j + 1) (hj.trans_le ℓ'.ord_le)).shrinkSites (ℓ'.Ω (j + 1)) 1)) ↔
      ∀ j, P.oldOrder n ≤ j → ∀ hj : j < n,
        ℓ.S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X = (C.pi n ℓ.ord_le).unionSites X ∩
          (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1) := by
    refine ha.forall_oldOrder_succ_iff fun i hi ↦ ?_
    have key : ∀ hj : i + 1 < n + 1,
        ℓ'.S (i + 1 + 1) ∩ (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding) =
          (C'.pi (n + 1) ℓ'.ord_le).unionSites (X.map hπ.cubeEquiv.toEmbedding) ∩
            (ℓ'.Ω (i + 1 + 1) \
              (C'.r (i + 1 + 1) (hj.trans_le ℓ'.ord_le)).shrinkSites (ℓ'.Ω (i + 1 + 1)) 1) ↔
        ℓ.S (i + 1) ∩ (C.pi n ℓ.ord_le).unionSites X = (C.pi n ℓ.ord_le).unionSites X ∩
          (ℓ.Ω (i + 1) \ (C.r (i + 1) (by have := ℓ.ord_le; omega)).shrinkSites (ℓ.Ω (i + 1)) 1) :=
      fun hj ↦ by
        rw [h.S_succ (i + 1) (by omega), h.Ω_succ (i + 1) (by omega), hX,
          (hC.isLift_r (j := i + 1) (by have := ℓ.ord_le; omega)
            (hj.trans_le ℓ'.ord_le)).shrinkSites_blockPreimage, ← blockPreimage_inter,
          ← blockPreimage_sdiff, ← blockPreimage_inter, hC.blockPreimage_inj]
    exact ⟨fun H hj ↦ (key (by omega)).1 (H (by omega)), fun H hj ↦ (key hj).2 (H (by omega))⟩
  have hfree : (∀ X'' ∈ ℓ'.largeComponents, X'' ≠ X.map hπ.cubeEquiv.toEmbedding →
      Disjoint (enlargeIter (2 * P.width + 2) (cover (C'.pi (n + 1) ℓ'.ord_le) (C'.r (n + 1)
        ℓ'.ord_le) (X.map hπ.cubeEquiv.toEmbedding)))
        (enlargeIter P.width (cover (C'.pi (n + 1) ℓ'.ord_le) (C'.r (n + 1) ℓ'.ord_le) X''))) ↔
      ∀ X'' ∈ ℓ.largeComponents, X'' ≠ X →
        Disjoint (enlargeIter (2 * P.width + 2) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X))
          (enlargeIter P.width (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X'')) := by
    rw [h.largeComponents_eq_map hC hn1, forall_mem_map]
    refine forall₂_congr fun Y _ ↦ ?_
    rw [Equiv.toEmbedding_apply, Equiv.finsetCongr_apply, Ne, map_inj, hπ.cover_map hr,
      hπ.cover_map hr, enlargeIter_map_castEquiv, enlargeIter_map_castEquiv, disjoint_map]
  constructor
  · intro hB
    exact ⟨(hmem X).1 hB.mem_largeComponents, ha,
      hC.inCube_succ_blockPreimage_iff.1 (hX ▸ hB.inCube),
      (inShortBox_blockPreimage_iff hs C.odd_L).1 (hX ▸ hB.inShortBox),
      hbox.1 hB.isBox_inter, hcube.1 hB.inCube_inter, hΩ.1 hB.sdiff_Ω, hZ.1 hB.Z_inter,
      hS.1 hB.S_inter, hfree.1 hB.free⟩
  · intro hA
    exact ⟨(hmem X).2 hA.mem_largeComponents, hC.isActive_succ ha,
      hX ▸ hC.inCube_succ_blockPreimage_iff.2 hA.inCube,
      hX ▸ (inShortBox_blockPreimage_iff hs C.odd_L).2 hA.inShortBox,
      hbox.2 hA.isBox_inter, hcube.2 hA.inCube_inter, hΩ.2 hA.sdiff_Ω, hZ.2 hA.Z_inter,
      hS.2 hA.S_inter, hfree.2 hA.free⟩

/-- **The small and old components of run B are the lifts of those of run A**, where the operation
of run A is active (`AgreeShifted.isSmallOld_map_iff`). -/
theorem AgreeShifted.smallOldComponents_eq_map (ha : P.IsActive C n) :
    ℓ'.smallOldComponents P = (ℓ.smallOldComponents P).map
      (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.toEmbedding := by
  ext X'
  obtain ⟨X, rfl⟩ := (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.surjective X'
  rw [mem_map_equiv, Equiv.symm_apply_apply, Equiv.finsetCongr_apply, mem_smallOldComponents,
    mem_smallOldComponents]
  exact h.isSmallOld_map_iff hC X ha

end Label

end WilsonLoop

end CoreLean
