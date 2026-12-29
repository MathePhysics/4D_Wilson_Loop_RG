module

public import CoreLean.WilsonLoop.Core.BoxLayerPoints
public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.BoxTreeValues
public import CoreLean.WilsonLoop.Core.StepRegionsTreated

/-!
# The sides of the boxes of the layers

The boxes `Q_{i+1}` of the layers `h ≤ i ≤ n` of a small and old component have at most `100LMR_{h+1}` points of `T^{(i)}` on a side (Core, the text before `lem:tree-loops`): they lie in a cube of side `100MR_ja_j` with `h < j ≤ i + 1`.

* `CubeSystem.InCube.sidesLE`: the sides of a union of cells in such a cube.
* `Label.IsSmallOld.sidesLE_boxQ`: the sides of the boxes.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- A set in a union of `w` consecutive cubes per direction has at most `w` times the side of a cube coordinates in every direction. -/
theorem CubeGrid.card_image_apply_le {m : ℕ} [NeZero m] {g : CubeGrid m} {A : Finset (Site m)} {c : g.Idx} {w : ℕ} (hA : A ⊆ g.unionSites (Cubes.box c fun _ ↦ w)) (ν : Fin 4) : #(A.image (· ν)) ≤ g.side * w := by
  classical
  refine (card_le_mul_card_image (f := blockIdx g.side g.num) (A.image (· ν)) g.side fun u _ ↦ ?_).trans (Nat.mul_le_mul_left _ ?_)
  · refine (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq ?_
    exact card_filter_blockIdx_eq g.side_mul_num g.odd_side u
  · refine (card_le_card (t := arc (c ν) w) fun u hu ↦ ?_).trans ((card_arc _ _).trans_le (min_le_left _ _))
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact Cubes.mem_box.1 (mem_filter.1 (hA hx)).2 ν

/-- A union of cells has, in every direction, at least the side of a cell times as many coordinates as the set of its cells. -/
theorem CubeGrid.IsUnion.mul_card_image_apply_le {m : ℕ} [NeZero m] {g : CubeGrid m} {A : Finset (Site m)} (hA : g.IsUnion A) (ν : Fin 4) : g.side * #((g.pointsIn A).image (· ν)) ≤ #(A.image (· ν)) := by
  classical
  have h : (g.pointsIn A).image (· ν) ⊆ (A.image (· ν)).image (blockIdx g.side g.num) := fun u hu ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    refine mem_image.2 ⟨g.centre y ν, mem_image_of_mem _ (CubeGrid.mem_pointsIn.1 hy), ?_⟩
    exact congrFun (CubeGrid.cubeOf_centre y) ν
  have hfib : ∀ u ∈ (g.pointsIn A).image (· ν), g.side ≤ #{v ∈ A.image (· ν) | blockIdx g.side g.num v = u} := fun u hu ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    refine (card_filter_blockIdx_eq g.side_mul_num g.odd_side (y ν)).symm.trans_le (card_le_card fun v hv ↦ mem_filter.2 ⟨mem_image.2 ⟨Function.update (g.centre y) ν v, ?_, Function.update_self _ _ _⟩, (mem_filter.1 hv).2⟩)
    refine (hA.centre_mem_iff y).1 (CubeGrid.mem_pointsIn.1 hy) (CubeGrid.mem_sites.2 (funext fun μ ↦ ?_))
    by_cases hμ : μ = ν
    · subst hμ
      rw [CubeGrid.cubeOf, Function.update_self]
      exact (mem_filter.1 hv).2
    · rw [CubeGrid.cubeOf, Function.update_of_ne hμ]
      exact congrFun (CubeGrid.cubeOf_centre y) μ
  calc g.side * #((g.pointsIn A).image (· ν)) = ∑ _u ∈ (g.pointsIn A).image (· ν), g.side := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ (g.pointsIn A).image (· ν), #{v ∈ A.image (· ν) | blockIdx g.side g.num v = u} := sum_le_sum hfib
    _ ≤ ∑ u ∈ (A.image (· ν)).image (blockIdx g.side g.num), #{v ∈ A.image (· ν) | blockIdx g.side g.num v = u} := sum_le_sum_of_subset h
    _ = _ := (card_eq_sum_card_image _ _).symm

/-- **The sides of a union of cells in a cube** (Core, the text before `lem:tree-loops`): a nonempty union of cells of the order `i` in a cube of side `wMR_ja_j`, `m ≤ j ≤ i + 1`, has at most `wLMR_m` points of `T^{(i)}` on a side, also after a signed permutation of the axes. -/
theorem CubeSystem.InCube.sidesLE {C : CubeSystem} {i j m w : ℕ} {A : Finset (Site C.size)} (h : C.InCube j w A) (hmj : m ≤ j) (hji : j ≤ i + 1) (hi : i ≤ C.k) (hA : (C.cells i hi).IsUnion A) (hne : A.Nonempty) (R : SignedPerm (Fin 4)) :
    SidesLE (w * (C.L * C.M * C.R m)) ((C.toScales.pointsAt i hi A).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site) := by
  classical
  obtain ⟨hj, c, hc⟩ := h
  set σ : LatticeSymm (C.cellNum i) := LatticeSymm.ofSignedPerm R
  intro x₀ ℓv hℓ hbox μ
  -- the box is not empty
  obtain ⟨x, hx⟩ := hne
  have hy : (C.cells i hi).cubeOf x ∈ C.toScales.pointsAt i hi A := CubeGrid.mem_pointsIn.2 ((hA.centre_mem_iff _).2 (hA x hx))
  have hz : σ.site ((C.cells i hi).cubeOf x) ∈ Cubes.box x₀ ℓv := hbox ▸ mem_image_of_mem _ hy
  -- the coordinates of the box in the direction `μ`
  have h₁ : ℓv μ ≤ #((Cubes.box x₀ ℓv).image (· μ)) := by
    refine ((card_arc (x₀ μ) (ℓv μ)).trans (min_eq_left (hℓ μ).le)).symm.trans_le (card_le_card fun v hv ↦ ?_)
    refine mem_image.2 ⟨Function.update (σ.site ((C.cells i hi).cubeOf x)) μ v, Cubes.mem_box.2 fun ν ↦ ?_, Function.update_self _ _ _⟩
    by_cases hν : ν = μ
    · subst hν
      rwa [Function.update_self]
    · rw [Function.update_of_ne hν]
      exact Cubes.mem_box.1 hz ν
  have h₂ : #((Cubes.box x₀ ℓv).image (· μ)) ≤ #((C.toScales.pointsAt i hi A).image (· (σ.perm.symm μ))) := by
    rw [← hbox, image_image]
    refine le_of_eq_of_le (congrArg card ?_) (card_image_le (f := fun v ↦ σ.eps (σ.perm.symm μ) * v + σ.shift μ))
    rw [image_image]
    rfl
  have h₃ := (hA.mul_card_image_apply_le (σ.perm.symm μ)).trans (CubeGrid.card_image_apply_le hc _)
  rw [C.r_side hj] at h₃
  have h₄ : (C.cells i hi).side = C.L ^ i := C.toScales.cells_side i hi
  rw [h₄] at h₃
  have h₅ : C.M * C.R j * C.L ^ j * w ≤ C.L ^ i * (w * (C.L * C.M * C.R m)) := by
    calc C.M * C.R j * C.L ^ j * w ≤ C.M * C.R m * C.L ^ (i + 1) * w := by
          have := C.R_le_R hmj hj
          have := Nat.pow_le_pow_right C.L_pos hji
          gcongr
      _ = _ := by ring
  exact (h₁.trans h₂).trans (Nat.le_of_mul_le_mul_left (h₃.trans h₅) (pow_pos C.L_pos _))

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The sides of the boxes** (Core, the text before `lem:tree-loops`): `Q_{i+1}`, `h ≤ i ≤ n`, has at most `100LMR_{h+1}` points of `T^{(i)}` on a side, also after a signed permutation of the axes. -/
theorem sidesLE_boxQ (hX : ℓ.IsSmallOld P.toOperationParams X) (R : SignedPerm (Fin 4)) {i : ℕ} (hi : i ≤ C.k) (hhi : P.oldOrder n ≤ i) (hin : i ≤ n) :
    SidesLE (100 * (C.L * C.M * C.R (P.oldOrder n + 1))) ((C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site) := by
  have hb := hX.isActive.oldOrder_lt_baseOrder
  have hb' := hX.isActive.baseOrder_add_one_lt
  have hhn := hX.oldOrder_lt
  -- the box is a union of cells
  have hU : (C.cells i hi).IsUnion (ℓ.boxQ P.toOperationParams X (i + 1)) := by
    rcases hin.eq_or_lt with rfl | hlt
    · rw [boxQ_top]
      exact hX.isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi hi)
    · rw [boxQ, boxShell_succ_sub_eq_reducedRegion (by omega) hlt]
      exact (hX.isUnion_reducedRegion (by omega) hlt).of_dvd (C.cells_side_dvd_pi_succ (hlt.trans_le ℓ.ord_le))
  -- it contains `W_h`
  have hne : (ℓ.boxQ P.toOperationParams X (i + 1)).Nonempty := by
    obtain ⟨c, hc⟩ := hX.oldCubes_nonempty le_rfl hhn
    refine Finset.Nonempty.mono (hX.boxQ_mono (show P.oldOrder n ≤ i + 1 by omega)) ⟨(C.r (P.oldOrder n + 1) (hhn.trans_le ℓ.ord_le)).centre c, ?_⟩
    rw [hX.boxQ_oldOrder]
    refine oldNbhd_mono (Nat.zero_le 1) ?_
    rw [oldNbhd, dite_eq_left hhn]
    exact mem_filter.2 ⟨mem_univ _, (CubeGrid.cubeOf_centre c).symm ▸ hc⟩
  -- the cube
  rcases le_or_gt (i + 1) (P.baseOrder C n) with h | h
  · refine ((hX.inCube_inter (i + 1) (by omega) (by omega)).mono ?_).sidesLE (by omega) le_rfl hi hU hne R
    rw [hX.Z_inter i hhi (by omega), boxQ, boxShell_succ_sub_eq_reducedRegion (by omega) (by omega), reducedRegion_of_le_baseOrder (by omega) h (by omega), Nat.add_sub_cancel]
    exact oldNbhd_mono (by norm_num)
  · refine ((hX.inCube_inter (P.baseOrder C n + 1) (by omega) (by omega)).mono ?_).sidesLE (by omega) (by omega) hi hU hne R
    rw [hX.Z_inter _ (by omega) (by omega)]
    exact (hX.boxQ_subset_treatedBox _).trans (oldNbhd_mono (by norm_num))

end Label.IsSmallOld

end CoreLean.WilsonLoop
