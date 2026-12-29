module

public import CoreLean.WilsonLoop.Core.BoxCrossingLinear
public import CoreLean.WilsonLoop.Core.CubeProblemSymm
public import CoreLean.WilsonLoop.Core.GridIsometries
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.LayerForest
public import CoreLean.WilsonLoop.Core.LatticeSymmLinearPart

/-!
# The boxes of two neighbouring layers in coordinates

For nested boxes `Q_h ⊂ … ⊂ Q_{n+1}` which carry the layers of the scales `h ≤ i ≤ n` (`Scales.IsLayerBoxes`), the points of `T^{(j+1)}` in `Q_{j+2} ⊃ Q_{j+1}` and
those of `T^{(j)}` in `Q_{j+1} ⊃ Q_j` are boxes in the position of `LatticePath.IsNestedBox`, also after a signed permutation of the coordinates.

* `LatticePath.exists_isNestedBox`: boxes of points of two neighbouring lattices, the inner one farther than a block from the complement of the middle one.
* `Scales.IsLayerBoxes.exists_isNestedBox`: the boxes of the layers.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open CubeGrid (parent)
open LatticePaths Blocks

namespace LatticePath

variable {S : Scales} {j : ℕ}

local notation "pt" => CoreLean.pt

/-- The point of `T^{(j+1)}` in whose block the point `z` of `T^{(j)}` lies. -/
def blockPoint (hj : j + 1 ≤ S.k) (z : Site (S.cellNum j)) : Site (S.cellNum (j + 1)) := parent (S.cells j (by omega)) (S.cells (j + 1) hj) z

/-- The centre of the block of a point of `T^{(j+1)}`. -/
def blockMid (hj : j + 1 ≤ S.k) (y : Site (S.cellNum (j + 1))) : Site (S.cellNum j) := S.centreChild j hj y

theorem blockMid_ofs (hj : j + 1 ≤ S.k) (y : Site (S.cellNum (j + 1))) (w : Fin 4 → ℤ) :
    blockMid hj (ofs y w) = ofs (blockMid hj y) fun μ => S.L * w μ :=
  centreChild_ofs hj y w

/-- A point at offsets at most `(L - 1)/2` from the centre of a block lies in the block. -/
theorem blockPoint_ofs_blockMid (hj : j + 1 ≤ S.k) (y : Site (S.cellNum (j + 1))) {m : Fin 4 → ℤ} (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2) :
    blockPoint hj (ofs (blockMid hj y) m) = y := by
  have h : S.blockCentre j hj (S.centreChild j hj y) = blockMid hj y := S.blockCentre_centreChild hj y
  have h1 := S.parent_ofs_blockCentre hj (z := S.centreChild j hj y) (m := m) hm
  rw [h] at h1
  exact h1.trans (S.parent_centreChild hj y)

theorem ofs_blockMid_blockPoint (hj : j + 1 ≤ S.k) (z : Site (S.cellNum j)) : ofs (blockMid hj (blockPoint hj z)) (S.axialOffset hj z) = z :=
  S.ofs_axialOffset hj z

/-- The block of a point displaced by `L w`. -/
theorem blockPoint_ofs_mul (hj : j + 1 ≤ S.k) (z : Site (S.cellNum j)) (w : Fin 4 → ℤ) :
    blockPoint hj (ofs z fun μ => S.L * w μ) = ofs (blockPoint hj z) w := by
  have h : ofs z (fun μ => S.L * w μ) = ofs (blockMid hj (ofs (blockPoint hj z) w)) (S.axialOffset hj z) := by
    rw [blockMid_ofs, ofs_ofs]
    conv_lhs => rw [← ofs_blockMid_blockPoint hj z]
    rw [ofs_ofs, add_comm]
  rw [h]
  exact blockPoint_ofs_blockMid hj _ (S.natAbs_axialOffset_le hj z)

/-- A displacement by `k` in one direction moves a point by at most `|k|`. -/
theorem dinf_ofs_single_le {m : ℕ} [NeZero m] (z : Site m) (μ : Fin 4) (k : ℤ) : dinf (ofs z (Pi.single μ k)) z ≤ k.natAbs := by
  refine dinf_le_iff.2 fun ν => ?_
  have h : ofs z (Pi.single μ k) ν - z ν = (((Pi.single μ k : Fin 4 → ℤ) ν : ℤ) : ZMod m) := by simp [ofs]
  rw [h]
  refine (cd_intCast_le _).trans ?_
  by_cases hν : ν = μ
  · subst hν; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hν]; exact Nat.zero_le _

/-- **The points of `T^{(j)}` in the blocks of the points of a box** form a box with `L` times as many points on a side. -/
theorem mem_box_iff_parent_mem (hj : j + 1 ≤ S.k) {y₀ : Site (S.cellNum (j + 1))} {s : Fin 4 → ℕ} (hs : ∀ μ, s μ < S.cellNum (j + 1)) {z : Site (S.cellNum j)} :
    z ∈ Cubes.box (ofs (blockMid hj y₀) fun _ => -(S.blockRadius : ℤ)) (fun μ => S.L * s μ) ↔
      blockPoint hj z ∈ Cubes.box y₀ s := by
  have hL := S.L_eq_two_mul_blockRadius_add_one
  have hL0 := S.L_pos
  have hcell : ∀ μ, S.L * s μ < S.cellNum j := fun μ => by
    rw [← S.L_mul_cellNum_succ (show j < S.mT + S.k by omega)]
    exact Nat.mul_lt_mul_of_pos_left (hs μ) hL0
  constructor
  · intro hz
    have h1 := mem_box_iff_val.1 hz
    set v : Fin 4 → ℕ := fun μ => (z μ - ofs (blockMid hj y₀) (fun _ => -(S.blockRadius : ℤ)) μ).val with hv
    have h2 : z = ofs (blockMid hj (ofs y₀ fun μ => ((v μ / S.L : ℕ) : ℤ))) fun μ => ((v μ % S.L : ℕ) : ℤ) - S.blockRadius := by
      rw [blockMid_ofs, ofs_ofs]
      funext μ
      have h3 : ((v μ : ℕ) : ZMod (S.cellNum j)) = z μ - ofs (blockMid hj y₀) (fun _ => -(S.blockRadius : ℤ)) μ := ZMod.natCast_zmod_val _
      have h4 : (S.L : ℤ) * ((v μ / S.L : ℕ) : ℤ) + (((v μ % S.L : ℕ) : ℤ) - S.blockRadius) = v μ + -(S.blockRadius : ℤ) := by
        have := Nat.div_add_mod (v μ) S.L
        have h5 : (S.L : ℤ) * ((v μ / S.L : ℕ) : ℤ) + ((v μ % S.L : ℕ) : ℤ) = v μ := by exact_mod_cast this
        omega
      change z μ = blockMid hj y₀ μ + (((S.L : ℤ) * ((v μ / S.L : ℕ) : ℤ) + (((v μ % S.L : ℕ) : ℤ) - S.blockRadius) : ℤ) : ZMod _)
      rw [h4, Int.cast_add, Int.cast_natCast, h3]
      change z μ = blockMid hj y₀ μ + (z μ - (blockMid hj y₀ μ + ((-(S.blockRadius : ℤ) : ℤ) : ZMod _)) + ((-(S.blockRadius : ℤ) : ℤ) : ZMod _))
      ring
    have h6 : blockPoint hj z = ofs y₀ fun μ => ((v μ / S.L : ℕ) : ℤ) := by
      conv_lhs => rw [h2]
      refine blockPoint_ofs_blockMid hj _ fun μ => ?_
      have := Nat.mod_lt (v μ) hL0
      omega
    rw [h6]
    refine mem_box_iff_val.2 fun μ => ?_
    have h7 : v μ / S.L < s μ := (Nat.div_lt_iff_lt_mul hL0).2 (by rw [mul_comm]; exact h1 μ)
    have h8 : ofs y₀ (fun μ => ((v μ / S.L : ℕ) : ℤ)) μ - y₀ μ = ((v μ / S.L : ℕ) : ZMod _) := by
      change y₀ μ + ((((v μ / S.L : ℕ) : ℕ) : ℤ) : ZMod _) - y₀ μ = _
      rw [add_sub_cancel_left, Int.cast_natCast]
    rw [h8, ZMod.val_natCast_of_lt (h7.trans (hs μ))]
    exact h7
  · intro hz
    have h1 := mem_box_iff_val.1 hz
    set y : Site (S.cellNum (j + 1)) := blockPoint hj z with hy
    have hm := S.natAbs_axialOffset_le hj z
    set m := S.axialOffset hj z
    have h2 : z = ofs (blockMid hj (ofs y₀ fun μ => ((y μ - y₀ μ).val : ℤ))) m := by
      have h3 : ofs y₀ (fun μ => ((y μ - y₀ μ).val : ℤ)) = y := by funext μ; simp [ofs]
      rw [h3]; exact (ofs_blockMid_blockPoint hj z).symm
    refine mem_box_iff_val.2 fun μ => ?_
    have h4 := h1 μ
    have h5 := hm μ
    have h6 : (S.L : ℤ) * ((y μ - y₀ μ).val : ℤ) + S.L ≤ S.L * s μ := by
      have : S.L * ((y μ - y₀ μ).val + 1) ≤ S.L * s μ := Nat.mul_le_mul_left _ h4
      rw [mul_add, mul_one] at this
      exact_mod_cast this
    have h60 : (0 : ℤ) ≤ (S.L : ℤ) * ((y μ - y₀ μ).val : ℤ) := by positivity
    have h7 : z μ - ofs (blockMid hj y₀) (fun _ => -(S.blockRadius : ℤ)) μ =
        ((S.L * ((y μ - y₀ μ).val : ℤ) + m μ + S.blockRadius : ℤ) : ZMod _) := by
      conv_lhs => rw [h2, blockMid_ofs]
      simp only [ofs, Pi.add_apply]
      push_cast; ring
    have h8 := hcell μ
    have h9 : (S.L * s μ : ℤ) < S.cellNum j := by exact_mod_cast h8
    have h10 : S.blockRadius = (S.L - 1) / 2 := rfl
    rw [h7]
    have h11 : ((((S.L * ((y μ - y₀ μ).val : ℤ) + m μ + S.blockRadius : ℤ) : ZMod (S.cellNum j)).val : ℕ) : ℤ) =
        S.L * ((y μ - y₀ μ).val : ℤ) + m μ + S.blockRadius := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    have h12 : (((S.L * s μ : ℕ) : ℕ) : ℤ) = S.L * s μ := by push_cast; rfl
    omega

/-- **Boxes of points of two neighbouring lattices in coordinates**: a box `P` of points of `T^{(j+1)}` shorter than the torus, a box `P'` in its interior, and a box `F'`
of points of `T^{(j)}` such that every point within the distance `L` of `F'` lies in the block of a point of `P'`. -/
theorem exists_isNestedBox (hj : j + 1 ≤ S.k) {P P' : Finset (Site (S.cellNum (j + 1)))} {F' : Finset (Site (S.cellNum j))}
    (hP : ∃ x₀ ℓv, (∀ μ, ℓv μ < S.cellNum (j + 1)) ∧ P = Cubes.box x₀ ℓv) (hP' : Cubes.IsBox P') (hint : IsInteriorIn P' P) (hF' : Cubes.IsBox F')
    (hne : F'.Nonempty) (hsep : ∀ z ∈ F', ∀ z', dinf z' z ≤ S.L → blockPoint hj z' ∈ P') :
    ∃ x₀ ℓv r s z₀ rf sf, IsNestedBox S j hj x₀ ℓv r s z₀ rf sf ∧ P = Cubes.box x₀ ℓv ∧ P' = Cubes.box (pt x₀ r) s ∧
      (∀ z, z ∈ Cubes.box z₀ (fun μ => S.L * s μ) ↔ blockPoint hj z ∈ P') ∧ F' = Cubes.box (pt z₀ rf) sf := by
  obtain ⟨x₀, ℓv, hℓ, rfl⟩ := hP
  obtain ⟨z, hz⟩ := hne
  have hL0 := S.L_pos
  have hzP := hsep z hz z (by rw [dinf_self]; exact Nat.zero_le _)
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hint.exists_eq_box_pt hℓ hP' ⟨_, hzP⟩
  have hsm : ∀ μ, s μ < S.cellNum (j + 1) := fun μ => by have := hrs μ; have := hℓ μ; omega
  have hiff := fun z => mem_box_iff_parent_mem (S := S) hj (y₀ := pt x₀ r) hsm (z := z)
  set z₀ := ofs (blockMid hj (pt x₀ r)) fun _ => -(S.blockRadius : ℤ) with hz₀
  -- the sides of the middle box
  have h3 : ∀ μ, 3 ≤ s μ := fun μ => by
    obtain ⟨y, hy⟩ : ∃ y, y = blockPoint hj z := ⟨_, rfl⟩
    rw [← hy] at hzP
    have hstep : ∀ k : ℤ, k.natAbs ≤ 1 → ofs y (Pi.single μ k) ∈
        Cubes.box (pt x₀ r) s := fun k hk => by
      have h1 := hsep z hz (ofs z fun ν => S.L * (Pi.single μ k : Fin 4 → ℤ) ν) (by
        have e : (fun ν => (S.L : ℤ) * (Pi.single μ k : Fin 4 → ℤ) ν) = Pi.single μ (S.L * k) := by
          funext ν
          by_cases hν : ν = μ
          · subst hν; simp
          · simp [Pi.single_eq_of_ne hν]
        rw [e]
        refine (dinf_ofs_single_le z μ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul_left _ hk).trans (mul_one _).le)
      rwa [blockPoint_ofs_mul hj, ← hy] at h1
    have h1 : y + unit _ μ ∈ Cubes.box (pt x₀ r) s := by
      have := hstep 1 le_rfl
      rwa [show ofs y (Pi.single μ 1) = y + unit _ μ by
        funext ν
        by_cases hν : ν = μ
        · subst hν; simp [ofs, unit]
        · simp [ofs, unit, Pi.single_eq_of_ne hν]] at this
    have h2 : y - unit _ μ ∈ Cubes.box (pt x₀ r) s := by
      have := hstep (-1) (by norm_num)
      rwa [show ofs y (Pi.single μ (-1)) = y - unit _ μ by
        funext ν
        by_cases hν : ν = μ
        · subst hν; simp [ofs, unit, sub_eq_add_neg]
        · simp [ofs, unit, Pi.single_eq_of_ne hν]] at this
    have h4 := (add_unit_mem_box_iff_val hsm hzP μ).1 h1
    have h5 := (sub_unit_mem_box_iff_val hsm hzP μ).1 h2
    omega
  -- the inner box of the finer lattice
  have hroom : ∀ μ, S.L * s μ + S.L ≤ S.cellNum j := fun μ => by
    rw [← S.L_mul_cellNum_succ (show j < S.mT + S.k by omega), ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (hsm μ)
  have hfl : ∀ μ, S.L * s μ < S.cellNum j := fun μ => by have := hroom μ; omega
  have hF : ∀ w ∈ F', ∀ w', dinf w' w ≤ S.L → w' ∈ Cubes.box z₀ fun μ => S.L * s μ := fun w hw w' h => (hiff w').2 (hsep w hw w' h)
  have hintF : IsInteriorIn F' (Cubes.box z₀ fun μ => S.L * s μ) := isInteriorIn_iff.2
    ⟨fun w hw => hF w hw w (by rw [dinf_self]; exact Nat.zero_le _), fun w hw μ =>
      ⟨hF w hw _ ((dinf_add_unit w μ).trans hL0), hF w hw _ (by
        have := dinf_add_unit (w - unit _ μ) μ
        rw [sub_add_cancel, dinf_comm] at this
        exact this.trans hL0)⟩⟩
  obtain ⟨rf, sf, hrf, hsf, hrsf, rfl⟩ := hintF.exists_eq_box_pt hfl hF' ⟨z, hz⟩
  have hinner : ∀ μ, rf μ + sf μ < S.cellNum j := fun μ => (hrsf μ).trans (hfl μ)
  refine ⟨x₀, ℓv, r, s, z₀, rf, sf, ⟨hr, h3, hrs, hℓ, hz₀, fun μ => ?_, hsf, fun μ => ?_⟩, rfl, rfl, hiff, rfl⟩
  · -- the first corner of the inner box, lowered by `L`
    by_contra! hlt
    have h1 : pt z₀ rf ∈ Cubes.box (pt z₀ rf) sf := mem_box_iff_val.2 fun ν => by simpa using hsf ν
    have h2 := mem_box_iff_val.1 (hF _ h1 _ ((dinf_ofs_single_le (pt z₀ rf) μ (-(S.L : ℤ))).trans (by simp))) μ
    have h4 : ofs (pt z₀ rf) (Pi.single μ (-(S.L : ℤ))) μ - z₀ μ = ((S.cellNum j - (S.L - rf μ) : ℕ) : ZMod (S.cellNum j)) := by
      rw [Nat.cast_sub (by have := hroom μ; omega), Nat.cast_sub hlt.le]
      simp [ofs, CoreLean.pt]; ring
    rw [h4, ZMod.val_natCast_of_lt (by have := hroom μ; omega)] at h2
    have := hroom μ
    omega
  · -- the last corner of the inner box, raised by `L`
    by_contra! hlt
    have h1 : pt z₀ (fun ν => rf ν + (sf ν - 1)) ∈ Cubes.box (pt z₀ rf) sf := (mem_box_pt_iff_val hinner).2 fun ν => by
      have h5 : pt z₀ (fun ν => rf ν + (sf ν - 1)) ν - z₀ ν = ((rf ν + (sf ν - 1) : ℕ) : ZMod (S.cellNum j)) := by simp [CoreLean.pt]
      have h6 := hsf ν; have h7 := hinner ν
      rw [h5, ZMod.val_natCast_of_lt (by omega)]
      omega
    have h2 := mem_box_iff_val.1 (hF _ h1 _ ((dinf_ofs_single_le (pt z₀ fun ν => rf ν + (sf ν - 1)) μ (S.L : ℤ)).trans (by simp))) μ
    have h4 : ofs (pt z₀ fun ν => rf ν + (sf ν - 1)) (Pi.single μ (S.L : ℤ)) μ - z₀ μ = ((rf μ + (sf μ - 1) + S.L : ℕ) : ZMod (S.cellNum j)) := by
      push_cast
      simp [ofs, CoreLean.pt]; ring
    have h6 := hsf μ; have h7 := hrsf μ; have h8 := hroom μ
    rw [h4, ZMod.val_natCast_of_lt (by omega)] at h2
    omega

end LatticePath

/-! ### The boxes of the layers in the coordinates of a signed permutation -/

/-- A signed permutation of the axes acts on the points of all the lattices alike. -/
theorem CubeGrid.liftSymm_ofSignedPerm {n : ℕ} [NeZero n] (g : CubeGrid n) (R : SignedPerm (Fin 4)) :
    g.liftSymm (LatticeSymm.ofSignedPerm R) = LatticeSymm.ofSignedPerm R := by
  have h : g.centre 0 = 0 := funext fun _ => blockCtr_zero
  exact congrArg (fun t => (⟨_, _, t⟩ : LatticeSymm n)) h

theorem CubeSystem.symmAt_ofSignedPerm (C : CubeSystem) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k) (R : SignedPerm (Fin 4)) :
    C.symmAt hij hj (LatticeSymm.ofSignedPerm R) = LatticeSymm.ofSignedPerm R := by
  have h : (C.cells j hj).centre 0 = 0 := funext fun _ => blockCtr_zero
  have h0 : (C.cells i (hij.trans hj)).centre 0 = 0 := funext fun _ => blockCtr_zero
  have h1 : (C.cells i (hij.trans hj)).cubeOf ((C.cells j hj).centre 0) = 0 := by rw [h, ← h0, CubeGrid.cubeOf_centre]
  exact congrArg (fun t => (⟨_, _, t⟩ : LatticeSymm (C.cellNum i))) h1

/-- The points of the lattice `T^{(i)}` in a set of points of the torus. -/
def Scales.pointsAt (S : Scales) (i : ℕ) (hi : i ≤ S.k) (A : Finset (Site S.size)) : Finset (Site (S.cellNum i)) := (S.cells i hi).pointsIn A

theorem Scales.mem_pointsAt {S : Scales} {i : ℕ} {hi : i ≤ S.k} {A : Finset (Site S.size)} {y : Site (S.cellNum i)} :
    y ∈ S.pointsAt i hi A ↔ (S.cells i hi).centre y ∈ A :=
  CubeGrid.mem_pointsIn

open LatticePath in
/-- **The boxes of two neighbouring layers in coordinates** (Core, the paragraph before `lem:tree-loops`): the points of `T^{(j+1)}` in `Q_{j+2} ⊃ Q_{j+1}` and those of
`T^{(j)}` in `Q_{j+1} ⊃ Q_j`, in the coordinates of a signed permutation of the axes. -/
theorem Scales.IsLayerBoxes.exists_isNestedBox {S : Scales} {h n : ℕ} {Q : ℕ → Finset (Site S.size)} (H : S.IsLayerBoxes h n Q) {j : ℕ} (hhj : h ≤ j)
    (hjn : j + 1 ≤ n) (hj : j + 1 ≤ S.k) (R : SignedPerm (Fin 4)) :
    ∃ x₀ ℓv r s z₀ rf sf, IsNestedBox S j hj x₀ ℓv r s z₀ rf sf ∧
      (S.pointsAt (j + 1) hj (Q (j + 2))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum (j + 1))).site = Cubes.box x₀ ℓv ∧
      (S.pointsAt (j + 1) hj (Q (j + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum (j + 1))).site = Cubes.box (CoreLean.pt x₀ r) s ∧
      (S.pointsAt j (by omega) (Q (j + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum j)).site =
        Cubes.box z₀ (fun μ => S.L * s μ) ∧
      (S.pointsAt j (by omega) (Q j)).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum j)).site = Cubes.box (CoreLean.pt z₀ rf) sf := by
  set Γ : LatticeSymm (S.cellNum (j + 1)) := LatticeSymm.ofSignedPerm R
  set γ : LatticeSymm (S.cellNum j) := LatticeSymm.ofSignedPerm R
  have hpar : ∀ z, blockPoint hj (γ.site z) = Γ.site (blockPoint hj z) := fun z =>
    CubeGrid.parent_site_of_lift ((S.cells j (by omega)).liftSymm_ofSignedPerm R) ((S.cells (j + 1) hj).liftSymm_ofSignedPerm R)
      (Scales.cells_side_dvd_cells _ _ (Nat.le_succ j)) z
  have hu2 := H.isUnion_outer (i := j + 1) (by omega) hjn hj
  have hu1 := H.isUnion_inner (j + 1) (by omega) hjn hj
  have hu0 := H.isUnion_inner j hhj (by omega) (by omega)
  -- the outer box
  have hP : ∃ x₀ ℓv, (∀ μ, ℓv μ < S.cellNum (j + 1)) ∧ (S.pointsAt (j + 1) hj (Q (j + 2))).image Γ.site = Cubes.box x₀ ℓv := by
    obtain ⟨x₀, ℓv, -, h1, h2⟩ := (hu2.isBox_pointsIn (H.isBox (j + 2) (by omega) (by omega))).exists_eq_box_of_inShortBox
      (hu2.inShortBox_pointsIn (H.inShortBox_of_le (by omega) (by omega))) (hu2.pointsIn_nonempty (H.nonempty_of_le (by omega) (by omega)))
    have h3 : S.pointsAt (j + 1) hj (Q (j + 2)) = Cubes.box x₀ ℓv := h2
    rw [h3]
    exact ⟨_, _, fun μ => h1 _, Γ.image_site_box x₀ ℓv⟩
  -- the inner box of the finer lattice
  have hmem : ∀ z, z ∈ S.pointsAt j (by omega) (Q (j + 1)) ↔ blockPoint hj z ∈ S.pointsAt (j + 1) hj (Q (j + 1)) := fun z => by
    rw [Scales.mem_pointsAt, Scales.mem_pointsAt]
    exact hu1.centre_mem_iff_centre_parent_mem (Scales.cells_side_dvd_cells _ _ (Nat.le_succ j)) z
  have hsep : ∀ w ∈ (S.pointsAt j (by omega) (Q j)).image γ.site, ∀ w', dinf w' w ≤ S.L →
      blockPoint hj w' ∈ (S.pointsAt (j + 1) hj (Q (j + 1))).image Γ.site := by
    intro w hw w' hd
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    obtain ⟨z', rfl⟩ : ∃ z', w' = γ.site z' := ⟨γ.invSite w', (γ.site_invSite w').symm⟩
    rw [γ.dinf_site] at hd
    rw [hpar]
    refine mem_image_of_mem _ ((hmem z').1 (Scales.mem_pointsAt.2 ?_))
    refine (H.sep j hhj (by omega)).symm.mem_of_dinf_le (pow_pos S.L_pos _) (Scales.mem_pointsAt.1 hz) ?_
    refine (Scales.dinf_centre_cells (S := S) (by omega) z' z).trans_le ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hd
  obtain ⟨x₀, ℓv, r, s, z₀, rf, sf, h1, h2, h3, h4, h5⟩ := LatticePath.exists_isNestedBox hj (P' := (S.pointsAt (j + 1) hj (Q (j + 1))).image Γ.site)
    (F' := (S.pointsAt j (by omega) (Q j)).image γ.site) hP ((hu1.isBox_pointsIn (H.isBox (j + 1) (by omega) (by omega))).image_site Γ)
    ((H.isInteriorIn (i := j + 1) (by omega) hjn hj).image_site Γ) ((hu0.isBox_pointsIn (H.isBox j hhj (by omega))).image_site γ)
    ((hu0.pointsIn_nonempty (H.nonempty_of_le hhj (by omega))).image _) hsep
  refine ⟨x₀, ℓv, r, s, z₀, rf, sf, h1, h2, h3, ?_, h5⟩
  ext w
  rw [h4]
  obtain ⟨z, rfl⟩ : ∃ z, w = γ.site z := ⟨γ.invSite w, (γ.site_invSite w).symm⟩
  rw [hpar, Γ.site_mem_image_site, γ.site_mem_image_site]
  exact hmem z

end CoreLean.WilsonLoop
