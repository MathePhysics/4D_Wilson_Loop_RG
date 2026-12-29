module

public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.BoxCrossingBound
public import CoreLean.WilsonLoop.Core.BoxExtension
public import CoreLean.WilsonLoop.Core.ScaleSite

/-!
# Two fields on the bonds of a shell and on the bonds which enter the next box, on the torus

Let `P ⊃ P'` be boxes of points of `T^{(n+1)}`, and let the points of `T^{(n)}` in the blocks of the points of `P'` contain a further box, which stays farther than a
block from their complement. A field of `T^{(n+1)}` is given on `P \ P'` and on the bonds which enter `P'`, and on the outermost layer of `P'` it is the average of a
field of `T^{(n)}`. This file carries Core, `lem:box-tree-values`, from the coordinates of `ℤ⁴` (`Core/BoxCrossingBound.lean`) to this situation.

* `LatticePath.exists_norm_stepAverage_mul_inv_hol_le`: the average at a bond is within `6L²η` of the transport along the straight path between the centres of its blocks.
* `LatticePath.IsNestedBox`: the boxes in coordinates.
* `LatticePath.IsNestedBox.exists_dev_mul_inv_le`: two pairs of fields which agree on the trees are close on the bonds which enter `P'` (part (i)).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.LatticePath

open CubeGrid (parent)
open LatticePaths LatticeKappa BlockPaths RelativeAverage AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The average against the straight path -/

section Average

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average at a bond against the straight path between the centres** (Core, the proof of `lem:block-bond-comparison`, `‖e^{iβ_c} - 1‖ ≤ 144 L²η`): if the
plaquettes with their corners in the two blocks of the bond `c = (μ, y)` are within `β` of `1` and `L²β` is small, `M(V)(c)` is within `6L²β` of `V([c])`. -/
theorem exists_norm_stepAverage_mul_inv_hol_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k) (V : GField G (S.cellNum n)) (β : ℝ), 0 ≤ β → (S.L : ℝ) ^ 2 * β ≤ c →
      ∀ (μ : Fin 4) (y : Site (S.cellNum (n + 1))),
      (∀ p ∈ plaquettesIn (S.bondPts hn (μ, y)), ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) →
      ‖(((stepAverage S hr n hn V μ y : G.carrier) : GLN) : Mat) - V.toConfig.hol (segZ μ (S.centreChild n hn y) (S.L : ℤ))‖ ≤ 6 * S.L ^ 2 * β := by
  have hsN1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hr0 := hr.pos
  refine ⟨r / (4 * Real.sqrt N), by positivity, fun S n hn V β hβ hβc μ y hP => ?_⟩
  set h := (S.L - 1) / 2 with hh
  have hL : ((2 * h + 1 : ℕ) : ℝ) = S.L := congrArg Nat.cast S.L_eq_two_mul_blockRadius_add_one.symm
  have hLZ : ((2 * h + 1 : ℕ) : ℤ) = S.L := congrArg Nat.cast S.L_eq_two_mul_blockRadius_add_one.symm
  have hβr : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * β) ≤ r := by
    have h2 : (S.L : ℝ) ^ 2 * β * (4 * Real.sqrt N) ≤ r := (le_div_iff₀ (by positivity)).1 hβc
    linarith
  have hhL : (h : ℝ) ≤ S.L / 2 := by rw [← hL]; push_cast; linarith
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hcoef : 4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2 ≤ 7 / 2 * (S.L : ℝ) ^ 2 := by
    rw [hL]
    have h1 : (S.L : ℝ) * h ≤ S.L * (S.L / 2) := mul_le_mul_of_nonneg_left hhL (Nat.cast_nonneg _)
    have h2 : (h : ℝ) ^ 2 ≤ (S.L / 2) ^ 2 := pow_le_pow_left₀ h0 hhL 2
    linarith
  have hLβ : 0 ≤ (S.L : ℝ) ^ 2 * β := by positivity
  have hsmall : (4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2) * β ≤ r := by
    have h1 := mul_le_mul_of_nonneg_right hcoef hβ
    have h2 : 4 * ((S.L : ℝ) ^ 2 * β) ≤ Real.sqrt N * (4 * ((S.L : ℝ) ^ 2 * β)) := le_mul_of_one_le_left (by positivity) hsN1
    linarith
  have hPtwo : PlaqBound V.toConfig (boxR (S.centreChild n hn y) (loB h) (hiB h μ)) β :=
    plaqBound_mono (fun z hz ↦ Finset.mem_coe.2 ((S.mem_twoBlocks_centreChild_iff hn).1 hz)) (plaqBound_toConfig_iff.2 hP)
  have hM : ((stepAverage S hr n hn V μ y : G.carrier) : GLN) = avgM V.toConfig (S.centreChild n hn y) μ h :=
    S.coe_stepAverage_eq_avgM_centreChild hn hr hβ hβr μ y fun z ν ν' hz ↦
      plaqDev_le_of_forall_mem_plaquettesIn hβ (fun p hp ↦ (hs_le_opNorm (NeZero.pos N) _).trans (hP p hp)) hz
  have hA := norm_avgM_sub_hol_segZ_le hG hr V.isGField_toConfig hβ hPtwo hsmall
  rw [← hM, hLZ] at hA
  refine hA.trans ?_
  have h3 : Real.pi / 2 ≤ 1.58 := by linarith [Real.pi_lt_d2]
  calc Real.pi / 2 * ((4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2) * β)
      ≤ 1.58 * (7 / 2 * (S.L : ℝ) ^ 2 * β) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_right hcoef hβ) (by positivity) (by norm_num)
    _ ≤ 6 * S.L ^ 2 * β := by linarith

/-- The transport along `k` increasing steps from `p` is the holonomy along the straight path of `k` bonds. -/
theorem lift_walk_replicate {m : ℕ} [NeZero m] (V : GField G m) (x₀ : Site m) (p : Pt) (μ : Fin 4) (k : ℕ) :
    ((FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (walk p (List.replicate k (μ, true))) : G.carrier) : GLN) =
      V.toConfig.hol (LatticePaths.seg μ true (proj x₀ p) k) := by
  induction k generalizing p with
  | zero => simp [walk, LatticePaths.seg]
  | succ k ih =>
    rw [List.replicate_succ, walk, map_mul, Subgroup.coe_mul]
    have h1 : stepTo p (μ, true) = p + e μ := rfl
    rw [h1, ih, proj_add_e]
    simp [LatticePaths.seg, stepBd, bd, Config.hol, Config.val, dvec]

end Average

/-! ### The boxes in coordinates -/

variable {S : Scales} {n : ℕ}

/-- **Two boxes of points of `T^{(n+1)}` and a third box of points of `T^{(n)}`** (Core, the paragraph before `lem:tree-loops`): the box `P` with the first corner `x₀` and
the sides `ℓ`, the box `P'` inside it with the first corner `x₀ + r` and the sides `s`, the box of the points of `T^{(n)}` in the blocks of the points of `P'`, with
the first corner `z₀`, and the box with the first corner `z₀ + r_f` and the sides `s_f` inside it, which is farther than a block from its complement. -/
structure IsNestedBox (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k) (x₀ : Site (S.cellNum (n + 1))) (ℓv r s : Fin 4 → ℕ) (z₀ : Site (S.cellNum n))
    (rf sf : Fin 4 → ℕ) : Prop where
  r_pos : ∀ μ, 0 < r μ
  three_le : ∀ μ, 3 ≤ s μ
  room : ∀ μ, r μ + s μ < ℓv μ
  short : ∀ μ, ℓv μ < S.cellNum (n + 1)
  corner : z₀ = ofs (S.centreChild n hn (pt x₀ r)) fun _ => -(S.blockRadius : ℤ)
  inner_le : ∀ μ, S.L ≤ rf μ
  sf_pos : ∀ μ, 0 < sf μ
  outer_le : ∀ μ, rf μ + sf μ + S.L ≤ S.L * s μ

/-- The centre of the block of a displaced point. -/
theorem centreChild_ofs (hn : n + 1 ≤ S.k) (y : Site (S.cellNum (n + 1))) (w : Fin 4 → ℤ) :
    S.centreChild n hn (ofs y w) = ofs (S.centreChild n hn y) fun μ => S.L * w μ := by
  refine (S.centreChild_eq_cast_scaleSite hn _).trans ((congrArg (Site.cast _) (scaleSite_ofs S.L y w)).trans ?_)
  rw [Site.cast_ofs]
  exact congrArg (fun z => ofs z _) (S.centreChild_eq_cast_scaleSite hn y).symm

/-- The outermost layer of a box. -/
def boxSurface {m : ℕ} [NeZero m] (y₀ : Site m) (s : Fin 4 → ℕ) : Finset (Site m) :=
  Cubes.box y₀ s \ Cubes.box (pt y₀ 1) (s - 2)

namespace IsNestedBox

variable {hn : n + 1 ≤ S.k} {x₀ : Site (S.cellNum (n + 1))} {ℓv r s : Fin 4 → ℕ} {z₀ : Site (S.cellNum n)} {rf sf : Fin 4 → ℕ}
  (H : IsNestedBox S n hn x₀ ℓv r s z₀ rf sf)

include H

theorem s_pos (μ : Fin 4) : 0 < s μ := by have := H.three_le μ; omega

/-- The boxes `(P, P')` in the coordinates relative to `x₀`. -/
abbrev boxes : Boxes := shellBoxes ℓv r s H.r_pos H.s_pos H.room

theorem corner_lt (μ : Fin 4) : H.boxes.c μ + 1 < H.boxes.d μ := by
  have := H.three_le μ
  change (r μ : ℤ) + 1 < r μ + s μ - 1
  omega

theorem outer_lt (μ : Fin 4) : rf μ + sf μ < S.L * s μ := by have := H.outer_le μ; have := S.L_pos; omega

/-- The boxes of the finer lattice in the coordinates relative to `z₀`. -/
abbrev fineBoxes : Boxes := shellBoxes (fun μ => S.L * s μ) rf sf (fun μ => S.L_pos.trans_le (H.inner_le μ)) H.sf_pos H.outer_lt

theorem fine_short (μ : Fin 4) : S.L * s μ < S.cellNum n := by
  rw [← S.L_mul_cellNum_succ (show n < S.mT + S.k by omega)]
  exact Nat.mul_lt_mul_of_pos_left (by have := H.room μ; have := H.short μ; omega) S.L_pos

theorem isRefinement : Boxes.IsRefinement (H.boxes.surface H.corner_lt) H.fineBoxes S.L S.blockRadius where
  hL := S.L_eq_two_mul_blockRadius_add_one
  hSc _ := rfl
  hSd _ := rfl
  hb μ := by
    change ((S.L * s μ : ℕ) : ℤ) - 1 = 0 + S.L * ((r μ : ℤ) + s μ - 1 - r μ + 1) - 1
    push_cast; ring
  hc μ := by
    have := H.inner_le μ
    change (0 : ℤ) + S.L ≤ rf μ
    omega
  hd μ := by
    have := H.outer_le μ
    change (rf μ : ℤ) + sf μ - 1 + S.L ≤ ((S.L * s μ : ℕ) : ℤ) - 1
    omega

/-- The centre of the block of a point of `T^{(n+1)}` in the coordinates of the finer lattice. -/
theorem centreChild_proj (w : Pt) : S.centreChild n hn (proj x₀ w) = proj z₀ (Boxes.centrePt (H.boxes.surface H.corner_lt) H.fineBoxes S.L S.blockRadius w) := by
  have h1 : proj x₀ w = ofs (pt x₀ r) fun μ => w μ - r μ := by
    funext μ
    simp [proj, pt, ofs]
  have h2 : proj z₀ (Boxes.centrePt (H.boxes.surface H.corner_lt) H.fineBoxes S.L S.blockRadius w) =
      ofs z₀ fun μ => 0 + S.blockRadius + S.L * (w μ - r μ) := rfl
  refine (congrArg (S.centreChild n hn) h1).trans ((centreChild_ofs hn _ _).trans ?_)
  rw [h2, H.corner, ofs_ofs]
  congr 1
  funext μ
  simp only [Pi.add_apply]
  ring

/-- The points of `P \ P⁻` in the coordinates of `ℤ⁴`. -/
theorem proj_mem_of_shrink {w : Pt} (hw : (H.boxes.shrink H.corner_lt).Shell w) :
    proj x₀ w ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ (r + 1)) (s - 2) := by
  have h1 : ∀ μ, 0 < (r + 1) μ := fun μ => Nat.succ_pos _
  have h2 : ∀ μ, 0 < (s - 2) μ := fun μ => by have := H.three_le μ; change 0 < s μ - 2; omega
  have h3 : ∀ μ, (r + 1) μ + (s - 2) μ < ℓv μ := fun μ => by
    have := H.three_le μ; have := H.room μ; change r μ + 1 + (s μ - 2) < _; omega
  refine proj_mem (hr := h1) (hs := h2) (hrs := h3) H.short ⟨hw.1, hw.2.imp fun μ h => ?_⟩
  have h4 := H.three_le μ
  change w μ < (r μ : ℤ) + 1 ∨ (r μ : ℤ) + s μ - 1 - 1 < w μ at h
  change w μ < ((r μ + 1 : ℕ) : ℤ) ∨ ((r μ + 1 : ℕ) : ℤ) + ((s μ - 2 : ℕ) : ℤ) - 1 < w μ
  omega

omit H in
theorem pt_add_one {m : ℕ} (x₀ : Site m) (r : Fin 4 → ℕ) : pt (pt x₀ r) 1 = pt x₀ (r + 1) := by
  funext μ
  simp [pt, add_assoc]

/-- The points of the outermost layer of `P'` in the coordinates of `ℤ⁴`. -/
theorem proj_mem_boxSurface {w : Pt} (hw : (H.boxes.surface H.corner_lt).Shell w) : proj x₀ w ∈ boxSurface (pt x₀ r) s := by
  have h1 := mem_sdiff.1 (H.proj_mem_of_shrink hw.shrink_of_surface)
  rw [boxSurface, pt_add_one]
  refine mem_sdiff.2 ⟨(mem_box_pt_iff_val fun μ => (H.room μ).trans (H.short μ)).2 fun μ => ?_, h1.2⟩
  have h2 : (r μ : ℤ) ≤ w μ := (hw.1 μ).1
  have h3 : w μ ≤ (r μ : ℤ) + s μ - 1 := (hw.1 μ).2
  have h4 := H.room μ; have h5 := H.short μ
  have h6 : (((proj x₀ w μ - x₀ μ).val : ℕ) : ℤ) = w μ := by
    rw [proj, add_sub_cancel_left, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The coordinates of a point of the outermost layer of `P'`. -/
theorem shell_coord_of_mem_boxSurface {y : Site (S.cellNum (n + 1))} (hy : y ∈ boxSurface (pt x₀ r) s) :
    (H.boxes.surface H.corner_lt).Shell (coord x₀ y) := by
  rw [boxSurface, pt_add_one, mem_sdiff, mem_box_pt_iff_val fun μ => (H.room μ).trans (H.short μ),
    mem_box_pt_iff_val fun μ => by have := H.room μ; have := H.short μ; have := H.three_le μ; change r μ + 1 + (s μ - 2) < _; omega] at hy
  obtain ⟨μ, hμ⟩ := not_forall.1 hy.2
  refine ⟨fun ν => ?_, μ, ?_⟩
  · have h1 := hy.1 ν
    change (r ν : ℤ) ≤ ((y ν - x₀ ν).val : ℤ) ∧ ((y ν - x₀ ν).val : ℤ) ≤ (r ν : ℤ) + s ν - 1
    omega
  · have h1 := hy.1 μ; have h2 := H.three_le μ
    change ¬(r μ + 1 ≤ (y μ - x₀ μ).val ∧ (y μ - x₀ μ).val < r μ + 1 + (s μ - 2)) at hμ
    change ((y μ - x₀ μ).val : ℤ) < (r μ : ℤ) + 1 ∨ (r μ : ℤ) + s μ - 1 - 1 < ((y μ - x₀ μ).val : ℤ)
    omega

/-- The points of the blocks of the outermost layer of `P'` lie in the shell of the finer lattice. -/
theorem mem_fine_of_parent_mem {z : Site (S.cellNum n)} (hz : parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∈ boxSurface (pt x₀ r) s) :
    z ∈ Cubes.box z₀ (fun μ => S.L * s μ) \ Cubes.box (pt z₀ rf) sf := by
  set y := parent (S.cells n (by omega)) (S.cells (n + 1) hn) z with hy
  have h1 := H.shell_coord_of_mem_boxSurface hz
  set w := coord x₀ y
  set m := S.axialOffset hn z
  have hm : ∀ μ, (m μ).natAbs ≤ S.blockRadius := fun μ => by
    have := S.natAbs_axialOffset_le hn z μ
    simp only [Scales.blockRadius]; omega
  have h2 : z = proj z₀ (Boxes.centrePt (H.boxes.surface H.corner_lt) H.fineBoxes S.L S.blockRadius w + m) := by
    have h3 : S.blockCentre n hn z = proj z₀ (Boxes.centrePt (H.boxes.surface H.corner_lt) H.fineBoxes S.L S.blockRadius w) := by
      exact (congrArg (S.centreChild n hn) (proj_coord x₀ y).symm).trans (H.centreChild_proj w)
    rw [← S.ofs_axialOffset hn z, h3]
    funext μ
    simp [proj, ofs, m, add_assoc]
  have hL := S.L_eq_two_mul_blockRadius_add_one
  have hL0 : (0 : ℤ) < S.L := by exact_mod_cast S.L_pos
  rw [h2]
  refine proj_mem (hr := fun μ => S.L_pos.trans_le (H.inner_le μ)) (hs := H.sf_pos) (hrs := H.outer_lt) H.fine_short ⟨fun μ => ?_, ?_⟩
  · have b1 : (r μ : ℤ) ≤ w μ := (h1.1 μ).1
    have b2 : w μ ≤ (r μ : ℤ) + s μ - 1 := (h1.1 μ).2
    have b3 := hm μ
    have m1 : (0 : ℤ) ≤ S.L * (w μ - r μ) := mul_nonneg hL0.le (by omega)
    have m2 : (S.L : ℤ) * (w μ - r μ) ≤ S.L * (s μ - 1) := mul_le_mul_of_nonneg_left (by omega) hL0.le
    have m3 : (S.L : ℤ) * (s μ - 1) = S.L * s μ - S.L := by ring
    change (0 : ℤ) ≤ 0 + S.blockRadius + S.L * (w μ - r μ) + m μ ∧ 0 + S.blockRadius + S.L * (w μ - r μ) + m μ ≤ ((S.L * s μ : ℕ) : ℤ) - 1
    push_cast
    omega
  · obtain ⟨κ, hκ⟩ := h1.2
    have b1 : (r κ : ℤ) ≤ w κ := (h1.1 κ).1
    have b2 : w κ ≤ (r κ : ℤ) + s κ - 1 := (h1.1 κ).2
    have b3 := hm κ
    have b4 := H.inner_le κ; have b5 := H.outer_le κ
    refine ⟨κ, ?_⟩
    change w κ < (r κ : ℤ) + 1 ∨ (r κ : ℤ) + s κ - 1 - 1 < w κ at hκ
    change 0 + (S.blockRadius : ℤ) + S.L * (w κ - r κ) + m κ < rf κ ∨ (rf κ : ℤ) + sf κ - 1 < 0 + S.blockRadius + S.L * (w κ - r κ) + m κ
    rcases hκ with hκ | hκ
    · left
      rw [show w κ = r κ by omega, sub_self, mul_zero]
      omega
    · right
      rw [show w κ = (r κ : ℤ) + s κ - 1 by omega, show (S.L : ℤ) * ((r κ : ℤ) + s κ - 1 - r κ) = S.L * s κ - S.L by ring]
      have b6 : (rf κ : ℤ) + sf κ + S.L ≤ S.L * s κ := by exact_mod_cast b5
      omega

/-- The bond of the direction `0` to the first corner of `P'`. -/
theorem mem_axialRoot : ((0 : Fin 4), proj x₀ (H.boxes.c - e 0)) ∈ axialRoot (Cubes.box (pt x₀ r) s) := by
  rw [axialRoot_box (fun μ => by have := H.room μ; have := H.short μ; omega) H.s_pos, mem_singleton, Prod.mk.injEq]
  refine ⟨rfl, eq_sub_iff_add_eq.2 ?_⟩
  rw [← proj_add_e, sub_add_cancel]
  funext μ
  change x₀ μ + (((r μ : ℕ) : ℤ) : ZMod _) = x₀ μ + ((r μ : ℕ) : ZMod _)
  rw [Int.cast_natCast]

/-- The coordinates of the ends of a bond between `P \ P'` and the outermost layer of `P'`, as a step which enters `P'`. -/
theorem exists_step {μ : Fin 4} {y : Site (S.cellNum (n + 1))}
    (hy : (y ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s ∧ y + unit _ μ ∈ boxSurface (pt x₀ r) s) ∨
      (y ∈ boxSurface (pt x₀ r) s ∧ y + unit _ μ ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s)) :
    ∃ x : Pt, ∃ τ : Bool, H.boxes.Shell x ∧ (H.boxes.surface H.corner_lt).Shell (stepTo x (μ, τ)) ∧
      stepBd x (μ, τ) = if τ then bd μ (coord x₀ y) else (bd μ (coord x₀ y))⁻¹ := by
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨coord x₀ y, true, shell_coord H.short h1, ?_, rfl⟩
    change (H.boxes.surface H.corner_lt).Shell (coord x₀ y + e μ)
    rw [← coord_add_unit H.short (mem_sdiff.1 h1).1 μ]
    exact H.shell_coord_of_mem_boxSurface h2
  · have h3 := H.shell_coord_of_mem_boxSurface h1
    have h4 : y ∈ Cubes.box x₀ ℓv := by
      have := (mem_sdiff.1 (H.proj_mem_of_shrink h3.shrink_of_surface)).1
      rwa [proj_coord] at this
    have h5 := shell_coord (hr := H.r_pos) (hs := H.s_pos) (hrs := H.room) H.short h2
    rw [coord_add_unit H.short h4 μ] at h5
    refine ⟨coord x₀ y + e μ, false, h5, ?_, ?_⟩
    · change (H.boxes.surface H.corner_lt).Shell (coord x₀ y + e μ - e μ)
      rwa [add_sub_cancel_right]
    · change (bd μ (coord x₀ y + e μ - e μ))⁻¹ = _
      rw [add_sub_cancel_right]; rfl

/-- The corners of a plaquette of the shell `P \ P⁻` on the torus. -/
theorem plaqCorners_subset_of_shrink {q : Plq} (hq : q.In (H.boxes.shrink H.corner_lt).Shell) :
    plaqCorners (proj x₀ q.2) q.1.1 q.1.2 ⊆ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ (r + 1)) (s - 2) := by
  intro y hy
  simp only [plaqCorners, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact H.proj_mem_of_shrink hq.1
  · exact proj_add_e x₀ q.2 _ ▸ H.proj_mem_of_shrink hq.2.1
  · exact proj_add_e x₀ q.2 _ ▸ H.proj_mem_of_shrink hq.2.2.1
  · rw [← proj_add_e, ← proj_add_e]; exact H.proj_mem_of_shrink hq.2.2.2

/-- The corners of a plaquette of the shell of the finer lattice on the torus. -/
theorem plaqCorners_subset_of_fine {q : Plq} (hq : q.In H.fineBoxes.Shell) :
    plaqCorners (proj z₀ q.2) q.1.1 q.1.2 ⊆ Cubes.box z₀ (fun μ => S.L * s μ) \ Cubes.box (pt z₀ rf) sf := by
  intro y hy
  simp only [plaqCorners, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact proj_mem H.fine_short hq.1
  · exact proj_add_e z₀ q.2 _ ▸ proj_mem H.fine_short hq.2.1
  · exact proj_add_e z₀ q.2 _ ▸ proj_mem H.fine_short hq.2.2.1
  · rw [← proj_add_e, ← proj_add_e]; exact proj_mem H.fine_short hq.2.2.2

/-- The points of the two blocks of a bond of the outermost layer of `P'` lie in the shell of the finer lattice. -/
theorem bondPts_subset {c : Fin 4 × Site (S.cellNum (n + 1))} (h1 : c.2 ∈ boxSurface (pt x₀ r) s) (h2 : c.2 + unit _ c.1 ∈ boxSurface (pt x₀ r) s) :
    S.bondPts hn c ⊆ Cubes.box z₀ (fun μ => S.L * s μ) \ Cubes.box (pt z₀ rf) sf := fun z hz => by
  rcases Scales.mem_bondPts.1 hz with h | h
  · exact H.mem_fine_of_parent_mem (h ▸ h1)
  · exact H.mem_fine_of_parent_mem (h ▸ h2)

end IsNestedBox

/-- The holonomy of the boundary of a plaquette in coordinates is that of the plaquette of the torus. -/
theorem dev_lift_bdry {m : ℕ} [NeZero m] {G : GaugeGroup N} (V : GField G m) (x₀ : Site m) (q : Plq) :
    dev (FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (bdry q.1.1 q.1.2 q.2)) =
      ‖((plaq V.toConfig q.1.1 q.1.2 (proj x₀ q.2) : GLN) : Mat) - 1‖ := by
  have h : FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (bdry q.1.1 q.1.2 q.2) =
      V q.1.1 (proj x₀ q.2) * V q.1.2 (proj x₀ q.2 + unit m q.1.1) * (V q.1.1 (proj x₀ q.2 + unit m q.1.2))⁻¹ * (V q.1.2 (proj x₀ q.2))⁻¹ := by
    simp [bdry, bd, proj_add_e]
  rw [dev, h, plaq_eq]; rfl

/-- Two fields which agree on the tree of two boxes have the same transports along its paths. -/
theorem lift_tau_congr {m : ℕ} [NeZero m] {G : GaugeGroup N} {x₀ : Site m} {ℓv r s : Fin 4 → ℕ} {hr : ∀ μ, 0 < r μ} {hs : ∀ μ, 0 < s μ}
    {hrs : ∀ μ, r μ + s μ < ℓv μ} (hℓ : ∀ μ, ℓv μ < m) {V V' : GField G m}
    (hV : ∀ b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s), V b.1 b.2 = V' b.1 b.2) {x : Pt} (hx : (shellBoxes ℓv r s hr hs hrs).Shell x) :
    FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) ((shellBoxes ℓv r s hr hs hrs).tau x) =
      FreeGroup.lift (fun b : Fin 4 × Pt => V' b.1 (proj x₀ b.2)) ((shellBoxes ℓv r s hr hs hrs).tau x) :=
  lift_walk_congr fun _ hb => hV _ (mem_shellTree_of_mem_bonds hℓ hx hb)

section Fields

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **Two fields on the bonds which enter the next box** (Core, `lem:box-tree-values`(i), the second case). Let the fields `V`, `V'` of `T^{(n+1)}` agree on the tree of
`(P, P')` and on the bond of the direction `0` to the first corner of `P'`, and the fields `W`, `W'` of `T^{(n)}` on the tree of the next pair of boxes, and let `V`,
`V'` be the averages of `W`, `W'` on the outermost layer of `P'`. If the plaquettes in `P \ P⁻` are within `η`, `η'` of `1` for `V`, `V'`, and those of the shell of
`T^{(n)}` within `η_f`, `η'_f` for `W`, `W'`, with `L²η_f` and `L²η'_f` small, then `V(b)V'(b)⁻¹` is within `40K²(η + η') + 60L²K²(η_f + η'_f)` of `1` on the
bonds `b` between `P \ P'` and `P'`. -/
theorem IsNestedBox.exists_dev_mul_inv_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k} {x₀ : Site (S.cellNum (n + 1))} {ℓv r' s : Fin 4 → ℕ} {z₀ : Site (S.cellNum n)}
      {rf sf : Fin 4 → ℕ}, IsNestedBox S n hn x₀ ℓv r' s z₀ rf sf → ∀ {K : ℕ}, (∀ μ, ℓv μ ≤ K) → (∀ μ, S.L * s μ ≤ K) →
      ∀ {V V' : GField G (S.cellNum (n + 1))} {W W' : GField G (S.cellNum n)},
      (∀ b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r') s), V b.1 b.2 = V' b.1 b.2) →
      (∀ b ∈ axialRoot (Cubes.box (pt x₀ r') s), V b.1 b.2 = V' b.1 b.2) →
      (∀ b ∈ shellTree (Cubes.box z₀ fun μ => S.L * s μ) (Cubes.box (pt z₀ rf) sf), W b.1 b.2 = W' b.1 b.2) →
      (∀ μ y, y ∈ boxSurface (pt x₀ r') s → y + unit _ μ ∈ boxSurface (pt x₀ r') s → V μ y = stepAverage S hr n hn W μ y) →
      (∀ μ y, y ∈ boxSurface (pt x₀ r') s → y + unit _ μ ∈ boxSurface (pt x₀ r') s → V' μ y = stepAverage S hr n hn W' μ y) →
      ∀ {η η' ηF ηF' : ℝ}, 0 ≤ η → 0 ≤ η' → 0 ≤ ηF → 0 ≤ ηF' → (S.L : ℝ) ^ 2 * ηF ≤ c → (S.L : ℝ) ^ 2 * ηF' ≤ c →
      (∀ x μ ν, plaqCorners x μ ν ⊆ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ (r' + 1)) (s - 2) → ‖((plaq V.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ η) →
      (∀ x μ ν, plaqCorners x μ ν ⊆ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ (r' + 1)) (s - 2) → ‖((plaq V'.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ η') →
      (∀ x μ ν, plaqCorners x μ ν ⊆ Cubes.box z₀ (fun μ => S.L * s μ) \ Cubes.box (pt z₀ rf) sf → ‖((plaq W.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ ηF) →
      (∀ x μ ν, plaqCorners x μ ν ⊆ Cubes.box z₀ (fun μ => S.L * s μ) \ Cubes.box (pt z₀ rf) sf → ‖((plaq W'.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ ηF') →
      ∀ μ y, ((y ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s ∧ y + unit _ μ ∈ boxSurface (pt x₀ r') s) ∨
        (y ∈ boxSurface (pt x₀ r') s ∧ y + unit _ μ ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s)) →
      dev (V μ y * (V' μ y)⁻¹) ≤ 40 * K ^ 2 * (η + η') + 60 * S.L ^ 2 * K ^ 2 * (ηF + ηF') := by
  obtain ⟨c, hc, A⟩ := exists_norm_stepAverage_mul_inv_hol_le hr hG
  refine ⟨c, hc, ?_⟩
  intro S n hn x₀ ℓv r' s z₀ rf sf H K hK hKF V V' W W' hT he hTF hM hM' η η' ηF ηF' h0 h0' h0F h0F' hc1 hc2 hη hη' hηF hηF' μ y hy
  -- the averages against the straight paths
  have hκ : ∀ {V : GField G (S.cellNum (n + 1))} {W : GField G (S.cellNum n)} {ηF : ℝ}, 0 ≤ ηF → (S.L : ℝ) ^ 2 * ηF ≤ c →
      (∀ μ y, y ∈ boxSurface (pt x₀ r') s → y + unit _ μ ∈ boxSurface (pt x₀ r') s → V μ y = stepAverage S hr n hn W μ y) →
      (∀ x μ ν, plaqCorners x μ ν ⊆ Cubes.box z₀ (fun μ => S.L * s μ) \ Cubes.box (pt z₀ rf) sf → ‖((plaq W.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ ηF) →
      ∀ μ w, (H.boxes.surface H.corner_lt).Shell w → (H.boxes.surface H.corner_lt).Shell (w + e μ) →
        dev (V μ (proj x₀ w) * (FreeGroup.lift (fun b : Fin 4 × Pt => W b.1 (proj z₀ b.2))
          (walk (Boxes.centrePt (H.boxes.surface H.corner_lt) H.fineBoxes S.L S.blockRadius w) (List.replicate S.L (μ, true))))⁻¹) ≤ 6 * S.L ^ 2 * ηF := by
    intro V W ηF h0 hc hM hη μ w h1 h2
    have g1 := H.proj_mem_boxSurface h1
    have g2 : proj x₀ w + unit _ μ ∈ boxSurface (pt x₀ r') s := proj_add_e x₀ w μ ▸ H.proj_mem_boxSurface h2
    have g3 := A S n hn W ηF h0 hc μ (proj x₀ w) fun p hp => hη _ _ _ ((mem_plaquettesIn.1 hp).2.trans (H.bondPts_subset (c := (μ, proj x₀ w)) g1 g2))
    have g4 : ∀ X Y : G.carrier, dev (X * Y⁻¹) = ‖((X : GLN) : Mat) - (Y : GLN)‖ := fun X Y => by
      rw [dev, Subgroup.coe_mul, Subgroup.coe_inv]
      exact norm_mul_inv_sub_one'' (isU_of_mem Y.2)
    rw [g4, lift_walk_replicate, hM μ _ g1 g2, ← H.centreChild_proj w]
    simpa [segZ] using g3
  -- the plaquettes and the trees
  have hK' : ∀ ν, H.boxes.b ν - H.boxes.a ν < K := fun ν => by change (ℓv ν : ℤ) - 1 - 0 < K; have := hK ν; omega
  have hKF' : ∀ ν, H.fineBoxes.b ν - H.fineBoxes.a ν < K := fun ν => by change ((S.L * s ν : ℕ) : ℤ) - 1 - 0 < K; have := hKF ν; omega
  obtain ⟨x, τ, hx, hx', hst⟩ := H.exists_step hy
  have key := dev_crossing_le H.corner_lt H.isRefinement hK' hKF' (V := fun b => V b.1 (proj x₀ b.2)) (V' := fun b => V' b.1 (proj x₀ b.2))
    (W := fun b => W b.1 (proj z₀ b.2)) (W' := fun b => W' b.1 (proj z₀ b.2)) (fun x hx => lift_tau_congr H.short hT hx) (he _ H.mem_axialRoot)
    (fun x hx => lift_tau_congr H.fine_short hTF hx)
    (fun q hq => (dev_lift_bdry V x₀ q).trans_le (hη _ _ _ (H.plaqCorners_subset_of_shrink hq)))
    (fun q hq => (dev_lift_bdry V' x₀ q).trans_le (hη' _ _ _ (H.plaqCorners_subset_of_shrink hq)))
    (fun q hq => (dev_lift_bdry W z₀ q).trans_le (hηF _ _ _ (H.plaqCorners_subset_of_fine hq)))
    (fun q hq => (dev_lift_bdry W' z₀ q).trans_le (hηF' _ _ _ (H.plaqCorners_subset_of_fine hq)))
    h0 h0' h0F h0F' (by positivity) (by positivity) (hκ h0F hc1 hM hηF) (hκ h0F' hc2 hM' hηF') hx hx'
  have hdev : dev (FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (stepBd x (μ, τ)) *
      (FreeGroup.lift (fun b : Fin 4 × Pt => V' b.1 (proj x₀ b.2)) (stepBd x (μ, τ)))⁻¹) = dev (V μ y * (V' μ y)⁻¹) := by
    rw [hst]
    have e1 : ∀ V : GField G (S.cellNum (n + 1)), FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (bd μ (coord x₀ y)) = V μ y := fun V => by
      simp [bd, proj_coord]
    cases τ
    · simp only [Bool.false_eq_true, ite_false, map_inv, e1, inv_inv]
      rw [show (V μ y)⁻¹ * V' μ y = (V μ y)⁻¹ * (V μ y * (V' μ y)⁻¹)⁻¹ * (V μ y)⁻¹⁻¹ by group, dev_conj, dev_inv]
    · simp only [ite_true, e1]
  rw [hdev] at key
  refine key.trans ?_
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by have := hK 0; have := H.room 0; omega)
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hs : 0 ≤ ηF + ηF' := add_nonneg h0F h0F'
  have k1 : (K : ℝ) ^ 2 * (ηF + ηF') ≤ S.L ^ 2 * (K ^ 2 * (ηF + ηF')) := le_mul_of_one_le_left (by positivity) hL1
  have k2 : (S.L : ℝ) ^ 2 * (ηF + ηF') * K ≤ S.L ^ 2 * (ηF + ηF') * K ^ 2 :=
    mul_le_mul_of_nonneg_left (by rw [pow_two]; exact le_mul_of_one_le_left (by positivity) hK1) (by positivity)
  linarith

omit [NeZero N] [CompactSpace G.carrier] in
/-- **Two fields on the bonds of a shell** (Core, `lem:box-tree-values`(i), the first case): if they agree on the tree of `(P, P')`, `V(b)V'(b)⁻¹` is within
`5K²(η + η')` of `1` on the bonds with both ends in `P \ P'`. -/
theorem dev_mul_inv_le_of_eq_on_shellTree {m : ℕ} [NeZero m] {x₀ : Site m} {ℓv r' s : Fin 4 → ℕ} (hr' : ∀ μ, 0 < r' μ) (hs : ∀ μ, 0 < s μ)
    (hrs : ∀ μ, r' μ + s μ < ℓv μ) (hℓ : ∀ μ, ℓv μ < m) {K : ℕ} (hK : ∀ μ, ℓv μ ≤ K) {V V' : GField G m}
    (hT : ∀ b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r') s), V b.1 b.2 = V' b.1 b.2) {η η' : ℝ} (h0 : 0 ≤ η) (h0' : 0 ≤ η')
    (hη : ∀ x μ ν, plaqCorners x μ ν ⊆ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s → ‖((plaq V.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ η)
    (hη' : ∀ x μ ν, plaqCorners x μ ν ⊆ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s → ‖((plaq V'.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ η')
    {μ : Fin 4} {y : Site m} (hy : y ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s) (hy' : y + unit m μ ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s) :
    dev (V μ y * (V' μ y)⁻¹) ≤ 5 * K ^ 2 * (η + η') := by
  have hcor : ∀ {q : Plq}, q.In (shellBoxes ℓv r' s hr' hs hrs).Shell →
      plaqCorners (proj x₀ q.2) q.1.1 q.1.2 ⊆ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s := fun {q} hq z hz => by
    simp only [plaqCorners, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact proj_mem hℓ hq.1
    · exact proj_add_e x₀ q.2 _ ▸ proj_mem hℓ hq.2.1
    · exact proj_add_e x₀ q.2 _ ▸ proj_mem hℓ hq.2.2.1
    · rw [← proj_add_e, ← proj_add_e]; exact proj_mem hℓ hq.2.2.2
  have key := dev_step_le (B := shellBoxes ℓv r' s hr' hs hrs) (K := K) (fun ν => by change (ℓv ν : ℤ) - 1 - 0 < K; have := hK ν; omega)
    (V := fun b => V b.1 (proj x₀ b.2)) (V' := fun b => V' b.1 (proj x₀ b.2)) (fun x hx => lift_tau_congr hℓ hT hx)
    (fun q hq => (dev_lift_bdry V x₀ q).trans_le (hη _ _ _ (hcor hq))) (fun q hq => (dev_lift_bdry V' x₀ q).trans_le (hη' _ _ _ (hcor hq))) h0 h0'
    (x := coord x₀ y) (s := (μ, true)) (shell_coord hℓ hy) (by
      change (shellBoxes ℓv r' s hr' hs hrs).Shell (coord x₀ y + e μ)
      rw [← coord_add_unit hℓ (mem_sdiff.1 hy).1 μ]; exact shell_coord hℓ hy')
  have e1 : ∀ V : GField G m, FreeGroup.lift (fun b : Fin 4 × Pt => V b.1 (proj x₀ b.2)) (stepBd (coord x₀ y) (μ, true)) = V μ y := fun V => by
    simp [stepBd, bd, proj_coord]
  rwa [e1, e1] at key

end Fields

end CoreLean.WilsonLoop.LatticePath
