module

public import CoreLean.WilsonLoop.Core.AveragedPlaquettesLocal
public import CoreLean.WilsonLoop.Core.BlockCirculation
public import CoreLean.WilsonLoop.Core.BoxTreeLinear
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.FieldAverageLinear

/-!
# The values on the layers of a box and the curvature of a form

Let `B` be functions on the bonds of the layers of nested boxes which vanish on the tree of the box, and let `A` be a form of the lattice `T^{(0)}` with the averages `L^iQ_iA = B`
within `ω`, up to the means `Y` of the path sums at the points on the outer faces of the layers. Then `|B(b)|²` is at most a multiple of `K²` times the curvature of `A` in the
layers next to `b`, up to a multiple of `K⁶ω²` (Core, `lem:box-tree-values`(ii) and the step (5) of the proof of `lem:box-shells-action`).

* `Scales.IsLayerBoxes.sq_norm_shell_le_of_form`: the bonds of one layer.
* `Scales.IsLayerBoxes.sq_norm_crossing_le_of_form`: the bonds which enter the next box.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Blocks BlockPaths RelativeAverage AxialReference
open LatticePath (blockPoint blockMid mem_box_iff_parent_mem blockPoint_ofs_blockMid)

/-! ### The blocks at the faces of the boxes -/

section Geometry

variable {S : Scales}

theorem CubeGrid.cubeOf_ofs_centre_of_inM {n : ℕ} [NeZero n] (g : CubeGrid n) (y : g.Idx) {v : Fin 4 → ℤ} {ρ : ℕ} (hρ : ρ ≤ (g.side - 1) / 2) (hv : InM ρ v) :
    g.cubeOf (ofs (g.centre y) v) = y := by
  refine CubeGrid.mem_sites.1 (mem_siteBox.2 (dinf_le_iff.2 fun μ => ?_))
  have h : ofs (g.centre y) v μ - g.centre y μ = ((v μ : ℤ) : ZMod n) := by simp [ofs]
  rw [h]
  refine (cd_intCast_le _).trans ?_
  have := hv μ
  omega

theorem Scales.cubeOf_centre_eq_blockPoint {j : ℕ} (hj : j + 1 ≤ S.k) (z : Site (S.cellNum j)) :
    (S.cells (j + 1) hj).cubeOf ((S.cells j (by omega)).centre z) = blockPoint hj z := by
  have h := CubeGrid.parent_cubeOf (Scales.cells_side_dvd_cells (by omega : j ≤ S.k) hj (Nat.le_succ j)) ((S.cells j (by omega)).centre z)
  exact h.symm.trans (congrArg (blockPoint hj) (CubeGrid.cubeOf_centre (g := S.cells j (by omega)) z))

variable {h n : ℕ} {Q : ℕ → Finset (Site S.size)}

theorem subset_of_distGE {m : ℕ} [NeZero m] {D : ℕ} (hD : 0 < D) {A B : Finset (Site m)} (h : DistGE D A Bᶜ) : A ⊆ B := fun x hx => by
  by_contra hB
  have := h x hx x (mem_compl.2 hB)
  rw [dinf_self] at this
  omega

theorem Scales.IsLayerBoxes.subset_succ (H : S.IsLayerBoxes h n Q) {i : ℕ} (hhi : h ≤ i) (hin : i ≤ n) : Q i ⊆ Q (i + 1) :=
  subset_of_distGE (pow_pos S.L_pos _) (H.sep i hhi hin)

/-- A point in the block of a point next to the complement of `Q_{j+1}` does not lie in `Q_j`. -/
theorem notMem_box_of_near {j : ℕ} (hj : j + 1 ≤ S.k) (hsep : DistGE (2 * S.L ^ (j + 1)) (Q j) (Q (j + 1))ᶜ) {x : Site S.size} {y' : Site (S.cellNum (j + 1))}
    (h1 : dinf y' ((S.cells (j + 1) hj).cubeOf x) ≤ 1) (h2 : y' ∉ S.pointsAt (j + 1) hj (Q (j + 1))) : x ∉ Q j := fun hx => by
  have h3 := hsep x hx _ (mem_compl.2 fun h => h2 (Scales.mem_pointsAt.2 h))
  have h4 := CubeGrid.dinf_centre_cubeOf_le (g := S.cells (j + 1) hj) x
  have h5 := S.dinf_centre_cells hj ((S.cells (j + 1) hj).cubeOf x) y'
  have h6 := dinf_triangle x ((S.cells (j + 1) hj).centre ((S.cells (j + 1) hj).cubeOf x)) ((S.cells (j + 1) hj).centre y')
  have h7 := Nat.mul_le_mul_left (S.L ^ (j + 1)) ((dinf_comm _ _).trans_le h1)
  have h8 : (S.cells (j + 1) hj).side = S.L ^ (j + 1) := rfl
  have h9 : 0 < S.L ^ (j + 1) := pow_pos S.L_pos _
  rw [h8] at h4
  omega

theorem Scales.IsLayerBoxes.mem_sdiff_of_boxOuter (H : S.IsLayerBoxes h n Q) {j : ℕ} (hhj : h ≤ j) (hjn : j + 1 ≤ n) (hj : j + 1 ≤ S.k)
    (hsep : DistGE (2 * S.L ^ (j + 1)) (Q j) (Q (j + 1))ᶜ) {x : Site S.size}
    (hx : (S.cells (j + 1) hj).cubeOf x ∈ boxOuter (S.pointsAt (j + 1) hj (Q (j + 2))) (S.pointsAt (j + 1) hj (Q (j + 1)))) : x ∈ Q (j + 2) \ Q j := by
  obtain ⟨h1, y', h2, h3⟩ := mem_boxOuter.1 hx
  exact mem_sdiff.2 ⟨((H.isUnion_outer (i := j + 1) (by omega) hjn hj).mem_iff_centre x).2 (Scales.mem_pointsAt.1 h1), notMem_box_of_near hj hsep h2 h3⟩

/-- The block of a point of the outermost layer of `Q_{j+1}` lies in the layer `j`. -/
theorem Scales.IsLayerBoxes.mem_sdiff_of_blockPoint (H : S.IsLayerBoxes h n Q) {j : ℕ} (hhj : h ≤ j) (hjn : j + 1 ≤ n) (hj : j + 1 ≤ S.k)
    (hsep : DistGE (2 * S.L ^ (j + 1)) (Q j) (Q (j + 1))ᶜ) {z : Site (S.cellNum j)}
    (hz : blockPoint hj z ∈ boxOuter (S.pointsAt (j + 1) hj (Q (j + 1))) (S.pointsAt (j + 1) hj (Q (j + 1)))) :
    z ∈ S.pointsAt j (by omega) (Q (j + 1)) \ S.pointsAt j (by omega) (Q j) := by
  obtain ⟨h1, y', h2, h3⟩ := mem_boxOuter.1 hz
  rw [← Scales.cubeOf_centre_eq_blockPoint] at h1 h2
  exact mem_sdiff.2 ⟨Scales.mem_pointsAt.2 (((H.isUnion_inner (j + 1) (by omega) hjn hj).mem_iff_centre _).2 (Scales.mem_pointsAt.1 h1)),
    fun h => notMem_box_of_near hj hsep h2 h3 (Scales.mem_pointsAt.1 h)⟩

theorem Scales.IsLayerBoxes.mem_sdiff_of_layer (H : S.IsLayerBoxes h n Q) {i : ℕ} (hhi : h ≤ i) (hin : i ≤ n) (hi : i ≤ S.k) {x : Site S.size}
    (hx : (S.cells i hi).cubeOf x ∈ S.pointsAt i hi (Q (i + 1)) \ S.pointsAt i hi (Q i)) : x ∈ Q (i + 1) \ Q i := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
  exact mem_sdiff.2 ⟨((H.isUnion_outer hhi hin hi).mem_iff_centre x).2 (Scales.mem_pointsAt.1 h1),
    fun h => h2 (Scales.mem_pointsAt.2 (((H.isUnion_inner i hhi hin hi).mem_iff_centre x).1 h))⟩

theorem Scales.cubeOf_ofs_levelEmbedding {i : ℕ} (hi : i ≤ S.k) (y : Site (S.cellNum i)) {v : Fin 4 → ℤ} (hv : InM (Blocks.half S.L i) v) :
    (S.cells i hi).cubeOf (ofs (S.levelEmbedding i (hi.trans (Nat.le_add_left _ _)) y) v) = y := by
  refine CubeGrid.cubeOf_ofs_centre_of_inM (S.cells i hi) y (ρ := Blocks.half S.L i) ?_ hv
  have h1 := Blocks.two_half_add_one S.odd_L i
  have h2 : (S.cells i hi).side = S.L ^ i := rfl
  omega

end Geometry

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The means of the path sums -/

/-- The mean over a block of the path sums of a form which is small on the block. -/
theorem norm_siteL_le {n : ℕ} [NeZero n] {y : Site n} {ρ : ℕ} (hn : 4 * ρ + 2 ≤ n) {X : Form1 N n} {ω : ℝ} (h0 : 0 ≤ ω)
    (hX : ∀ σ w, Bm y ρ w → Bm y ρ (w + unit n σ) → ‖X σ w‖ ≤ ω) : ‖siteL (N := N) y ρ X‖ ≤ 4 * ρ * ω := by
  classical
  have h1 : ∀ (x : Pts ρ) (Γ : Ords (offP ρ x)), ‖BsumL (N := N) (stair y (offP ρ x) (ordG ρ x Γ) 0) X‖ ≤ 4 * ρ * ω := fun x Γ => by
    have h2 := (chain_endpt_stair y (offP ρ x) (ordG ρ x Γ) 0).1
    rw [LatticePaths.ofs_zero] at h2
    have h3 := norm_BsumL_sub_gradient_le (B := X) (g := fun _ => 0) (W := univ.filter fun z => Bm y ρ z) h0 (fun b hb => by
      obtain ⟨h4, h5⟩ := mem_bondsIn.1 hb
      simpa using hX b.1 b.2 (mem_filter.1 h4).2 (mem_filter.1 h5).2) (γ := stair y (offP ρ x) (ordG ρ x Γ) 0)
      (fun t ht => (stair_in_block hn (offP_inM ρ x) _ ((ordG_perm ρ x Γ).nodup_iff.2 (by decide)) t ht).imp (fun h => by simpa using h) (fun h => by simpa using h)) h2
    simp only [sub_zero] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ h0)
    exact_mod_cast BlockHolonomies.length_stair_le y (offP_inM ρ x) (ordG_perm ρ x Γ)
  have h2 : siteL (N := N) y ρ X = (((2 * ρ + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x : Pts ρ, ((nG ρ x : ℂ))⁻¹ • ∑ i, bsG (N := N) y ρ x i X := by simp [siteL]
  have hav : ∀ {κ : Type} [Fintype κ] (k : ℕ), Fintype.card κ = k → 0 < k → ∀ F : κ → Mat, (∀ i, ‖F i‖ ≤ 4 * ρ * ω) → ‖((k : ℂ))⁻¹ • ∑ i, F i‖ ≤ 4 * ρ * ω := by
    intro κ _ k hk hk0 F hF
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hk']
    refine (norm_sum_le_of_le _ fun i _ => hF i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, hk, nsmul_eq_mul]
  rw [h2, ← Nat.cast_pow]
  exact hav _ (BlockPaths.card_pts ρ) (by positivity) _ fun x => hav _ (Fintype.card_fin _) (card_ords_pos _) _ fun i => h1 x (enumG ρ x i)

variable {S : Scales}

/-- The mean of the path sums of the values of the layer `j` in the block of a point of `T^{(j+1)}` in the box of the finer layers, and `0` at the other points. -/
def blockMeanSum (S : Scales) {j : ℕ} (hj : j + 1 ≤ S.k) (A₁ : Finset (Site (S.cellNum (j + 1)))) (B' : Fin 4 × Site (S.cellNum j) → Mat) (p : Site (S.cellNum (j + 1))) :
    Mat := by
  classical
  exact if p ∈ A₁ then siteL (N := N) (blockMid hj p) S.blockRadius (fun σ z => B' (σ, z)) else 0

omit [NeZero N] in
theorem bondCurvature_add_gradient {n : ℕ} [NeZero n] (β : Fin 4 × Site n → Mat) (g : Site n → Mat) :
    bondCurvature (fun c => β c + g c.2 - g (c.2 + unit n c.1)) = bondCurvature β := by
  funext μ ν x
  simp only [bondCurvature]
  have h : x + unit n μ + unit n ν = x + unit n ν + unit n μ := by abel
  change (β (ν, x + unit n μ) + g (x + unit n μ) - g (x + unit n μ + unit n ν) - (β (ν, x) + g x - g (x + unit n ν))) -
    (β (μ, x + unit n ν) + g (x + unit n ν) - g (x + unit n ν + unit n μ) - (β (μ, x) + g x - g (x + unit n μ))) =
    (β (ν, x + unit n μ) - β (ν, x)) - (β (μ, x + unit n ν) - β (μ, x))
  rw [h]
  abel

omit [NeZero N] in
/-- The averages of the order `j + 1` are the line averages of those of the order `j`. -/
theorem smul_levelAverage_succ_eq_TsumL {j : ℕ} (hj : j + 1 ≤ S.k) (A : Fin 4 × Site S.size → Mat) (c : Fin 4 × Site (S.cellNum (j + 1))) :
    ((S.L : ℝ) ^ (j + 1) • S.levelAverage Mat (j + 1) (hj.trans (Nat.le_add_left _ _)) A) c =
      TsumL (N := N) (blockMid hj c.2) c.1 S.blockRadius (fun σ z => ((S.L : ℝ) ^ j • S.levelAverage Mat j (by omega) A) (σ, z)) := by
  have hr : S.L / 2 = S.blockRadius := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  have h1 := TsumL_apply_eq_smul_blockLineAverage (N := N) S.blockRadius (fun y : Site (S.cellNum (j + 1)) => blockMid hj y)
    (fun σ z => ((S.L : ℝ) ^ j • S.levelAverage Mat j (by omega) A) (σ, z)) c.1 c.2
  have h2 : (fun y : Site (S.cellNum (j + 1)) => blockMid hj y) = S.stepEmbedding j (by omega) := funext fun y => S.centreChild_eq_cast_scaleSite hj y
  rw [h1, h2, ← S.L_eq_two_mul_blockRadius_add_one, S.levelAverage_succ (by omega), hr]
  change _ = (S.L : ℝ) • blockLineAverage Mat S.blockRadius (S.stepEmbedding j (by omega)) ((S.L : ℝ) ^ j • S.levelAverage Mat j (by omega) A) c
  rw [map_smul]
  simp only [Pi.smul_apply, smul_smul, pow_succ']

omit [NeZero N] in
theorem lineSum_eq_BsumL {j : ℕ} (hj : j + 1 ≤ S.k) (γ : Fin 4 × Site (S.cellNum j) → Mat) (c : Fin 4 × Site (S.cellNum (j + 1))) :
    S.lineSum hj γ c = BsumL (N := N) (segZ c.1 (blockMid hj c.2) ((2 * S.blockRadius + 1 : ℕ) : ℤ)) (fun σ z => γ (σ, z)) := by
  rw [RegularAverages.segZ_nat, RelativeAverage.BsumL_seg_true, sum_apply, Scales.lineSum, ← S.L_eq_two_mul_blockRadius_add_one]
  rfl

theorem blockMid_add_unit {j : ℕ} (hj : j + 1 ≤ S.k) (y : Site (S.cellNum (j + 1))) (μ : Fin 4) :
    blockMid hj (y + unit _ μ) = cPlus (blockMid hj y) μ S.blockRadius := by
  rw [cPlus, ← S.L_eq_two_mul_blockRadius_add_one]
  exact S.centreChild_add_unit hj y μ

omit [NeZero N] in
/-- The points of the two blocks of a bond of `T^{(j+1)}` are those whose blocks are the ends of the bond. -/
theorem blockPoint_of_mem_bondBlocks {j : ℕ} (hj : j + 1 ≤ S.k) (h3 : 3 ≤ S.cellNum (j + 1)) {y : Site (S.cellNum (j + 1))} {μ : Fin 4} {z : Site (S.cellNum j)}
    (hz : z ∈ bondBlocks (blockMid hj y) μ S.blockRadius) : blockPoint hj z = y ∨ blockPoint hj z = y + unit _ μ := by
  have h1 : z ∈ Cubes.box (ofs (blockMid hj y) fun _ => -(S.blockRadius : ℤ)) (fun i => S.L * (if i = μ then 2 else 1)) := by
    refine Cubes.mem_box.2 fun i => Cubes.mem_arc.2 (lt_of_lt_of_eq (Cubes.mem_arc.1 (Cubes.mem_box.1 hz i)) ?_)
    have := S.L_eq_two_mul_blockRadius_add_one
    split_ifs <;> omega
  have h2 := (mem_box_iff_parent_mem hj (fun i => by split_ifs <;> omega)).1 h1
  obtain ⟨v, hv, -, h4⟩ := exists_pt_eq_of_mem_box h2
  have hv0 : ∀ i ≠ μ, v i = 0 := fun i hi => by have := hv i; simp only [hi, ite_false] at this; omega
  have hvμ : v μ < 2 := by have := hv μ; simpa using this
  rw [h4]
  rcases (show v μ = 0 ∨ v μ = 1 by omega) with h5 | h5
  · left; funext i
    by_cases hi : i = μ
    · subst hi; simp [CoreLean.pt, h5]
    · simp [CoreLean.pt, hv0 i hi]
  · right; funext i
    by_cases hi : i = μ
    · subst hi; simp [CoreLean.pt, h5, unit]
    · simp [CoreLean.pt, hv0 i hi, unit, Pi.single_eq_of_ne hi]

/-! ### The bounds -/

variable {h n : ℕ} {Q : ℕ → Finset (Site S.size)}

omit [NeZero N] in
/-- **The values on the bonds of a layer** (Core, `lem:box-tree-values`(ii), the first case, with `lem:averaged-plaquettes`). -/
theorem Scales.IsLayerBoxes.sq_norm_shell_le_of_form (H : S.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K i : ℕ} (hhi : h ≤ i) (hin : i ≤ n) (hi : i ≤ S.k)
    (hK : SidesLE K ((S.pointsAt i hi (Q (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site)) {A : Fin 4 × Site S.size → Mat}
    {B : Fin 4 × Site (S.cellNum i) → Mat} (hT : ∀ b ∈ S.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) i hi, B b = 0) {ω : ℝ} (h0 : 0 ≤ ω)
    (hrel : ∀ c ∈ bondsIn (S.pointsAt i hi (Q (i + 1)) \ S.pointsAt i hi (Q i)),
      ‖((S.L : ℝ) ^ i • S.levelAverage Mat i (hi.trans (Nat.le_add_left _ _)) A) c - B c‖ ≤ ω)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ bondsIn (S.pointsAt i hi (Q (i + 1)) \ S.pointsAt i hi (Q i))) :
    ‖B b‖ ^ 2 ≤ K ^ 2 * (60 * curvatureEnergyOn A (plaquettesIn (Q (i + 1) \ Q i)) + 20000 * K ^ 4 * ω ^ 2) := by
  refine (H.sq_norm_shell_le R hhi hin hi hK hT h0 hrel hb).trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _) (by positivity))
  refine S.curvatureEnergyOn_smul_levelAverage_le _ A fun y hy v hv => H.mem_sdiff_of_layer hhi hin hi ?_
  rwa [Scales.cubeOf_ofs_levelEmbedding hi y hv]

/-- **The values on the bonds which enter the next box** (Core, `lem:box-tree-values`(ii), the second case, with `lem:averaged-plaquettes`). -/
theorem Scales.IsLayerBoxes.sq_norm_crossing_le_of_form (H : S.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K j : ℕ} (hK1 : 1 ≤ K) (hhj : h ≤ j) (hjn : j + 1 ≤ n)
    (hj : j + 1 ≤ S.k) (hsep : DistGE (2 * S.L ^ (j + 1)) (Q j) (Q (j + 1))ᶜ) (h3 : 3 ≤ S.cellNum (j + 1))
    (hK : SidesLE K ((S.pointsAt (j + 1) hj (Q (j + 2))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum (j + 1))).site))
    (hKF : SidesLE K ((S.pointsAt j (by omega) (Q (j + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum j)).site)) {A : Fin 4 × Site S.size → Mat}
    {B : Fin 4 × Site (S.cellNum (j + 1)) → Mat} {B' : Fin 4 × Site (S.cellNum j) → Mat}
    (hT : ∀ b ∈ S.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) (j + 1) hj, B b = 0)
    (hTF : ∀ b ∈ S.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) j (by omega), B' b = 0) {ω : ℝ} (h0 : 0 ≤ ω)
    (hrel : ∀ c ∈ bondsIn (S.pointsAt (j + 1) hj (Q (j + 2))), c ∉ bondsIn (S.pointsAt (j + 1) hj (Q (j + 1))) →
      ‖((S.L : ℝ) ^ (j + 1) • S.levelAverage Mat (j + 1) (hj.trans (Nat.le_add_left _ _)) A) c -
        (B c - blockMeanSum S hj (S.pointsAt (j + 1) hj (Q (j + 1))) B' c.2 + blockMeanSum S hj (S.pointsAt (j + 1) hj (Q (j + 1))) B' (c.2 + unit _ c.1))‖ ≤ ω)
    (hrel₀ : ∀ c ∈ bondsIn (S.pointsAt j (by omega) (Q (j + 1)) \ S.pointsAt j (by omega) (Q j)), ‖((S.L : ℝ) ^ j • S.levelAverage Mat j (by omega) A) c - B' c‖ ≤ ω)
    {b : Fin 4 × Site (S.cellNum (j + 1))}
    (hb : (b.2 ∈ S.pointsAt (j + 1) hj (Q (j + 2)) \ S.pointsAt (j + 1) hj (Q (j + 1)) ∧ b.2 + unit _ b.1 ∈ S.pointsAt (j + 1) hj (Q (j + 1))) ∨
      (b.2 ∈ S.pointsAt (j + 1) hj (Q (j + 1)) ∧ b.2 + unit _ b.1 ∈ S.pointsAt (j + 1) hj (Q (j + 2)) \ S.pointsAt (j + 1) hj (Q (j + 1)))) :
    ‖B b‖ ^ 2 ≤ K ^ 2 * (80000 * S.L ^ 3 * curvatureEnergyOn A (plaquettesIn (Q (j + 2) \ Q j)) + 3010000 * S.L ^ 2 * K ^ 4 * ω ^ 2) := by
  classical
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = S.pointsAt (j + 1) hj (Q (j + 1)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = S.pointsAt j (by omega) (Q (j + 1)) \ S.pointsAt j (by omega) (Q j) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (S.L : ℝ) ^ (j + 1) • S.levelAverage Mat (j + 1) (hj.trans (Nat.le_add_left _ _)) A := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (S.L : ℝ) ^ j • S.levelAverage Mat j (by omega) A := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = blockMeanSum S hj A₁ B' := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = curvatureEnergyOn A (plaquettesIn (Q (j + 2) \ Q j)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ curvatureEnergyOn_nonneg _ _
  have hL := S.L_eq_two_mul_blockRadius_add_one
  have hLr : (S.L : ℝ) = 2 * S.blockRadius + 1 := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hn : 4 * S.blockRadius + 2 < S.cellNum j := by
    have h1 := S.L_mul_cellNum_succ (j := j) (by omega)
    have h2 := Nat.mul_le_mul_left S.L h3
    omega
  -- the energies
  have hEγ : curvatureEnergyOn γ (plaquettesIn D) ≤ E := by
    rw [hγ, hE, hD]
    refine S.curvatureEnergyOn_smul_levelAverage_le _ A fun y hy v hv => ?_
    have h1 := H.mem_sdiff_of_layer hhj (by omega) (by omega : j ≤ S.k) (x := ofs (S.levelEmbedding j (by omega) y) v) (by rwa [Scales.cubeOf_ofs_levelEmbedding (by omega) y hv])
    exact mem_sdiff.2 ⟨H.subset_succ (by omega) hjn (mem_sdiff.1 h1).1, (mem_sdiff.1 h1).2⟩
  have hEβ : curvatureEnergyOn (fun c => β c + g c.2 - g (c.2 + unit _ c.1)) (plaquettesIn (boxOuter (S.pointsAt (j + 1) hj (Q (j + 2))) A₁)) ≤ E := by
    rw [curvatureEnergyOn, bondCurvature_add_gradient, hβ, hE, hA₁]
    refine S.curvatureEnergyOn_smul_levelAverage_le _ A fun y hy v hv => H.mem_sdiff_of_boxOuter hhj hjn hj hsep ?_
    rwa [Scales.cubeOf_ofs_levelEmbedding hj y hv]
  -- the mean of the values against that of the averages
  have hmean : ∀ p ∈ boxOuter A₁ A₁, ‖g p - siteL (N := N) (blockMid hj p) S.blockRadius (fun σ z => γ (σ, z))‖ ≤ 2 * S.L * ω := fun p hp => by
    have h1 : g p = siteL (N := N) (blockMid hj p) S.blockRadius (fun σ z => B' (σ, z)) := by
      rw [hg, blockMeanSum]; exact ite_eq_left (mem_boxOuter.1 hp).1
    have h2 : ∀ z, Bm (blockMid hj p) S.blockRadius z → z ∈ D := fun z hz => by
      have h4 : z = ofs (blockMid hj p) (rep (blockMid hj p) S.blockRadius z) := by
        funext i
        simp only [ofs, Pi.add_apply, rep_cast]
        abel
      rw [hD]
      refine H.mem_sdiff_of_blockPoint hhj hjn hj hsep ?_
      rw [← hA₁, h4, blockPoint_ofs_blockMid hj p fun μ => ?_]
      · exact hp
      · have := hz μ
        change _ ≤ S.blockRadius
        omega
    rw [h1, ← map_sub]
    refine (norm_siteL_le (by omega) h0 fun σ w h4 h5 => ?_).trans (mul_le_mul_of_nonneg_right (by linarith only [hLr]) h0)
    have h6 := hrel₀ (σ, w) (by rw [← hD]; exact mem_bondsIn.2 ⟨h2 _ h4, h2 _ h5⟩)
    rw [← hγ, norm_sub_rev] at h6
    exact h6
  -- the comparison of the two layers
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.sqrt (216 * S.L ^ 3 * E) + 4 * S.L * ω := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hcomp : ∀ c ∈ bondsIn (boxOuter A₁ A₁), ‖β c + g c.2 - g (c.2 + unit _ c.1) - S.lineSum hj γ c‖ ≤ κ := fun c hc => by
    obtain ⟨h1, h2⟩ := mem_bondsIn.1 hc
    have h4 := hmean _ h1
    have h5 := hmean _ h2
    have h6 := sq_norm_lineAverage_sub_le (N := N) hn (blockMid hj c.2) c.1 (fun σ z => γ (σ, z))
    have h7 : β c = TsumL (N := N) (blockMid hj c.2) c.1 S.blockRadius (fun σ z => γ (σ, z)) := by rw [hβ, hγ]; exact smul_levelAverage_succ_eq_TsumL hj A c
    rw [← h7, ← blockMid_add_unit, ← lineSum_eq_BsumL, ← hLr] at h6
    have h8 : curvatureEnergyOn (fun b => γ (b.1, b.2)) (plaquettesIn (bondBlocks (blockMid hj c.2) c.1 S.blockRadius)) ≤ E := by
      refine le_trans (curvatureEnergyOn_mono γ fun p hp => ?_) hEγ
      obtain ⟨h9, h10⟩ := mem_plaquettesIn.1 hp
      refine mem_plaquettesIn.2 ⟨h9, fun z hz => ?_⟩
      have h11 : blockPoint hj z = c.2 ∨ blockPoint hj z = c.2 + unit _ c.1 := blockPoint_of_mem_bondBlocks hj h3 (h10 hz)
      rw [hD]
      refine H.mem_sdiff_of_blockPoint hhj hjn hj hsep ?_
      rw [← hA₁]
      rcases h11 with h11 | h11 <;> rw [h11]
      exacts [h1, h2]
    have h9 := Real.le_sqrt_of_sq_le (h6.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
    have h10 : β c + g c.2 - g (c.2 + unit _ c.1) - S.lineSum hj γ c =
        (siteL (N := N) (blockMid hj c.2) S.blockRadius (fun σ z => γ (σ, z)) - siteL (N := N) (blockMid hj (c.2 + unit _ c.1)) S.blockRadius (fun σ z => γ (σ, z)) +
          β c - S.lineSum hj γ c) + (g c.2 - siteL (N := N) (blockMid hj c.2) S.blockRadius (fun σ z => γ (σ, z))) -
          (g (c.2 + unit _ c.1) - siteL (N := N) (blockMid hj (c.2 + unit _ c.1)) S.blockRadius (fun σ z => γ (σ, z))) := by abel
    rw [h10, hκ]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h9 h4)) h5).trans (le_of_eq ?_))
    ring
  have hmain := H.sq_norm_crossing_le R (β := fun c => β c + g c.2 - g (c.2 + unit _ c.1)) (γ := γ) hhj hjn hj hK hKF hT hTF h0 hκ0 (fun c hc hc' => by
      have h1 := hrel c hc hc'
      rw [← hβ, ← hA₁, ← hg] at h1
      refine (le_of_eq (congrArg norm ?_)).trans h1
      abel) (fun c hc => by rw [hγ]; exact hrel₀ c hc) (by rw [← hA₁]; exact hcomp) hb
  rw [← hA₁, ← hD] at hmain
  rw [← hE]
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hκ2 : κ ^ 2 ≤ 432 * S.L ^ 3 * E + 32 * S.L ^ 2 * ω ^ 2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ 216 * (S.L : ℝ) ^ 3 * E by positivity)
    rw [hκ]
    generalize Real.sqrt (216 * (S.L : ℝ) ^ 3 * E) = s at h1 ⊢
    linarith only [h1, sq_nonneg (s - 4 * S.L * ω)]
  have hL3 : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL1
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hK4 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hK1)
  have a1 : E ≤ S.L ^ 3 * E := le_mul_of_one_le_left hE0 hL3
  have hω2 : 0 ≤ ω ^ 2 := sq_nonneg _
  have a2 : (S.L : ℝ) ^ 2 * ω ^ 2 ≤ S.L ^ 2 * K ^ 4 * ω ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hω2
    exact le_mul_of_one_le_right (by positivity) hK4
  have a3 : (K : ℝ) ^ 4 * ω ^ 2 ≤ S.L ^ 2 * K ^ 4 * ω ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hω2
    exact le_mul_of_one_le_left (by positivity) hL2
  have a4 : 0 ≤ (S.L : ℝ) ^ 3 * E := by positivity
  have a5 : 0 ≤ (S.L : ℝ) ^ 2 * K ^ 4 * ω ^ 2 := by positivity
  linarith only [hEβ, hEγ, hκ2, a1, a2, a3, a4, a5]

end CoreLean.WilsonLoop
