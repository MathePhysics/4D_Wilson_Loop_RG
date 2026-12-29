module

public import CoreLean.WilsonLoop.Core.BoxTreeValues
public import CoreLean.WilsonLoop.Core.CirculationPullback
public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.AxialSmallnessBetween

/-!
# The tree of nested boxes and the functions on the bonds (Core, `lem:box-tree-values`(ii))

Functions `B_i` on the bonds of the lattices `T^{(i)}` vanish on the tree of the layers of nested boxes `Q_h ⊂ … ⊂ Q_{n+1}`. If `B_{j+1}` and `B_j` are close to functions
`β` and `γ` such that the value of `β` on a bond between two points of the outermost layer of `Q_{j+1}` is close to the sum of `γ` over the straight path between the centres of
the blocks, then the values of `B_{j+1}` on the bonds which enter `Q_{j+1}` are bounded by the circulations of `β` and `γ`.

* `Scales.IsLayerBoxes.sq_norm_crossing_le`: the bonds which enter `Q_{j+1}`.
* `Scales.IsLayerBoxes.sq_norm_shell_le`: the bonds with both ends in `Q_{i+1} \ Q_i`.

## Implementation notes

The Core states part (ii) for the linear averages of one form on the finest lattice, without the comparison on the outermost layer of `Q_{j+1}`. In general its two sides
there differ by the means of `γ` over the paths from the centres of the blocks to their points, and the statement holds after these means are subtracted, which does not change
the circulations of `β`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open LatticePath LatticePaths Blocks BlockPaths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "pt" => CoreLean.pt

/-! ### Curvature energies on sets of plaquettes -/

section Energy

variable {m : ℕ} [NeZero m]

/-- The circulations of a function and of its image under a symmetry have the same norms. -/
theorem norm_bondCurvature_fieldEquiv_imagePlaq (h : LatticeSymm m) (B : Fin 4 × Site m → E) (p : Site m × Fin 4 × Fin 4) :
    ‖bondCurvature (h.fieldEquiv E B) (h.imagePlaq p).2.1 (h.imagePlaq p).2.2 (h.imagePlaq p).1‖ = ‖bondCurvature B p.2.1 p.2.2 p.1‖ := by
  have key : ‖bondCurvature (h.fieldEquiv E B) (h.perm p.2.1) (h.perm p.2.2)
      (squareBase (h.site p.1) (h.perm p.2.1) (h.sign p.2.1) (h.perm p.2.2) (h.sign p.2.2))‖ = ‖bondCurvature B p.2.1 p.2.2 p.1‖ := by
    rw [bondCurvature_eq_circG, h.circG_fieldEquiv, bondCurvature_eq_circG]
    split
    · rfl
    · exact norm_neg _
  unfold LatticeSymm.imagePlaq
  dsimp only
  split_ifs
  · exact key
  · rw [bondCurvature_swap, norm_neg]
    exact key

theorem curvatureEnergyOn_fieldEquiv (h : LatticeSymm m) (B : Fin 4 × Site m → E) (A : Finset (Site m)) :
    curvatureEnergyOn (h.fieldEquiv E B) (plaquettesIn (A.image h.site)) = curvatureEnergyOn B (plaquettesIn A) := by
  have hs : (plaquettesIn A).image h.imagePlaq = plaquettesIn (A.image h.site) := by
    ext q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      exact (h.imagePlaq_mem_plaquettesIn_iff (W := A.image h.site) (W' := A) (fun x => h.site_mem_image_site.symm) (mem_plaquettesIn.1 hp).1).2 hp
    · have h1 : q ∈ univ.filter fun p : Site m × Fin 4 × Fin 4 => p.2.1 < p.2.2 ∧ True := mem_filter.2 ⟨mem_univ _, (mem_plaquettesIn.1 hq).1, trivial⟩
      rw [← h.image_imagePlaq fun _ => True] at h1
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
      exact mem_image_of_mem _ ((h.imagePlaq_mem_plaquettesIn_iff (W := A.image h.site) (W' := A) (fun x => h.site_mem_image_site.symm) (mem_filter.1 hp).2.1).1 hq)
  rw [← hs, curvatureEnergyOn, sum_image fun p hp q hq he => h.imagePlaq_injOn (mem_plaquettesIn.1 hp).1 (mem_plaquettesIn.1 hq).1 he]
  exact sum_congr rfl fun p _ => by rw [norm_bondCurvature_fieldEquiv_imagePlaq]

/-- A change of a function by at most `ω` on every bond changes its energy on a set of plaquettes by at most `32 ω²` for each of them, besides a factor two. -/
theorem curvatureEnergyOn_le_of_norm_sub_le {β β' : Fin 4 × Site m → E} {ω : ℝ} (h : ∀ b, ‖β' b - β b‖ ≤ ω) (P : Finset (Site m × Fin 4 × Fin 4)) :
    curvatureEnergyOn β' P ≤ 2 * curvatureEnergyOn β P + 32 * ω ^ 2 * #P := by
  rw [curvatureEnergyOn, curvatureEnergyOn, mul_sum, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  obtain ⟨x, μ, ν⟩ := p
  dsimp only
  have h1 : ‖bondCurvature β' μ ν x‖ ≤ ‖bondCurvature β μ ν x‖ + 4 * ω := by
    have h2 : bondCurvature β' μ ν x = bondCurvature β μ ν x + bondCurvature (β' - β) μ ν x := by rw [bondCurvature_sub]; simp
    have h3 : ‖bondCurvature (β' - β) μ ν x‖ ≤ 4 * ω := by
      have h' : ∀ b, ‖(β' - β) b‖ ≤ ω := h
      rw [bondCurvature_apply]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
      linarith only [h' (ν, x + Pi.single μ 1), h' (ν, x), h' (μ, x + Pi.single ν 1), h' (μ, x)]
    rw [h2]
    exact (norm_add_le _ _).trans (add_le_add_right h3 _)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith only [h4, sq_nonneg (‖bondCurvature β μ ν x‖ - 4 * ω)]

theorem card_plaquettesIn_le_mul (A : Finset (Site m)) : #(plaquettesIn A) ≤ 16 * #A := by
  have h : plaquettesIn A ⊆ A ×ˢ (univ : Finset (Fin 4 × Fin 4)) := fun p hp => by
    refine mem_product.2 ⟨(mem_plaquettesIn.1 hp).2 ?_, mem_univ _⟩
    simp [plaqCorners]
  refine (card_le_card h).trans (le_of_eq ?_)
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]

end Energy

theorem LatticeSymm.norm_dirSign_smul {m : ℕ} (h : LatticeSymm m) (μ : Fin 4) (x : E) : ‖(h.dirSign μ : ℝ) • x‖ = ‖x‖ := by
  cases hs : h.sign μ
  · rw [h.dirSign_of_not_sign hs]; simp
  · rw [h.dirSign_of_sign hs]; simp

/-! ### The sum over a straight path between two centres -/

/-- The sum of a function over the `L` bonds of the straight path between the centres of the blocks of the ends of a bond of `T^{(j+1)}`. -/
def Scales.lineSum (S : Scales) {j : ℕ} (hj : j + 1 ≤ S.k) (γ : Fin 4 × Site (S.cellNum j) → E) (b : Fin 4 × Site (S.cellNum (j + 1))) : E :=
  ∑ i ∈ range S.L, γ (b.1, blockMid hj b.2 + i • unit _ b.1)

omit [NormedSpace ℝ E] in
theorem Scales.norm_lineSum_sub_le {S : Scales} {j : ℕ} (hj : j + 1 ≤ S.k) {γ γ' : Fin 4 × Site (S.cellNum j) → E} {ω : ℝ} (h : ∀ b, ‖γ' b - γ b‖ ≤ ω)
    (b : Fin 4 × Site (S.cellNum (j + 1))) : ‖S.lineSum hj γ' b - S.lineSum hj γ b‖ ≤ S.L * ω := by
  rw [Scales.lineSum, Scales.lineSum, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ => h _).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

theorem CubeGrid.cubeOf_centre_site {n : ℕ} [NeZero n] {g g' : CubeGrid n} {k : LatticeSymm g.num} {Γ : LatticeSymm g'.num} (h : g.liftSymm k = g'.liftSymm Γ)
    (y : g'.Idx) : g.cubeOf (g'.centre (Γ.site y)) = k.site (g.cubeOf (g'.centre y)) := by
  rw [CubeGrid.centre_site_of_lift rfl, ← h, CubeGrid.cubeOf_liftSymm_site]

/-- The centre of the block of the image of a point is the image of the centre. -/
theorem Scales.blockMid_site {S : Scales} {j : ℕ} (hj : j + 1 ≤ S.k) {Γ : LatticeSymm (S.cellNum (j + 1))} {γ : LatticeSymm (S.cellNum j)}
    (h : (S.cells j (by omega)).liftSymm γ = (S.cells (j + 1) hj).liftSymm Γ) (y : Site (S.cellNum (j + 1))) :
    blockMid hj (Γ.site y) = γ.site (blockMid hj y) :=
  CubeGrid.cubeOf_centre_site (g := S.cells j (by omega)) (g' := S.cells (j + 1) hj) h y

theorem LatticeSymm.site_add_nsmul_unit {m : ℕ} (h : LatticeSymm m) (x : Site m) (μ : Fin 4) (i : ℕ) :
    h.site (x + i • unit m μ) = h.site x + i • (h.eps μ • unit m (h.perm μ)) := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul, ← add_assoc, h.site_add_unit, ih, succ_nsmul, add_assoc]

/-- The sum over a straight path between two centres is that of the image of the function over the image of the path. -/
theorem Scales.lineSum_fieldEquiv {S : Scales} {j : ℕ} (hj : j + 1 ≤ S.k) {Γ : LatticeSymm (S.cellNum (j + 1))} {k : LatticeSymm (S.cellNum j)}
    (h : (S.cells j (by omega)).liftSymm k = (S.cells (j + 1) hj).liftSymm Γ) (hp : k.perm = Γ.perm) (hs : k.sign = Γ.sign)
    (γ : Fin 4 × Site (S.cellNum j) → E) (b : Fin 4 × Site (S.cellNum (j + 1))) :
    S.lineSum hj (k.fieldEquiv E γ) (Γ.imageBond b) = (k.dirSign b.1 : ℝ) • S.lineSum hj γ b := by
  obtain ⟨μ, y⟩ := b
  rw [Scales.lineSum, Scales.lineSum, smul_sum]
  by_cases hσ : Γ.sign μ
  · refine sum_congr rfl fun i _ => ?_
    refine Eq.trans (congrArg _ (Prod.ext ?_ ?_)) (k.fieldEquiv_apply_imageBond γ (μ, blockMid hj y + i • unit _ μ))
    · rw [LatticeSymm.imageBond_fst, LatticeSymm.imageBond_fst, hp]
    · simp only [LatticeSymm.imageBond, hσ, hs, ↓reduceIte, Scales.blockMid_site hj h, k.site_add_nsmul_unit, hp, LatticeSymm.eps, one_smul]
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < S.L := mem_range.1 hi
    refine Eq.trans (congrArg _ (Prod.ext ?_ ?_)) (k.fieldEquiv_apply_imageBond γ (μ, blockMid hj y + i • unit _ μ))
    · rw [LatticeSymm.imageBond_fst, LatticeSymm.imageBond_fst, hp]
    · have hL : ofs (blockMid hj y) (Pi.single μ (S.L : ℤ)) = blockMid hj y + S.L • unit _ μ := by
        funext ν
        by_cases hν : ν = μ
        · subst hν; simp [ofs, unit]
        · simp [ofs, unit, Pi.single_eq_of_ne hν]
      have hadd : blockMid hj (y + unit _ μ) = ofs (blockMid hj y) (Pi.single μ (S.L : ℤ)) := S.centreChild_add_unit hj y μ
      simp only [LatticeSymm.imageBond, hσ, hs, Bool.false_eq_true, ↓reduceIte, Scales.blockMid_site hj h, hadd, hL]
      rw [add_assoc, ← succ_nsmul, k.site_add_nsmul_unit, k.site_add_nsmul_unit]
      simp only [hp, LatticeSymm.eps, hs, hσ, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, smul_neg]
      have hc : (S.L • unit (S.cellNum j) (Γ.perm μ) : Site (S.cellNum j)) =
          (S.L - 1 - i) • unit (S.cellNum j) (Γ.perm μ) + (i + 1) • unit (S.cellNum j) (Γ.perm μ) := by rw [← add_nsmul]; congr 1; omega
      rw [hc]
      abel

/-! ### The bonds which enter the next box -/

/-- **A function on a bond which enters the next box** (Core, `lem:box-tree-values`(ii), the second case, see the module documentation). -/
theorem Scales.IsLayerBoxes.sq_norm_crossing_le {S : Scales} {h n : ℕ} {Q : ℕ → Finset (Site S.size)} (H : S.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K j : ℕ}
    (hhj : h ≤ j) (hjn : j + 1 ≤ n) (hj : j + 1 ≤ S.k)
    (hK : SidesLE K ((S.pointsAt (j + 1) hj (Q (j + 2))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum (j + 1))).site))
    (hKF : SidesLE K ((S.pointsAt j (by omega) (Q (j + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum j)).site))
    {B β : Fin 4 × Site (S.cellNum (j + 1)) → E} {B' γ : Fin 4 × Site (S.cellNum j) → E}
    (hT : ∀ b ∈ S.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) (j + 1) hj, B b = 0)
    (hTF : ∀ b ∈ S.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) j (by omega), B' b = 0) {ω κ : ℝ} (h0 : 0 ≤ ω) (h0κ : 0 ≤ κ)
    (hβ : ∀ b ∈ bondsIn (S.pointsAt (j + 1) hj (Q (j + 2))), b ∉ bondsIn (S.pointsAt (j + 1) hj (Q (j + 1))) → ‖β b - B b‖ ≤ ω)
    (hγ : ∀ b ∈ bondsIn (S.pointsAt j (by omega) (Q (j + 1)) \ S.pointsAt j (by omega) (Q j)), ‖γ b - B' b‖ ≤ ω)
    (hκ : ∀ b ∈ bondsIn (boxOuter (S.pointsAt (j + 1) hj (Q (j + 1))) (S.pointsAt (j + 1) hj (Q (j + 1)))), ‖β b - S.lineSum hj γ b‖ ≤ κ)
    {b : Fin 4 × Site (S.cellNum (j + 1))}
    (hb : (b.2 ∈ S.pointsAt (j + 1) hj (Q (j + 2)) \ S.pointsAt (j + 1) hj (Q (j + 1)) ∧ b.2 + unit _ b.1 ∈ S.pointsAt (j + 1) hj (Q (j + 1))) ∨
      (b.2 ∈ S.pointsAt (j + 1) hj (Q (j + 1)) ∧ b.2 + unit _ b.1 ∈ S.pointsAt (j + 1) hj (Q (j + 2)) \ S.pointsAt (j + 1) hj (Q (j + 1)))) :
    ‖B b‖ ^ 2 ≤ K ^ 2 * (6720 * curvatureEnergyOn β (plaquettesIn (boxOuter (S.pointsAt (j + 1) hj (Q (j + 2))) (S.pointsAt (j + 1) hj (Q (j + 1))))) +
      3600 * curvatureEnergyOn γ (plaquettesIn (S.pointsAt j (by omega) (Q (j + 1)) \ S.pointsAt j (by omega) (Q j))) + 150 * κ ^ 2 + 3000000 * K ^ 4 * ω ^ 2) := by
  classical
  obtain ⟨x₀, ℓv, r', s, z₀, rf, sf, HB, e1, e2, e3, e4⟩ := H.exists_isNestedBox hhj hjn hj R
  have hlift : (S.cells j (by omega)).liftSymm (LatticeSymm.ofSignedPerm R) = (S.cells (j + 1) hj).liftSymm (LatticeSymm.ofSignedPerm R) :=
    ((S.cells j (by omega)).liftSymm_ofSignedPerm R).trans ((S.cells (j + 1) hj).liftSymm_ofSignedPerm R).symm
  set Γ : LatticeSymm (S.cellNum (j + 1)) := LatticeSymm.ofSignedPerm R with hΓ
  set k : LatticeSymm (S.cellNum j) := LatticeSymm.ofSignedPerm R with hk
  have hline := fun a => Scales.lineSum_fieldEquiv hj hlift rfl rfl γ a
  set A₂ := S.pointsAt (j + 1) hj (Q (j + 2))
  set A₁ := S.pointsAt (j + 1) hj (Q (j + 1))
  set D₁ := S.pointsAt j (by omega) (Q (j + 1))
  set D₀ := S.pointsAt j (by omega) (Q j)
  set P := Cubes.box x₀ ℓv
  set P' := Cubes.box (pt x₀ r') s
  set F := Cubes.box z₀ fun μ => S.L * s μ
  set F' := Cubes.box (pt z₀ rf) sf
  have hsm : ∀ μ, s μ < S.cellNum (j + 1) := fun μ => by have := HB.room μ; have := HB.short μ; omega
  -- the norms of the images
  have nsub : ∀ {m : ℕ} [NeZero m] (k : LatticeSymm m) (f g : Fin 4 × Site m → E) (b : Fin 4 × Site m),
      ‖k.fieldEquiv E f (k.imageBond b) - k.fieldEquiv E g (k.imageBond b)‖ = ‖f b - g b‖ := by
    intro m _ k f g b
    rw [k.fieldEquiv_apply_imageBond, k.fieldEquiv_apply_imageBond, ← smul_sub, k.norm_dirSign_smul]
  have nz : ∀ {m : ℕ} [NeZero m] (k : LatticeSymm m) (f : Fin 4 × Site m → E) (T : Finset (Fin 4 × Site m)), (∀ b, k.imageBond b ∈ T → f b = 0) →
      ∀ b ∈ T, k.fieldEquiv E f b = 0 := by
    intro m _ k f T hf b hb
    obtain ⟨b, rfl⟩ : ∃ a, b = k.imageBond a := ⟨k.preBond b, (k.imageBond_preBond b).symm⟩
    rw [k.fieldEquiv_apply_imageBond, hf b hb, smul_zero]
  have t1 := nz Γ B (shellTree P P') fun b hb => hT b (mem_layerTree.2 (Or.inl ((LatticeSymm.mem_pullbackBonds _).2 (by rw [← e1, ← e2] at hb; exact hb))))
  have t2 := nz Γ B (axialRoot P') fun b hb => hT b (mem_layerTree.2 (Or.inr (Or.inr
    ⟨by omega, (LatticeSymm.mem_pullbackBonds _).2 (by rw [← e2] at hb; exact hb)⟩)))
  have t3 := nz k B' (shellTree F F') fun b hb => hTF b (mem_layerTree.2 (Or.inl ((LatticeSymm.mem_pullbackBonds _).2 (by rw [← e3, ← e4] at hb; exact hb))))
  have mIn : ∀ {m : ℕ} [NeZero m] (k : LatticeSymm m) (A : Finset (Site m)) (b : Fin 4 × Site m), k.imageBond b ∈ bondsIn (A.image k.site) ↔ b ∈ bondsIn A := by
    intro m _ k A b
    exact k.imageBond_mem_bondsIn_iff (W := A.image k.site) (W' := A) (fun x => k.site_mem_image_site.symm) b
  have o2 : F \ F' = (D₁ \ D₀).image k.site := by
    rw [← e3, ← e4]
    exact (image_sdiff D₁ D₀ (f := k.site) k.siteEquiv.injective).symm
  -- the functions which equal `B` and `B'` where these are given
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin 4 × Site (S.cellNum (j + 1)) → E, β' = fun b => if b ∈ bondsIn P ∧ b ∉ bondsIn P' then Γ.fieldEquiv E B b else Γ.fieldEquiv E β b := ⟨_, rfl⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Fin 4 × Site (S.cellNum j) → E, γ' = fun b => if b ∈ bondsIn (F \ F') then k.fieldEquiv E B' b else k.fieldEquiv E γ b := ⟨_, rfl⟩
  have d1 : ∀ b, ‖β' b - Γ.fieldEquiv E β b‖ ≤ ω := fun b => by
    obtain ⟨b, rfl⟩ : ∃ a, b = Γ.imageBond a := ⟨Γ.preBond b, (Γ.imageBond_preBond b).symm⟩
    rw [hβ']
    dsimp only
    split_ifs with hc
    · rw [nsub, norm_sub_rev]
      rw [← e1, ← e2, mIn, mIn] at hc
      exact hβ b hc.1 hc.2
    · rwa [sub_self, norm_zero]
  have d2 : ∀ b, ‖γ' b - k.fieldEquiv E γ b‖ ≤ ω := fun b => by
    obtain ⟨b, rfl⟩ : ∃ a, b = k.imageBond a := ⟨k.preBond b, (k.imageBond_preBond b).symm⟩
    rw [hγ']
    dsimp only
    split_ifs with hc
    · rw [nsub, norm_sub_rev]
      rw [o2, mIn] at hc
      exact hγ b hc
    · rwa [sub_self, norm_zero]
  have hbP : ∀ {b : Fin 4 × Site (S.cellNum (j + 1))}, b ∈ bondsIn P → b ∉ bondsIn P' → β' b = Γ.fieldEquiv E B b := fun h1 h2 => by
    rw [hβ']; exact ite_eq_left ⟨h1, h2⟩
  -- the trees
  have t1' : ∀ b ∈ shellTree P P', β' b = 0 := fun b hb => by
    obtain ⟨h1, h2, -⟩ := (mem_shellTree_box_iff HB.short HB.s_pos HB.room).1 hb
    rw [hbP (mem_bondsIn.2 ⟨(mem_sdiff.1 h1).1, (mem_sdiff.1 h2).1⟩) fun h => (mem_sdiff.1 h1).2 (mem_bondsIn.1 h).1]
    exact t1 b hb
  have t2' : ∀ b ∈ axialRoot P', β' b = 0 := fun b hb => by
    obtain ⟨h1, h2, h3⟩ := mem_axialRoot.1 hb
    have h4 := (mem_box_pt_iff_val fun μ => (HB.room μ).trans (HB.short μ)).1 h2
    have h5 : b.2 + unit _ 0 ∈ P := mem_box_iff_val.2 fun μ => by have := h4 μ; have := HB.room μ; omega
    have h6 : b.2 ∈ P := by
      have := (sub_unit_mem_box_iff_val HB.short h5 0).2 (by have := h4 0; have := HB.r_pos 0; omega)
      rwa [add_sub_cancel_right] at this
    have h7 : b.2 ∉ P' := by simpa using h3 0
    rw [hbP (mem_bondsIn.2 ⟨h6, by rw [h1]; exact h5⟩) fun h => h7 (mem_bondsIn.1 h).1]
    exact t2 b hb
  have t3' : ∀ b ∈ shellTree F F', γ' b = 0 := fun b hb => by
    obtain ⟨h1, h2, -⟩ := (mem_shellTree_box_iff HB.fine_short HB.sf_pos HB.outer_lt).1 hb
    rw [hγ']
    exact (ite_eq_left (mem_bondsIn.2 ⟨h1, h2⟩)).trans (t3 b hb)
  -- the outermost layer
  have hbox := sdiff_subset_boxOuter_box (x₀ := x₀) HB.short HB.r_pos HB.room HB.three_le
  have osurf : ∀ y, Γ.site y ∈ boxSurface (pt x₀ r') s → y ∈ boxOuter A₁ A₁ := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
    have h3 : Γ.site y ∈ P := mem_box_iff_val.2 fun μ => by have := (mem_box_pt_iff_val fun μ => (HB.room μ).trans (HB.short μ)).1 h1 μ; have := HB.room μ; omega
    rw [IsNestedBox.pt_add_one] at h2
    obtain ⟨-, y', h4, h5⟩ := mem_boxOuter.1 (hbox (mem_sdiff.2 ⟨h3, h2⟩))
    obtain ⟨z', rfl⟩ : ∃ z', y' = Γ.site z' := ⟨Γ.invSite y', (Γ.site_invSite y').symm⟩
    rw [Γ.dinf_site] at h4
    have h6 : Γ.site y ∈ A₁.image Γ.site := e2 ▸ h1
    have h7 : Γ.site z' ∉ A₁.image Γ.site := e2 ▸ h5
    exact mem_boxOuter.2 ⟨Γ.site_mem_image_site.1 h6, z', h4, fun h => h7 (Γ.site_mem_image_site.2 h)⟩
  have hκ' : ∀ μ y, y ∈ boxSurface (pt x₀ r') s → y + unit _ μ ∈ boxSurface (pt x₀ r') s →
      ‖β' (μ, y) - ∑ i ∈ range S.L, γ' (μ, blockMid hj y + i • unit _ μ)‖ ≤ κ + S.L * ω := by
    intro μ y h1 h2
    obtain ⟨a, ha⟩ : ∃ a, (μ, y) = Γ.imageBond a := ⟨Γ.preBond (μ, y), (Γ.imageBond_preBond _).symm⟩
    have hβ'' : β' (μ, y) = Γ.fieldEquiv E β (μ, y) := by
      rw [hβ']
      exact ite_eq_right fun hc => hc.2 (mem_bondsIn.2 ⟨(mem_sdiff.1 h1).1, (mem_sdiff.1 h2).1⟩)
    have ha' : a ∈ bondsIn (boxOuter A₁ A₁) := by
      have e : ((Γ.imageBond a).2 = y ∧ (Γ.imageBond a).2 + unit _ (Γ.imageBond a).1 = y + unit _ μ) := by rw [← ha]; exact ⟨rfl, rfl⟩
      rcases Γ.imageBond_ends a with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4, h3] at e
      · exact mem_bondsIn.2 ⟨osurf _ (e.1 ▸ h1), osurf _ (e.2 ▸ h2)⟩
      · exact mem_bondsIn.2 ⟨osurf _ (e.2 ▸ h2), osurf _ (e.1 ▸ h1)⟩
    have l1 := Scales.norm_lineSum_sub_le hj d2 (μ, y)
    have l2 : ‖Γ.fieldEquiv E β (μ, y) - S.lineSum hj (k.fieldEquiv E γ) (μ, y)‖ ≤ κ := by
      have hl : S.lineSum hj (k.fieldEquiv E γ) (Γ.imageBond a) = (k.dirSign a.1 : ℝ) • S.lineSum hj γ a := hline a
      rw [ha, hl, Γ.fieldEquiv_apply_imageBond]
      change ‖(Γ.dirSign a.1 : ℝ) • β a - (Γ.dirSign a.1 : ℝ) • S.lineSum hj γ a‖ ≤ κ
      rw [← smul_sub, Γ.norm_dirSign_smul]
      exact hκ a ha'
    rw [hβ'']
    change ‖_ - S.lineSum hj γ' (μ, y)‖ ≤ _
    rw [← sub_add_sub_cancel _ (S.lineSum hj (k.fieldEquiv E γ) (μ, y)) _]
    exact (norm_add_le _ _).trans (add_le_add l2 (by rwa [norm_sub_rev]))
  -- the bond
  have o3 : ∀ {y : Site (S.cellNum (j + 1))}, y ∈ A₂ \ A₁ → Γ.site y ∈ P \ P' := fun hy => by
    rw [← e1, ← e2]
    exact mem_sdiff.2 ⟨mem_image_of_mem _ (mem_sdiff.1 hy).1, fun h => (mem_sdiff.1 hy).2 (Γ.site_mem_image_site.1 h)⟩
  have o4 : ∀ {y : Site (S.cellNum (j + 1))}, y ∈ A₁ → Γ.site y ∈ P' := fun hy => e2 ▸ mem_image_of_mem _ hy
  have hends : ((Γ.imageBond b).2 ∈ P \ P' ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ boxSurface (pt x₀ r') s) ∨
      ((Γ.imageBond b).2 ∈ boxSurface (pt x₀ r') s ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ P \ P') := by
    have hE : ((Γ.imageBond b).2 ∈ P \ P' ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ P') ∨
        ((Γ.imageBond b).2 ∈ P' ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ P \ P') := by
      rcases Γ.imageBond_ends b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
      · exact hb.imp (fun h => ⟨o3 h.1, o4 h.2⟩) fun h => ⟨o4 h.1, o3 h.2⟩
      · exact hb.symm.imp (fun h => ⟨o3 h.2, o4 h.1⟩) fun h => ⟨o4 h.2, o3 h.1⟩
    refine hE.imp (fun h => ⟨h.1, mem_boxSurface_of_neighbour HB.short HB.room (μ := (Γ.imageBond b).1) h.2 (Or.inr ?_)⟩)
      fun h => ⟨mem_boxSurface_of_neighbour HB.short HB.room (μ := (Γ.imageBond b).1) h.1 (Or.inl (mem_sdiff.1 h.2).2), h.2⟩
    rw [add_sub_cancel_right]
    exact (mem_sdiff.1 h.1).2
  have hval : ‖β' (Γ.imageBond b)‖ = ‖B b‖ := by
    have h1 : b ∈ bondsIn A₂ ∧ b ∉ bondsIn A₁ := by
      have hsub : A₁ ⊆ A₂ := fun y hy => by
        have h2 := o4 hy
        have h3 : Γ.site y ∈ P := mem_box_iff_val.2 fun μ => by
          have := (mem_box_pt_iff_val fun μ => (HB.room μ).trans (HB.short μ)).1 h2 μ; have := HB.room μ; omega
        rw [← e1] at h3
        exact Γ.site_mem_image_site.1 h3
      rcases hb with h | h
      · exact ⟨mem_bondsIn.2 ⟨(mem_sdiff.1 h.1).1, hsub h.2⟩, fun h' => (mem_sdiff.1 h.1).2 (mem_bondsIn.1 h').1⟩
      · exact ⟨mem_bondsIn.2 ⟨hsub h.1, (mem_sdiff.1 h.2).1⟩, fun h' => (mem_sdiff.1 h.2).2 (mem_bondsIn.1 h').2⟩
    rw [hbP (by rw [← e1, mIn]; exact h1.1) (by rw [← e2, mIn]; exact h1.2), Γ.fieldEquiv_apply_imageBond, Γ.norm_dirSign_smul]
  have key := HB.sq_norm_le (hK x₀ ℓv HB.short e1) (hKF z₀ _ HB.fine_short e3) t1' t2' t3' (by positivity : 0 ≤ κ + S.L * ω) hκ'
    (μ := (Γ.imageBond b).1) (y := (Γ.imageBond b).2) hends
  rw [Prod.mk.eta, hval] at key
  -- the energies
  have hcard : ∀ {m : ℕ} [NeZero m] (z : Site m) (ℓ : Fin 4 → ℕ), (∀ μ, ℓ μ ≤ K) → ∀ {A : Finset (Site m)}, A ⊆ Cubes.box z ℓ → (#(plaquettesIn A) : ℝ) ≤ 16 * K ^ 4 := by
    intro m _ z ℓ hℓ A hA
    have h1 : #(Cubes.box z ℓ) ≤ K ^ 4 := (Cubes.card_box_le z ℓ).trans ((prod_le_prod' fun μ _ => hℓ μ).trans (by simp))
    exact_mod_cast (card_plaquettesIn_le_mul A).trans (Nat.mul_le_mul_left _ ((card_le_card hA).trans h1))
  have E1 : curvatureEnergyOn β' (plaquettesIn (P \ Cubes.box (pt x₀ (r' + 1)) (s - 2))) ≤ 2 * curvatureEnergyOn β (plaquettesIn (boxOuter A₂ A₁)) + 512 * K ^ 4 * ω ^ 2 := by
    have h1 : P \ Cubes.box (pt x₀ (r' + 1)) (s - 2) ⊆ (boxOuter A₂ A₁).image Γ.site := fun y hy => by
      obtain ⟨h1, y', h2, h3⟩ := mem_boxOuter.1 (hbox hy)
      change y ∈ P at h1
      rw [← e1] at h1
      obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
      obtain ⟨z', rfl⟩ : ∃ z', y' = Γ.site z' := ⟨Γ.invSite y', (Γ.site_invSite y').symm⟩
      rw [Γ.dinf_site] at h2
      exact mem_image_of_mem _ (mem_boxOuter.2 ⟨hz, z', h2, fun h => h3 (o4 h)⟩)
    refine (curvatureEnergyOn_le_of_norm_sub_le d1 _).trans (add_le_add ?_ ?_)
    · rw [← curvatureEnergyOn_fieldEquiv Γ β]
      exact mul_le_mul_of_nonneg_left (curvatureEnergyOn_mono _ (plaquettesIn_mono h1)) zero_le_two
    · have := mul_le_mul_of_nonneg_left (hcard x₀ ℓv (hK x₀ ℓv HB.short e1) (sdiff_subset (s := P) (t := Cubes.box (pt x₀ (r' + 1)) (s - 2)))) (by positivity : 0 ≤ 32 * ω ^ 2)
      exact this.trans (le_of_eq (by ring))
  have E2 : curvatureEnergyOn γ' (plaquettesIn (F \ F')) ≤ 2 * curvatureEnergyOn γ (plaquettesIn (D₁ \ D₀)) + 512 * K ^ 4 * ω ^ 2 := by
    refine (curvatureEnergyOn_le_of_norm_sub_le d2 _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [o2, curvatureEnergyOn_fieldEquiv]
    · have := mul_le_mul_of_nonneg_left (hcard z₀ _ (hKF z₀ _ HB.fine_short e3) (sdiff_subset (s := F) (t := F'))) (by positivity : 0 ≤ 32 * ω ^ 2)
      exact this.trans (le_of_eq (by ring))
  have hLK : S.L ≤ K := le_trans (Nat.le_mul_of_pos_right _ (HB.s_pos 0)) (hKF z₀ _ HB.fine_short e3 0)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast S.L_pos.trans_le hLK
  have hLK' : (S.L : ℝ) ≤ K := by exact_mod_cast hLK
  have E3 : (κ + S.L * ω) ^ 2 ≤ 2 * κ ^ 2 + 2 * K ^ 4 * ω ^ 2 := by
    have h1 : (S.L * ω) ^ 2 ≤ K ^ 4 * ω ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hLK' 2).trans (pow_le_pow_right₀ hK1 (by norm_num))
    nlinarith only [h1, sq_nonneg (κ - S.L * ω)]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have h9 : 0 ≤ (K : ℝ) ^ 4 * ω ^ 2 := by positivity
  linarith only [E1, E2, E3, h9]

/-- **A function on a bond of a shell** (Core, `lem:box-tree-values`(ii), the first case): `B` vanishes on the bonds of the tree of the layers of the scale `i`, and is within
`ω` of `β` on the bonds with both ends in `Q_{i+1} \ Q_i`. -/
theorem Scales.IsLayerBoxes.sq_norm_shell_le {S : Scales} {h n : ℕ} {Q : ℕ → Finset (Site S.size)} (H : S.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K i : ℕ}
    (hhi : h ≤ i) (hin : i ≤ n) (hi : i ≤ S.k) (hK : SidesLE K ((S.pointsAt i hi (Q (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site))
    {B β : Fin 4 × Site (S.cellNum i) → E} (hT : ∀ b ∈ S.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) i hi, B b = 0) {ω : ℝ} (h0 : 0 ≤ ω)
    (hβ : ∀ b ∈ bondsIn (S.pointsAt i hi (Q (i + 1)) \ S.pointsAt i hi (Q i)), ‖β b - B b‖ ≤ ω) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ bondsIn (S.pointsAt i hi (Q (i + 1)) \ S.pointsAt i hi (Q i))) :
    ‖B b‖ ^ 2 ≤ K ^ 2 * (60 * curvatureEnergyOn β (plaquettesIn (S.pointsAt i hi (Q (i + 1)) \ S.pointsAt i hi (Q i))) + 20000 * K ^ 4 * ω ^ 2) := by
  classical
  set Γ : LatticeSymm (S.cellNum i) := LatticeSymm.ofSignedPerm R with hΓ
  set A₂ := S.pointsAt i hi (Q (i + 1))
  set A₁ := S.pointsAt i hi (Q i)
  obtain ⟨x₀, ℓv, hℓ, e1⟩ : ∃ x₀ ℓv, (∀ μ, ℓv μ < S.cellNum i) ∧ A₂.image Γ.site = Cubes.box x₀ ℓv := by
    have hu := H.isUnion_outer hhi hin hi
    obtain ⟨x₀, ℓv, -, h1, h2⟩ := (hu.isBox_pointsIn (H.isBox (i + 1) (by omega) (by omega))).exists_eq_box_of_inShortBox
      (hu.inShortBox_pointsIn (H.inShortBox_of_le (by omega) (by omega))) (hu.pointsIn_nonempty (H.nonempty_of_le (by omega) (by omega)))
    have h3 : A₂ = Cubes.box x₀ ℓv := h2
    rw [h3]
    exact ⟨_, _, fun μ => h1 _, Γ.image_site_box x₀ ℓv⟩
  have hu1 := H.isUnion_inner i hhi hin hi
  have hint : IsInteriorIn (A₁.image Γ.site) (A₂.image Γ.site) := (H.isInteriorIn hhi hin hi).image_site Γ
  rw [e1] at hint
  have hbx : Cubes.IsBox (A₁.image Γ.site) := (hu1.isBox_pointsIn (H.isBox i hhi (by omega))).image_site Γ
  have hne : (A₁.image Γ.site).Nonempty := (hu1.pointsIn_nonempty (H.nonempty_of_le hhi (by omega))).image _
  obtain ⟨r', s, hr', hs, hrs, e2⟩ := hint.exists_eq_box_pt hℓ hbx hne
  have o2 : Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s = (A₂ \ A₁).image Γ.site := by
    rw [← e1, ← e2]
    exact (image_sdiff A₂ A₁ (f := Γ.site) Γ.siteEquiv.injective).symm
  have mIn : ∀ b, Γ.imageBond b ∈ bondsIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s) ↔ b ∈ bondsIn (A₂ \ A₁) := fun b => by
    rw [o2]
    exact Γ.imageBond_mem_bondsIn_iff (W := (A₂ \ A₁).image Γ.site) (W' := A₂ \ A₁) (fun x => Γ.site_mem_image_site.symm) b
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin 4 × Site (S.cellNum i) → E, β' = fun b => if b ∈ bondsIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s) then Γ.fieldEquiv E B b
    else Γ.fieldEquiv E β b := ⟨_, rfl⟩
  have d1 : ∀ b, ‖β' b - Γ.fieldEquiv E β b‖ ≤ ω := fun b => by
    obtain ⟨b, rfl⟩ : ∃ a, b = Γ.imageBond a := ⟨Γ.preBond b, (Γ.imageBond_preBond b).symm⟩
    rw [hβ']
    dsimp only
    split_ifs with hc
    · rw [Γ.fieldEquiv_apply_imageBond, Γ.fieldEquiv_apply_imageBond, ← smul_sub, Γ.norm_dirSign_smul, norm_sub_rev]
      exact hβ b ((mIn b).1 hc)
    · rwa [sub_self, norm_zero]
  have hbP : ∀ b ∈ bondsIn (A₂ \ A₁), β' (Γ.imageBond b) = (Γ.dirSign b.1 : ℝ) • B b := fun b hb => by
    rw [hβ', ← Γ.fieldEquiv_apply_imageBond]
    exact ite_eq_left ((mIn b).2 hb)
  have hb' := mem_bondsIn.1 ((mIn b).2 hb)
  have key := sq_norm_le_of_eq_zero_on_shellTree hr' hs hrs hℓ (hK x₀ ℓv hℓ e1) (β := β') (fun a ha => by
      obtain ⟨h1, h2, -⟩ := (mem_shellTree_box_iff hℓ hs hrs).1 ha
      obtain ⟨a, rfl⟩ : ∃ a', a = Γ.imageBond a' := ⟨Γ.preBond a, (Γ.imageBond_preBond a).symm⟩
      rw [hbP a ((mIn a).1 (mem_bondsIn.2 ⟨h1, h2⟩)),
        hT a (mem_layerTree.2 (Or.inl ((LatticeSymm.mem_pullbackBonds _).2 (by rw [← e1, ← e2] at ha; exact ha)))), smul_zero])
    (μ := (Γ.imageBond b).1) (y := (Γ.imageBond b).2) hb'.1 hb'.2
  rw [Prod.mk.eta, hbP b hb, Γ.norm_dirSign_smul] at key
  have hcard : (#(plaquettesIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s)) : ℝ) ≤ 16 * K ^ 4 := by
    have h1 : #(Cubes.box x₀ ℓv) ≤ K ^ 4 := (Cubes.card_box_le x₀ ℓv).trans ((prod_le_prod' fun μ _ => hK x₀ ℓv hℓ e1 μ).trans (by simp))
    exact_mod_cast (card_plaquettesIn_le_mul _).trans (Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans h1))
  have E1 := curvatureEnergyOn_le_of_norm_sub_le d1 (plaquettesIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s))
  have E2 : curvatureEnergyOn (Γ.fieldEquiv E β) (plaquettesIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s)) = curvatureEnergyOn β (plaquettesIn (A₂ \ A₁)) := by
    rw [o2, curvatureEnergyOn_fieldEquiv]
  rw [E2] at E1
  have E3 := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 32 * ω ^ 2)
  have h9 : 0 ≤ (K : ℝ) ^ 4 * ω ^ 2 := by positivity
  rw [mul_comm (30 : ℝ), mul_assoc] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  linarith only [E1, E3, h9]

end CoreLean.WilsonLoop
