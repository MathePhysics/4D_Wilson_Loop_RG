module

public import CoreLean.WilsonLoop.Core.ActivitySumGeometry
public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.JacobianLevelLocality
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.StraightDeviation

@[expose] public section

/-!
# The averages of a field in the axial gauge are near the straight extension of its average

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:localised-background`: a gauge
field `F` in the axial gauge of the mean rule of a sequence of domains, whose plaquettes on the two
blocks `B^j(y)`, `B^j(y + e_μ)` of a bond of `T^{(j)}` are at most `a (a₀/a_j)²`, both blocks of the
scale `j`, has averages `M^i(F)`, `i < j`, which on the bonds of `T^{(i)}` in the two blocks are
within `C a` of those of the straight extension of `V`, for every field `V` of `T^{(j)}` with
`V_μ(y) = M^j(F)_μ(y)` (`cor:axial-straight`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.meanChainsAt_of_plaqDev_le`: the averages and the mean transports
  along the chain of a site of the scale `j` are defined if the plaquettes are small on a union of
  cells of `T^{(j)}` which contains the site.
* `CoreLean.WilsonLoop.DomainSeq.exists_norm_fieldAverage_sub_straightExt_le`: the bound.
* `CoreLean.WilsonLoop.Scales.exists_bondCells_of_isUnion`: the ends of a bond of `T^{(i)}` in a union
  of cubes of at least three cells of `T^{(j)}` lie in the two blocks of a bond of `T^{(j)}` in it.
* `CoreLean.WilsonLoop.DomainSeq.exists_norm_fieldAverage_sub_mixedData_le`: the averages of a field
  in the axial gauge of a sequence are within `C a` of the mixed data of its averages of the orders
  `n + 1` and `n` (the function `B` of the proof of `lem:localised-background`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open BoxGeometry AxialStraightLattice LevelsBridge MultiscaleAverages BlockPaths BlockHolonomies
  RetainedInteriorStraddling RetainedGauge GaugeGroup Lattices LatticePaths

/-- A site of the two blocks of `Reg`, the region of the bond `(μ, c)`, lies in the cube `c` or in
the cube `c + e_μ`. -/
theorem CubeGrid.cubeOf_of_mem_Reg {h m k i j : ℕ} (g : CubeGrid (nn h m k i)) (hs : (g.side : ℤ) = Lz h ^ (j - i))
    (hij : i ≤ j) (c : g.Idx) {z : Fin 4 → ℤ} (hz : ∀ σ, ((z σ : ℤ) : ZMod g.num) = c σ) {μ : Fin 4} {p : Site (nn h m k i)}
    (hp : p ∈ Reg h j μ i (baseOf h m k z j i)) : g.cubeOf p = c ∨ g.cubeOf p = c + unit _ μ := by
  have hbase : baseOf h m k z j i = g.centre c := funext fun σ => by
    show ((Lz h ^ (j - i) * z σ : ℤ) : ZMod (nn h m k i)) = blockCtr g.side (c σ)
    rw [blockCtr_eq_intCast g.side_mul_num (hz σ), hs]
  obtain ⟨v, hv, hb, rfl⟩ := hp
  rw [hbase]
  exact hb.imp (g.cubeOf_img_of_inB hs hij c (μ := μ) hv).1 (g.cubeOf_img_of_inB hs hij c hv).2

/-- One of the two neighbours of a site in a direction lies in the cube of the site. -/
theorem CubeGrid.cubeOf_add_or_sub_unit {n : ℕ} [NeZero n] (g : CubeGrid n) (h3 : 3 ≤ g.side) (x : Site n) (μ : Fin 4) :
    g.cubeOf (x + unit n μ) = g.cubeOf x ∨ g.cubeOf (x - unit n μ) = g.cubeOf x := by
  set t : ℤ := (x μ - blockCtr g.side (blockIdx g.side g.num (x μ))).valMinAbs with ht
  have htb : t.natAbs ≤ (g.side - 1) / 2 := cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side (x μ)
  have hxt : x μ = blockCtr g.side (blockIdx g.side g.num (x μ)) + (t : ZMod n) := by rw [ht, ZMod.coe_valMinAbs]; ring
  have key : ∀ (s : ℤ) (x' : Site n), (t + s).natAbs ≤ (g.side - 1) / 2 → x' μ = x μ + (s : ZMod n) → (∀ σ ≠ μ, x' σ = x σ) →
      g.cubeOf x' = g.cubeOf x := fun s x' hs h1 h2 => funext fun σ => by
    by_cases hσ : σ = μ
    · subst hσ
      show blockIdx g.side g.num (x' σ) = blockIdx g.side g.num (x σ)
      rw [h1]
      conv_lhs => rw [hxt, add_assoc, ← Int.cast_add]
      exact blockIdx_blockCtr_add_intCast g.side_mul_num g.odd_side _ hs
    · exact congrArg (blockIdx g.side g.num) (h2 σ hσ)
  rcases le_or_gt t 0 with h | h
  · exact Or.inl (key 1 _ (by omega) (by simp [unit]) fun σ hσ => by simp [unit, Pi.single_eq_of_ne hσ])
  · exact Or.inr (key (-1) _ (by omega) (by simp [unit, sub_eq_add_neg]) fun σ hσ => by simp [unit, Pi.single_eq_of_ne hσ])

/-- The plaquettes of a field read along an equality of the numbers of sites. -/
theorem plaqBoundHS_cast_iff {G : GaugeGroup N} {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (V : GField G n) (A : Set (Site n')) (c : ℝ) :
    PlaqBoundHS (V.cast e).toConfig A c ↔ PlaqBoundHS V.toConfig (Site.cast e ⁻¹' A) c := by
  subst e
  exact Iff.rfl

namespace Scales

variable (S : Scales) {i j : ℕ}

/-- The cube of the grid of the blocks `B^j` on `T^{(i)}` of a point is the point of `T^{(j)}`
whose block contains the block of the point. -/
theorem cubeOf_cellsOn (hij : i ≤ j) (hj : j ≤ S.k) (x : Site (S.cellNum i)) :
    (S.cellsOn hij hj).cubeOf x = CubeGrid.parent (S.cells i (hij.trans hj)) (S.cells j hj) x := by
  funext σ
  show blockIdx (S.L ^ (j - i)) _ _ = blockIdx (S.L ^ j / S.L ^ i) _ _
  rw [Nat.pow_div hij S.L_pos]
  rfl

/-- **The ends of a bond of `T^{(i)}` lie in the two blocks of a bond of `T^{(j)}`**, `i ≤ j` (Core,
the proof of `lem:localised-background`: "if they coincide we replace `y_+` by a neighbour of `y_-`
whose block lies in `Ω_{n+1}`"): if both ends lie in a union `W` of cubes of a grid whose cubes
consist of at least three cells of `T^{(j)}` in each direction, there is a bond of `T^{(j)}` with both
blocks in `W` which contain them. -/
theorem exists_bondCells_of_isUnion (hij : i ≤ j) (hj : j ≤ S.k) {g : CubeGrid S.size} (hg : (S.cells j hj).side ∣ g.side)
    (h3 : 3 ≤ g.side / (S.cells j hj).side) {W : Finset (Site S.size)} (hW : g.IsUnion W) (ν : Fin 4) (x : Site (S.cellNum i))
    (hx : (S.cells i (hij.trans hj)).centre x ∈ W) (hx' : (S.cells i (hij.trans hj)).centre (x + unit _ ν) ∈ W) :
    ∃ b : Fin 4 × Site (S.cellNum j), S.bondCells hj b ⊆ W ∧ (S.cells i (hij.trans hj)).centre x ∈ S.bondCells hj b ∧
      (S.cells i (hij.trans hj)).centre (x + unit _ ν) ∈ S.bondCells hj b := by
  have hc : ∀ w : Site (S.cellNum i), (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre w) = (S.cellsOn hij hj).cubeOf w := fun w =>
    (CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells (hij.trans hj) hj hij) w).trans (S.cubeOf_cellsOn hij hj w).symm
  have hWj : (S.cells j hj).IsUnion W := hW.of_dvd hg
  set y : Site (S.cellNum j) := (S.cellsOn hij hj).cubeOf x with hy
  have hy' : y - unit (S.cellNum j) 0 + unit (S.cellNum j) 0 = y := sub_add_cancel _ _
  have hyW : (S.cells j hj).centre y ∈ W := by rw [hy, ← hc]; exact (hWj.mem_iff_centre _).1 hx
  rcases (S.cellsOn hij hj).cubeOf_add_unit x ν with h | h
  · -- both ends in one block: a neighbour in the same cube of `g`
    have hpar : ∀ y' : Site (S.cellNum j), CubeGrid.parent (S.cells j hj) g y' = CubeGrid.parent (S.cells j hj) g y → (S.cells j hj).centre y' ∈ W :=
      fun y' h' => hW _ hyW (CubeGrid.mem_sites.2 ((CubeGrid.cubeOf_centre_eq_parent hg y').trans
        (h'.trans (CubeGrid.cubeOf_centre_eq_parent hg y).symm)))
    rcases (CubeGrid.parentGrid hg).cubeOf_add_or_sub_unit h3 y 0 with h1 | h1
    · refine ⟨(0, y), S.bondCells_subset hj hWj hyW (hpar _ h1), Scales.mem_bondCells.2 (Or.inl (hc x)), Scales.mem_bondCells.2 (Or.inl ((hc _).trans h))⟩
    · refine ⟨(0, y - unit (S.cellNum j) 0), S.bondCells_subset hj hWj (hpar _ h1) ?_, Scales.mem_bondCells.2 (Or.inr ?_), Scales.mem_bondCells.2 (Or.inr ?_)⟩
      · exact (congrArg (fun t => (S.cells j hj).centre t ∈ W) hy').mpr hyW
      · exact (hc x).trans hy'.symm
      · exact ((hc _).trans h).trans hy'.symm
  · refine ⟨(ν, y), S.bondCells_subset hj hWj hyW ?_, Scales.mem_bondCells.2 (Or.inl (hc x)), Scales.mem_bondCells.2 (Or.inr ((hc _).trans h))⟩
    have h1 := (hWj.mem_iff_centre _).1 hx'
    exact (congrArg (fun t => (S.cells j hj).centre t ∈ W) ((hc _).trans h)).mp h1

/-- Two points of the two cells of a bond of `T^{(j)}` have a distance of at most `2 a_j`. -/
theorem dinf_le_of_mem_bondCells (S : Scales) {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} {z x : Site S.size} (hz : z ∈ S.bondCells hj b)
    (hx : x ∈ S.bondCells hj b) : Blocks.dinf z x ≤ 2 * S.L ^ j := by
  refine CubeGrid.dinf_le_of_near (g := S.cells j hj) (r := 1) (Cubes.near_iff.2 fun σ => ?_)
  have key : ∀ u v : Site (S.cellNum j), (u = b.2 ∨ u = b.2 + unit _ b.1) → (v = b.2 ∨ v = b.2 + unit _ b.1) → Blocks.cd (u σ - v σ) ≤ 1 := by
    rintro u v (rfl | rfl) (rfl | rfl)
    · simp [Blocks.cd_zero]
    · rw [Pi.add_apply, sub_add_cancel_left, Blocks.cd_neg]
      exact cd_unit_apply_le _ _ _
    · rw [Pi.add_apply, add_sub_cancel_left]
      exact cd_unit_apply_le _ _ _
    · simp [Blocks.cd_zero]
  exact key _ _ (Scales.mem_bondCells.1 hz) (Scales.mem_bondCells.1 hx)

end Scales

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

section Layers

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {hr : G.IsLogRadius r}

/-- **The averages and the mean transports along the chain of a site are defined**, if the
plaquettes with corners in a union `W` of cells of `T^{(j)}`, `j = j(x)`, which contains the site are
at most `a (a₀/a_j)²`, `0 ≤ a ≤ c₂` (`DomainSeq.meanChains_of_plaqDev_le` for one site). -/
theorem meanChainsAt_of_plaqDev_le [NeZero N] {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    {W : Finset (Site S.size)} {x : Site S.size} (hW : (S.cells _ (D.toDomSeq.sc_le x)).IsUnion W) (hx : x ∈ W)
    (hV : ∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev V (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 2) :
    D.MeanChainsAt hr x V := by
  obtain h0 | ⟨m, hm⟩ : D.toDomSeq.sc x = 0 ∨ ∃ m, D.toDomSeq.sc x = m + 1 := by
    rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h | h
    exacts [Or.inl h, Or.inr ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩]
  · exact ⟨fun n hn ↦ absurd hn (by omega), fun n hn ↦ absurd hn (by omega)⟩
  have hj : D.toDomSeq.sc x ≤ S.k := D.toDomSeq.sc_le x
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by linarith
  have ha' : 0 ≤ a / (S.L : ℝ) ^ 2 := by positivity
  have hc' : a / (S.L : ℝ) ^ 2 ≤ regAvgSmallConst G r S.L := (div_le_self ha hL2).trans hc
  have hVj : ∀ y ν σ, plaqCorners y ν σ ⊆ W →
      (plaqDev V (y, ν, σ) : ℝ) ≤ a / (S.L : ℝ) ^ 2 * (S.spacing 0 / S.spacing (D.toDomSeq.sc x - 1)) ^ 2 := by
    intro y ν σ hy
    refine (hV y ν σ hy).trans_eq ?_
    rw [hm, Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul m, div_mul_eq_mul_div,
      mul_comm, mul_div_assoc, mul_div_cancel_right₀ _ hL0.ne', mul_comm]
  refine MeanChainsAt.of_mem_fineAvgDomainOn
    (fineAvgDomainOn_subset_of_subset S hr (hW x hx) _
      (fineAvgDomainOn_anti S hr _ (by omega) hj
        (mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hj hW ha' hc' hVj)))
    fun n hn ↦ S.meanDomain_fieldAverage_of_plaqDev_le hr hj hW ha' hc' hVj
      (sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst hr.pos.le (S.three_le_L.trans' (by norm_num)) hc)
      ((GaugeGroup.meanRadiusOf_le_inv_1024 r).trans (by norm_num)) hn ?_
  rw [CubeGrid.parent_cubeOf (S.cells_side_dvd_cells _ _ n.le_succ)]
  exact (hW.of_dvd (S.cells_side_dvd_cells _ hj hn)).mem_iff_centre x |>.1 hx

/-- The averages and the mean transports along the chains are defined for a field with the plaquette bounds of `𝔘(a)`
on the domains `Ω_i`, `i ≥ 1` (`DomainSeq.meanChains_of_plaqDev_le` asks for them on `Ω₀` too, which a field given on a
support does not have). -/
theorem meanChains_of_hasSmallPlaquettes [NeZero N] {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ i, 1 ≤ i → i ≤ S.k → D.HasSmallPlaquettes i V a) : D.MeanChains hr V := fun x => by
  rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h0 | h0
  · exact ⟨fun n hn ↦ absurd hn (by omega), fun n hn ↦ absurd hn (by omega)⟩
  · exact meanChainsAt_of_plaqDev_le ha hc (D.isUnion_cells (D.toDomSeq.sc_le x)) (Finset.mem_sdiff.1 (D.mem_sdiff_sc x)).1
      (hV _ h0 (D.toDomSeq.sc_le x))

/-- **The averages of a field in the axial gauge are near those of the straight extension of its
average** (Core, `cor:axial-straight`, as the proof of `lem:localised-background` uses it): see the
head of the file. -/
theorem exists_norm_fieldAverage_sub_straightExt_le [NeZero N] (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
      {F : GField G S.size} {a : ℝ}, 0 ≤ a → a ≤ cs → ∀ {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)),
      (∀ x ∈ S.bondCells hj b, D.toDomSeq.sc x = j) →
      (∀ x ∈ S.bondCells hj b, ∀ l < j, (TransportRule.mean S hr hG).chainStep hr F l x = 1) →
      (∀ y ν σ, plaqCorners y ν σ ⊆ S.bondCells hj b → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ V : GField G (S.cellNum j), V b.1 b.2 = fieldAverage S hr j hj F b.1 b.2 →
      ∀ {i : ℕ} (hi : i < j) (ν : Fin 4) (x : Site (S.cellNum i)),
        (S.cells i (hi.le.trans hj)).centre x ∈ S.bondCells hj b → (S.cells i (hi.le.trans hj)).centre (x + unit _ ν) ∈ S.bondCells hj b →
        ‖((fieldAverage S hr i (hi.le.trans hj) F ν x : GLN) : Mat) -
            (fieldAverage S hr i (hi.le.trans hj) (straightExt S j hj V) ν x : GLN)‖ ≤ max 1 (4 * (59 * Real.sqrt N)) * a := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨1, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩
  obtain ⟨hL3, h, hh⟩ := hL
  obtain ⟨c₁, hc₁, H⟩ := exists_norm_Mpow_sub_gridExt_le G G.isClosed_mats h (by omega)
  refine ⟨min c₁ (regAvgSmallConst G r L), lt_min hc₁ (regAvgSmallConst_pos G hr.pos (by omega)), ?_⟩
  intro S hSL e he R _ D F a ha hac j hj ⟨μ, y⟩ hsc hax hP V hV i hi ν x hx hx'
  have hSh : S.blockRadius = h := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  subst hSh
  subst hSL
  have hLz : Lz S.blockRadius = S.L := by rw [S.L_eq_two_mul_blockRadius_add_one, Lz]; push_cast; ring
  have ha₂ := hac.trans (min_le_right _ _)
  have hWu := S.isUnion_bondCells hj (μ, y)
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by linarith
  -- the averages are the holomorphic averages on the two blocks
  have hdom : F ∈ fineAvgDomainOn S hr (S.bondCells hj (μ, y)) j hj := by
    refine mem_fineAvgDomainOn_of_plaqDev_le_of_cells S hr hj hWu ha ha₂ fun w ν σ hw => (hP w ν σ hw).trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← S.spacing_zero_div_succ_sq_mul m, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hL2
  set U : Config N (nn S.blockRadius S.mT S.k 0) := (F.cast S.size_eq_nn).toConfig with hU
  have havg : ∀ {l : ℕ} (hl : l ≤ j) (ν : Fin 4) (w : Site (S.cellNum l)), (S.cells l (hl.trans hj)).centre w ∈ S.bondCells hj (μ, y) →
      (S.cells l (hl.trans hj)).centre (w + unit _ ν) ∈ S.bondCells hj (μ, y) →
      (fieldAverage S hr l (hl.trans hj) F ν w : GLN) =
        Mpow S.blockRadius S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U l ν (w.cast (Scales.cellNum_eq_nn (hl.trans hj))) :=
    fun hl ν w hw hw' => fieldAverage_apply_eq_Mpow_LogM S hr hj hWu hdom hl ν w hw hw'
  -- the region of the bond consists of the points of the two blocks
  set z : Fin 4 → ℤ := fun σ => ((y σ).val : ℤ) with hz
  have hzy : ∀ σ, ((z σ : ℤ) : ZMod (S.cellNum j)) = y σ := fun σ => by simp [hz]
  have hside : ∀ {l : ℕ} (hl : l ≤ j), (((S.cellsOn hl hj).cast (Scales.cellNum_eq_nn (hl.trans hj))).side : ℤ) = Lz S.blockRadius ^ (j - l) :=
    fun hl => by rw [hLz]; exact Nat.cast_pow _ _
  have hparent : ∀ {l : ℕ} (hl : l ≤ j) (w : Site (S.cellNum l)),
      ((S.cellsOn hl hj).cast (Scales.cellNum_eq_nn (hl.trans hj))).cubeOf (w.cast (Scales.cellNum_eq_nn (hl.trans hj))) =
        (S.cells j hj).cubeOf ((S.cells l (hl.trans hj)).centre w) := fun hl w => by
    rw [CubeGrid.cubeOf_cast_cast, S.cubeOf_cellsOn hl hj]
    exact (CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells (hl.trans hj) hj hl) w).symm
  have hreg : ∀ {l : ℕ} (hl : l ≤ j) (w : Site (S.cellNum l)),
      w.cast (Scales.cellNum_eq_nn (hl.trans hj)) ∈ Reg S.blockRadius j μ l (baseOf S.blockRadius S.mT S.k z j l) →
      (S.cells l (hl.trans hj)).centre w ∈ S.bondCells hj (μ, y) := fun hl w hw => by
    have h1 := CubeGrid.cubeOf_of_mem_Reg _ (hside hl) hl y hzy hw
    rw [hparent hl w] at h1
    exact Scales.mem_bondCells.2 h1
  have hreg₀ : ∀ w : Site S.size, w.cast S.size_eq_nn ∈ Reg S.blockRadius j μ 0 (baseOf S.blockRadius S.mT S.k z j 0) →
      w ∈ S.bondCells hj (μ, y) := fun w hw => by
    have h1 := CubeGrid.cubeOf_of_mem_Reg ((S.cells j hj).cast S.size_eq_nn) (by rw [hLz]; exact Nat.cast_pow _ _) (Nat.zero_le j) y hzy hw
    rw [CubeGrid.cubeOf_cast_cast] at h1
    exact Scales.mem_bondCells.2 h1
  have hplaq : PlaqBoundHS U (Reg S.blockRadius j μ 0 (baseOf S.blockRadius S.mT S.k z j 0))
      (a * ((((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ j) := by
    rw [hU, plaqBoundHS_cast_iff, ← S.L_eq_two_mul_blockRadius_add_one, inv_pow,
      ← eq_inv_of_mul_eq_one_left (S.spacing_zero_div_sq_mul_pow j)]
    exact fun ν σ w hw => hP w ν σ (plaqIn_coe_iff.1 ⟨hreg₀ _ hw.1, hreg₀ _ hw.2.1, hreg₀ _ hw.2.2.1, hreg₀ _ hw.2.2.2⟩)
  have htrans : ∀ l < j, ∀ w ∈ Reg S.blockRadius j μ (l + 1) (baseOf S.blockRadius S.mT S.k z j (l + 1)), ∀ q : Pts S.blockRadius,
      RelativeAverage.trans (Mpow S.blockRadius S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U l) (up S.blockRadius S.mT S.k l w)
        S.blockRadius q = 1 := by
    intro l hl w hw q
    have hlk : l + 1 ≤ S.k := (Nat.succ_le_of_lt hl).trans hj
    obtain ⟨w, rfl⟩ := Site.cast_surjective (Scales.cellNum_eq_nn hlk) w
    obtain ⟨v, hv⟩ := Site.cast_surjective (Scales.cellNum_eq_nn (l.le_succ.trans hlk))
      (ofs (up S.blockRadius S.mT S.k l (w.cast (Scales.cellNum_eq_nn hlk))) (offP S.blockRadius q))
    have hpar : CubeGrid.parent (S.cells l (l.le_succ.trans hlk)) (S.cells (l + 1) hlk) v = w := by
      refine Site.cast_injective (Scales.cellNum_eq_nn hlk) ((D.parent_cast hlk v).symm.trans ?_)
      exact (congrArg (RetainedInteriorParentChain.parent D.toSeqDom l) hv).trans (parent_of_child D.toSeqDom hlk _ _ (offP_inM _ q))
    have hvW : (S.cells l (l.le_succ.trans hlk)).centre v ∈ S.bondCells hj (μ, y) := by
      have h1 := hreg hl w hw
      have h2 : (S.cells j hj).cubeOf ((S.cells (l + 1) hlk).centre w) = (S.cells j hj).cubeOf ((S.cells l (l.le_succ.trans hlk)).centre v) :=
        (congrArg (fun t => (S.cells j hj).cubeOf ((S.cells (l + 1) hlk).centre t)) (hpar.symm.trans
          (CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells (l.le_succ.trans hlk) hlk l.le_succ) v).symm)).trans
          (S.cubeOf_centre_cubeOf hlk hj hl _)
      rw [Scales.mem_bondCells] at h1 ⊢
      rwa [h2] at h1
    have hs := hsc _ hvW
    have hchain : D.MeanChainsAt hr ((S.cells l (l.le_succ.trans hlk)).centre v) F := by
      refine meanChainsAt_of_plaqDev_le (W := S.bondCells hj (μ, y)) ha ha₂ ?_ hvW ?_
      · simp only [hs]; exact hWu
      · rw [hs]; exact hP
    have h2 := TransportRule.mean_chainStep_eq_transportFromParent D hr hG hchain (hl.trans_eq hs.symm)
    have h3 := parent_of_child D.toSeqDom hlk (w.cast (Scales.cellNum_eq_nn hlk)) _ (offP_inM (SequenceAverages.hS D.toSeqDom) q)
    have h4 := parentCoordinate_child D.toSeqDom hlk (w.cast (Scales.cellNum_eq_nn hlk)) q
    have h5 : Site.cast (D.cellNum_eq_nn (l.le_succ.trans hlk)) ((S.cells l (l.le_succ.trans hlk)).cubeOf ((S.cells l (l.le_succ.trans hlk)).centre v)) =
        ofs (up (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k l (w.cast (Scales.cellNum_eq_nn hlk))) (offP (SequenceAverages.hS D.toSeqDom) q) :=
      (congrArg _ (CubeGrid.cubeOf_centre (g := S.cells l _) v)).trans hv
    rw [hax _ hvW l hl, h5, transportFromParent, h3, h4, ← GField.toConfig_cast] at h2
    exact h2.symm
  have hVj : (V μ y : GLN) = Mpow S.blockRadius S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U j μ (baseOf S.blockRadius S.mT S.k z j j) := by
    rw [show V μ y = _ from hV, havg le_rfl μ y (S.centre_mem_bondCells_left hj _) (S.centre_mem_bondCells_right hj _)]
    congr 1
    funext σ
    rw [Site.cast_eq_natCast_val]
    simp [baseOf, hz]
  have hmain := H S.mT S.k j S.one_le_mT (by omega) hj μ z U a ha (hac.trans (min_le_left _ _)) (fun b _ _ => GField.val_mem (F.cast S.size_eq_nn) b)
    hplaq htrans i hi _ (hside hi.le) y hzy V hVj ν (x.cast (Scales.cellNum_eq_nn (hi.le.trans hj)))
    (by rw [hparent hi.le x]; exact Scales.mem_bondCells.1 hx)
    (by rw [← Site.cast_add_unit, hparent hi.le]; exact Scales.mem_bondCells.1 hx')
  rw [havg hi.le ν x hx hx', (fieldAverage_straightExt S hr hi.le hj V).1]
  have h1 : gridExt ((S.cellsOn hi.le hj).cast (Scales.cellNum_eq_nn (hi.le.trans hj))) V ν (x.cast (Scales.cellNum_eq_nn (hi.le.trans hj))) =
      gridExt (S.cellsOn hi.le hj) V ν x :=
    (congrFun (congrFun (gridExt_cast (S.cellsOn hi.le hj) (Scales.cellNum_eq_nn (hi.le.trans hj)) V).symm ν) _).trans (GField.cast_apply_cast _ _ ν x)
  exact (congrArg (fun t : G.carrier => ‖_ - ((t : GLN) : Mat)‖ ≤ _) h1).mp hmain

end Layers

/-- **The averages of a field in the axial gauge are near the mixed data** (Core, the proof of
`lem:localised-background`, "The function `B`"), on a set `Z` of sites which is a union of cubes of the order `n + 1`
with a side of at least three cells: on `Z` let `F` be in the axial gauge of the mean rule of a
sequence, with plaquettes at most `a (a₀/a_j)²` on `Ω_j` for `j = n, n + 1`, `j ≥ 1`.  On a
bond of `T^{(i)}`, `i ≤ n`, with both ends in `Ω_n ∩ Z`, whose ends lie both in `Ω_{n+1}` or both outside it, and not in `Ω_{n+2}`,
the average `M^i(F)` is within `C a` of the mixed data of `M^{n+1}(F)` and `M^n(F)`. The bound of the plaquettes is needed
within the distance `2 a_{n+1}` of the first end of the bond only (Core, `lem:localised-background`(v)). -/
theorem exists_norm_fieldAverage_sub_mixedData_le_near [NeZero N] (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 1 ≤ e →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k), ∀ {Z : Finset (Site S.size)},
      (∀ hg : 1 + (n + 1) ≤ S.mT + S.k, (S.grid (1 + (n + 1)) hg).IsUnion Z) → ∀ {F : GField G S.size},
      (∀ x ∈ Z, ∀ l < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr F l x = 1) →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ cs →
      ∀ {i : ℕ} (hi : i ≤ n) (ν : Fin 4) (x : Site (S.cellNum i)),
        (S.cells i (by omega)).centre x ∈ D.Ω n ∩ Z → (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω n ∩ Z →
        ((S.cells i (by omega)).centre x ∈ D.Ω (n + 1) ↔ (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω (n + 1)) →
        (S.cells i (by omega)).centre x ∉ D.Ω (n + 2) → (S.cells i (by omega)).centre (x + unit _ ν) ∉ D.Ω (n + 2) →
        (∀ j, 1 ≤ j → n ≤ j → j ≤ n + 1 → ∀ y μ ρ, plaqCorners y μ ρ ⊆ D.Ω j ∩ Z → (∀ z ∈ plaqCorners y μ ρ, Blocks.dinf z ((S.cells i (by omega)).centre x) ≤ 2 * S.L ^ (n + 1)) →
          (plaqDev F (y, μ, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) →
        ‖((fieldAverage S hr i (by omega) F ν x : GLN) : Mat) -
            (mixedData S hr (D.Ω (n + 1)) n hn (fieldAverage S hr (n + 1) hn F) (fieldAverage S hr n (Nat.le_of_succ_le hn) F) i ν x : GLN)‖ ≤
          max 1 (4 * (59 * Real.sqrt N)) * a := by
  obtain ⟨cs, hcs, H⟩ := exists_norm_fieldAverage_sub_straightExt_le (r := r) hG hr L
  refine ⟨cs, hcs, ?_⟩
  intro S hSL e he R _ D he1 n hn Z hZ F hax a ha hac i hi ν x hx hx' hiff hx2 hx2' hP
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hC : 0 ≤ max 1 (4 * (59 * Real.sqrt N)) * a := by positivity
  have hZ' := hZ (by omega)
  obtain ⟨hx, hxZ⟩ := Finset.mem_inter.1 hx
  obtain ⟨hx', hxZ'⟩ := Finset.mem_inter.1 hx'
  have h3 : ∀ m, 3 ≤ S.L ^ (1 + m) / S.L ^ m := fun m => by
    rw [Nat.pow_div (by omega) S.L_pos, Nat.add_sub_cancel, pow_one]
    exact S.three_le_L
  by_cases hxΩ : (S.cells i (by omega)).centre x ∈ D.Ω (n + 1)
  · -- both ends in `Ω_{n+1}`: the order `n + 1`
    have hU2 : (S.grid (1 + (n + 1)) (by omega)).IsUnion (D.Ω (n + 2)) := by
      rcases le_or_gt (n + 2) S.k with h | h
      · exact (D.isUnion (n + 2) h).of_dvd (Scales.grid_side_dvd _ _ (by omega))
      · rw [D.Ω_eq_empty _ h]
        exact CubeGrid.isUnion_empty
    have hU : (S.grid (1 + (n + 1)) (by omega)).IsUnion ((D.Ω (n + 1) \ D.Ω (n + 2)) ∩ Z) :=
      (((D.isUnion (n + 1) hn).of_dvd (Scales.grid_side_dvd _ _ (by omega))).sdiff hU2).inter hZ'
    obtain ⟨b, hb, h1, h2⟩ := S.exists_bondCells_of_isUnion (hi.trans n.le_succ) hn (g := S.grid (1 + (n + 1)) (by omega))
      (Scales.grid_side_dvd _ _ (by omega)) (h3 _) hU ν x (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hxΩ, hx2⟩, hxZ⟩)
      (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hiff.1 hxΩ, hx2'⟩, hxZ'⟩)
    rw [mixedData_of_mem (hi.trans hnk) (Scales.mem_bondsMeeting.2 (Or.inl hxΩ))]
    have hsc : ∀ w ∈ S.bondCells hn b, D.toDomSeq.sc w = n + 1 := fun w hw =>
      (D.mem_sdiff_iff_eq_sc.1 (Finset.mem_inter.1 (hb hw)).1).symm
    exact H hSL D ha hac hn b hsc (fun w hw l hl => hax w (Finset.mem_inter.1 (hb hw)).2 l (hl.trans_eq (hsc w hw).symm))
      (fun w ν' σ' hw => hP (n + 1) n.succ_pos n.le_succ le_rfl w ν' σ' ((hw.trans hb).trans (Finset.inter_subset_inter_right Finset.sdiff_subset))
        fun z hz => S.dinf_le_of_mem_bondCells (hw hz) h1) _ rfl (Nat.lt_succ_of_le hi) ν x h1 h2
  · have hxΩ' := fun h => hxΩ (hiff.2 h)
    rw [mixedData_of_notMem (hi.trans hnk) (fun h => (Scales.mem_bondsMeeting.1 h).elim hxΩ hxΩ')]
    rcases hi.lt_or_eq with hi' | rfl
    · -- both ends in `Ω_n \ Ω_{n+1}`: the order `n`
      have hU : (S.grid (1 + n) (by omega)).IsUnion ((D.Ω n \ D.Ω (n + 1)) ∩ Z) :=
        (((D.isUnion n hnk).of_dvd (Scales.grid_side_dvd _ _ (by omega))).sdiff ((D.isUnion (n + 1) hn).of_dvd (Scales.grid_side_dvd _ _ (by omega)))).inter
          (hZ'.of_dvd (Scales.grid_side_dvd _ _ (by omega)))
      obtain ⟨b, hb, h1, h2⟩ := S.exists_bondCells_of_isUnion hi hnk (g := S.grid (1 + n) (by omega))
        (Scales.grid_side_dvd _ _ (by omega)) (h3 _) hU ν x (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hx, hxΩ⟩, hxZ⟩)
        (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hx', hxΩ'⟩, hxZ'⟩)
      have hsc : ∀ w ∈ S.bondCells hnk b, D.toDomSeq.sc w = n := fun w hw => (D.mem_sdiff_iff_eq_sc.1 (Finset.mem_inter.1 (hb hw)).1).symm
      exact H hSL D ha hac hnk b hsc (fun w hw l hl => hax w (Finset.mem_inter.1 (hb hw)).2 l (hl.trans_eq (hsc w hw).symm))
        (fun w ν' σ' hw => hP n (by omega) le_rfl n.le_succ w ν' σ' ((hw.trans hb).trans (Finset.inter_subset_inter_right Finset.sdiff_subset))
          fun z hz => (S.dinf_le_of_mem_bondCells (hw hz) h1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos n.le_succ)))
        _ rfl hi' ν x h1 h2
    · rw [fieldAverage_straightExt_self, sub_self, norm_zero]
      exact hC

/-- **The averages of a field in the axial gauge are near the mixed data**, with the bound of the plaquettes on the whole set (Core, the proof of
`lem:localised-background`, "The function `B`"): on a set `Z` of sites which is a union of cubes of the order `n + 1`
with a side of at least three cells: on `Z` let `F` be in the axial gauge of the mean rule of a
sequence, with plaquettes at most `a (a₀/a_j)²` on `Ω_j` for `j = n, n + 1`, `j ≥ 1`.  On a
bond of `T^{(i)}`, `i ≤ n`, with both ends in `Ω_n ∩ Z`, whose ends lie both in `Ω_{n+1}` or both outside it, and not in `Ω_{n+2}`,
the average `M^i(F)` is within `C a` of the mixed data of `M^{n+1}(F)` and `M^n(F)`. -/
theorem exists_norm_fieldAverage_sub_mixedData_le_on [NeZero N] (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 1 ≤ e →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k), ∀ {Z : Finset (Site S.size)},
      (∀ hg : 1 + (n + 1) ≤ S.mT + S.k, (S.grid (1 + (n + 1)) hg).IsUnion Z) → ∀ {F : GField G S.size},
      (∀ x ∈ Z, ∀ l < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr F l x = 1) →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ cs →
      (∀ j, 1 ≤ j → n ≤ j → j ≤ n + 1 → ∀ x ν ρ, plaqCorners x ν ρ ⊆ D.Ω j ∩ Z → (plaqDev F (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ {i : ℕ} (hi : i ≤ n) (ν : Fin 4) (x : Site (S.cellNum i)),
        (S.cells i (by omega)).centre x ∈ D.Ω n ∩ Z → (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω n ∩ Z →
        ((S.cells i (by omega)).centre x ∈ D.Ω (n + 1) ↔ (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω (n + 1)) →
        (S.cells i (by omega)).centre x ∉ D.Ω (n + 2) → (S.cells i (by omega)).centre (x + unit _ ν) ∉ D.Ω (n + 2) →
        ‖((fieldAverage S hr i (by omega) F ν x : GLN) : Mat) -
            (mixedData S hr (D.Ω (n + 1)) n hn (fieldAverage S hr (n + 1) hn F) (fieldAverage S hr n (Nat.le_of_succ_le hn) F) i ν x : GLN)‖ ≤
          max 1 (4 * (59 * Real.sqrt N)) * a := by
  obtain ⟨cs, hcs, H⟩ := exists_norm_fieldAverage_sub_mixedData_le_near (r := r) hG hr L
  exact ⟨cs, hcs, fun {S} hSL {e he R} _ D he1 n hn {Z} hZ {F} hax {a} ha hac hP {i} hi ν x hx hx' hiff hx2 hx2' =>
    H hSL D he1 n hn hZ hax ha hac hi ν x hx hx' hiff hx2 hx2' fun j h1 h2 h3 y μ ρ hc _ => hP j h1 h2 h3 y μ ρ hc⟩

/-- The averages of a field in the axial gauge are near the mixed data: the case of the whole lattice. -/
theorem exists_norm_fieldAverage_sub_mixedData_le [NeZero N] (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 1 ≤ e →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k), ∀ {F : GField G S.size}, D.IsAxialGauge (TransportRule.mean S hr hG) hr F →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ cs → (1 ≤ n → D.HasSmallPlaquettes n F a) → D.HasSmallPlaquettes (n + 1) F a →
      ∀ {i : ℕ} (hi : i ≤ n) (ν : Fin 4) (x : Site (S.cellNum i)),
        (S.cells i (by omega)).centre x ∈ D.Ω n → (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω n →
        ((S.cells i (by omega)).centre x ∈ D.Ω (n + 1) ↔ (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω (n + 1)) →
        (S.cells i (by omega)).centre x ∉ D.Ω (n + 2) → (S.cells i (by omega)).centre (x + unit _ ν) ∉ D.Ω (n + 2) →
        ‖((fieldAverage S hr i (by omega) F ν x : GLN) : Mat) -
            (mixedData S hr (D.Ω (n + 1)) n hn (fieldAverage S hr (n + 1) hn F) (fieldAverage S hr n (Nat.le_of_succ_le hn) F) i ν x : GLN)‖ ≤
          max 1 (4 * (59 * Real.sqrt N)) * a := by
  obtain ⟨cs, hcs, H⟩ := exists_norm_fieldAverage_sub_mixedData_le_on (r := r) hG hr L
  refine ⟨cs, hcs, fun {S} hSL {e he R} _ D he1 n hn F hax a ha hac hP hP' i hi ν x hx hx' hiff hx2 hx2' =>
    H hSL D he1 n hn (Z := Finset.univ) (fun _ => CubeGrid.isUnion_univ) (fun x _ => hax x) ha hac (fun j h1 h2 h3 x ν ρ hc => ?_) hi ν x
      (Finset.mem_inter.2 ⟨hx, Finset.mem_univ _⟩) (Finset.mem_inter.2 ⟨hx', Finset.mem_univ _⟩) hiff hx2 hx2'⟩
  rcases h2.eq_or_lt with rfl | h2
  · exact hP h1 x ν ρ (hc.trans Finset.inter_subset_left)
  · obtain rfl : j = n + 1 := by omega
    exact hP' x ν ρ (hc.trans Finset.inter_subset_left)

end DomainSeq

end WilsonLoop

end CoreLean
