module

public import CoreLean.WilsonLoop.Core.CubeProblem
public import CoreLean.StraightExtension

@[expose] public section

/-!
# The averages of a straight extension

This file proves the remark after `def:cube-minimiser` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): "The average of the order `j` of the
straight extension is `V_j`, and its averages of the lower orders are straight extensions of
`V_j` to the intermediate lattices, by the definition of the average: the transports inside the
blocks are trivial, and the loops of `def:block-paths` have trivial holonomy."  It proves the
precise form of this for the average `CoreLean.WilsonLoop.blockAverage` of `CoreLean.WilsonLoop`
(the logarithm on the ball of radius `r_G`): every loop has the holonomy `1`, so it lies in the
ball, the first branch of `eq:average` is taken with `β_c = log 1 = 0`, and the average is the
transport along the bond.

## Main definitions

* `CoreLean.WilsonLoop.gridExt g V`: the straight extension relative to a grid of cubes `g`, `1` on
  the bonds inside a cube and `V(μ, c)` on the bonds leaving the cube `c`;
  `CoreLean.WilsonLoop.straightExt_eq_gridExt`: `Q^{s*}_j` is the case of the cells of `T^{(j)}`.
* `CoreLean.WilsonLoop.Scales.cellsOn`: the grid of the blocks `B^j(y)` on the lattice `T^{(i)}`.

## Main results

* `CoreLean.Config.blockAverage_of_eq_V0`: one step, on a configuration which near the bond is the
  reference field `V₀` of `CoreLean.AxialReference` (whose loops are `1`, `avg_V0`).
* `CoreLean.WilsonLoop.blockAverage_gridExt`: `M(gridExt g V) = gridExt g' V` for the grid `g'` of
  the coarse lattice, and the loops lie in the ball.
* `CoreLean.WilsonLoop.averagePow_gridExt`: the same for `M^m`, with the membership in the domain
  `𝒪` (`CoreLean.WilsonLoop.avgDomain`).
* `CoreLean.WilsonLoop.fieldAverage_straightExt`,
  `CoreLean.WilsonLoop.fieldAverage_straightExt_self`: `M^i(Q^{s*}_j V_j)` is the straight
  extension of `V_j` to `T^{(i)}` for `i ≤ j`, and `M^j(Q^{s*}_j V_j) = V_j`.
* `CoreLean.WilsonLoop.cubeData_eq_gridExt`, `CoreLean.WilsonLoop.cubeData_self`,
  `CoreLean.WilsonLoop.continuous_cubeData_of_le`: the data `V_□` of a cube on the layers `i ≤ j`.
* `CoreLean.WilsonLoop.straightExt_mem_fineAvgDomainOn`: for every `j` and every `V_j`, the
  straight extension lies in the domain `fineAvgDomainOn W j` of the averages of the orders
  `i ≤ j` (at every bond).
* `CoreLean.WilsonLoop.gridExt_gauge`, `CoreLean.WilsonLoop.straightExt_gauge`: the straight
  extension is gauge covariant, `gridExt g (V^u) = (gridExt g V)^{ũ}` with the block-constant lift
  `ũ = g.blockConst u` (Core, the proof of `thm:step-identity`, the gauge fixing).

## The former hypothesis `hdom`

An earlier version of the plaquette test asked the straight extension `Q^{s*}_j V_j` to lie in
the set where the averages of *all* the orders `i ≤ k` take their first branch at every bond.
For `j < i ≤ k` these are averages `M^{i-j}(V_j)` of `V_j` itself, whose loops are not small for
a general `V_j`, so that hypothesis failed although these orders do not enter the problem of the
cube (the minimal sequence of order `j` has no layers above `j`).  The domain is now restricted
to the orders `i ≤ j` (`CoreLean.WilsonLoop.fineAvgDomainOn`), where it holds for every `V_j`
(`straightExt_mem_fineAvgDomainOn`), and the hypothesis is gone: the graph of the problem of a
cube asks no condition on `V_j` (`CoreLean.WilsonLoop.cubeGraph`).
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths BlockPaths AxialReference AverageHolo

/-- **One step of the average of a field which is a straight extension near a bond.**  Let `U`
agree, on the bonds with both ends in the two blocks `B(c₋) ∪ B(c₊)` of the bond `c` from `y` in
the direction `μ`, with the field `V₀` which is `W` on the bonds from `B(c₋)` to `B(c₊)` and `1`
on the others.  Then every loop of `c` has the holonomy `1` (it lies in the ball of any radius
`r ≥ 0`), and `M(U)(c) = W` (`def:average`, the remark after `def:cube-minimiser`). -/
theorem Config.blockAverage_of_eq_V0 {r : ℝ} (hr : 0 ≤ r) {h n : ℕ} [NeZero ((2 * h + 1) * n)]
    (hn : 4 * h + 4 ≤ (2 * h + 1) * n) (U : Config N ((2 * h + 1) * n)) (μ : Fin 4)
    (y : Site n) (W : GLN)
    (hU : ∀ (w : Site ((2 * h + 1) * n)) σ,
      (Bm (WilsonLoop.scaleSite (2 * h + 1) y) h w ∨
        Bp (WilsonLoop.scaleSite (2 * h + 1) y) h μ w) →
      (Bm (WilsonLoop.scaleSite (2 * h + 1) y) h (w + unit _ σ) ∨
        Bp (WilsonLoop.scaleSite (2 * h + 1) y) h μ (w + unit _ σ)) →
      U σ w = AxialReference.V0 (WilsonLoop.scaleSite (2 * h + 1) y) h μ W σ w) :
    (∀ x Γ Γ', Average.InBall r (U.hol (lpathZ (WilsonLoop.scaleSite (2 * h + 1) y) μ
      ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ'))) ∧
      U.blockAverage r (2 * h + 1) μ y = W := by
  set c := WilsonLoop.scaleSite (2 * h + 1) y
  have hn2 : 4 * h + 2 ≤ (2 * h + 1) * n := by omega
  have hh : (2 * h + 1) / 2 = h := by omega
  have hnd : ∀ x Γ, (ordG h x Γ).Nodup := fun x Γ ↦ (ordG_perm h x Γ).nodup_iff.2 (by decide)
  have e1 : ∀ x Γ, U.hol (stair c (offP h x) (ordG h x Γ) 0) =
      (AxialReference.V0 c h μ W).hol (stair c (offP h x) (ordG h x Γ) 0) := fun x Γ ↦
    StraightExtension.hol_agree hU _
      (StraightExtension.paths_in hn2 μ (offP_inM h x) _ (hnd x Γ)).1
  have e2 : ∀ x, U.hol (segZ μ (ofs c (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) =
      (AxialReference.V0 c h μ W).hol (segZ μ (ofs c (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) :=
    fun x ↦
    StraightExtension.hol_agree hU _
      (StraightExtension.paths_in hn2 μ (offP_inM h x) [] List.nodup_nil).2.2
  have e3 : ∀ x Γ', U.hol (stair (ofs c (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) (offP h x)
      (ordG h x Γ') 0) = (AxialReference.V0 c h μ W).hol
        (stair (ofs c (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) (offP h x) (ordG h x Γ') 0) :=
    fun x Γ' ↦
    StraightExtension.hol_agree hU _
      (StraightExtension.paths_in hn2 μ (offP_inM h x) _ (hnd x Γ')).2.1
  have e4 : U.hol (segZ μ c ((2 * h + 1 : ℕ) : ℤ)) =
      (AxialReference.V0 c h μ W).hol (segZ μ c ((2 * h + 1 : ℕ) : ℤ)) := by
    have := (StraightExtension.paths_in (y := c) hn2 μ (inM_zero h) [] List.nodup_nil).2.2
    rw [ofs_zero] at this
    exact StraightExtension.hol_agree hU _ this
  let G₀ : GaugeGroup N := ⟨⊥, fun U hU ↦ by rw [Subgroup.mem_bot.1 hU]; exact one_mem _⟩
  obtain ⟨hl, -⟩ := avg_V0 (y := c) hn2 G₀ (W := W) (μ := μ) (offP h) (offP_inM h)
    (ordG h) (ordG h) hnd hnd
  have hl' : ∀ x Γ Γ', U.hol (lpathZ c μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ') = 1 :=
    fun x Γ Γ' ↦ by
      rw [← loop_eq_holZ]
      simp only [e1, e2, e3, e4]
      exact hl x Γ Γ'
  refine ⟨fun x Γ Γ' ↦ ?_, ?_⟩
  · rw [hl' x Γ Γ', Average.InBall, Units.val_one, sub_self, norm_zero]
    exact hr
  · unfold Config.blockAverage avgG
    rw [hh]
    unfold avgZ
    rw [Average.avg_of_forall_loop_eq_one Average.logU_one fun x Γ Γ' ↦ by
      rw [loop_eq_holZ]; exact hl' x Γ Γ', e4]
    exact hol_ctilde hn2

namespace WilsonLoop

/-! ### The straight extension relative to a grid -/

section GridExt

variable {G : GaugeGroup N}

/-- The straight extension relative to a grid of cubes: the gauge field which on a positive bond
`(μ, x)` is `1` if both ends lie in one cube of `g`, and `V(μ, c)` if not, `c` the cube of `x`
(Core, `def:cube-minimiser`(i), for the blocks of any scale). -/
def gridExt {n : ℕ} (g : CubeGrid n) (V : GField G g.num) : GField G n :=
  fun μ x ↦ if g.cubeOf x = g.cubeOf (x + unit n μ) then 1 else V μ (g.cubeOf x)

/-- The straight extension `Q^{s*}_j` is the straight extension relative to the cells of
`T^{(j)}`. -/
theorem straightExt_eq_gridExt (S : Scales) (j : ℕ) (hj : j ≤ S.k) (V : GField G (S.cellNum j)) :
    straightExt S j hj V = gridExt (S.cells j hj) V := rfl

/-- **The straight extension is gauge covariant**: `gridExt g (V^u) = (gridExt g V)^{ũ}`, where
`ũ = g.blockConst u` equals `u(c)` on the cube `c` (Core, the proof of `thm:step-identity`, the
gauge fixing: "the straight extension of `V^u_n` is the transform of that of `V_n` by the gauge
transformation `ũ` of `T^{(0)}` which equals `u(y)` on the block `B^n(y)`").  A bond inside a cube
carries `1 = ũ(x) 1 ũ(x + e_μ)⁻¹`; a bond from the cube `c` to the cube `c + e_μ`
(`CubeGrid.cubeOf_add_unit`) carries `u(c) V(μ, c) u(c + e_μ)⁻¹`. -/
theorem gridExt_gauge {n : ℕ} [NeZero n] (g : CubeGrid n) (V : GField G g.num)
    (u : g.Idx → G.carrier) : gridExt g (V.gauge u) = (gridExt g V).gauge (g.blockConst u) := by
  funext μ x
  simp only [gridExt, GField.gauge, CubeGrid.blockConst_apply]
  split_ifs with h
  · rw [mul_one, ← h, mul_inv_cancel]
  · rw [((g.cubeOf_add_unit x μ).resolve_left (Ne.symm h))]

/-- **The straight extension `Q^{s*}_j` is gauge covariant**: `Q^{s*}_j(V^u) = (Q^{s*}_j V)^{ũ}`
with `ũ(x) = u(y)` for `x ∈ B^j(y)` (`gridExt_gauge`). -/
theorem straightExt_gauge (S : Scales) (j : ℕ) (hj : j ≤ S.k) (V : GField G (S.cellNum j))
    (u : Site (S.cellNum j) → G.carrier) :
    straightExt S j hj (V.gauge u) =
      (straightExt S j hj V).gauge ((S.cells j hj).blockConst u) :=
  gridExt_gauge (S.cells j hj) V u

/-- The grid with the same cubes, on the lattice `t` times coarser: the side is divided by `t`. -/
def CubeGrid.coarsen {n p : ℕ} (g : CubeGrid n) (t s : ℕ) (ht : 0 < t) (hn : n = t * p)
    (hs : g.side = t * s) : CubeGrid p where
  side := s
  num := g.num
  odd_side := (Nat.odd_mul.1 (hs ▸ g.odd_side)).2
  side_mul_num := by
    have := g.side_mul_num
    rw [hs, mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_left ht (this.trans hn)

/-- The grid with the same cubes on a lattice with the same number of sites per side. -/
def CubeGrid.cast {n n' : ℕ} (g : CubeGrid n) (h : n = n') : CubeGrid n' where
  side := g.side
  num := g.num
  odd_side := g.odd_side
  side_mul_num := g.side_mul_num.trans h

/-- The straight extension commutes with the transport along an equality of sizes. -/
theorem gridExt_cast {n n' : ℕ} (g : CubeGrid n) (h : n = n') (V : GField G g.num) :
    (gridExt g V).cast h = gridExt (g.cast h) V := by
  subst h
  rfl

end GridExt


/-! ### One step of the average of a straight extension -/

section OneStep

open AxialReference

variable {G : GaugeGroup N} {h p : ℕ} [NeZero p] [NeZero ((2 * h + 1) * p)]

/-- The cubes of a grid of the fine lattice are those of the coarse lattice, read at the block
of a point. -/
theorem cubeOf_eq_coarsen_cubeOf (g : CubeGrid ((2 * h + 1) * p)) (s : ℕ)
    (hs : g.side = (2 * h + 1) * s) {w : Site ((2 * h + 1) * p)} {y : Site p}
    (hw : ∀ σ, blockIdx (2 * h + 1) p (w σ) = y σ) :
    g.cubeOf w = (g.coarsen (2 * h + 1) s (by omega) rfl hs).cubeOf y := by
  funext σ
  simp only [CubeGrid.cubeOf]
  rw [← hw σ, hs]
  exact (blockIdx_blockIdx rfl (g.coarsen (2 * h + 1) s (by omega) rfl hs).side_mul_num
    (odd_two_mul_add_one h) (g.coarsen (2 * h + 1) s (by omega) rfl hs).odd_side (w σ)).symm

/-- Near a bond `c` from `L y` in the direction `μ`, the straight extension relative to a grid of
side `L s` is the field `V₀` of `CoreLean.AxialReference.V0`, with the value of the straight
extension relative to the coarse grid of side `s` at `c` as the transport between the blocks. -/
theorem gridExt_eq_V0 (hn : 4 * h + 4 ≤ (2 * h + 1) * p) (g : CubeGrid ((2 * h + 1) * p)) (s : ℕ)
    (hs : g.side = (2 * h + 1) * s) (V : GField G g.num) (μ : Fin 4) (y : Site p)
    (w : Site ((2 * h + 1) * p)) (σ : Fin 4)
    (hw : Bm (scaleSite (2 * h + 1) y) h w ∨ Bp (scaleSite (2 * h + 1) y) h μ w)
    (hw' : Bm (scaleSite (2 * h + 1) y) h (w + unit _ σ) ∨
      Bp (scaleSite (2 * h + 1) y) h μ (w + unit _ σ)) :
    (gridExt g V).toConfig σ w = AxialReference.V0 (scaleSite (2 * h + 1) y) h μ
      ((gridExt (g.coarsen (2 * h + 1) s (by omega) rfl hs) V μ y : G.carrier) : GLN) σ w := by
  set c := scaleSite (2 * h + 1) y
  have hstep : rep c h (w + unit _ σ) μ = rep c h w μ + (Pi.single σ (1 : ℤ) : Fin 4 → ℤ) μ := by
    rw [StraightExtension.rep_succ hn hw σ]
    rfl
  have hsingle : 0 ≤ (Pi.single σ (1 : ℤ) : Fin 4 → ℤ) μ := by
    by_cases hσ : μ = σ
    · subst hσ
      simp
    · simp [Pi.single_eq_of_ne hσ]
  have hM : ∀ {u}, Bm c h u → g.cubeOf u = (g.coarsen (2 * h + 1) s (by omega) rfl hs).cubeOf y :=
    fun hu ↦ cubeOf_eq_coarsen_cubeOf g s hs (blockIdx_of_bm hu)
  have hP : ∀ {u}, Bp c h μ u →
      g.cubeOf u = (g.coarsen (2 * h + 1) s (by omega) rfl hs).cubeOf (y + unit p μ) :=
    fun hu ↦ cubeOf_eq_coarsen_cubeOf g s hs (blockIdx_of_bp hu)
  simp only [GField.toConfig, gridExt, AxialReference.V0]
  rcases hw with hm | hp <;> rcases hw' with hm' | hp'
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hM hm, hM hm'])),
      ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨rfl, -, hp⟩; exact disj hm' hp))]
    rfl
  · obtain rfl : σ = μ := by
      by_contra hσ
      have := ((hp' μ).2 rfl).1
      rw [hstep, Pi.single_eq_of_ne (Ne.symm hσ)] at this
      have := (hm μ).2
      omega
    have hc : σ = σ ∧ Bm c h w ∧ Bp c h σ (w + unit _ σ) := ⟨rfl, hm, hp'⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    congr 1
    split_ifs with h1 h2 h2
    · rfl
    · rw [hM hm, hP hp'] at h1
      exact absurd h1 h2
    · rw [hM hm, hP hp'] at h1
      exact absurd h2 h1
    · exact congrArg (V σ) (hM hm)
  · exfalso
    have h1 := ((hp μ).2 rfl).1
    have h2 := (hm' μ).2
    rw [hstep] at h2
    omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hP hp, hP hp'])),
      ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨-, hm, -⟩; exact disj hm hp))]
    rfl

variable {r : ℝ} (hr : G.IsLogRadius r)

omit [NeZero p] [NeZero ((2 * h + 1) * p)] in
/-- **One step of the average of a straight extension** (the remark after `def:cube-minimiser`):
for an odd `L`, the average of the straight extension relative to a grid of side `L s`
is the straight extension relative to the grid of side `s` of the coarse lattice, and every loop
of every bond lies in the ball of radius `r_G` (it has the holonomy `1`). -/
theorem blockAverage_gridExt [CompactSpace G.carrier] {L p : ℕ} [NeZero p] [NeZero (L * p)]
    (hL : Odd L) (hn : 2 * L + 2 ≤ L * p) (g : CubeGrid (L * p)) (s : ℕ) (hs : g.side = L * s)
    (V : GField G g.num) :
    blockAverage G hr L (gridExt g V) = gridExt (g.coarsen L s hL.pos rfl hs) V ∧
      (gridExt g V).toConfig.AvgLoopsIn r L := by
  obtain ⟨h, rfl⟩ := hL
  have hn' : 4 * h + 4 ≤ (2 * h + 1) * p := by omega
  have key := fun μ y ↦ Config.blockAverage_of_eq_V0 hr.pos.le hn' (gridExt g V).toConfig μ y
    _ (gridExt_eq_V0 hn' g s hs V μ y)
  refine ⟨funext fun μ ↦ funext fun y ↦ Subtype.ext ((key μ y).2), ?_⟩
  intro μ y
  generalize hk : (2 * h + 1) / 2 = k
  obtain rfl : k = h := by omega
  exact (key μ y).1

end OneStep

/-! ### The iterated average of a straight extension -/

section Iterate

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **The averages of a straight extension are straight extensions** (the remark after
`def:cube-minimiser`): for an odd `L` and a grid of side `L^m s` of the lattice `m` steps
finer, `M^m` of the straight extension relative to the grid is the straight extension relative to
the grid of side `s` of the coarse lattice, and every average of the iteration takes the first
branch of `eq:average` at every bond (the straight extension lies in the domain `𝒪`). -/
theorem averagePow_gridExt {L n : ℕ} [NeZero L] [NeZero n] (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) :
    ∀ (m : ℕ) (g : CubeGrid (fineSize L n m)) (s : ℕ) (hs : g.side = L ^ m * s)
      (V : GField G g.num),
      averagePow G hr L m (gridExt g V) =
          gridExt (g.coarsen (L ^ m) s (pow_pos hL.pos m) (fineSize_eq L n m) hs) V ∧
        gridExt g V ∈ avgDomain hr L m
  | 0, g, s, hs, V => by
    refine ⟨?_, Set.mem_univ _⟩
    obtain ⟨side, num, h1, h2⟩ := g
    simp only [pow_zero, one_mul] at hs
    subst hs
    rfl
  | m + 1, g, s, hs, V => by
    have hle : n ≤ fineSize L n m := by
      rw [fineSize_eq]
      exact Nat.le_mul_of_pos_left n (pow_pos hL.pos m)
    have hn' : 2 * L + 2 ≤ L * fineSize L n m := hn.trans (Nat.mul_le_mul_left L hle)
    have : NeZero (L * fineSize L n m) := inferInstanceAs (NeZero (fineSize L n (m + 1)))
    have hs' : g.side = L * (L ^ m * s) := by rw [hs, pow_succ']; ring
    obtain ⟨h1, h2⟩ := blockAverage_gridExt hr hL hn' g (L ^ m * s) hs' V
    obtain ⟨h3, h4⟩ := averagePow_gridExt hL hn m (g.coarsen L (L ^ m * s) hL.pos rfl hs') s rfl V
    refine ⟨?_, h2, ?_⟩
    · exact (congrArg (averagePow G hr L m) h1).trans h3
    · exact h1 ▸ h4

/-- The grid of the sites of a lattice: cubes of side `1`. -/
def CubeGrid.one (n : ℕ) : CubeGrid n where
  side := 1
  num := n
  odd_side := odd_one
  side_mul_num := one_mul n

omit [CompactSpace G.carrier] in
/-- The straight extension relative to the grid of side `1` is the field itself, on a lattice
with at least two sites per side. -/
theorem gridExt_one {n : ℕ} [NeZero n] (hn : 1 < n) (V : GField G n) :
    gridExt (CubeGrid.one n) V = V := by
  have hc : ∀ x, (CubeGrid.one n).cubeOf x = x := fun x ↦ funext fun μ ↦ by
    simp only [CubeGrid.cubeOf, CubeGrid.one, blockIdx, Nat.sub_self, Nat.zero_div, add_zero,
      Nat.div_one]
    exact ZMod.natCast_zmod_val (x μ)
  funext μ x
  have hne : x ≠ x + unit n μ := by
    intro h
    have h1 := congrFun h μ
    rw [Pi.add_apply, unit, Pi.single_eq_same] at h1
    have h2 : (1 : ZMod n) = 0 := by linear_combination -h1
    have : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero h2
  simp only [gridExt]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hc, hc]; exact hne))]
  exact congrArg (V μ) (hc x)

omit [CompactSpace G.carrier] in
/-- The straight extension relative to a grid of side `1` is the field itself, transported along
the equality of the number of cubes and of sites per side. -/
theorem gridExt_of_side_eq_one {n : ℕ} [NeZero n] (hn : 1 < n) (g : CubeGrid n)
    (h1 : g.side = 1) (V : GField G g.num) :
    gridExt g V = V.cast (by simpa [h1] using g.side_mul_num) := by
  obtain ⟨side, num, ho, hm⟩ := g
  simp only at h1
  subst h1
  have hm' : num = n := by simpa using hm
  subst hm'
  exact gridExt_one hn V

end Iterate

/-! ### The averages of the straight extension of a field of `T^{(j)}` -/

section Scales

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- The grid of the blocks `B^j(y)`, `y ∈ T^{(j)}`, on the lattice `T^{(i)}`, `i ≤ j`: cubes of
side `L^{j-i}` in units of `a_i`, indexed by the points of `T^{(j)}`. -/
def Scales.cellsOn {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k) : CubeGrid (S.cellNum i) :=
  ((S.cells j hj).cast (S.fineSize_cellNum (j := i) (by omega))).coarsen (S.L ^ i)
    (S.L ^ (j - i)) (pow_pos S.L_pos i) (fineSize_eq _ _ _)
    (by simp only [CubeGrid.cast, Scales.cells, Scales.grid_side, ← pow_add,
      Nat.add_sub_cancel' hij])

/-- **The averages of the straight extension** (the remark after `def:cube-minimiser`):
for `i ≤ j ≤ k`, `M^i(Q^{s*}_j V_j)` is the straight extension of `V_j` to `T^{(i)}`, and the
straight extension lies in the domain `𝒪` of the averages of the order `i`. -/
theorem fieldAverage_straightExt {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k)
    (V : GField G (S.cellNum j)) :
    fieldAverage S hr i (hij.trans hj) (straightExt S j hj V) = gridExt (S.cellsOn hij hj) V ∧
      (straightExt S j hj V).cast (S.fineSize_cellNum (by omega)) ∈ avgDomain hr S.L i := by
  unfold fieldAverage
  rw [straightExt_eq_gridExt, gridExt_cast (S.cells j hj) _ V]
  exact averagePow_gridExt hr S.odd_L (S.two_mul_L_add_two_le (hij.trans hj)) i
    ((S.cells j hj).cast (S.fineSize_cellNum (by omega))) (S.L ^ (j - i)) _ V

/-- **`M^j(Q^{s*}_j V_j) = V_j`** (the remark after `def:cube-minimiser`). -/
theorem fieldAverage_straightExt_self {j : ℕ} (hj : j ≤ S.k) (V : GField G (S.cellNum j)) :
    fieldAverage S hr j hj (straightExt S j hj V) = V := by
  rw [(fieldAverage_straightExt S hr le_rfl hj V).1]
  exact (gridExt_of_side_eq_one
    (by have := S.two_mul_L_add_two_le hj; nlinarith [S.three_le_L]) (S.cellsOn le_rfl hj)
    (by simp [Scales.cellsOn, CubeGrid.coarsen]) V).trans (GField.cast_rfl V)

/-- **The straight extension lies in the domain of the averages of the orders `i ≤ j`, at every
bond** (the remark after `def:cube-minimiser`): for every set `W` of fine sites,
`Q^{s*}_j V_j ∈ fineAvgDomainOn W j`, since the loops of every bond of `T^{(i+1)}`, `i < j`, of
the straight extension `M^i(Q^{s*}_j V_j)` of `V_j` to `T^{(i)}` have the holonomy `1`.  This is
the former hypothesis `hdom` of the identification of the plaquette test, now proved for every
`V_j` and every `j`. -/
theorem straightExt_mem_fineAvgDomainOn (W : Finset (Site S.size)) {j : ℕ} (hj : j ≤ S.k)
    (V : GField G (S.cellNum j)) : straightExt S j hj V ∈ fineAvgDomainOn S hr W j hj := by
  intro i hi μ y _ _
  rw [(fieldAverage_straightExt S hr hi.le hj V).1,
    gridExt_cast (S.cellsOn hi.le hj) (S.L_mul_cellNum_succ (by omega)).symm
      (V : GField G (S.cellsOn hi.le hj).num)]
  have hs : ((S.cellsOn hi.le hj).cast (S.L_mul_cellNum_succ (by omega)).symm).side =
      S.L * S.L ^ (j - (i + 1)) := by
    simp only [CubeGrid.cast, Scales.cellsOn, CubeGrid.coarsen]
    rw [← pow_succ']
    congr 1
    omega
  exact (blockAverage_gridExt hr S.odd_L (S.two_mul_L_add_two_le (by omega)) _ _ hs V).2 μ y

/-- **The straight extension lies in the domain of the averages read by the constraints**: for
a sequence of domains with `Ω_{j+1} = ∅` and every set `W`, `Q^{s*}_j V_j ∈ layerAvgDomain D W`
for every `V_j`; the bonds of the layers have orders `i ≤ j`, and
`CoreLean.WilsonLoop.straightExt_mem_fineAvgDomainOn` holds on every set. -/
theorem straightExt_mem_layerAvgDomain {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) {j : ℕ} (hj : j ≤ S.k) (hΩ : D.Ω (j + 1) = ∅)
    (V : GField G (S.cellNum j)) : straightExt S j hj V ∈ layerAvgDomain hr D W := by
  intro i hi b hb _ _
  have hij : i ≤ j := not_lt.1 fun h ↦ D.notMem_layerBonds_of_lt hΩ hi h b hb
  exact fineAvgDomainOn_anti S hr _ hij hj (straightExt_mem_fineAvgDomainOn S hr _ hj V)

end Scales

/-! ### The data of a cube -/

section Cube

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) {j : ℕ} (hj : j ≤ C.k)

/-- **The data of a cube on the layers `i ≤ j` are straight extensions of `V_j`** (the remark
after `def:cube-minimiser`): `V_□ = M^i(Q^{s*}_j V_j)` is the straight extension of `V_j`
to `T^{(i)}`.  Only these layers enter: the minimal sequence of the order `j` has no layers of
order above `j` (`CoreLean.WilsonLoop.minimalSeq`). -/
theorem cubeData_eq_gridExt (V : GField G (C.cellNum j)) {i : ℕ} (hij : i ≤ j) :
    cubeData C hr j hj V i = gridExt (C.cellsOn hij hj) V := by
  simp only [cubeData, hij.trans hj, ↓reduceDIte]
  exact (fieldAverage_straightExt C.toScales hr hij hj V).1

/-- **The data of a cube on the top layer are `V_j`** (the remark after `def:cube-minimiser`). -/
theorem cubeData_self (V : GField G (C.cellNum j)) : cubeData C hr j hj V j = V := by
  simp only [cubeData, hj, ↓reduceDIte]
  exact fieldAverage_straightExt_self C.toScales hr hj V

/-- The data of a cube are continuous in `V_j` on the layers `i ≤ j`, everywhere. -/
theorem continuous_cubeData_of_le {i : ℕ} (hij : i ≤ j) :
    Continuous fun V : GField G (C.cellNum j) ↦ cubeData C hr j hj V i := by
  simp only [cubeData_eq_gridExt C hr hj _ hij]
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  unfold gridExt
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp (continuous_apply μ)

end Cube

end WilsonLoop

end CoreLean
