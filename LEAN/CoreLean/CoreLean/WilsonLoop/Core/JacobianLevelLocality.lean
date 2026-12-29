module

public import CoreLean.WilsonLoop.Core.JacobianLevelTerm
public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.LocalAverages
public import CoreLean.WilsonLoop.Core.PairSpace
public import CoreLean.WilsonLoop.Core.StepCascade

/-!
# The locality of the Jacobian terms — `𝖹(X; ·)` reads the pair on the bonds of `X` only

The Core's `lem:pair-terms`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks that the terms
`𝖹(X)` of `eq:jacobian-polymer`, read at the average `M^n(𝐔)` of the configuration of a pair, be
functions of the pair on the bonds of `X`, invariant under the gauge transformations of the sites
of `X`.  By the locality of the average (`lem:average`(ii)), `M^n(𝐔)(c)` reads `𝐔` only on the
backward cone of `c`; for a union `X` of cubes of `π_{n+1}`, the cone of a bond of `T^{(n)}` with
both ends in `X` consists of bonds with both ends in `X`.  This file proves the locality of
upstream's iterated average `Mpow` on the unions of cells, for every domain and logarithm of the
group mean, and deduces the locality and the gauge invariance of `𝖹(X; ·)`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.bondsInCone`: the bonds of upstream's lattices `T^{(l)}`, `l ≤ j`,
  with both ends in a set `W` of fine sites, read at the centres of their cells.
* `CoreLean.WilsonLoop.CubeSystem.jacobianPairTerm`: `𝖹(X; q)`, the term of a pair `q` on the
  sites of `X`, at its configuration continued by `1`.

## Main statements

* `CoreLean.WilsonLoop.Scales.isBlockCone_bondsInCone`: on a union of cells of `T^{(j)}`, the
  bonds with both ends in it form a union of backward cones (`MultiscaleAverages.IsBlockCone`).
* `CoreLean.WilsonLoop.Scales.Mpow_apply_congr_of_isUnion`: **`lem:average`(ii) iterated**, for
  upstream's `Mpow` with every domain and logarithm: two configurations which agree on the bonds
  with both ends in a union `W` of cells of `T^{(j)}` have the same `Mpow` of order `i ≤ j` at the
  bonds of `T^{(i)}` with both ends in `W`.
* `CoreLean.WilsonLoop.CubeSystem.levelAverage_apply_congr`: the same for `M^n` on a system of
  cubes.
* `CoreLean.WilsonLoop.CubeSystem.bondCells_subset_unionSites_jacobianCubes`: the two cells of
  order `n + 1` of a bond `c` of `T^{(n+1)}` lie in `X_c`.
* `CoreLean.WilsonLoop.CubeSystem.jacobianLevelTerm_congr_of_eqOnBondsIn`: **`𝖹(X; U)` reads `U`
  only on the bonds of `X`.**
* `CoreLean.WilsonLoop.CubeSystem.jacobianLevelTerm_gauge_of_eqOnBondsIn`,
  `CoreLean.WilsonLoop.CubeSystem.jacobianPairTerm_gauge`: **`lem:pair-terms`(ii), the invariance
  under the gauge transformations of the sites of `X`**, with values in `G` on `X`, acting on the
  configurations, respectively on the pairs on `X`.
* `CoreLean.WilsonLoop.CubeSystem.jacobianPairTerm_eq_of_eqOnBondsIn`,
  `CoreLean.WilsonLoop.CubeSystem.jacobianPairTerm_restrict`: the term of a pair is the term of
  every configuration which agrees with it on the bonds of `X`; in particular the term of a pair
  on a larger set is the term of its restriction to `X`.
* `CoreLean.WilsonLoop.CubeSystem.norm_jacobianPairTerm_le`,
  `CoreLean.WilsonLoop.CubeSystem.jacobianPairTerm_eq_zero_of_lt`: **`lem:pair-terms`(ii)**, the
  bound `|𝖹(X; q)| ≤ 22 d (M + 1)⁴` and the vanishing unless `d_{n+1}(X) ≤ 15`.

## Implementation notes

* The cone `Scales.bondsInCone` is the family which `fieldAverage_apply_eq_Mpow_LogM`
  (`Core/LocalAverages.lean`) builds in its proof; `isBlockCone_bondsInCone` names it, so that
  `MultiscaleAverages.Mpow_apply_congr_of_cone` applies to it for every domain and logarithm.
  That proof can be rewritten through `isBlockCone_bondsInCone` when `Core/LocalAverages.lean` is
  next edited (it has some 300 importers, so it is left as it is here).
* The gauge transformations of the sites of `X` are functions on the whole fine lattice with
  values in `G` on `X` only; off `X` they do not act on the pairs on `X`, and they are replaced by
  `1` there to apply the invariance on the whole lattice (`jacobianLevelTerm_gauge`).

## References

* Core, `def:average`, `lem:average`(ii), (iii), `lem:pair-terms`(ii), `eq:jacobian-polymer`,
  `lem:jacobian-factor`(v).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open WilsonLoop GaugeGroup Lattices SequenceIndex MultiscaleAverages

namespace WilsonLoop

/-! ### The backward cones of a union of cells -/

namespace Scales

variable (S : Scales) {j : ℕ}

/-- **The bonds with both ends in a set of fine sites** on upstream's lattices `T^{(l)}`,
`l ≤ j`: the bonds `(μ, y)` of `T^{(l)}` (`nn h m_𝕋 k l` sites per side) whose ends `y`,
`y + e_μ`, read on `T^{(l)}` along `cellNum = nn`, have the centres of their cells in `W` (every
bond for `l > j`, where the condition is void).  For a
union `W` of cells of `T^{(j)}` it is a union of backward cones of the iterated average
(`isBlockCone_bondsInCone`). -/
def bondsInCone (hj : j ≤ S.k) (W : Finset (Site S.size)) :
    ∀ l, Fin 4 → Site (nn S.blockRadius S.mT S.k l) → Prop :=
  fun l μ y ↦ ∀ hl : l ≤ j,
    (S.cells l (by omega)).centre
        (y.cast (Scales.cellNum_eq_nn (by omega)).symm : Site (S.cellNum l)) ∈ W ∧
      (S.cells l (by omega)).centre
        ((y.cast (Scales.cellNum_eq_nn (by omega)).symm + unit _ μ : Site (S.cellNum l))) ∈ W

variable {S}

/-- **On a union of cells of `T^{(j)}` the bonds with both ends in it form a union of backward
cones** (Core, `def:average`, `lem:average`(ii)): the bonds of the two blocks of a bond of
`T^{(l+1)}` with both ends in `W` have both ends in `W` (`centre_cast_mem_of_blockPair`). -/
theorem isBlockCone_bondsInCone (hj : j ≤ S.k) {W : Finset (Site S.size)}
    (hW : (S.cells j hj).IsUnion W) : IsBlockCone hj (S.bondsInCone hj W) := by
  intro l hl μ y hy σ w hw hw' hl'
  refine ⟨S.centre_cast_mem_of_blockPair hj hW (by omega) (hy (by omega)).1 (hy (by omega)).2 hw,
    ?_⟩
  have := S.centre_cast_mem_of_blockPair hj hW (by omega) (hy (by omega)).1 (hy (by omega)).2 hw'
  simp only [Site.cast_add, Site.cast_unit, Site.cast_cast] at this ⊢
  exact this

/-- **`lem:average`(ii) iterated, for upstream's iterated average on a union of cells** (Core,
`def:average`): if `W` is a union of cells of `T^{(j)}` and two configurations of the fine lattice
agree on the bonds with both ends in `W`, then for `i ≤ j` their iterated averages `Mpow` of
order `i` agree at every bond of `T^{(i)}` with both ends in `W`, for every domain and logarithm
of the group mean.  No hypothesis on the branches of `eq:average`. -/
theorem Mpow_apply_congr_of_isUnion (inN : GLN → Prop) (log : GLN → Mat) (hj : j ≤ S.k)
    {W : Finset (Site S.size)} (hW : (S.cells j hj).IsUnion W) {U U' : Config N S.size}
    (hU : EqOnBondsIn W U U') {i : ℕ} (hij : i ≤ j) (μ : Fin 4) (y : Site (S.cellNum i))
    (hy : (S.cells i (by omega)).centre y ∈ W)
    (hy' : (S.cells i (by omega)).centre (y + unit _ μ) ∈ W) :
    Mpow S.blockRadius S.mT S.k inN log (U.cast S.size_eq_nn) i μ
        (y.cast (Scales.cellNum_eq_nn (by omega))) =
      Mpow S.blockRadius S.mT S.k inN log (U'.cast S.size_eq_nn) i μ
        (y.cast (Scales.cellNum_eq_nn (by omega))) := by
  refine Mpow_apply_congr_of_cone inN log (hij.trans hj) (S.bondsInCone hj W)
    ((isBlockCone_bondsInCone hj hW).mono hij) (fun σ x hx ↦ ?_) fun _ ↦ ?_
  · obtain ⟨hx₁, hx₂⟩ := hx (Nat.zero_le _)
    obtain ⟨z, rfl⟩ : ∃ z : Site S.size, z.cast S.size_eq_nn = x :=
      ⟨x.cast S.size_eq_nn.symm, by simp⟩
    simp only [Site.cast_cast] at hx₁ hx₂
    replace hx₁ : z ∈ W := S.centre_cells_zero_cast z ▸ hx₁
    rw [S.centre_cells_zero_cast_add_unit] at hx₂
    rw [Config.cast_apply_cast, Config.cast_apply_cast]
    exact hU (σ, _) (mem_bondsIn.2 ⟨hx₁, hx₂⟩)
  · simpa only [Site.cast_add, Site.cast_unit, Site.cast_cast, Site.cast_rfl] using ⟨hy, hy'⟩

end Scales

/-! ### The transport of the cubes of a grid -/

namespace CubeGrid

/-- The cube of the transported site in the transported grid is the cube of the site. -/
@[simp]
theorem cubeOf_cast_cast {a b : ℕ} [NeZero a] [NeZero b] (g : CubeGrid a) (e : a = b)
    (x : Site a) : (g.cast e).cubeOf (x.cast e) = g.cubeOf x := by
  subst e
  rfl

end CubeGrid

/-! ### The gauge transformations of the pairs -/

namespace PairOn

variable {n : ℕ} [NeZero n] {X : Finset (Site n)}

/-- **The configuration of the transformed pair is the transformed configuration on the bonds of
`X`**: `(q^u).toConfig = (q.toConfig)^u` on the bonds of `X`; off them the first is `1`. -/
theorem toConfig_gauge (q : PairOn N X) (u : Site n → GLN) :
    EqOnBondsIn X (q.gauge u).toConfig (q.toConfig.gauge u) := fun b hb ↦ by
  rw [toConfig_of_mem _ hb, gauge_U, Config.gauge, toConfig_of_mem _ hb]

end PairOn

/-! ### The locality of the Jacobian terms -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hn : n + 1 ≤ C.k} {r : ℝ}

/-- **`lem:average`(ii) iterated, on a system of cubes**: if `W` is a union of cells of
`T^{(n)}` and two configurations of the fine lattice agree on the bonds with both ends in `W`,
then their averages `M^n` agree at the bonds of `T^{(n)}` whose ends have the centres of their
cells in `W`, for every radius `r` of the logarithm. -/
theorem levelAverage_apply_congr {W : Finset (Site C.size)}
    (hW : (C.cells n (by omega)).IsUnion W) {U U' : Config N C.size} (hU : EqOnBondsIn W U U')
    (σ : Fin 4) (y : Site (C.L * C.cellNum (n + 1)))
    (hy : (C.cells n (by omega)).centre
      (y.cast (C.L_mul_cellNum_succ (by omega)) : Site (C.cellNum n)) ∈ W)
    (hy' : (C.cells n (by omega)).centre
      ((y + unit _ σ).cast (C.L_mul_cellNum_succ (by omega)) : Site (C.cellNum n)) ∈ W) :
    C.levelAverage r n hn U σ y = C.levelAverage r n hn U' σ y := by
  rw [Site.cast_add_unit] at hy'
  have := Scales.Mpow_apply_congr_of_isUnion (S := C.toScales) (Average.InBall r) Average.logU
    (by omega) hW hU le_rfl σ _ hy hy'
  simp only [Site.cast_cast] at this
  rw [levelAverage, levelAverage, Config.cast_apply_eq, Config.cast_apply_eq]
  exact this

variable (C hn) in
/-- **The cube of `π_{n+1}` of the centre of a cell of `T^{(n)}`** is the cube of the point in
the grid `levelGrid`, the cubes of `π_{n+1}` read on `T^{(n)}`. -/
theorem cubeOf_centre_cells (y : Site (C.L * C.cellNum (n + 1))) :
    (C.pi (n + 1) hn).cubeOf ((C.cells n (by omega)).centre
        (y.cast (C.L_mul_cellNum_succ (by omega)) : Site (C.cellNum n))) =
      (C.levelGrid n hn).cubeOf y := by
  rw [C.centre_cells_eq_cast_scaleSite, scaleSite_cast, Site.cast_cast]
  exact (CubeGrid.cubeOf_cast_cast ((C.pi (n + 1) hn).cast (C.size_eq_pow_mul hn))
    (C.size_eq_pow_mul hn).symm _).trans
    (CubeGrid.cubeOf_scaleSite (L := C.L ^ n) (M := C.L * C.M)
      (g := (C.pi (n + 1) hn).cast (C.size_eq_pow_mul hn))
      (by rw [CubeGrid.cast, pi_side]; ring) y)

variable (hn) in
/-- A point of `T^{(n)}` lies in the cubes `X` of `π_{n+1}` read on `T^{(n)}` iff the centre of
its cell lies in the union of the cubes of `X`. -/
theorem centre_cells_mem_unionSites_iff (X : Finset (C.pi (n + 1) hn).Idx)
    (y : Site (C.L * C.cellNum (n + 1))) :
    (C.cells n (by omega)).centre
        (y.cast (C.L_mul_cellNum_succ (by omega)) : Site (C.cellNum n)) ∈
          (C.pi (n + 1) hn).unionSites X ↔ y ∈ (C.levelGrid n hn).unionSites X := by
  exact (CubeGrid.mem_unionSites (g := C.pi (n + 1) hn)).trans
    ((iff_of_eq (congrArg (· ∈ X) (cubeOf_centre_cells C hn y))).trans
      (CubeGrid.mem_unionSites (g := C.levelGrid n hn)).symm)

variable (hn) in
/-- A union of cubes of `π_{n+1}` is a union of cells of `T^{(n)}`. -/
theorem isUnion_cells_unionSites_pi (X : Finset (C.pi (n + 1) hn).Idx) :
    (C.cells n (by omega)).IsUnion ((C.pi (n + 1) hn).unionSites X) :=
  (CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi_succ hn)

variable (C) in
/-- **The two cells of order `n + 1` of a bond `c` of `T^{(n+1)}` lie in `X_c`**, the union of the
cubes of `π_{n+1}` near `c` (`CubeGrid.jacobianCubes`): a fine site in the cell of `c_-` or `c_+`
lies in a cell of `T^{(n)}` whose point lies in the block of `c_-` or `c_+`
(`CubeGrid.mem_unionSites_jacobianCubes_of_blockIdx`). -/
theorem bondCells_subset_unionSites_jacobianCubes (hn : n + 1 ≤ C.k)
    (c : Fin 4 × Site (C.cellNum (n + 1))) :
    C.bondCells hn c ⊆
      (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) := by
  intro x hx
  have e := C.L_mul_cellNum_succ (j := n) (by omega)
  have hdvd : (C.cells n (by omega)).side ∣ (C.cells (n + 1) hn).side :=
    Scales.grid_side_dvd _ _ (by omega)
  obtain ⟨w, hw⟩ : ∃ w : Site (C.L * C.cellNum (n + 1)),
      (w.cast e : Site (C.cellNum n)) = (C.cells n (by omega)).cubeOf x :=
    ⟨_, Site.cast_cast_symm e _⟩
  have hx' := CubeGrid.parent_cubeOf (C.cells_side_dvd_pi_succ hn)
    ((C.cells n (by omega)).centre ((C.cells n (by omega)).cubeOf x))
  rw [CubeGrid.cubeOf_centre, CubeGrid.parent_cubeOf (C.cells_side_dvd_pi_succ hn), ← hw,
    cubeOf_centre_cells C hn w] at hx'
  have hpw (σ : Fin 4) : CubeGrid.parent (C.cells n (by omega)) (C.cells (n + 1) hn)
      ((C.cells n (by omega)).cubeOf x) σ = blockIdx C.L (C.cellNum (n + 1)) (w σ) := by
    refine (Scales.parent_cells_apply hn _ σ).trans ?_
    rw [← hw, blockIdx_cast_apply]
  refine CubeGrid.mem_unionSites.2 (hx' ▸ CubeGrid.mem_unionSites.1
    (CubeGrid.mem_unionSites_jacobianCubes_of_blockIdx rfl C.L_le_M ?_))
  rw [Scales.mem_bondCells, ← CubeGrid.parent_cubeOf hdvd] at hx
  rcases hx with h | h
  · exact Or.inl fun σ ↦ (hpw σ).symm.trans (congrFun h σ)
  · exact Or.inr fun σ ↦ (hpw σ).symm.trans (congrFun h σ)

variable {G : GaugeGroup N} (hG : G.LieInput) {X : Finset (C.pi (n + 1) hn).Idx}

/-- **`𝖹(X; U)` reads `U` only on the bonds of `X`** (Core, `lem:pair-terms`, through
`lem:average`(ii)): two configurations of the fine lattice which agree on the bonds with both
ends in the union of the cubes of `X` have the same term `𝖹(X)`.  The term reads `M^n(U)` on the
bonds of `X` (`jacobianLevelTerm_congr`), and these read `U` on the bonds of `X`
(`levelAverage_apply_congr`, `X` being a union of cells of `T^{(n)}`). -/
theorem jacobianLevelTerm_congr_of_eqOnBondsIn {U U' : Config N C.size}
    (hU : EqOnBondsIn ((C.pi (n + 1) hn).unionSites X) U U') :
    C.jacobianLevelTerm hG r n hn X U = C.jacobianLevelTerm hG r n hn X U' :=
  jacobianLevelTerm_congr hG fun σ x hx hx' ↦ levelAverage_apply_congr
    (isUnion_cells_unionSites_pi hn X) hU σ x ((centre_cells_mem_unionSites_iff hn X x).2 hx)
    ((centre_cells_mem_unionSites_iff hn X _).2 hx')

/-- **The gauge invariance of `𝖹(X; ·)` under the gauge transformations of the sites of `X`**
(Core, `lem:pair-terms`(ii)): for a transformation `u` with values in `G` at the sites of `X`, a
configuration which agrees with `U^u` on the bonds of `X` has the term `𝖹(X)` of `U`.  The
transformation is continued by `1` off `X` (it does not act on the bonds of `X` there), and the
invariance on the whole lattice applies (`jacobianLevelTerm_gauge`). -/
theorem jacobianLevelTerm_gauge_of_eqOnBondsIn {u : Site C.size → GLN}
    (hu : ∀ x ∈ (C.pi (n + 1) hn).unionSites X, u x ∈ G.carrier) {U U' : Config N C.size}
    (hU' : EqOnBondsIn ((C.pi (n + 1) hn).unionSites X) U' (U.gauge u)) :
    C.jacobianLevelTerm hG r n hn X U' = C.jacobianLevelTerm hG r n hn X U := by
  classical
  set Y := (C.pi (n + 1) hn).unionSites X
  let v : Site C.size → GLN := fun x ↦ if x ∈ Y then u x else 1
  have hv : ∀ x, v x ∈ G.carrier := fun x ↦ by
    by_cases hx : x ∈ Y
    · simpa [v, hx] using hu x hx
    · simp [v, hx, G.carrier.one_mem]
  rw [jacobianLevelTerm_congr_of_eqOnBondsIn hG (U' := U.gauge v) fun b hb ↦ ?_,
    jacobianLevelTerm_gauge hG U hv]
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  rw [hU' b hb]
  simp only [Config.gauge, v, Y, h₁, h₂, ↓reduceIte]

/-- **The Jacobian term `𝖹(X; q)` of a pair** `q` on the union of the cubes of `X` (Core,
`lem:pair-terms`(ii), `eq:jacobian-polymer`): the term `jacobianLevelTerm` at the configuration
of the pair continued by `1` (`PairOn.toConfig`).  It is the term of every configuration which
agrees with the pair on the bonds of `X` (`jacobianPairTerm_eq_of_eqOnBondsIn`), so the
continuation by `1` is immaterial, and it is invariant under the gauge transformations of the
sites of `X` (`jacobianPairTerm_gauge`). -/
def jacobianPairTerm (C : CubeSystem) (hG : G.LieInput) (r : ℝ) (n : ℕ) (hn : n + 1 ≤ C.k)
    (X : Finset (C.pi (n + 1) hn).Idx)
    (q : PairOn N ((C.pi (n + 1) hn).unionSites X)) : ℂ :=
  C.jacobianLevelTerm hG r n hn X q.toConfig

/-- **`lem:pair-terms`(ii), the invariance**: `𝖹(X; q^u) = 𝖹(X; q)` for a gauge transformation
`u` with values in `G` at the sites of `X`. -/
theorem jacobianPairTerm_gauge {u : Site C.size → GLN}
    (hu : ∀ x ∈ (C.pi (n + 1) hn).unionSites X, u x ∈ G.carrier)
    (q : PairOn N ((C.pi (n + 1) hn).unionSites X)) :
    C.jacobianPairTerm hG r n hn X (q.gauge u) = C.jacobianPairTerm hG r n hn X q :=
  jacobianLevelTerm_gauge_of_eqOnBondsIn hG hu (q.toConfig_gauge u)

/-- **The term of a pair does not depend on the continuation**: `𝖹(X; q)` is the term `𝖹(X; U)`
of every configuration `U` which agrees with the configuration of `q` on the bonds of `X`
(`jacobianLevelTerm_congr_of_eqOnBondsIn`). -/
theorem jacobianPairTerm_eq_of_eqOnBondsIn {q : PairOn N ((C.pi (n + 1) hn).unionSites X)}
    {U : Config N C.size} (h : EqOnBondsIn ((C.pi (n + 1) hn).unionSites X) q.toConfig U) :
    C.jacobianPairTerm hG r n hn X q = C.jacobianLevelTerm hG r n hn X U :=
  jacobianLevelTerm_congr_of_eqOnBondsIn hG h

/-- **The term of a pair on a larger set is the term of its restriction**: for a pair `q` on a
set `Y` containing the cubes of `X`, `𝖹(X)` at the configuration of `q` is `𝖹(X; q|_X)`. -/
theorem jacobianPairTerm_restrict {Y : Finset (Site C.size)}
    (hY : (C.pi (n + 1) hn).unionSites X ⊆ Y) (q : PairOn N Y) :
    C.jacobianPairTerm hG r n hn X (q.restrict hY) = C.jacobianLevelTerm hG r n hn X q.toConfig :=
  jacobianPairTerm_eq_of_eqOnBondsIn hG (PairOn.toConfig_restrict hY q)

/-- The term of the pair of a configuration of the torus on `X` is the term of the
configuration (`PairOn.toConfig_ofConfig`). -/
@[simp]
theorem jacobianPairTerm_ofConfig (U : Config N C.size) (J : Form1 N C.size) :
    C.jacobianPairTerm hG r n hn X (PairOn.ofConfig _ U J) = C.jacobianLevelTerm hG r n hn X U :=
  jacobianPairTerm_eq_of_eqOnBondsIn hG (PairOn.toConfig_ofConfig U J)

/-- **The bound `|𝖹(X; q)| ≤ 22 d (M + 1)⁴`** (Core, `lem:pair-terms`(ii),
`eq:pair-terms-bounds`), at every pair. -/
theorem norm_jacobianPairTerm_le (q : PairOn N ((C.pi (n + 1) hn).unionSites X)) :
    ‖C.jacobianPairTerm hG r n hn X q‖ ≤
      22 * Module.finrank ℝ (LieSpace hG) * (C.M + 1) ^ 4 :=
  norm_jacobianLevelTerm_le hG _

/-- **`𝖹(X; q) = 0` unless `d_{n+1}(X) ≤ 15`** (Core, `lem:pair-terms`(ii)). -/
theorem jacobianPairTerm_eq_zero_of_lt (h : 15 < (C.levelGrid n hn).linSize X)
    (q : PairOn N ((C.pi (n + 1) hn).unionSites X)) : C.jacobianPairTerm hG r n hn X q = 0 :=
  jacobianLevelTerm_eq_zero_of_lt hG h _

end CubeSystem

end WilsonLoop

end CoreLean
