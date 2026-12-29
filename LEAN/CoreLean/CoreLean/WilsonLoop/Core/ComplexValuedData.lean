module

public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.DataRows
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.StraightRows

/-!
# Data with complex values, and the averages of a complex straight extension

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-pair`, `def:chain-pair`,
`def:label-data`) continues the data of a sequence of domains to complex configurations `𝐔`: data
on the bonds of the layers with values in `G^c`.  On the bonds of a localisation which are not bonds
of the given sequence they are the averages `M^i(Q^{s*}_n V)` of the straight extension of a
configuration `V` of `T^{(n)}`.  This file has such data, and the remark after `def:cube-minimiser`
for complex configurations: these averages are straight extensions of `V`, so that they are
holomorphic in `V` with no condition on its size.

## Main definitions

* `CoreLean.WilsonLoop.ComplexData`: data with values in `GL_N(ℂ)` on all the lattices `T^{(j)}`;
  `CoreLean.WilsonLoop.Data.toComplex`: gauge data as complex data;
  `CoreLean.WilsonLoop.ComplexData.toLayer`: their values on the bonds of the layers;
  `CoreLean.WilsonLoop.ComplexData.bondRows`: `(1/i) log(V V₀⁻¹)`.
* `CoreLean.WilsonLoop.Config.gridExt`, `CoreLean.WilsonLoop.Scales.complexStraightExt`: the
  straight extension of a configuration relative to a grid, and `Q^{s*}_n V`.
* `CoreLean.WilsonLoop.Scales.complexStraightData`: the data `M^i(Q^{s*}_n V)`.

## Main statements

* `CoreLean.WilsonLoop.Config.blockAverage_gridExt`,
  `CoreLean.WilsonLoop.Scales.complexAverage_complexStraightExt`: the averages of a straight
  extension are straight extensions.
* `CoreLean.WilsonLoop.Scales.complexStraightData_self`: `M^n(Q^{s*}_n V) = V`.
* `CoreLean.WilsonLoop.toComplex_cubeData_apply`: for a gauge field `V` the data
  `complexStraightData` are the data `cubeData` of the Core on the scales `i ≤ n`.
* `CoreLean.WilsonLoop.Scales.analyticAt_complexStraightData`: they are holomorphic in `V`.

## Implementation notes

* **Data on all bonds.**  As for gauge data (`CoreLean.WilsonLoop.Data`), complex data are given on
  all the lattices `T^{(j)}`, and only their values on the bonds of the layers enter.
* **`G^c`.**  The values are in `GL_N(ℂ)`; that they lie in `G^c` is a statement about the data.
* **One step of the average** is `Config.blockAverage_of_eq_V0`, as for gauge fields
  (`blockAverage_gridExt`), and where the straight extension leaves a cube is read off from the case
  of a gauge field (`gridExt_eq_V0`), at the constant field `-1`.

## References

* Core, `def:cube-minimiser` and the remark after it, `def:average`, `def:chain-pair`,
  `def:label-data`.
-/

@[expose] public section

open Matrix CoreLean.MultiscaleAverages

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Complex data -/

/-- **Data with complex values** for the scales `S`: a configuration with values in `GL_N(ℂ)` on
every lattice `T^{(j)}` (Core, `def:chain-pair`: data with values in `G^c`).  Only the values on the
bonds of the layers enter. -/
abbrev ComplexData (N : ℕ) (S : Scales) := (j : ℕ) → Config N (S.cellNum j)

variable {G : GaugeGroup N} {S : Scales}

/-- Gauge data as complex data. -/
def Data.toComplex (V : Data G S) : ComplexData N S := fun j ↦ (V j).toConfig

@[simp]
theorem Data.toComplex_apply (V : Data G S) (j : ℕ) (μ : Fin 4) (y : Site (S.cellNum j)) :
    V.toComplex j μ y = V j μ y :=
  rfl

/-- Data with values in `G` are determined by their embedding. -/
theorem Data.toComplex_injective :
    Function.Injective (Data.toComplex : Data G S → ComplexData N S) :=
  fun _ _ h ↦ funext fun j ↦ GField.toConfig_injective (congrFun h j)

namespace ComplexData

/-- **The field `(1/i) log(V V₀⁻¹)` of two complex data** at the bonds of the lattices (Core,
`def:box-fluctuation`(i): `B' = (1/i) log V'`, `V' = V^{(N)} V₀⁻¹`), as a field on the bonds of
each scale (`bondRows`). -/
def bondRows (V V₀ : ComplexData N S) (i : ℕ) : Fin 4 × Site (S.cellNum i) → Mat :=
  WilsonLoop.bondRows (V i) (V₀ i)

/-- At values in `G` the field `bondRows` is the logarithm `bondLog` of the deviation. -/
theorem bondRows_toComplex {V W : Data G S} {V₀ : ComplexData N S} {i : ℕ}
    {b : Fin 4 × Site (S.cellNum i)} (h : V₀ i b.1 b.2 = W i b.1 b.2) :
    bondRows V.toComplex V₀ i b = bondLog (V i) (W i) b := by
  simp only [bondRows, WilsonLoop.bondRows, layerRows, h]
  rfl

section Layer

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- **The values of complex data on the bonds of the layers**, as for gauge data
(`Data.toLayer`). -/
def toLayer (V : ComplexData N S) (c : SequenceIndex.LBond D.toSeqDom) : GLN :=
  V c.scale c.1.2.2 (D.lbondSite c)

variable {D} {V V' : ComplexData N S}

@[simp]
theorem toLayer_toLBond (V : ComplexData N S) {j : ℕ} (hj : j ≤ S.k)
    (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    V.toLayer D (D.toLBond hj b hb) = V j b.1 b.2 := by
  rw [toLayer, D.lbondSite_toLBond]
  rfl

@[simp]
theorem toLayer_toComplex (V : Data G S) : V.toComplex.toLayer D = V.toLayer D :=
  rfl

/-- Data agree on the layers if they agree at the bonds of every layer. -/
theorem toLayer_eq_toLayer_iff : V.toLayer D = V'.toLayer D ↔
    ∀ (j : ℕ) (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, V j b.1 b.2 = V' j b.1 b.2 := by
  refine ⟨fun h j hj b hb ↦ ?_, fun h ↦ funext fun c ↦ h _ c.2.1 _ (D.mem_layerBonds_lbondSite c)⟩
  simpa only [toLayer_toLBond] using congrFun h (D.toLBond hj b hb)

end Layer

end ComplexData

/-! ### The straight extension of a configuration -/

namespace Config

variable {n : ℕ}

/-- **The straight extension of a configuration relative to a grid of cubes** (Core,
`def:cube-minimiser`(i)), as `CoreLean.WilsonLoop.gridExt` for a gauge field: `1` on a bond inside a
cube, and `V(μ, c)` on a bond in the direction `μ` which leaves the cube `c`. -/
def gridExt (g : CubeGrid n) (V : Config N g.num) : Config N n :=
  fun μ x ↦ if g.cubeOf x = g.cubeOf (x + unit n μ) then 1 else V μ (g.cubeOf x)

variable {g : CubeGrid n} {V : Config N g.num} {μ : Fin 4} {x : Site n}

theorem gridExt_of_eq (h : g.cubeOf x = g.cubeOf (x + unit n μ)) : gridExt g V μ x = 1 := by
  simp [gridExt, h]

theorem gridExt_of_ne (h : g.cubeOf x ≠ g.cubeOf (x + unit n μ)) :
    gridExt g V μ x = V μ (g.cubeOf x) := by
  simp [gridExt, h]

/-- The straight extension of a gauge field as a configuration. -/
theorem toConfig_gridExt (g : CubeGrid n) (V : GField G g.num) :
    (WilsonLoop.gridExt g V).toConfig = gridExt g V.toConfig := by
  funext μ x
  simp only [GField.toConfig, gridExt, WilsonLoop.gridExt]
  split_ifs <;> rfl

theorem cast_gridExt {n' : ℕ} (g : CubeGrid n) (h : n = n') (V : Config N g.num) :
    (gridExt g V).cast h = gridExt (g.cast h) V := by
  subst h
  rfl

/-- The straight extension reads the side of the grid only. -/
theorem gridExt_congr {g g' : CubeGrid n} (hs : g.side = g'.side) (hnum : g.num = g'.num)
    (V : Config N g.num) : gridExt g V = gridExt g' (V.cast hnum) := by
  obtain ⟨side, num, _, _⟩ := g
  obtain ⟨side', num', _, _⟩ := g'
  obtain rfl : side = side' := hs
  obtain rfl : num = num' := hnum
  rfl

/-- The group `{1, -1}`. -/
private def signGroup : GaugeGroup 1 where
  carrier :=
    { carrier := {x | x = 1 ∨ x = -1}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by rintro _ (rfl | rfl) <;> simp }
  unitary := by rintro _ (rfl | rfl) <;> simp [Matrix.mem_unitaryGroup_iff]

section OneStep

open BlockPaths AxialReference

variable {h p : ℕ} [NeZero p] [NeZero ((2 * h + 1) * p)]

/-- Near a bond from `L y` in the direction `μ`, the bonds which leave a cube of a grid of side
`L s` are those which go in the direction `μ` from one block of the bond to the other, if the bond
leaves a cube of the grid of side `s` of the block lattice. -/
private theorem cubeOf_ne_iff (hn : 4 * h + 4 ≤ (2 * h + 1) * p) (g : CubeGrid ((2 * h + 1) * p))
    (s : ℕ) (hs : g.side = (2 * h + 1) * s) (μ : Fin 4) (y : Site p)
    (w : Site ((2 * h + 1) * p)) (σ : Fin 4)
    (hw : Bm (scaleSite (2 * h + 1) y) h w ∨ Bp (scaleSite (2 * h + 1) y) h μ w)
    (hw' : Bm (scaleSite (2 * h + 1) y) h (w + unit _ σ) ∨
      Bp (scaleSite (2 * h + 1) y) h μ (w + unit _ σ)) :
    g.cubeOf w ≠ g.cubeOf (w + unit _ σ) ↔
      (σ = μ ∧ Bm (scaleSite (2 * h + 1) y) h w ∧
        Bp (scaleSite (2 * h + 1) y) h μ (w + unit _ μ)) ∧
      (g.coarsen (2 * h + 1) s (by omega) rfl hs).cubeOf y ≠
        (g.coarsen (2 * h + 1) s (by omega) rfl hs).cubeOf (y + unit p μ) := by
  have key := gridExt_eq_V0 hn g s hs (G := signGroup) (fun _ _ ↦ ⟨-1, Or.inr rfl⟩) μ y w σ hw hw'
  have h1 : (1 : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) ≠ -1 := fun h ↦ by
    have := congrArg (fun U : (Matrix (Fin 1) (Fin 1) ℂ)ˣ ↦ (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
    norm_num at this
  simp only [GField.toConfig, WilsonLoop.gridExt, AxialReference.V0] at key
  split_ifs at key <;> simp_all

/-- **One step of the average of a straight extension** (Core, the remark after
`def:cube-minimiser`) for configurations with values in `GL_N(ℂ)`: the average of the straight
extension relative to a grid of side `L s` is the straight extension relative to the grid of side
`s` of the block lattice, and every loop of every bond lies in every ball about `1`. -/
theorem blockAverage_gridExt {r : ℝ} (hr : 0 ≤ r) (hn : 4 * h + 4 ≤ (2 * h + 1) * p)
    (g : CubeGrid ((2 * h + 1) * p)) (s : ℕ) (hs : g.side = (2 * h + 1) * s)
    (V : Config N g.num) :
    (gridExt g V).blockAverage r (2 * h + 1) =
        gridExt (g.coarsen (2 * h + 1) s (by omega) rfl hs) V ∧
      (gridExt g V).AvgLoopsIn r (2 * h + 1) := by
  have key := fun μ y ↦ Config.blockAverage_of_eq_V0 hr hn (gridExt g V) μ y
    (gridExt (g.coarsen (2 * h + 1) s (by omega) rfl hs) V μ y) fun w σ hw hw' ↦ by
      have hiff := cubeOf_ne_iff hn g s hs μ y w σ hw hw'
      rw [AxialReference.V0]
      split_ifs with hc
      · obtain ⟨rfl, hm, hp⟩ := hc
        by_cases h₁ : g.cubeOf w = g.cubeOf (w + unit _ σ)
        · refine (gridExt_of_eq h₁).trans (gridExt_of_eq (not_not.1 fun h₂ ↦ ?_)).symm
          exact hiff.2 ⟨⟨rfl, hm, hp⟩, h₂⟩ h₁
        · exact (gridExt_of_ne h₁).trans ((congrArg (V σ)
            (cubeOf_eq_coarsen_cubeOf g s hs (blockIdx_of_bm hm))).trans
              (gridExt_of_ne (hiff.1 h₁).2).symm)
      · exact gridExt_of_eq (not_not.1 fun h₁ ↦ hc (hiff.1 h₁).1)
  refine ⟨funext fun μ ↦ funext fun y ↦ (key μ y).2, fun μ y ↦ ?_⟩
  generalize hk : (2 * h + 1) / 2 = k
  obtain rfl : k = h := by omega
  exact (key μ y).1

end OneStep

end Config

/-! ### The averages of the straight extension of a configuration of `T^{(n)}` -/

namespace Scales

variable {n : ℕ} (hn : n ≤ S.k)

/-- **The straight extension `Q^{s*}_n V`** of a configuration `V` of `T^{(n)}` with values in
`GL_N(ℂ)` (Core, `def:cube-minimiser`(i)). -/
def complexStraightExt (S : Scales) (n : ℕ) (hn : n ≤ S.k) (V : Config N (S.cellNum n)) :
    Config N S.size :=
  Config.gridExt (S.cells n hn) V

theorem toConfig_straightExt (V : GField G (S.cellNum n)) :
    (straightExt S n hn V).toConfig = S.complexStraightExt n hn V.toConfig :=
  Config.toConfig_gridExt (S.cells n hn) V

private theorem Mpow_gridExt {j : ℕ} (hj : j ≤ n) (V : Config N (S.cellNum n)) :
    Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat))
        ((S.complexStraightExt n hn V).cast S.size_eq_nn) j =
      Config.gridExt ((S.cellsOn hj hn).cast (cellNum_eq_nn (hj.trans hn))) V := by
  induction j with
  | zero =>
    exact (Config.cast_gridExt (S.cells n hn) S.size_eq_nn V).trans <|
      Config.gridExt_congr (g := (S.cells n hn).cast S.size_eq_nn)
        (g' := (S.cellsOn hj hn).cast (cellNum_eq_nn (hj.trans hn)))
        (by simp [CubeGrid.cast, cellsOn, CubeGrid.coarsen]) rfl V
  | succ j ih =>
    have hjk : j < S.k := by omega
    have hL := S.L_eq_two_mul_blockRadius_add_one
    set g := (S.cellsOn (Nat.le_of_succ_le hj) hn).cast (cellNum_eq_nn hjk.le)
    have hside : (g.cast (nn_succ S.blockRadius S.mT S.k j hjk)).side =
        (2 * S.blockRadius + 1) * S.L ^ (n - (j + 1)) := by
      change S.L ^ (n - j) = _
      rw [← hL, ← pow_succ', show n - (j + 1) + 1 = n - j by omega]
    have : NeZero ((2 * S.blockRadius + 1) * nn S.blockRadius S.mT S.k (j + 1)) :=
      ⟨by rw [← nn_succ _ _ _ _ hjk]; exact NeZero.ne _⟩
    have h4 : 4 * S.blockRadius + 4 ≤
        (2 * S.blockRadius + 1) * nn S.blockRadius S.mT S.k (j + 1) := by
      have h := S.two_mul_L_add_two_le (i := j + 1) hjk
      rw [cellNum_eq_nn hjk, hL] at h
      exact (by omega : _ ≤ 2 * (2 * S.blockRadius + 1) + 2).trans h
    obtain ⟨h₁, h₂⟩ := Config.blockAverage_gridExt (r := 0) le_rfl h4 _ _ hside V
    have e := Config.cast_gridExt g (nn_succ S.blockRadius S.mT S.k j hjk) V
    rw [Mpow, ih (Nat.le_of_succ_le hj)]
    exact (Mcfg_LogM_of_avgLoopsIn (r := 0) hjk _ (e.symm ▸ h₂)).trans
      ((congrArg (Config.blockAverage 0 _) e).trans h₁)

/-- **The averages of the straight extension** (Core, the remark after `def:cube-minimiser`) for
configurations with values in `GL_N(ℂ)`: for `j ≤ n`, `M^j(Q^{s*}_n V)` is the straight extension of
`V` to `T^{(j)}`. -/
theorem complexAverage_complexStraightExt {j : ℕ} (hj : j ≤ n) (V : Config N (S.cellNum n)) :
    S.complexAverage j (hj.trans hn) (S.complexStraightExt n hn V) =
      Config.gridExt (S.cellsOn hj hn) V := by
  funext μ y
  rw [complexAverage, Mpow_gridExt hn hj]
  exact (congrFun₂ (Config.cast_gridExt (S.cellsOn hj hn) (cellNum_eq_nn (hj.trans hn)) V) μ _).symm
    |>.trans (Config.cast_apply_cast _ _ _ _)

/-- **The data `M^j(Q^{s*}_n V)`** of the straight extension of a configuration `V` of `T^{(n)}`
(Core, `def:label-data`(i): the outer bonds of a localisation), as `cubeData` for a gauge field; `1`
beyond `k`. -/
def complexStraightData (S : Scales) (n : ℕ) (hn : n ≤ S.k) (V : Config N (S.cellNum n)) :
    ComplexData N S :=
  fun j ↦ if hj : j ≤ S.k then S.complexAverage j hj (S.complexStraightExt n hn V) else 1

theorem complexStraightData_of_le {j : ℕ} (hj : j ≤ n) (V : Config N (S.cellNum n)) :
    S.complexStraightData n hn V j = Config.gridExt (S.cellsOn hj hn) V := by
  rw [complexStraightData, dite_eq_left (hj.trans hn), complexAverage_complexStraightExt]

/-- **The data `M^j(Q^{s*}_n V)` read `V` at one bond or not at all**, `j ≤ n`: at the bond `(μ, y)`
of `T^{(j)}` they are `1` if both ends of the bond lie in one cell of `T^{(n)}`, and `V(μ, z)` if
not, `z` the cell of the first end. -/
theorem complexStraightData_apply {j : ℕ} (hj : j ≤ n) (V : Config N (S.cellNum n)) (μ : Fin 4)
    (y : Site (S.cellNum j)) :
    S.complexStraightData n hn V j μ y =
      if (S.cells n hn).cubeOf ((S.cells j (hj.trans hn)).centre y) =
          (S.cells n hn).cubeOf ((S.cells j (hj.trans hn)).centre (y + unit _ μ)) then 1
      else V μ ((S.cells n hn).cubeOf ((S.cells j (hj.trans hn)).centre y)) := by
  have h := cubeOf_cellsOn_eq_cubeOf_centre hj hn y
  exact (congrFun₂ (complexStraightData_of_le hn hj V) μ y).trans <| if_congr
    (iff_of_eq (congrArg₂ Eq h (cubeOf_cellsOn_eq_cubeOf_centre hj hn
        (y + unit _ μ)))) rfl (congrArg (V μ) h)

/-- **`M^n(Q^{s*}_n V) = V`** (Core, the remark after `def:cube-minimiser`), for a configuration. -/
theorem complexStraightData_self (V : Config N (S.cellNum n)) :
    S.complexStraightData n hn V n = V := by
  have h (y : Site (S.cellNum n)) : (S.cells n hn).cubeOf ((S.cells n hn).centre y) = y :=
    (S.cells n hn).cubeOf_centre y
  have hn₁ := S.two_mul_L_add_two_le hn
  funext μ y
  refine (complexStraightData_apply hn le_rfl V μ y).trans
    ((ite_eq_right fun e ↦ ?_).trans (congrArg (V μ) (h y)))
  have e' : unit (S.cellNum n) μ = 0 := left_eq_add.1 ((h y).symm.trans (e.trans (h _)))
  have : Fact (1 < S.cellNum n) := ⟨by nlinarith [S.three_le_L]⟩
  exact one_ne_zero ((congrFun e' μ).symm.trans (Pi.single_eq_same μ 1)).symm

/-- **The bond of `T^{(n)}` which the data `M^j(Q^{s*}_n V)` read** (Core,
`lem:chain-transport`(iii)): if the ends of a bond of `T^{(j)}` in a union `Z` of cells of
`T^{(n)}`, `j ≤ n`, lie in different cells, the bond of `T^{(n)}` between these cells lies in `Z`.
-/
theorem mem_bondsWithin_of_cubeOf_ne {Z : Finset (Site S.size)} (hZ : (S.cells n hn).IsUnion Z)
    {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ S.bondsWithin j (hj.trans hn) Z)
    (h : (S.cells n hn).cubeOf ((S.cells j (hj.trans hn)).centre b.2) ≠
      (S.cells n hn).cubeOf ((S.cells j (hj.trans hn)).centre (b.2 + unit _ b.1))) :
    (b.1, (S.cells n hn).cubeOf ((S.cells j (hj.trans hn)).centre b.2)) ∈
      S.bondsWithin n hn Z := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  refine Scales.mem_bondsWithin.2 ⟨(hZ.mem_iff_centre _).1 h₁, ?_⟩
  have e := ((S.cellsOn hj hn).cubeOf_add_unit b.2 b.1).resolve_left fun h' ↦ h <| by
    exact ((Scales.cubeOf_cellsOn_eq_cubeOf_centre hj hn _).symm.trans h'.symm).trans
      (Scales.cubeOf_cellsOn_eq_cubeOf_centre hj hn _)
  rw [Scales.cubeOf_cellsOn_eq_cubeOf_centre hj hn,
      Scales.cubeOf_cellsOn_eq_cubeOf_centre hj hn] at e
  exact (congrArg (fun z ↦ (S.cells n hn).centre z ∈ Z) e).mp ((hZ.mem_iff_centre _).1 h₂)

/-- **The data `M^j(Q^{s*}_n V)` on the bonds in a union `Z` of cells of `T^{(n)}` are holomorphic
in `V` on the bonds of `T^{(n)}` in `Z`** (Core, `def:cube-minimiser`(i)). -/
theorem analyticAt_complexStraightData_of_mem_bondsWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Z : Finset (Site S.size)} (hZ : (S.cells n hn).IsUnion Z)
    {V : E → Config N (S.cellNum n)} {e₀ : E}
    (hV : ∀ b ∈ S.bondsWithin n hn Z, AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀) {j : ℕ}
    (hj : j ≤ n) {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ S.bondsWithin j (hj.trans hn) Z) :
    AnalyticAt ℂ (fun e ↦ (S.complexStraightData n hn (V e) j b.1 b.2 : Mat)) e₀ := by
  simp only [complexStraightData_apply hn hj]
  split_ifs with h
  · exact analyticAt_const
  · exact hV (b.1, _) (mem_bondsWithin_of_cubeOf_ne hn hZ hj hb h)

/-- **The data `M^j(Q^{s*}_n V)` are holomorphic in `V`** on the scales `j ≤ n`. -/
theorem analyticAt_complexStraightData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → Config N (S.cellNum n)} {e₀ : E}
    (hV : ∀ μ z, AnalyticAt ℂ (fun e ↦ (V e μ z : Mat)) e₀) {j : ℕ} (hj : j ≤ n) (μ : Fin 4)
    (y : Site (S.cellNum j)) :
    AnalyticAt ℂ (fun e ↦ (S.complexStraightData n hn (V e) j μ y : Mat)) e₀ :=
  analyticAt_complexStraightData_of_mem_bondsWithin hn CubeGrid.isUnion_univ (fun _ _ ↦ hV _ _) hj
    (b := (μ, y)) (mem_bondsWithin.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

end Scales

/-- **The data of a cube as complex data**: for a gauge field `V` of `T^{(n)}` the data
`M^j(Q^{s*}_n V)`, `j ≤ n`, are the data `cubeData` of the Core (`def:cube-minimiser`(ii)). -/
theorem toComplex_cubeData_apply [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (C : CubeSystem) {n : ℕ} (hn : n ≤ C.k) (V : GField G (C.cellNum n)) {j : ℕ} (hj : j ≤ n) :
    (cubeData C hr n hn V).toComplex j = C.complexStraightData n hn V.toConfig j := by
  rw [Scales.complexStraightData_of_le hn hj, Data.toComplex, cubeData_eq_gridExt C hr hn V hj]
  exact Config.toConfig_gridExt (C.cellsOn hj hn) V

end CoreLean.WilsonLoop
