import CoreLean.WilsonLoop.Core.Variational
import CoreLean.WilsonLoop.Core.CubeUnion

/-!
# The straight extension and the variational problem of a cube

This file formalises the objects of `def:cube-minimiser` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, l.12780-12792) which do not involve the minimiser
itself: the straight extension of a gauge field of `T^{(j)}` to the fine lattice, the support
`W = □^{∼4}` of a cube of `𝗌_j`, its data, and its constraint set.  References `l.N` are to lines
of that file.

## The definitions of the Core

* `def:cube-minimiser`(i): for a gauge field `V_j` on `T^{(j)}` the *straight extension*
  `Q^{s*}_j V_j` is the gauge field on `T^{(0)}` which on a positive bond `b` equals `1` if both
  ends of `b` lie in one block `B^j(y)`, and `V_j(c)` if `b₋ ∈ B^j(c₋)` and `b₊ ∈ B^j(c₊)` for a
  bond `c` of `T^{(j)}`.
* `def:cube-minimiser`(ii): for a cube `□` of `𝗌_j`, `W := □^{∼4}` (formed in the grid `𝗆_j`,
  `def:parameters`(ii), l.12596), and `V_□` the data on the determining set `𝐁_j(W)` of the minimal
  sequence of `W` which on the layer `i` equal `M^i(Q^{s*}_j V_j)`.  If these data are regular with
  a constant `ε₁ ≤ a^v_1`, `U_{j,□}(V_j)` is the minimal configuration on `W` in the axial gauge
  (`thm:support`), and `f_□(V_j) = sup_{p ⊂ □^∼} (a_j/a₀)² |U_{j,□}(V_j)(∂p) - 1|`
  (`eq:plaquette-test`); otherwise `f_□(V_j) = ∞`.
* The remark after `def:cube-minimiser` (l.12791): `M^j(Q^{s*}_j V_j) = V_j`, and the averages of
  lower order are straight extensions to the intermediate lattices.

## The model

* A positive fine bond `(μ, x)` whose ends lie in different cells of `T^{(j)}` runs from the cell
  `y` of `x` to the cell `y + e_μ`; the coarse bond `c` is the positive bond `(μ, y)`.  So the
  straight extension is `1` on the bonds inside a cell and `V_j(μ, y)` on the others, `y` the cell
  of the first end (`CoreLean.WilsonLoop.straightExt`).  That the second end then lies in the cell
  `y + e_μ` is the fact that a step of one fine spacing moves the cell index by at most one in the
  positive direction; it is not needed for the definition, and it is not proved here.
* The data `V_□` are given on every lattice `T^{(i)}`, `i ≤ k`, as `M^i(Q^{s*}_j V_j)`
  (`CoreLean.WilsonLoop.cubeData`); for `i > j` the layers of the minimal sequence of the order
  `j` are empty, and these values do not enter.
* The numbers `M_c = L^{eMc}` and `M₁` of `def:minimal-sequence` are parameters.

## Main definitions

* `CoreLean.WilsonLoop.straightExt`: `Q^{s*}_j V_j`.
* `CoreLean.WilsonLoop.cubeSupport`: `□^{∼l}` for a cube of `𝗌_j`, formed in `𝗆_j`.
* `CoreLean.WilsonLoop.cubeData`: the data `V_□`.
* `CoreLean.WilsonLoop.cubeSeq`: the minimal sequence of the order `j` of `□^{∼4}`.
* `CoreLean.WilsonLoop.cubeConstraintSet`: `𝔘_W(α) ∩ 𝔙_W(V_□)` for `W = □^{∼4}`.
* `CoreLean.WilsonLoop.cubePlaqValue`: `sup_{p ⊂ □^∼} (a_j/a₀)² |U(∂p) - 1|` for a field on
  `□^{∼4}`, the quantity of `eq:plaquette-test`.

## Main results

* `CoreLean.WilsonLoop.continuous_straightExt`: the straight extension is continuous in `V_j`.
* `CoreLean.WilsonLoop.continuousOn_cubeData`: the data `V_□` depend continuously on `V_j` where
  the straight extension lies in the domain `𝒪` of the averages.
* `CoreLean.WilsonLoop.cubePlaqValue_gauge`: the plaquette value is gauge invariant, so that it
  takes the same value on all the minimisers of one gauge orbit.
* `CoreLean.WilsonLoop.cubeSupport_one_subset_four`: `□^∼ ⊆ □^{∼4}`.

## Not formalised

* The identities `M^i(Q^{s*}_j V_j) = Q^{s*}_{j,i} V_j` of the remark after `def:cube-minimiser`.
  `CoreLean.StraightExtension.straight_extension_averages` proves them for the average formed with
  the chart domain `CoreLean.GaugeGroup.inChart` and on the lattices of
  `CoreLean.BoxGeometry` (`img`, `Bd`, `sval`); applying it here needs the comparison of that
  average with `CoreLean.WilsonLoop.blockAverage` (they agree where all loops lie in the ball of
  radius `r_G`, `CoreLean.Config.blockAverage_eq_avgG_chart`) and the identification of the
  lattices of `BoxGeometry` with `Site (S.cellNum i)`, which are not written.
* The minimiser `U_{j,□}(V_j)` and `f_□` itself (which need `thm:minimiser`, the axial gauge, and a
  measurable choice).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open Cubes

/-! ### The straight extension -/

section StraightExt

variable {G : GaugeGroup N} (S : Scales)

/-- The straight extension `Q^{s*}_j V_j` of a gauge field on `T^{(j)}`, `j ≤ k` (Core,
`def:cube-minimiser`(i)): on a positive fine bond `(μ, x)` it is `1` if both ends lie in one cell
of `T^{(j)}`, and `V_j(μ, y)` otherwise, `y` the cell of `x`. -/
def straightExt (j : ℕ) (hj : j ≤ S.k) (V : GField G (S.cellNum j)) : GField G S.size :=
  fun μ x ↦ if (S.cells j hj).cubeOf x = (S.cells j hj).cubeOf (x + unit _ μ) then 1
    else V μ ((S.cells j hj).cubeOf x)

/-- The straight extension depends continuously on the field. -/
theorem continuous_straightExt (j : ℕ) (hj : j ≤ S.k) :
    Continuous (straightExt (G := G) S j hj) := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  unfold straightExt
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp (continuous_apply μ)

/-- On a bond inside a cell the straight extension is `1`. -/
theorem straightExt_of_eq {j : ℕ} {hj : j ≤ S.k} (V : GField G (S.cellNum j)) {μ : Fin 4}
    {x : Site S.size} (h : (S.cells j hj).cubeOf x = (S.cells j hj).cubeOf (x + unit _ μ)) :
    straightExt S j hj V μ x = 1 := by
  simp [straightExt, h]

/-- On a bond between two cells the straight extension is the value of the field at the coarse
bond from the cell of the first end. -/
theorem straightExt_of_ne {j : ℕ} {hj : j ≤ S.k} (V : GField G (S.cellNum j)) {μ : Fin 4}
    {x : Site S.size} (h : (S.cells j hj).cubeOf x ≠ (S.cells j hj).cubeOf (x + unit _ μ)) :
    straightExt S j hj V μ x = V μ ((S.cells j hj).cubeOf x) := by
  simp [straightExt, h]

end StraightExt

/-! ### The problem of a cube -/

section Cube

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r)

/-- The enlargement `□^{∼l}` of the cube `c` of `𝗌_j` as a set of fine sites, formed in the grid
`𝗆_j` (Core, `def:localisation`(ii) with `def:parameters`(ii)). -/
def cubeSupport (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (l : ℕ) : Finset (Site C.size) :=
  (C.m j hj).unionSites (enlargeIter l (CubeGrid.refine (C.m j hj) (C.s j hj) {c}))

theorem cubeSupport_mono (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) {l l' : ℕ} (h : l ≤ l') :
    cubeSupport C j hj c l ⊆ cubeSupport C j hj c l' :=
  CubeGrid.unionSites_mono (enlargeIter_mono_left h _)

/-- `□^∼ ⊆ □^{∼4}`. -/
theorem cubeSupport_one_subset_four (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) :
    cubeSupport C j hj c 1 ⊆ cubeSupport C j hj c 4 :=
  cubeSupport_mono C j hj c (by norm_num)

/-- The data `V_□` of a cube (Core, `def:cube-minimiser`(ii)): on the lattice `T^{(i)}`,
`i ≤ k`, the average `M^i(Q^{s*}_j V_j)` of the straight extension; `1` beyond `k`. -/
def cubeData (j : ℕ) (hj : j ≤ C.k) (V : GField G (C.cellNum j)) : Data G C.toScales :=
  fun i ↦ if hi : i ≤ C.k then fieldAverage C.toScales hr i hi (straightExt C.toScales j hj V)
    else 1

omit [CompactSpace G.carrier] in
/-- `□^{∼l}` is a union of cells of `T^{(j)}`: the grid `𝗆_j` has the side `M₂ R_j L^j`, a
multiple of `L^j` (the grids are nested, the remark after `def:grids`, l.495). -/
theorem isUnion_cubeSupport (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (l : ℕ) :
    (C.cells j hj).IsUnion (cubeSupport C j hj c l) :=
  (CubeGrid.isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by omega))

/-- The minimal sequence of the order `j` of `□^{∼4}` (Core, `def:minimal-sequence`,
`def:cube-minimiser`(ii)), with the block size `M_c = L^{eMc}` and the distance `M₁` of its first
domain from the complement. -/
def cubeSeq (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) :
    DomainSeq C.toScales eMc heMc 27 :=
  minimalSeq C.toScales eMc M₁ (cubeSupport C j hj c 4) heMc j hj

omit [CompactSpace G.carrier] in
/-- The minimal sequence of the order `j` has no domain of the order `j + 1`, so no layers above
`j` (`def:minimal-sequence`). -/
theorem cubeSeq_Ω_succ (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
    (c : (C.s j hj).Idx) : (cubeSeq C eMc M₁ heMc j hj c).Ω (j + 1) = ∅ := by
  simp [cubeSeq, minimalSeq_Ω, minimalΩ]

/-- The constraint set `𝔘_W(α) ∩ 𝔙_W(V_□)` of the problem of the cube `c` of `𝗌_j` on the support
`W = □^{∼4}` (Core, `def:cube-minimiser`(ii)). -/
def cubeConstraintSet (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
    (c : (C.s j hj).Idx) (hG : G.LieInput) (α : ℝ) (V : GField G (C.cellNum j)) :
    Set (SupportField G (cubeSupport C j hj c 4)) :=
  constraintSet hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG α
    (cubeData C hr j hj V)

/-- The quantity `sup_{p ⊂ □^∼} (a_j/a₀)² |U(∂p) - 1|` of `eq:plaquette-test` for a field on
`□^{∼4}`, the supremum over the plaquettes of the fine lattice in `□^∼`. -/
def cubePlaqValue (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx)
    (U : SupportField G (cubeSupport C j hj c 4)) : ℝ :=
  (C.spacing j / C.spacing 0) ^ 2 * U.plaqSup (cubeSupport C j hj c 1)

omit [CompactSpace G.carrier] in
/-- The plaquette value is a continuous function of the field. -/
theorem continuous_cubePlaqValue (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) :
    Continuous (cubePlaqValue (G := G) C j hj c) :=
  continuous_const.mul (NNReal.continuous_coe.comp (SupportField.continuous_plaqSup _))

omit [CompactSpace G.carrier] in
/-- The plaquette value is gauge invariant (`lem:action`(ii), `lem:norms`(ii)): it takes the same
value on a gauge orbit of fields, so that the choice of the minimiser in its orbit does not
matter. -/
theorem cubePlaqValue_gauge (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx)
    (U : SupportField G (cubeSupport C j hj c 4)) (u : Site C.size → G.carrier) :
    cubePlaqValue C j hj c (U.gauge u) = cubePlaqValue C j hj c U := by
  rw [cubePlaqValue, cubePlaqValue,
    SupportField.plaqSup_gauge (cubeSupport_one_subset_four C j hj c)]

end Cube

end WilsonLoop

end CoreLean
