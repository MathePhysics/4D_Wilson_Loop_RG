module

public import CoreLean.WilsonLoop.Core.MinimiserExistence
public import CoreLean.WilsonLoop.Core.CubeUnion

@[expose] public section

/-!
# The straight extension and the variational problem of a cube

This file formalises the objects of `def:cube-minimiser` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) which do not involve the minimiser
itself: the straight extension of a gauge field of `T^{(j)}` to the fine lattice, the support
`W = □^{∼4}` of a cube of `𝗌_j`, its data, and its constraint set.

## The definitions of the Core

* `def:cube-minimiser`(i): for a gauge field `V_j` on `T^{(j)}` the *straight extension*
  `Q^{s*}_j V_j` is the gauge field on `T^{(0)}` which on a positive bond `b` equals `1` if both
  ends of `b` lie in one block `B^j(y)`, and `V_j(c)` if `b₋ ∈ B^j(c₋)` and `b₊ ∈ B^j(c₊)` for a
  bond `c` of `T^{(j)}`.
* `def:cube-minimiser`(ii): for a cube `□` of `𝗌_j`, `W := □^{∼4}` (formed in the grid `𝗆_j`,
  `def:parameters`(ii)), and `V_□` the data on the determining set `𝐁_j(W)` of the minimal
  sequence of `W` which on the layer `i` equal `M^i(Q^{s*}_j V_j)`.  If these data are regular with
  a constant `ε₁ ≤ a^v_1`, `U_{j,□}(V_j)` is the minimal configuration on `W` in the axial gauge
  (`thm:support`), and `f_□(V_j) = sup_{p ⊂ □^∼} (a_j/a₀)² |U_{j,□}(V_j)(∂p) - 1|`
  (`eq:plaquette-test`); otherwise `f_□(V_j) = ∞`.
* The remark after `def:cube-minimiser`: `M^j(Q^{s*}_j V_j) = V_j`, and the averages of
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
* `CoreLean.WilsonLoop.CubeSystem.plaqValue`, `CubeSystem.plaqTestValue`:
  `(a_n/a₀)² sup_{p ⊂ T} |U(∂p) - 1|` for a field on a support, in `ℝ` and in `[0, ∞]`.
* `CoreLean.WilsonLoop.cubePlaqValue`: `sup_{p ⊂ □^∼} (a_j/a₀)² |U(∂p) - 1|` for a field on
  `□^{∼4}`, the quantity of `eq:plaquette-test`.

## Main results

* `CoreLean.WilsonLoop.continuous_straightExt`: the straight extension is continuous in `V_j`.
* `CoreLean.WilsonLoop.isUnion_cubeSupport`, `CoreLean.WilsonLoop.cubeSeq_Ω_succ`: `□^{∼l}` is a
  union of cells of `T^{(j)}`, and the minimal sequence of order `j` has no layers above `j`; so
  the constraints of the problem read only the averages of the orders `i ≤ j` at bonds with both
  ends in `□^{∼4}` (`CoreLean.WilsonLoop.fineAvgDomainOn`).
* `CoreLean.WilsonLoop.CubeSystem.plaqValue_gauge`, `cubePlaqValue_gauge`: the plaquette value is
  gauge invariant, so that it takes the same value on all the minimisers of one gauge orbit.
* `CoreLean.WilsonLoop.cubeSupport_one_subset_four`: `□^∼ ⊆ □^{∼4}`.

## Elsewhere and not formalised

* The identities `M^i(Q^{s*}_j V_j) = Q^{s*}_{j,i} V_j` of the remark after `def:cube-minimiser`
  are proved in `CoreLean.WilsonLoop.StraightAverages` (`fieldAverage_straightExt`).
* The minimiser `U_{j,□}(V_j)` and `f_□` itself (which need `thm:minimiser`, the axial gauge, and a
  measurable choice).
-/

open Finset

open scoped ENNReal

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

/-! ### The plaquettes of a field on a support -/

namespace CubeSystem

variable {G : GaugeGroup N} (C : CubeSystem) (n : ℕ) {Z : Finset (Site C.size)}
  (T : Finset (Site C.size))

/-- **The plaquettes of a field in a set, at the scale `n`**: the quantity
`(a_n/a₀)² sup_{p ⊂ T} |U(∂p) - 1|` for a field `U` on a set `Z` of fine sites, the supremum over
the plaquettes of `T^{(0)}` with their corners in `T` (Core, `eq:plaquette-test`,
`def:box-background`(i)). -/
def plaqValue (U : SupportField G Z) : ℝ :=
  (C.spacing n / C.spacing 0) ^ 2 * U.plaqSup T

/-- `plaqValue` in `[0, ∞]`, the form in which the tests take it (Core, `eq:plaquette-test`,
`def:box-background`(i)). -/
def plaqTestValue (U : SupportField G Z) : ℝ≥0∞ :=
  ENNReal.ofReal (C.plaqValue n T U)

/-- The plaquette value is a continuous function of the field. -/
theorem continuous_plaqValue : Continuous (C.plaqValue (G := G) (Z := Z) n T) :=
  continuous_const.mul (NNReal.continuous_coe.comp (SupportField.continuous_plaqSup _))

theorem continuous_plaqTestValue : Continuous (C.plaqTestValue (G := G) (Z := Z) n T) :=
  ENNReal.continuous_ofReal.comp (C.continuous_plaqValue n T)

variable {T}

/-- The plaquette value in a subset of the support is gauge invariant (`lem:action`(ii),
`lem:norms`(ii)). -/
theorem plaqValue_gauge (hT : T ⊆ Z) (U : SupportField G Z) (u : Site C.size → G.carrier) :
    C.plaqValue n T (U.gauge u) = C.plaqValue n T U := by
  rw [plaqValue, plaqValue, SupportField.plaqSup_gauge hT]

theorem plaqTestValue_gauge (hT : T ⊆ Z) (U : SupportField G Z) (u : Site C.size → G.carrier) :
    C.plaqTestValue n T (U.gauge u) = C.plaqTestValue n T U := by
  rw [plaqTestValue, plaqTestValue, C.plaqValue_gauge n hT]

end CubeSystem

/-! ### The cube -/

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

omit [CompactSpace G.carrier] in
/-- **`□^{∼l}` lies in the cubes of `𝗋_j` touching the cube of `𝗋_j` which contains `□`**, for
`L + l ≤ L²`: its points lie within `(L M₂ R_j a_j - 1)/2 + l M₂ R_j a_j` of the centre of `□`,
and `(L + l) M₂ ≤ L² M₂ ≤ M` (Core, the proof of `lem:region-cascade`(ii), with `l = 2`). -/
theorem cubeSupport_subset_unionSites_enlarge (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx)
    {l : ℕ} (hl : C.L + l ≤ C.L ^ 2) :
    cubeSupport C j hj c l ⊆
      (C.r j hj).unionSites (enlarge {CubeGrid.parent (C.s j hj) (C.r j hj) c}) := by
  intro y hy
  rw [cubeSupport, CubeGrid.unionSites_enlargeIter_refine (C.m_side_dvd_s hj), singleton_biUnion,
    mem_siteBox] at hy
  have hc := mem_siteBox.1 (CubeGrid.centre_mem_sites_parent (C.s_side_dvd_r hj) c)
  have hside : (C.s j hj).side + l * (C.m j hj).side ≤ (C.r j hj).side := by
    have hM : C.L ^ 2 * C.M₂ ≤ C.M := by
      rw [CubeSystem.M, CubeSystem.M₂, ← pow_add]
      exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    rw [C.s_side, C.m_side, C.r_side]
    calc C.L * C.M₂ * C.R j * C.L ^ j + l * (C.M₂ * C.R j * C.L ^ j)
        = (C.L + l) * C.M₂ * (C.R j * C.L ^ j) := by ring
      _ ≤ C.M * (C.R j * C.L ^ j) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hl).trans hM)
      _ = C.M * C.R j * C.L ^ j := by ring
  rw [CubeGrid.mem_unionSites, mem_enlarge]
  refine ⟨_, mem_singleton_self _, Near.symm (CubeGrid.near_cubeOf_iff_dinf_centre_le.2 ?_)⟩
  refine (Blocks.dinf_triangle _ ((C.s j hj).centre c) _).trans ?_
  have : ((C.s j hj).side - 1) / 2 ≤ (C.s j hj).side := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  omega

/-- The data `V_□` of a cube (Core, `def:cube-minimiser`(ii)): on the lattice `T^{(i)}`,
`i ≤ k`, the average `M^i(Q^{s*}_j V_j)` of the straight extension; `1` beyond `k`. -/
def cubeData (j : ℕ) (hj : j ≤ C.k) (V : GField G (C.cellNum j)) : Data G C.toScales :=
  fun i ↦ if hi : i ≤ C.k then fieldAverage C.toScales hr i hi (straightExt C.toScales j hj V)
    else 1

/-- The data of a cube are the averages of all orders of the straight extension. -/
theorem cubeData_eq_averages (j : ℕ) (hj : j ≤ C.k) (V : GField G (C.cellNum j)) :
    cubeData C hr j hj V = Data.averages hr (straightExt C.toScales j hj V) :=
  rfl

omit [CompactSpace G.carrier] in
/-- `□^{∼l}` is a union of cells of `T^{(j)}`: the grid `𝗆_j` has the side `M₂ R_j L^j`, a
multiple of `L^j` (the grids are nested, the remark after `def:grids`). -/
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
`□^{∼4}`, the supremum over the plaquettes of the fine lattice in `□^∼` (`CubeSystem.plaqValue`
on `□^∼`). -/
def cubePlaqValue (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx)
    (U : SupportField G (cubeSupport C j hj c 4)) : ℝ :=
  C.plaqValue j (cubeSupport C j hj c 1) U

omit [CompactSpace G.carrier] in
/-- The plaquette value is a continuous function of the field. -/
theorem continuous_cubePlaqValue (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) :
    Continuous (cubePlaqValue (G := G) C j hj c) :=
  C.continuous_plaqValue j _

omit [CompactSpace G.carrier] in
/-- The plaquette value is gauge invariant (`lem:action`(ii), `lem:norms`(ii)): it takes the same
value on a gauge orbit of fields, so that the choice of the minimiser in its orbit does not
matter. -/
theorem cubePlaqValue_gauge (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx)
    (U : SupportField G (cubeSupport C j hj c 4)) (u : Site C.size → G.carrier) :
    cubePlaqValue C j hj c (U.gauge u) = cubePlaqValue C j hj c U :=
  C.plaqValue_gauge j (cubeSupport_one_subset_four C j hj c) U u

end Cube

end WilsonLoop

end CoreLean
