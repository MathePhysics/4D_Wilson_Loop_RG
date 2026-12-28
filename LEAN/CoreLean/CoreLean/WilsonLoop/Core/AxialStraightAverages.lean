module

public import CoreLean.AxialStraight
public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.RegularAveragesUniform
public import CoreLean.WilsonLoop.Core.StraightPlaquettes

/-!
# The averages inside two blocks of a field in the axial gauge — `cor:axial-straight`

Core `cor:axial-straight` (`Continuum Limit Drafts/BALABAN_CORE.tex`): let `c'` be a bond of
`T^{(j)}` and `U` a gauge field whose plaquettes with corners in the two blocks `B^j(c')` are at
most `α (a₀/a_j)²`, `α ≤ c_s`, and which is in the axial gauge there: the transports
`M^n(U)_𝔱(x_{n+1}, x_n)` along the chains of the two blocks are `1` for `n < j`.  Then, for
`i ≤ j` and every bond `c` of `T^{(i)}` in the two blocks, `‖M^i(U)(c) - s(c)‖ ≤ C_s α`, where
`s(c) = 1` if both ends of `c` lie in one of the two blocks and `s(c) = M^j(U)(c')` if they lie in
the two: `s = M^i(Q^{s*}_j M^j(U))`, the average of the straight extension
(`lem:chain-transport`(iii), `fieldAverage_straightExt`).

The proof is the Core's induction downwards on `i`, from `lem:axial-smallness` applied on
`T^{(i)}` with the reference field which is trivial inside the blocks of order one and equals
`M^{i+1}(U)` on the bonds between them: a bond of `T^{(i)}` with both ends in one block `B¹(ỹ)`
has `‖M^i(U)(b) - 1‖ ≤ C_ax α₀`, and a bond from `B¹(ỹ)` to `B¹(ỹ + e_ρ)` has
`‖M^i(U)(b) - M^{i+1}(U)(ρ, ỹ)‖ ≤ C_ax α₀`, with `α₀ = 2 α L^{-2(j-i-1)}` by
`prop:regular-averages`(ii).  The sum of the errors is upstream's `AxialStraight.sigma`, at most
`4 C_ax α`.

## Main statements

* `CoreLean.WilsonLoop.fieldAverage_straightExt_apply`: the value `s(c)` of the averages of a
  straight extension at a bond, in terms of the blocks of its ends;
  `CoreLean.WilsonLoop.fieldAverage_straightExt_eq_one_of_parent_eq`,
  `CoreLean.WilsonLoop.fieldAverage_succ_straightExt_eq_of_parent_eq`: its values at a bond of
  `T^{(i)}` inside a block of order one, and at a bond between two such blocks (the value at the
  bond of `T^{(i+1)}` between their centres).
* `CoreLean.WilsonLoop.TransportRule.chainStep_centre_self`: the step of the order `i` of the
  chain of a point of `T^{(i)}` is the transport of `M^i(F)` to it.
* `CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_pow_of_le`: `prop:regular-averages`(ii)
  between the orders `i ≤ j`, the plaquettes of `M^i(U)` are at most `2 α L^{-2(j-i)}`.
* `CoreLean.WilsonLoop.exists_norm_sub_one_le_of_transport_eq_one`,
  `CoreLean.WilsonLoop.exists_norm_sub_stepAverage_le_of_transport_eq_one`:
  **`lem:axial-smallness`** for the rules `ax` and `m`, uniformly in `L`, at the bonds in one
  block with the reference field `1` (from `exists_norm_mul_inv_sub_one_le_of_transport_eq` of
  `Core/AxialSmallnessOp.lean`), and at the bonds between two blocks with the reference field of
  `cor:axial-straight` (from `exists_norm_val_sub_transport_mul_stepAverage_le` of
  `Core/AxialSmallnessBetweenOp.lean`, the transports being trivial).
* `CoreLean.WilsonLoop.exists_norm_fieldAverage_sub_straightExt_le`: **`cor:axial-straight`** for
  the rules `ax` and `m`, on a union of blocks;
  `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_straightExt_le`: the same in the
  deviation `bondDeviation` of the tests.

## Implementation notes

* **The rules.**  The Core states the lemma and the corollary for `𝔱 ∈ {ax, m}`
  (`def:transports`).  They are stated here for the rules `TransportRule.ofRetained S hr hG t`,
  that is, `TransportRule.ax` and `TransportRule.mean`, with a quantifier over upstream's names
  `t : RetainedGauge.TransportRule` of the two; a general `TransportRule` carries the covariance
  and the locality only.  The induction uses the rule through the two forms of
  `lem:axial-smallness` and `TransportRule.chainStep_centre_self` only.
* **A union of blocks.**  The Core's corollary is for the two blocks `B^j(c')` of a bond `c'` of
  `T^{(j)}`.  Its proof bounds each bond of `T^{(i)}` through the blocks of its two ends, so the
  statement holds, and is proved here, for every union `R` of blocks of points of `T^{(j)}`; the
  Core's is the case `R = S.bondCells hj c'`.  One block is a case, with no neighbour.
* **One block.**  The Core applies `lem:axial-smallness` at a bond `c̃` of `T^{(i+1)}` whose two
  blocks contain the ends of `b`, and picks a neighbouring point when both ends lie in one block.
  The proof of the lemma for such a bond reads the fields in that block only, and it is stated
  for one block here, so that no neighbour is chosen.
* **The blocks of order one** of `T^{(i)}` are given by the points of `T^{(i+1)}` of the points of
  `T^{(i)}` (`CubeGrid.parent` of the grids of the cells), as for the transports
  (`Scales.EqOnBlock`, `TransportRule.transport_congr`).
* **The induction.**  Upstream's `AxialStraight.axial_straight` is this induction for abstract
  families of bonds with a map from the bonds of each order to those of the next; a bond in one
  block has no bond of the next order, so the induction is run here on the bonds of the lattices,
  with upstream's sums `AxialStraight.sigma` and their bound `AxialStraight.sigma_le`.
* **Upstream** proves the corollary for its holomorphic averages `Mpow` of a configuration of
  the fine lattice, in the coordinates of the two blocks
  (`CoreLean.RetainedAxialStraight.retained_axial_straight_all_bonds`).  Reading it for
  `fieldAverage` needs the dictionary of these coordinates at all the orders `i ≤ j`; the
  induction needs it for one step.
* **The constants** `C_s`, `c_s` depend on `G` and `r_G` only, while the Core lets them depend
  on `L`; the Core's values `C_s = max {1, 4 C_ax}` and `c_s = min {c₂, c_ax / 2}` are in the
  proof and not in the statement, with `C_ax = 59 √N` in the statements of
  `lem:axial-smallness`.  The numbers `c_ax` of the two forms of the lemma depend on `G` and `r_G`
  only, and the Core's `c₂ = min {α_M, c_*/2, 1/(4C₀)}` of `prop:regular-averages`, which depends
  on `L` through `α_M = r_G/(8√N L²)`, is replaced by the larger `regAvgUniformConst G r`, at
  which (ii) holds as well (`Core/RegularAveragesUniform.lean`).
* **The place of the lemmas.**  The general lemmas of this file are here to spare the dependents
  of their homes a rebuild: `AxialStraight.sigma_nonneg` belongs in upstream's
  `CoreLean/AxialStraight.lean` (it is a step of the proof of `AxialStraight.axial_straight`
  there); `Scales.cubeOf_centre_parent` next to `Scales.cubeOf_centre_cubeOf` and
  `TransportRule.chainStep_centre_self` next to `TransportRule.chainStep_of_lt`
  (`Core/AxialGauge.lean`); `plaqDev_fieldAverage_le_two_mul_pow_of_le` next to
  `plaqDev_fieldAverage_le_two_mul_of_le_uniform` (`Core/RegularAveragesUniform.lean`); and the
  lemmas `fieldAverage_straightExt_*`, `fieldAverage_succ_straightExt_*` next to
  `fieldAverage_straightExt` (`Core/StraightAverages.lean`, with `Scales.cubeOf_cellsOn_eq_cubeOf_centre` of
  `Core/StraightPlaquettes.lean`).

## References

* Core `cor:axial-straight`, `lem:axial-smallness`, `prop:regular-averages`(ii),
  `lem:chain-transport`(iii), `def:axial-gauge`, `def:transports`, `lem:norms`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- The sums `σ` of `cor:axial-straight` are nonnegative. -/
theorem AxialStraight.sigma_nonneg {C L : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    0 ≤ AxialStraight.sigma C L k := by
  induction k with
  | zero => simp [AxialStraight.sigma]
  | succ k ih => rw [AxialStraight.sigma]; positivity

namespace WilsonLoop

open CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The cell of scale `n` of the centre of the point of `T^{(m+1)}` of a point `z` of `T^{(m)}` is
the cell of scale `n ≥ m + 1` of `z`: the blocks are nested (`CubeGrid.cubeOf_centre_parent` for
the grids of the cells). -/
theorem Scales.cubeOf_centre_parent (S : Scales) {m n : ℕ} (hm : m + 1 ≤ S.k) (hn : n ≤ S.k)
    (h : m + 1 ≤ n) (z : Site (S.cellNum m)) :
    (S.cells n hn).cubeOf ((S.cells (m + 1) hm).centre
        (parent (S.cells m (by omega)) (S.cells (m + 1) hm) z)) =
      (S.cells n hn).cubeOf ((S.cells m (by omega)).centre z) :=
  CubeGrid.cubeOf_centre_parent (S.cells_side_dvd_cells _ _ m.le_succ)
    (S.cells_side_dvd_cells _ _ h) z

omit [NeZero N] in
/-- **The step of the order `i` of the chain of a point of `T^{(i)}` is the transport of the
average `M^i(F)` to the point** (Core, `def:axial-gauge`): `M^i(F)_𝔱(x_{i+1}, x_i)` for
`x_i = z`, the point being read as a fine site. -/
theorem TransportRule.chainStep_centre_self {S : Scales} (𝔱 : TransportRule G S)
    (hr : G.IsLogRadius r) (F : GField G S.size) {i : ℕ} (hi : i + 1 ≤ S.k)
    (z : Site (S.cellNum i)) :
    𝔱.chainStep hr F i ((S.cells i (by omega)).centre z) =
      𝔱.transport i hi (fieldAverage S hr i (by omega) F) z :=
  (𝔱.chainStep_of_lt hr hi _).trans (congrArg (𝔱.transport i hi (fieldAverage S hr i (by omega) F))
    (CubeGrid.cubeOf_centre (g := S.cells i (by omega)) z))

/-- **`prop:regular-averages`(ii) between the orders `i ≤ j`** (Core, the proof of
`cor:axial-straight`: "the plaquettes of `U` with corners in `B^j(c')` are at most
`α (a_i/a_j)² (a₀/a_i)²`, so that those of `M^i(U)` are at most `2 α (a_i/a_j)²`"): let `R` be a
union of cells of `T^{(j)}` and `i ≤ j`.  If the plaquettes of a fine field `U` with corners in
`R` are at most `α (a₀/a_j)²`, `0 ≤ α ≤ c`, then the plaquettes of `M^i(U)` whose corners are
centres in `R` are at most `2 α L^{-2(j-i)}` (`plaqDev_fieldAverage_le_two_mul_of_le_uniform`
with `α L^{-2(j-i)}`).  The number `c = regAvgUniformConst G r` depends on `G` and `r_G` only,
and is at least the Core's `c₂` (`regAvgSmallConst_le_regAvgUniformConst`). -/
theorem plaqDev_fieldAverage_le_two_mul_pow_of_le {S : Scales} (hr : G.IsLogRadius r)
    {R : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k) (hR : (S.cells j hj).IsUnion R) {i : ℕ}
    (hij : i ≤ j) {U : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgUniformConst G r)
    (hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2)
    (p : Site (S.cellNum i) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites i (hij.trans hj) p ⊆ R) :
    (plaqDev (fieldAverage S hr i (hij.trans hj) U) p : ℝ) ≤
      2 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i) := by
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast S.one_lt_L.le)
  have hq : (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  refine (plaqDev_fieldAverage_le_two_mul_of_le_uniform S hr hj hR hij (V := U)
    (α := α * (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i)) (by positivity)
    ((mul_le_of_le_one_right hα hq).trans hc) (fun x ν ρ hx ↦ ?_) le_rfl p hp).trans_eq
    (mul_assoc _ _ _).symm
  rw [mul_assoc, ← Scales.spacing_zero_div_sq_eq_pow_mul S hij]
  exact hU x ν ρ hx

omit [NeZero N] in
/-- **The averages of a straight extension at a bond** (Core, `lem:chain-transport`(iii)): for
`i ≤ j` and a bond `(ρ, y)` of `T^{(i)}`, `M^i(Q^{s*}_j W)(ρ, y)` is `1` if the two ends lie in
one block of the order `j`, and `W` at the bond of `T^{(j)}` from the block of `y` otherwise
(`fieldAverage_straightExt`, `Scales.cubeOf_cellsOn_eq_cubeOf_centre`). -/
theorem fieldAverage_straightExt_apply {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ S.k) (W : GField G (S.cellNum j)) (ρ : Fin 4)
    (y : Site (S.cellNum i)) :
    fieldAverage S hr i (hij.trans hj) (straightExt S j hj W) ρ y =
      if (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) =
          (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (y + unit _ ρ)) then 1
      else W ρ ((S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y)) := by
  have e : ∀ z : Site (S.cellNum i), (S.cellsOn hij hj).cubeOf z =
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre z) := Scales.cubeOf_cellsOn_eq_cubeOf_centre hij hj
  rw [(fieldAverage_straightExt S hr hij hj W).1]
  by_cases h : (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) =
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (y + unit _ ρ))
  · have h₁ : gridExt (S.cellsOn hij hj) W ρ y = 1 :=
      gridExt_of_eq _ _ ((e y).trans (h.trans (e _).symm))
    refine h₁.trans ?_
    simp only [h, ↓reduceIte]
  · have h₂ : gridExt (S.cellsOn hij hj) W ρ y =
        W ρ ((S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y)) :=
      (gridExt_of_ne _ _ fun h' ↦ h ((e y).symm.trans (h'.trans (e _)))).trans
        (congrArg (W ρ) (e y))
    refine h₂.trans ?_
    simp only [h, ↓reduceIte]

omit [NeZero N] in
/-- **The averages of a straight extension at a bond inside a block of order one are trivial**
(Core, `lem:chain-transport`(iii)): for `i + 1 ≤ j`, if the two ends of a bond `(ρ, y)` of
`T^{(i)}` have the same point of `T^{(i+1)}`, then `M^i(Q^{s*}_j W)(ρ, y) = 1`. -/
theorem fieldAverage_straightExt_eq_one_of_parent_eq {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hi : i + 1 ≤ j) (hj : j ≤ S.k) (W : GField G (S.cellNum j)) {ρ : Fin 4}
    {y : Site (S.cellNum i)}
    (h : parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj))
        (y + unit _ ρ) =
      parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj)) y) :
    fieldAverage S hr i (by omega) (straightExt S j hj W) ρ y = 1 := by
  have e : (S.cells j hj).cubeOf ((S.cells i (by omega)).centre y) =
      (S.cells j hj).cubeOf ((S.cells i (by omega)).centre (y + unit _ ρ)) :=
    (S.cubeOf_centre_parent (hi.trans hj) hj hi y).symm.trans
      ((congrArg (fun c ↦ (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre c))
        h.symm).trans (S.cubeOf_centre_parent (hi.trans hj) hj hi _))
  refine (fieldAverage_straightExt_apply hr (Nat.le_of_succ_le hi) hj W ρ y).trans ?_
  simp only [e, ↓reduceIte]

omit [NeZero N] in
/-- **The averages of a straight extension at a bond between two blocks of order one and at the
bond of `T^{(i+1)}` between their centres agree** (Core, `lem:chain-transport`(iii); the proof of
`cor:axial-straight`: "`s(b) = s(c̃)`, because `b_±` and `c̃_±` lie in the same blocks of the order
`j`"): for `i + 1 ≤ j` and a bond `(ρ, y)` of `T^{(i)}` whose ends have the points `ỹ` and
`ỹ + e_ρ` of `T^{(i+1)}`, `M^{i+1}(Q^{s*}_j W)(ρ, ỹ) = M^i(Q^{s*}_j W)(ρ, y)`. -/
theorem fieldAverage_succ_straightExt_eq_of_parent_eq {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hi : i + 1 ≤ j) (hj : j ≤ S.k) (W : GField G (S.cellNum j)) {ρ : Fin 4}
    {y : Site (S.cellNum i)} {y₁ : Site (S.cellNum (i + 1))}
    (h : parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj)) y = y₁)
    (h' : parent (S.cells i (by omega)) (S.cells (i + 1) (hi.trans hj))
      (y + unit _ ρ) = y₁ + unit (S.cellNum (i + 1)) ρ) :
    fieldAverage S hr (i + 1) (hi.trans hj) (straightExt S j hj W) ρ y₁ =
      fieldAverage S hr i (by omega) (straightExt S j hj W) ρ y := by
  have e₁ : (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre y₁) =
      (S.cells j hj).cubeOf ((S.cells i (by omega)).centre y) :=
    (congrArg (fun c ↦ (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre c))
      h.symm).trans (S.cubeOf_centre_parent (hi.trans hj) hj hi y)
  have e₂ : (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre
        (y₁ + unit (S.cellNum (i + 1)) ρ)) =
      (S.cells j hj).cubeOf ((S.cells i (by omega)).centre (y + unit _ ρ)) :=
    (congrArg (fun c ↦ (S.cells j hj).cubeOf ((S.cells (i + 1) (hi.trans hj)).centre c))
      h'.symm).trans (S.cubeOf_centre_parent (hi.trans hj) hj hi _)
  exact (fieldAverage_straightExt_apply hr hi hj W ρ y₁).trans
    ((if_congr (Iff.of_eq (congrArg₂ (· = ·) e₁ e₂)) rfl (congrArg (W ρ) e₁)).trans
      (fieldAverage_straightExt_apply hr (Nat.le_of_succ_le hi) hj W ρ y).symm)

/-! ### `lem:axial-smallness` with the reference field of the corollary -/

/-- **`lem:axial-smallness` at the bonds in one block, with the trivial reference field** (Core, the
case "Bonds in one block" of the proof, for the rules `ax` and `m`): there is a number `c_ax > 0`,
depending on `G` and `r_G` only, such that for a rule `𝔱` (`TransportRule.ofRetained`) which is
`ax` or `m`, every gauge field `V` of `T^{(i)}`, `i + 1 ≤ k`, every `0 ≤ α₀ ≤ c_ax` and every point
`ỹ` of `T^{(i+1)}`: if the plaquettes of `V` with corners in the block `B¹(ỹ)` are at most `α₀ L⁻²`
and the transports `V_𝔱(ỹ, z)` to the points `z` of the block are `1`, then `‖V(b) - 1‖ ≤ 59 √N α₀`
for every bond `b` of `T^{(i)}` with both ends in the block.

For a bond with both ends in one block, the Core's proof compares `V` with the reference field
through the transports and the plaquettes in that block only: it uses the hypotheses (i) and (ii)
of the lemma on the one block, and neither (iii) nor the neighbouring block.  This is that case
with the reference field `1`, whose plaquettes and transports are trivial, and `59 √N` is the
Core's `C_ax`.

It is `exists_norm_mul_inv_sub_one_le_of_transport_eq`, the same case for two fields `V₀` and `V`,
at `V₀ = 1`. -/
theorem exists_norm_sub_one_le_of_transport_eq_one (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      (V : GField G (S.cellNum i)) ⦃α₀ : ℝ⦄, 0 ≤ α₀ → α₀ ≤ c → ∀ y₁ : Site (S.cellNum (i + 1)),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.blockPts hi y₁ →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z : Site (S.cellNum i),
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        (TransportRule.ofRetained S hr hG t).transport i hi V z = 1) →
      ∀ (ρ : Fin 4) (z : Site (S.cellNum i)),
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) (z + unit _ ρ) = y₁ →
        ‖(((V ρ z : G.carrier) : GLN) : Mat) - 1‖ ≤ 59 * Real.sqrt N * α₀ := by
  obtain ⟨c, hc, H⟩ := exists_norm_mul_inv_sub_one_le_of_transport_eq hr hG
  refine ⟨c, hc, fun S t i hi V α₀ hα₀ hα y₁ hP htr ρ z hz hz' ↦ ?_⟩
  have h := H t hi 1 V hα₀ hα y₁
    (fun z μ ν _ ↦ by rw [plaqDev_one, NNReal.coe_zero]; positivity) hP
    (fun z hz ↦ (htr z hz).trans
      (TransportRule.ofRetained_transportsOne hr hG t i hi z).symm) ρ z hz hz'
  simpa using h

/-- **`lem:axial-smallness` between two blocks, with the reference field of `cor:axial-straight`**
(Core, the case "Bonds between the blocks" of the proof, for the rules `ax` and `m`): there is a
number `c_ax > 0`, depending on `G` and `r_G` only, such that for a rule `𝔱`
(`TransportRule.ofRetained`) which is `ax` or `m`, every gauge field `V` of `T^{(i)}`, `i + 1 ≤ k`,
every `0 ≤ α₀ ≤ c_ax` and every bond `c̃ = (ρ, ỹ)` of `T^{(i+1)}`: if the plaquettes of `V` with
corners in `B¹(ỹ) ∪ B¹(ỹ + e_ρ)` are at most `α₀ L⁻²` and the transports `V_𝔱` from `ỹ` and from
`ỹ + e_ρ` to the points of their blocks are `1`, then `‖V(b) - M(V)(c̃)‖ ≤ 59 √N α₀` for every bond
`b` of `T^{(i)}` from `B¹(ỹ)` to `B¹(ỹ + e_ρ)`.

The Core applies the lemma with `α₁ = 0` and the reference field which is `1` on the bonds inside
the blocks of order one and `M(V)` on the bonds between them.  With trivial transports this is
the comparison of a bond between the blocks with the transports and the average
(`exists_norm_val_sub_transport_mul_stepAverage_le`, `lem:block-bond-comparison`), at
`β = √N α₀ L⁻²` since `‖X‖ ≤ √N |X|` (`lem:norms`(i)); it gives `26 √N α₀`, and the statement
keeps the Core's `C_ax = 59 √N`. -/
theorem exists_norm_sub_stepAverage_le_of_transport_eq_one (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      (V : GField G (S.cellNum i)) ⦃α₀ : ℝ⦄, 0 ≤ α₀ → α₀ ≤ c →
      ∀ (ρ : Fin 4) (y₁ : Site (S.cellNum (i + 1))),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hi (ρ, y₁) →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z ∈ S.bondPts hi (ρ, y₁),
        (TransportRule.ofRetained S hr hG t).transport i hi V z = 1) →
      ∀ z : Site (S.cellNum i),
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) (z + unit _ ρ) =
          y₁ + unit (S.cellNum (i + 1)) ρ →
        ‖(((V ρ z : G.carrier) : GLN) : Mat) -
          (((stepAverage S hr i hi V ρ y₁ : G.carrier) : GLN) : Mat)‖ ≤
          59 * Real.sqrt N * α₀ := by
  obtain ⟨c, hc, H⟩ := exists_norm_val_sub_transport_mul_stepAverage_le hr hG
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨c / Real.sqrt N, by positivity, fun S t i hi V α₀ hα₀ hα ρ y₁ hP htr z hz hz' ↦ ?_⟩
  have key := H S t i hi V _ (by positivity)
    (by rw [S.L_sq_mul_mul_mul_inv_L_sq]; exact (le_div_iff₀' hsN).1 hα) ρ y₁
    (norm_plaq_sub_one_le_sqrt_mul_of_plaqDev_le hP) z hz hz'
  rw [htr z (Scales.mem_bondPts.2 (Or.inl hz)),
    htr (z + unit _ ρ) (Scales.mem_bondPts.2 (Or.inr hz')), inv_one, one_mul, mul_one, mul_assoc,
    S.L_sq_mul_mul_mul_inv_L_sq] at key
  exact key.trans (by nlinarith [mul_nonneg hsN.le hα₀])

/-! ### The averages inside a union of blocks -/

/-- **`cor:axial-straight`: the averages inside two blocks of a field in the axial gauge** (Core,
for the rules `𝔱 ∈ {ax, m}` of `def:transports`), on a union of blocks: there are numbers
`C_s ≥ 1` and `c_s > 0`, depending on `G` and `r_G` only, with the following property.  Let
`𝔱` be the rule `ax` or the rule `m`, let `j ≤ k`, let `R` be a union of blocks of points of
`T^{(j)}`, and let `U` be a gauge field whose plaquettes with
corners in `R` are at most `α (a₀/a_j)²`, `0 ≤ α ≤ c_s`, and such that `M^n(U)_𝔱(x_{n+1}, x_n) = 1`
for every chain in `R` and every `n < j`.  Then for `i ≤ j` and every bond `c` of `T^{(i)}` with
both ends in `R`,
`‖M^i(U)(c) - s(c)‖ ≤ C_s α`, where `s = M^i(Q^{s*}_j M^j(U))` is `1` at the bonds with both ends
in one block and `M^j(U)(c')` at the bonds from the block of `c'₋` to that of `c'₊`, for the bonds
`c'` of `T^{(j)}` (`fieldAverage_straightExt_apply`, `lem:chain-transport`(iii)).

The Core's statement is the case `R = B^j(c')` of the two blocks of a bond `c'` of `T^{(j)}`
(`Scales.bondCells`, `Scales.isUnion_bondCells`); its proof bounds each bond `c` through the
blocks of its two ends only, and so gives the statement for a union of blocks, which includes one
block.  The Core's numbers are `C_s = max {1, 4 C_ax}` and `c_s = min {c₂, c_ax / 2}`, which
depend on `L`; here `c₂` is replaced by the larger `regAvgUniformConst G r`, at which
`prop:regular-averages`(ii) holds as well, and the numbers do not depend on `L`.

The proof is the Core's induction downwards on `i`, with the bound `σ_i α`,
`σ_i = σ_{i+1} + 2 C_ax L^{-2(j-i-1)} ≤ 4 C_ax` (`AxialStraight.sigma`): `lem:axial-smallness` on
`T^{(i)}` (`exists_norm_sub_one_le_of_transport_eq_one`,
`exists_norm_sub_stepAverage_le_of_transport_eq_one`) with `α₀ = 2 α L^{-2(j-i-1)}`, the
plaquettes of `M^i(U)` being at most `2 α L^{-2(j-i)}` by `prop:regular-averages`(ii)
(`plaqDev_fieldAverage_le_two_mul_pow_of_le`) and its transports trivial by the hypothesis on
the chains (`TransportRule.chainStep_centre_self`). -/
theorem exists_norm_fieldAverage_sub_straightExt_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃j : ℕ⦄
      (hj : j ≤ S.k)
      ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U : GField G S.size) ⦃α : ℝ⦄,
      0 ≤ α → α ≤ cs →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ R, ∀ n < j, (TransportRule.ofRetained S hr hG t).chainStep hr U n x = 1) →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (ρ : Fin 4) (y : Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre y ∈ R →
        (S.cells i (hij.trans hj)).centre (y + unit _ ρ) ∈ R →
        ‖(((fieldAverage S hr i (hij.trans hj) U ρ y : G.carrier) : GLN) : Mat) -
          (((fieldAverage S hr i (hij.trans hj)
            (straightExt S j hj (fieldAverage S hr j hj U)) ρ y : G.carrier) : GLN) : Mat)‖ ≤
          Cs * α := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_norm_sub_one_le_of_transport_eq_one hr hG
  obtain ⟨c₃, hc₃, H₂⟩ := exists_norm_sub_stepAverage_le_of_transport_eq_one hr hG
  -- the Core's `C_ax`
  obtain ⟨C, hCe⟩ : ∃ C : ℝ, C = 59 * Real.sqrt N := ⟨_, rfl⟩
  have hC : 0 ≤ C := hCe ▸ by positivity
  rw [← hCe] at H₁ H₂
  obtain ⟨c₀, hc₀, h₁c, h₂c⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧ c₀ ≤ c₃ :=
    ⟨min c₁ c₃, lt_min hc₁ hc₃, min_le_left _ _, min_le_right _ _⟩
  refine ⟨max 1 (4 * C), le_max_left _ _, min (regAvgUniformConst G r) (c₀ / 2),
    lt_min (regAvgUniformConst_pos G hr.pos) (half_pos hc₀), ?_⟩
  intro S t j hj R hR U α hα hαc hplaq hchain i hij ρ y hy hy'
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((S.L : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hq0 : 0 ≤ q := hq ▸ by positivity
  have hq1 : q ≤ 1 := hq ▸ inv_le_one_of_one_le₀ (by nlinarith)
  obtain ⟨W, hW⟩ : ∃ W, fieldAverage S hr j hj U = W := ⟨_, rfl⟩
  rw [hW]
  -- the induction of the Core, on `k = j - i`
  have key : ∀ (k i : ℕ) (hij : i ≤ j), j - i = k → ∀ (ρ : Fin 4) (y : Site (S.cellNum i)),
      (S.cells i (hij.trans hj)).centre y ∈ R →
      (S.cells i (hij.trans hj)).centre (y + unit _ ρ) ∈ R →
      ‖(((fieldAverage S hr i (hij.trans hj) U ρ y : G.carrier) : GLN) : Mat) -
        (((fieldAverage S hr i (hij.trans hj) (straightExt S j hj W) ρ y : G.carrier) : GLN) :
          Mat)‖ ≤ AxialStraight.sigma C S.L k * α := by
    intro k
    induction k with
    | zero =>
      intro i hij hk ρ y _ _
      obtain rfl : i = j := by omega
      rw [fieldAverage_straightExt_self, hW, sub_self, norm_zero, AxialStraight.sigma, zero_mul]
    | succ k ih =>
      intro i hij hk ρ y hy hy'
      have hi : i + 1 ≤ j := by omega
      have hik : i + 1 ≤ S.k := hi.trans hj
      have hdvd := S.cells_side_dvd_cells (hij.trans hj) hik i.le_succ
      have hR₁ : (S.cells (i + 1) hik).IsUnion R :=
        hR.of_dvd (S.cells_side_dvd_cells hik hj hi)
      -- a point of `T^{(i)}` lies in `R` iff its point of `T^{(i+1)}` does
      have hdown : ∀ (w : Site (S.cellNum i)) (c : Site (S.cellNum (i + 1))),
          parent (S.cells i (hij.trans hj)) (S.cells (i + 1) hik) w = c →
          ((S.cells i (hij.trans hj)).centre w ∈ R ↔ (S.cells (i + 1) hik).centre c ∈ R) :=
        fun w c h ↦ h ▸ hR₁.centre_mem_iff_centre_parent_mem hdvd w
      obtain ⟨α₀, hα₀e⟩ : ∃ a : ℝ, a = 2 * α * q ^ k := ⟨_, rfl⟩
      have hα₀ : 0 ≤ α₀ := hα₀e ▸ by positivity
      have hα₀c : α₀ ≤ c₀ := by
        have h₁ : α * q ^ k ≤ α := mul_le_of_le_one_right hα (pow_le_one₀ hq0 hq1)
        have h₂ := hαc.trans (min_le_right _ _)
        rw [hα₀e]
        linarith
      -- the plaquettes of `M^i(U)` in `R`, by `prop:regular-averages`(ii)
      have hpl : ∀ z μ ν, (∀ w ∈ plaqCorners z μ ν, (S.cells i (hij.trans hj)).centre w ∈ R) →
          (plaqDev (fieldAverage S hr i (hij.trans hj) U) (z, μ, ν) : ℝ) ≤
            α₀ * ((S.L : ℝ) ^ 2)⁻¹ := fun z μ ν hz ↦
        (plaqDev_fieldAverage_le_two_mul_pow_of_le hr hj hR hij hα (hαc.trans (min_le_left _ _))
          hplaq (z, μ, ν) fun x hx ↦ by
            obtain ⟨w, hw, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hx
            exact hz w hw).trans_eq (by rw [hk, hα₀e, hq, pow_succ]; ring)
      -- the transports of `M^i(U)` in `R`, by the axial gauge
      have htr : ∀ z : Site (S.cellNum i), (S.cells i (hij.trans hj)).centre z ∈ R →
          (TransportRule.ofRetained S hr hG t).transport i hik
            (fieldAverage S hr i (hij.trans hj) U) z = 1 := fun z hz ↦
        ((TransportRule.ofRetained S hr hG t).chainStep_centre_self hr U hik z).symm.trans
          (hchain _ hz i (by omega))
      obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Site (S.cellNum (i + 1)),
          parent (S.cells i (hij.trans hj)) (S.cells (i + 1) hik) y = y₁ := ⟨_, rfl⟩
      have hy₁R : (S.cells (i + 1) hik).centre y₁ ∈ R := (hdown y y₁ hy₁).1 hy
      have hσ := AxialStraight.sigma_nonneg (L := S.L) hC k
      rw [AxialStraight.sigma, ← hq]
      rcases CubeGrid.parent_add_unit hdvd y ρ with hp | hp
      · -- both ends in one block of order one: `s = 1`
        have h := H₁ t hik (fieldAverage S hr i (hij.trans hj) U) hα₀ (hα₀c.trans h₁c) y₁
          (fun z μ ν hz ↦ hpl z μ ν fun w hw ↦ (hdown w y₁ (Scales.mem_blockPts.1 (hz hw))).2 hy₁R)
          (fun z hz ↦ htr z ((hdown z y₁ hz).2 hy₁R)) ρ y hy₁ (hp.trans hy₁)
        rw [fieldAverage_straightExt_eq_one_of_parent_eq hr hi hj W hp, OneMemClass.coe_one,
          Units.val_one]
        calc _ ≤ C * α₀ := h
          _ ≤ AxialStraight.sigma C S.L k * α + C * α₀ :=
            le_add_of_nonneg_left (mul_nonneg hσ hα)
          _ = (AxialStraight.sigma C S.L k + 2 * C * q ^ k) * α := by rw [hα₀e]; ring
      · -- the ends in two blocks of order one: `s(b) = s(c̃)`, and the induction for `c̃`
        have hp' : parent (S.cells i (hij.trans hj)) (S.cells (i + 1) hik)
            (y + unit _ ρ) = y₁ + unit (S.cellNum (i + 1)) ρ :=
          hp.trans (congrArg (· + unit (S.cellNum (i + 1)) ρ) hy₁)
        have hy₁R' : (S.cells (i + 1) hik).centre (y₁ + unit (S.cellNum (i + 1)) ρ) ∈ R :=
          (hdown _ _ hp').1 hy'
        have h := H₂ t hik (fieldAverage S hr i (hij.trans hj) U) hα₀ (hα₀c.trans h₂c) ρ y₁
          (fun z μ ν hz ↦ hpl z μ ν fun w hw ↦ (Scales.mem_bondPts.1 (hz hw)).elim
            (fun h ↦ (hdown w _ h).2 hy₁R) fun h ↦ (hdown w _ h).2 hy₁R')
          (fun z hz ↦ htr z ((Scales.mem_bondPts.1 hz).elim (fun h ↦ (hdown z _ h).2 hy₁R)
            fun h ↦ (hdown z _ h).2 hy₁R')) y hy₁ hp'
        rw [← fieldAverage_succ_eq_stepAverage] at h
        have hIH := ih (i + 1) hi (by omega) ρ y₁ hy₁R hy₁R'
        rw [fieldAverage_succ_straightExt_eq_of_parent_eq hr hi hj W hy₁ hp'] at hIH
        calc _ ≤ _ + _ := norm_sub_le_norm_sub_add_norm_sub _
              (((fieldAverage S hr (i + 1) hik U ρ y₁ : G.carrier) : GLN) : Mat) _
          _ ≤ C * α₀ + AxialStraight.sigma C S.L k * α := add_le_add h hIH
          _ = (AxialStraight.sigma C S.L k + 2 * C * q ^ k) * α := by rw [hα₀e]; ring
  exact (key (j - i) i hij rfl ρ y hy hy').trans (mul_le_mul_of_nonneg_right
    ((AxialStraight.sigma_le C S.L hC (by linarith) _).trans (le_max_right _ _)) hα)

/-- **`cor:axial-straight` in the deviation of the tests**
(`exists_norm_fieldAverage_sub_straightExt_le`, `bondDeviation_le_ofReal_iff_norm_sub_le`): in the
setting of the corollary, on a union `R` of blocks of points of `T^{(j)}`, the average `M^i(U)`
deviates from `M^i(Q^{s*}_j M^j(U))` by at most `C_s α` at the bonds of `T^{(i)}` with both ends
in `R`, `i ≤ j`. -/
theorem exists_bondDeviation_fieldAverage_straightExt_le (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃j : ℕ⦄
      (hj : j ≤ S.k)
      ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U : GField G S.size) ⦃α : ℝ⦄,
      0 ≤ α → α ≤ cs →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ R, ∀ n < j, (TransportRule.ofRetained S hr hG t).chainStep hr U n x = 1) →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ R →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ R →
        bondDeviation (fieldAverage S hr i (hij.trans hj) U)
          (fieldAverage S hr i (hij.trans hj) (straightExt S j hj (fieldAverage S hr j hj U))) c ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_fieldAverage_sub_straightExt_le hr hG
  exact ⟨Cs, hCs, cs, hcs, fun S t j hj R hR U α hα hαc hplaq hchain i hij c hc hc' ↦
    (bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg (zero_le_one.trans hCs) hα)).2
      (H t hj hR U hα hαc hplaq hchain hij c.1 c.2 hc hc')⟩

end WilsonLoop

end CoreLean
