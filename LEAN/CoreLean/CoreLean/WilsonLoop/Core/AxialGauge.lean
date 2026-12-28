module

public import CoreLean.AxialGauge
public import CoreLean.WilsonLoop.Core.AverageCovariance
public import CoreLean.WilsonLoop.Core.MinimalOrbit

/-!
# The axial gauge of a sequence of domains — transport rules, `def:axial-gauge`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:axial-gauge`) fixes the gauge of
the fields with given averages block by block.  For `y ∈ Γ_j` and a point `x₀` of the block
`B^j(y)` the *chain* of `x₀` is `x₀, x₁, …, x_j = y` with `x_n ∈ T^{(n)}` and `x_n ∈ B¹(x_{n+1})`.
A field `U` is *in the axial gauge* (`def:axial-gauge`, with the right side `1`) if the transports
`M^n(U)_𝔱(x_{n+1}, x_n)` of its averages from `x_{n+1}` to `x_n` are trivial along every chain of
every block of the determining set, for a transport rule `𝔱` fixed throughout
(`def:transports`).  `lem:axial-representative` says that each orbit of the group `𝒢_𝐁` of the
gauge transformations trivial on the determining set contains exactly one field in the axial
gauge.  This file formalises these statements.

## Main definitions

* `CoreLean.WilsonLoop.Scales.blockCentre`: the centre `x_{n+1}` of the block of order one of a
  point `x_n` of `T^{(n)}`, as a point of `T^{(n)}`; it is `Scales.centreChild` of the block
  (`Scales.blockCentre_eq_centreChild`), and a block has `L⁴` points
  (`Scales.card_children_cells_succ`).
* `CoreLean.WilsonLoop.Scales.EqOnBlock`: two fields agree on the bonds of the block of order one
  of a point (`EqOnBondsIn` of the block); a transport reads the field there only
  (`TransportRule.transport_congr`).
* `CoreLean.WilsonLoop.TransportRule`: a transport rule (`def:transports`): for every order `n < k`,
  a transport `V_𝔱(y, x) ∈ G` of the gauge fields `V` of `T^{(n)}` from the centre `y` of the block
  of order one of `x` to `x`, covariant (`V^u_𝔱(y, x) = u(y) V_𝔱(y, x) u(x)⁻¹`), trivial at a
  centre, local on the block and measurable in `V`.
* `CoreLean.WilsonLoop.TransportRule.chainStep`: the transport `M^n(F)_𝔱(x_{n+1}, x_n)` along the
  step `n` of the chain of a fine site.
* `CoreLean.WilsonLoop.Scales.IsChainSteps`: the properties of a family of steps along the chains
  which the right sides of `eq:axial-gauge` have.
* `CoreLean.WilsonLoop.DomainSeq.HasChainSteps`: `eq:axial-gauge` with a given right side;
  `CoreLean.WilsonLoop.DomainSeq.IsAxialGaugeOf`: a fine field is in the axial gauge of a field
  `U₀` (`def:axial-gauge`); `CoreLean.WilsonLoop.DomainSeq.IsAxialGauge`: in the axial gauge (the
  right side `1`).
* `CoreLean.WilsonLoop.DomainSeq.axialRepTo`: the transformation of `eq:axial-transformation` for a
  given right side; `CoreLean.WilsonLoop.DomainSeq.axialRepOf` (relative to `U₀`) and
  `CoreLean.WilsonLoop.DomainSeq.axialRep` (the right side `1`).

## Main statements

* `CoreLean.WilsonLoop.TransportRule.chainStep_gauge`: the covariance of the transports of the
  averages (`lem:average`(iii) with `def:transports`).
* `lem:axial-representative`: `CoreLean.WilsonLoop.DomainSeq.axialRepOf_mem_detGauges`,
  `CoreLean.WilsonLoop.DomainSeq.isAxialGaugeOf_gauge_axialRepOf`,
  `CoreLean.WilsonLoop.DomainSeq.eq_axialRepOf_of_isAxialGaugeOf_gauge`,
  `CoreLean.WilsonLoop.DomainSeq.existsUnique_isAxialGaugeOf_gauge`: exactly one `u ∈ 𝒢_𝐁` puts a
  field in the axial gauge of `U₀`, and it is `axialRepOf` (`eq:axial-transformation`);
  `CoreLean.WilsonLoop.DomainSeq.axialRepOf_gauge`,
  `CoreLean.WilsonLoop.DomainSeq.gauge_gauge_axialRepOf`: the covariance, for every gauge
  transformation `w` (the Core asks `w` constant on the blocks);
  `CoreLean.WilsonLoop.DomainSeq.axialRepTo_apply_congr`: the locality along the chains.  The same
  for the right side `1`: `CoreLean.WilsonLoop.DomainSeq.existsUnique_isAxialGauge_gauge` and its
  parts.
* `CoreLean.WilsonLoop.DomainSeq.gauge_eq_self_of_isAxialGaugeOf`,
  `CoreLean.WilsonLoop.DomainSeq.gauge_eq_self_of_isAxialGauge`: two fields in the axial gauge (of
  `U₀`) in one orbit of `𝒢_𝐁` are equal.
* `CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.isAxialGaugeOf_iff`,
  `CoreLean.RetainedGauge.InAxialGauge.inAxialGauge_iff`: the axial gauge of a field in the axial
  gauge is the axial gauge, for our fields and for upstream's configurations; upstream's relation
  "in the axial gauge of" is an equivalence (`InAxialGauge.refl`, `.symm`, `.trans`).
* `CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.of_Ω_subset`: a field in the axial gauge of a
  sequence is in that of every sequence with smaller domains.
* `CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGauge`,
  `CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGaugeOf`: the gauges are Borel conditions.

## Implementation notes

* **The chains.**  A point `x_n` of the chain of a fine site `x₀` is the cell of scale `n` of
  `x₀`, `(S.cells n).cubeOf x₀`; the chains of the points of a block `B^j(y)`, `y ∈ Γ_j`, are those
  of the fine sites `x₀` with `j(x₀) = j` (upstream's scale `D.toDomSeq.sc`; `x₀ ∈ Ω_j \ Ω_{j+1}`
  if and only if its cell of scale `j` is in `Γ_j`,
  `CoreLean.WilsonLoop.DomainSeq.existsUnique_layer`).
  The condition of `def:axial-gauge` at the step `n` of the chain of `x₀` is
  `𝔱.chainStep hr F n x₀ = 𝔱.chainStep hr F₀ n x₀`, for `n < j(x₀)`.
* **The transport rule** is a structure with the properties of `def:transports` which the theory
  uses, rather than one of the Core's two symbols `ax`, `m`: the Core fixes one rule "throughout an
  argument", and the construction uses the mean rule `m` (the proof of
  `lem:covariant-gauge`(iii)).  The rule `ax` (the transport
  along the path which traverses the coordinates in increasing order) is
  `CoreLean.WilsonLoop.TransportRule.ax` (`Core/AxialTransport.lean`); the rule `m` (the group
  mean of `def:group-mean`(ii)) is `CoreLean.WilsonLoop.TransportRule.mean`
  (`Core/MeanTransport.lean`), the Core's partial rule extended off the domain of the mean by
  `ax`.  Every statement here holds for both.
* **Upstream's axial gauge.**  Upstream's `CoreLean.RetainedGauge.TransportRule` (`.axial | .mean`,
  `RetainedLandauGaugeData.lean`) names the Core's two rules, and
  `CoreLean.RetainedGauge.InAxialGauge` is `def:axial-gauge` relative to `U₀` for the
  configurations `GL(N, ℂ)` of upstream's retained lattice, read through
  `CoreLean.RetainedGauge.blockTransport`.  The names overlap with
  `CoreLean.WilsonLoop.TransportRule` and `CoreLean.WilsonLoop.DomainSeq.IsAxialGaugeOf`, which
  live in another namespace: here a rule is the structure of its properties and the fields take
  values in `G`.  A bridge (`.axial` to `TransportRule.ax`, `InAxialGauge` to `IsAxialGaugeOf`
  along the bridges of `Core/SeqDomBridge.lean`) is planned.
* **The representative** is upstream's abstract solution `CoreLean.Axial.rep` of
  `eq:axial-transformation` (`CoreLean/AxialGauge.lean`), read along the chain of each fine site:
  the levels are all the fine sites and the parent map is the identity, the chain being carried by
  `chainStep`.  The right side enters as the data `a` of `Axial.rep`; its triviality at the centres
  (`Scales.IsChainSteps`) makes the values at the different levels agree.  The covariance of the
  averages is `CoreLean.WilsonLoop.fieldAverage_gauge`.  The covariance of the representative is
  proved from the uniqueness, as in the Core.
* **Not formalised** (clauses of `lem:axial-representative`): the locality in terms of the bonds
  (`u` on `B^j(y)` depends only on `U` and `U₀` on the bonds of `B^j(y)`), which needs the locality
  of the averages and of the transports beyond `axialRepTo_apply_congr`, and the analyticity of `u`
  in `U` and `U₀`.

## References

* Core, `def:transports`, `def:axial-gauge`, `lem:axial-representative`, `eq:axial-transformation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The centre of the block of order one -/

namespace Scales

variable (S : Scales)

/-- The centre `x_{n+1}` of the block `B¹(x_{n+1})` of order one which contains a point `x_n` of
`T^{(n)}`, `n < k`, as a point of `T^{(n)}` (Core, the chains of `sec:axial-gauge`). -/
def blockCentre (n : ℕ) (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) : Site (S.cellNum n) :=
  (S.cells n (by omega)).cubeOf ((S.cells (n + 1) hn).centre
    (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z))

variable {S}

/-- The side of the cells of scale `m ≤ n` divides the side of the cells of scale `n`. -/
theorem cells_side_dvd_cells {m n : ℕ} (hm : m ≤ S.k) (hn : n ≤ S.k) (h : m ≤ n) :
    (S.cells m hm).side ∣ (S.cells n hn).side :=
  pow_dvd_pow _ h

/-- The cell of scale `n` of the centre of the cell of scale `m ≤ n` of a site is the cell of scale
`n` of the site: the cells are nested. -/
theorem cubeOf_centre_cubeOf {m n : ℕ} (hm : m ≤ S.k) (hn : n ≤ S.k) (h : m ≤ n)
    (x : Site S.size) :
    (S.cells n hn).cubeOf ((S.cells m hm).centre ((S.cells m hm).cubeOf x)) =
      (S.cells n hn).cubeOf x := by
  rw [← CubeGrid.parent_cubeOf (cells_side_dvd_cells hm hn h), CubeGrid.cubeOf_centre,
    CubeGrid.parent_cubeOf (cells_side_dvd_cells hm hn h)]

/-- The centre of a cell of scale `n` is the centre of its cell of every scale `m ≤ n`. -/
theorem centre_cubeOf_centre {m n : ℕ} (hm : m ≤ S.k) (hn : n ≤ S.k) (h : m ≤ n)
    (c : (S.cells n hn).Idx) :
    (S.cells m hm).centre ((S.cells m hm).cubeOf ((S.cells n hn).centre c)) =
      (S.cells n hn).centre c := by
  refine CubeGrid.centre_cubeOf_eq_self_iff.2 fun μ ↦ ?_
  obtain ⟨t, ht⟩ := cells_side_dvd_cells hm hn h
  exact Blocks.IsMul.of_mul (l := t) (ht ▸ CubeGrid.isMul_centre c μ)

/-- The cells of scale `0` are the sites. -/
theorem centre_cubeOf_zero (x : Site S.size) :
    (S.cells 0 (Nat.zero_le _)).centre ((S.cells 0 (Nat.zero_le _)).cubeOf x) = x := by
  refine CubeGrid.centre_cubeOf_eq_self_iff.2 fun μ ↦ ⟨(x μ).val, ?_⟩
  simp [Scales.cells_side]

/-- The centre of the block of order one of the cell of scale `n` of a site is the centre of its
cell of scale `n + 1`. -/
theorem blockCentre_cubeOf {n : ℕ} (hn : n + 1 ≤ S.k) (x : Site S.size) :
    S.blockCentre n hn ((S.cells n (by omega)).cubeOf x) =
      (S.cells n (by omega)).cubeOf
        ((S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf x)) := by
  unfold blockCentre
  rw [CubeGrid.parent_cubeOf (cells_side_dvd_cells _ _ (Nat.le_succ n))]

/-- The centre of the block of order one of `x_n` is `x_{n+1}`, as fine sites. -/
theorem centre_blockCentre_cubeOf {n : ℕ} (hn : n + 1 ≤ S.k) (x : Site S.size) :
    (S.cells n (by omega)).centre (S.blockCentre n hn ((S.cells n (by omega)).cubeOf x)) =
      (S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf x) := by
  rw [blockCentre_cubeOf, centre_cubeOf_centre _ _ (Nat.le_succ n)]

/-- A point of `T^{(m)}` which is the cell of the centre of a cell of a scale `n > m` is the centre
of its block of order one. -/
theorem blockCentre_cubeOf_centre {m n : ℕ} (hm : m + 1 ≤ S.k) (hn : n ≤ S.k) (h : m < n)
    (c : (S.cells n hn).Idx) :
    S.blockCentre m hm ((S.cells m (by omega)).cubeOf ((S.cells n hn).centre c)) =
      (S.cells m (by omega)).cubeOf ((S.cells n hn).centre c) := by
  rw [blockCentre_cubeOf, centre_cubeOf_centre _ _ h]

/-! ### The centres of the blocks of order one -/

variable (S) in
/-- The point of `T^{(n)}` at the centre of the block `B¹(y)` of order one of a point `y` of
`T^{(n+1)}`. -/
def centreChild (n : ℕ) (hn : n + 1 ≤ S.k) (y : (S.cells (n + 1) hn).Idx) : Site (S.cellNum n) :=
  (S.cells n (by omega)).cubeOf ((S.cells (n + 1) hn).centre y)

/-- The centre of the block of order one of a point is the centre of the block of its parent. -/
theorem blockCentre_eq_centreChild {n : ℕ} (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) :
    S.blockCentre n hn z =
      S.centreChild n hn (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) :=
  rfl

/-- The centre of a block of order one lies in the block. -/
@[simp]
theorem parent_centreChild {n : ℕ} (hn : n + 1 ≤ S.k) (y : (S.cells (n + 1) hn).Idx) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (S.centreChild n hn y) = y := by
  rw [centreChild, CubeGrid.parent_cubeOf (cells_side_dvd_cells _ _ (Nat.le_succ n)),
    CubeGrid.cubeOf_centre]

/-- The centre of the block of order one of a point lies in the same block. -/
@[simp]
theorem parent_blockCentre {n : ℕ} (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (S.blockCentre n hn z) =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z :=
  parent_centreChild hn _

/-- The centre of a block of order one is its own centre. -/
@[simp]
theorem blockCentre_blockCentre {n : ℕ} (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) :
    S.blockCentre n hn (S.blockCentre n hn z) = S.blockCentre n hn z := by
  rw [blockCentre_eq_centreChild hn (S.blockCentre n hn z), parent_blockCentre]
  rfl

/-- A point is the centre of its block of order one exactly when it is the centre of the block of
its parent. -/
theorem blockCentre_eq_self_iff {n : ℕ} (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) :
    S.blockCentre n hn z = z ↔
      S.centreChild n hn (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) = z :=
  Iff.rfl

/-- **A block of order one has `L⁴` points.** -/
theorem card_children_cells_succ {n : ℕ} (hn : n + 1 ≤ S.k) (y : (S.cells (n + 1) hn).Idx) :
    (CubeGrid.children (S.cells n (by omega)) (S.cells (n + 1) hn) y).card = S.L ^ 4 := by
  have hL : S.L ^ (n + 1) / S.L ^ n = S.L := by
    rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos S.L_pos n)]
  rw [CubeGrid.card_children (cells_side_dvd_cells _ _ (Nat.le_succ n)), cells_side, cells_side,
    hL]

/-! ### Agreement on a block of order one -/

/-- **Two fields agree on the block of order one of `z`** (Core, `def:transports`: a transport
from the centre of `B¹(y)` reads the field on the bonds of `B¹(y)`): `EqOnBondsIn` of the points
of `T^{(n)}` in the block of order one of the point `z`, that is, agreement on the positive bonds
`(μ, w)` with both ends `w`, `w + e_μ` in the block (`Scales.eqOnBlock_iff`).  Stated for functions
`Fin 4 → Site → α`, so for configurations and for gauge fields alike
(`Scales.eqOnBlock_toConfig_iff`). -/
def EqOnBlock {n : ℕ} (hn : n + 1 ≤ S.k) {α : Type*} (z : Site (S.cellNum n))
    (U U' : Fin 4 → Site (S.cellNum n) → α) : Prop :=
  EqOnBondsIn (n := S.cellNum n) (CubeGrid.children (S.cells n (by omega)) (S.cells (n + 1) hn)
    (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)) U U'

/-- **Agreement on a block in coordinates**: on the positive bonds `(μ, w)` whose ends `w`,
`w + e_μ` have the parent of `z`. -/
theorem eqOnBlock_iff {n : ℕ} (hn : n + 1 ≤ S.k) {α : Type*} {z : Site (S.cellNum n)}
    {U U' : Fin 4 → Site (S.cellNum n) → α} :
    S.EqOnBlock hn z U U' ↔ ∀ (μ : Fin 4) (w : Site (S.cellNum n)),
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
          CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (w + unit _ μ) =
          CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
        U μ w = U' μ w :=
  ⟨fun h μ w hw hw' ↦ h (μ, w) (mem_bondsIn.2 ⟨CubeGrid.mem_children.2 hw,
      CubeGrid.mem_children.2 hw'⟩),
    fun h b hb ↦ h b.1 b.2 (CubeGrid.mem_children.1 (mem_bondsIn.1 hb).1)
      (CubeGrid.mem_children.1 (mem_bondsIn.1 hb).2)⟩

namespace EqOnBlock

variable {n : ℕ} {hn : n + 1 ≤ S.k} {α β : Type*} {z : Site (S.cellNum n)}
  {U U' U'' : Fin 4 → Site (S.cellNum n) → α}

@[refl]
theorem refl (U : Fin 4 → Site (S.cellNum n) → α) : S.EqOnBlock hn z U U :=
  EqOnBondsIn.refl _ U

@[symm]
theorem symm (h : S.EqOnBlock hn z U U') : S.EqOnBlock hn z U' U :=
  EqOnBondsIn.symm h

theorem trans (h : S.EqOnBlock hn z U U') (h' : S.EqOnBlock hn z U' U'') :
    S.EqOnBlock hn z U U'' :=
  EqOnBondsIn.trans h h'

/-- Agreement on a block is preserved by applying a function to the values. -/
theorem comp_left (h : S.EqOnBlock hn z U U') (f : α → β) :
    S.EqOnBlock hn z (fun μ w ↦ f (U μ w)) (fun μ w ↦ f (U' μ w)) :=
  EqOnBondsIn.comp_left h f

end EqOnBlock

/-- Agreement on a block of order one depends on the point only through its block. -/
theorem eqOnBlock_iff_of_parent_eq {n : ℕ} (hn : n + 1 ≤ S.k) {α : Type*}
    {z z' : Site (S.cellNum n)}
    (h : CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z')
    {U U' : Fin 4 → Site (S.cellNum n) → α} :
    S.EqOnBlock hn z U U' ↔ S.EqOnBlock hn z' U U' := by
  rw [EqOnBlock, EqOnBlock, h]

/-- Agreement on the block of the centre of a block is agreement on the block. -/
@[simp]
theorem eqOnBlock_blockCentre_iff {n : ℕ} (hn : n + 1 ≤ S.k) {α : Type*}
    {z : Site (S.cellNum n)} {U U' : Fin 4 → Site (S.cellNum n) → α} :
    S.EqOnBlock hn (S.blockCentre n hn z) U U' ↔ S.EqOnBlock hn z U U' :=
  eqOnBlock_iff_of_parent_eq hn (parent_blockCentre hn z)

/-- Two gauge fields agree on a block if and only if their configurations do. -/
theorem eqOnBlock_toConfig_iff {G : GaugeGroup N} {n : ℕ} (hn : n + 1 ≤ S.k)
    {z : Site (S.cellNum n)} {V V' : GField G (S.cellNum n)} :
    S.EqOnBlock hn z V.toConfig V'.toConfig ↔ S.EqOnBlock hn z V V' :=
  eqOnBondsIn_toConfig_iff

/-- Agreement on the bonds of a set of points which contains the block of order one of `z` gives
agreement on the block. -/
theorem _root_.CoreLean.WilsonLoop.EqOnBondsIn.eqOnBlock {n : ℕ} (hn : n + 1 ≤ S.k) {α : Type*}
    {z : Site (S.cellNum n)} {X : Finset (Site (S.cellNum n))}
    {U U' : Fin 4 → Site (S.cellNum n) → α} (h : EqOnBondsIn X U U')
    (hX : CubeGrid.children (S.cells n (by omega)) (S.cells (n + 1) hn)
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ⊆ X) :
    S.EqOnBlock hn z U U' :=
  h.mono hX

end Scales

/-! ### Transport rules -/

/-- A **transport rule** (Core, `def:transports`): for every order `n < k`, the transport
`V_𝔱(y, x) ∈ G` of a gauge field `V` on `T^{(n)}` from the centre `y` of the block of order one of a
point `x` to `x`, with the properties of the Core's two rules `ax` and `m` which the theory uses:
the covariance `V^u_𝔱(y, x) = u(y) V_𝔱(y, x) u(x)⁻¹`, the trivial transport at a centre, the
locality (the transport reads `V` on the bonds of the block `B¹(y)` only) and the measurability in
`V`.  The rule `ax` is `CoreLean.WilsonLoop.TransportRule.ax`, the rule `m` is
`CoreLean.WilsonLoop.TransportRule.mean`.  See the module docstring. -/
structure TransportRule (G : GaugeGroup N) (S : Scales) where
  /-- The transport `V_𝔱(y, x)` from the centre `y` of the block of order one of `x` to `x`. -/
  transport (n : ℕ) (hn : n + 1 ≤ S.k) : GField G (S.cellNum n) → Site (S.cellNum n) → G.carrier
  /-- The covariance `V^u_𝔱(y, x) = u(y) V_𝔱(y, x) u(x)⁻¹` (`def:transports`). -/
  transport_gauge (n : ℕ) (hn : n + 1 ≤ S.k) (V : GField G (S.cellNum n))
    (u : Site (S.cellNum n) → G.carrier) (z : Site (S.cellNum n)) :
    transport n hn (V.gauge u) z = u (S.blockCentre n hn z) * transport n hn V z * (u z)⁻¹
  /-- The transport from a centre to itself is trivial. -/
  transport_of_blockCentre_eq (n : ℕ) (hn : n + 1 ≤ S.k) (V : GField G (S.cellNum n))
    (z : Site (S.cellNum n)) : S.blockCentre n hn z = z → transport n hn V z = 1
  /-- The transport reads the field on the bonds of the block of order one only: on the positive
  bonds with both ends in the block (`Scales.EqOnBlock`). -/
  transport_congr (n : ℕ) (hn : n + 1 ≤ S.k) (V V' : GField G (S.cellNum n))
    (z : Site (S.cellNum n)) (h : S.EqOnBlock hn z V V') :
    transport n hn V z = transport n hn V' z
  /-- The transport is a measurable function of the field. -/
  measurable_transport (n : ℕ) (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) :
    Measurable fun V ↦ transport n hn V z

namespace TransportRule

/-- **A rule transports the trivial field trivially**: `1_𝔱(y, x) = 1` at every order `n < k` and
every point.  The Core's two rules do (`TransportRule.ax_transportsOne`,
`TransportRule.mean_transportsOne`); the transports of the trivial field of any rule are central,
by `transport_gauge`, but need not be trivial. -/
def TransportsOne {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) : Prop :=
  ∀ n (hn : n + 1 ≤ S.k) z, 𝔱.transport n hn 1 z = 1

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales}
  (𝔱 : TransportRule G S) (hr : G.IsLogRadius r)

/-- The transport `M^n(F)_𝔱(x_{n+1}, x_n)` of the average of order `n` of a fine field `F` along the
step `n` of the chain of a fine site `x` (Core, `def:axial-gauge`), `x_n` being the cell of scale
`n` of `x`; it is `1` for `n ≥ k`, where there is no step. -/
def chainStep (F : GField G S.size) (n : ℕ) (x : Site S.size) : G.carrier :=
  if h : n + 1 ≤ S.k then
    𝔱.transport n h (fieldAverage S hr n (by omega) F) ((S.cells n (by omega)).cubeOf x)
  else 1

/-- Below the top order the step of the chain is the transport of the average. -/
theorem chainStep_of_lt {F : GField G S.size} {n : ℕ} (h : n + 1 ≤ S.k) (x : Site S.size) :
    𝔱.chainStep hr F n x =
      𝔱.transport n h (fieldAverage S hr n (by omega) F) ((S.cells n (by omega)).cubeOf x) :=
  by simp [chainStep, h]

/-- **The covariance of the transports of the averages** (`lem:average`(iii), `def:transports`):
`M^n(F^u)_𝔱(x_{n+1}, x_n) = u(x_{n+1}) M^n(F)_𝔱(x_{n+1}, x_n) u(x_n)⁻¹`, the points of the chain
being read as fine sites. -/
theorem chainStep_gauge (F : GField G S.size) (u : Site S.size → G.carrier) {n : ℕ}
    (h : n + 1 ≤ S.k) (x : Site S.size) :
    𝔱.chainStep hr (F.gauge u) n x =
      u ((S.cells (n + 1) h).centre ((S.cells (n + 1) h).cubeOf x)) * 𝔱.chainStep hr F n x *
        (u ((S.cells n (by omega)).centre ((S.cells n (by omega)).cubeOf x)))⁻¹ := by
  have e := 𝔱.transport_gauge n h (fieldAverage S hr n (by omega) F)
    (fun y ↦ u ((S.cells n (by omega)).centre y)) ((S.cells n (by omega)).cubeOf x)
  rw [chainStep_of_lt _ _ h, chainStep_of_lt _ _ h, fieldAverage_gauge]
  refine e.trans ?_
  rw [Scales.centre_blockCentre_cubeOf]

/-- At the centre of a cell of a scale `n`, the steps of the orders `m < n` are trivial. -/
theorem chainStep_centre_of_lt (F : GField G S.size) {m n : ℕ} (hn : n ≤ S.k) (h : m < n)
    (c : (S.cells n hn).Idx) : 𝔱.chainStep hr F m ((S.cells n hn).centre c) = 1 := by
  rw [chainStep_of_lt _ _ (by omega)]
  exact 𝔱.transport_of_blockCentre_eq _ _ _ _ (Scales.blockCentre_cubeOf_centre _ hn h c)

/-- At the centre of the cell of scale `n` of a site, the steps of the orders `m ≥ n` are those of
the site. -/
theorem chainStep_centre_cubeOf_of_le (F : GField G S.size) {m n : ℕ} (hn : n ≤ S.k) (h : n ≤ m)
    (x : Site S.size) :
    𝔱.chainStep hr F m ((S.cells n hn).centre ((S.cells n hn).cubeOf x)) =
      𝔱.chainStep hr F m x := by
  by_cases hm : m + 1 ≤ S.k
  · rw [chainStep_of_lt _ _ hm, chainStep_of_lt _ _ hm, Scales.cubeOf_centre_cubeOf _ _ h]
  · simp only [chainStep, hm, dite_false]

/-- The transport along a step of a chain is measurable in the fine field. -/
theorem measurable_chainStep (n : ℕ) (x : Site S.size) :
    Measurable fun F : GField G S.size ↦ 𝔱.chainStep hr F n x := by
  by_cases h : n + 1 ≤ S.k
  · simp only [chainStep, h, dite_true]
    exact (𝔱.measurable_transport n h _).comp ((measurable_averagePow G hr S.L n).comp
      (GField.continuous_cast _).measurable)
  · simp only [chainStep, h, dite_false]
    exact measurable_const

end TransportRule

/-! ### Families of steps along the chains -/

namespace Scales

variable (S : Scales) {K : Type*} [Group K]

/-- A **family of steps along the chains** of the fine sites: values `a n x` for the step `n` of
the chain of a fine site `x`, with the two properties of the transports `M^n(F)_𝔱(x_{n+1}, x_n)`
of the averages of a field which the proof of `lem:axial-representative` uses: at the centre of a
cell of a scale `n`, the steps of the orders `m < n` are trivial (a point of `T^{(m+1)}` is the
centre of its own block of order one), and the steps of the orders `m ≥ n` depend on the site only
through its cell of scale `n`.  The right sides of `eq:axial-gauge`, `1` and the steps of a field
`U₀`, are such families (`isChainSteps_one`, `TransportRule.isChainSteps_chainStep`). -/
structure IsChainSteps (a : ℕ → Site S.size → K) : Prop where
  /-- At the centre of a cell of a scale `n`, the steps of the orders `m < n` are trivial. -/
  centre_of_lt {m n : ℕ} (hn : n ≤ S.k) (h : m < n) (c : (S.cells n hn).Idx) :
    a m ((S.cells n hn).centre c) = 1
  /-- The steps of the orders `m ≥ n` read a site through its cell of scale `n`. -/
  centre_cubeOf_of_le {m n : ℕ} (hn : n ≤ S.k) (h : n ≤ m) (x : Site S.size) :
    a m ((S.cells n hn).centre ((S.cells n hn).cubeOf x)) = a m x

/-- The trivial steps form a family of steps along the chains. -/
theorem isChainSteps_one : S.IsChainSteps (1 : ℕ → Site S.size → K) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end Scales

/-- The transports of the averages of a field along the chains form a family of steps. -/
theorem TransportRule.isChainSteps_chainStep {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {S : Scales} (𝔱 : TransportRule G S) (hr : G.IsLogRadius r) (F : GField G S.size) :
    S.IsChainSteps (𝔱.chainStep hr F) :=
  ⟨fun hn h c ↦ 𝔱.chainStep_centre_of_lt hr F hn h c,
    fun hn h x ↦ 𝔱.chainStep_centre_cubeOf_of_le hr F hn h x⟩

/-! ### The axial gauge and the representative -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (𝔱 : TransportRule G S)
  (hr : G.IsLogRadius r)

/-- A fine field `F` **has the steps `a` along the chains** (Core, `def:axial-gauge` with the
right side `a`, for the rule `𝔱`): along the chain `x₀, …, x_j = y` of every point `x₀` of every
block `B^j(y)`, `y ∈ Γ_j`, the transports `M^n(F)_𝔱(x_{n+1}, x_n)`, `n < j`, are `a n x₀`.  The
index `j` of the block of `x₀` is upstream's scale `j(x₀) = D.toDomSeq.sc x₀` (see the module
docstring).  The two gauges of the Core are `IsAxialGaugeOf` and `IsAxialGauge`. -/
def HasChainSteps (a : ℕ → Site S.size → G.carrier) (F : GField G S.size) : Prop :=
  ∀ x : Site S.size, ∀ n < D.toDomSeq.sc x, 𝔱.chainStep hr F n x = a n x

/-- `F` is **in the axial gauge of `F₀`** (Core, `def:axial-gauge`, `eq:axial-gauge`): the
transports of the averages of `F` along the chains of the blocks of the determining set are those
of `F₀`. -/
def IsAxialGaugeOf (F₀ F : GField G S.size) : Prop :=
  D.HasChainSteps 𝔱 hr (𝔱.chainStep hr F₀) F

/-- `F` is **in the axial gauge** (Core, `def:axial-gauge`, with the right side `1`): the
transports of the averages of `F` along the chains of the blocks of the determining set are
trivial. -/
def IsAxialGauge (F : GField G S.size) : Prop :=
  D.HasChainSteps 𝔱 hr 1 F

/-- `IsAxialGauge` unfolded. -/
theorem isAxialGauge_iff {F : GField G S.size} :
    D.IsAxialGauge 𝔱 hr F ↔ ∀ x : Site S.size, ∀ n < D.toDomSeq.sc x, 𝔱.chainStep hr F n x = 1 :=
  .rfl

variable {D 𝔱 hr} in
/-- **The axial gauge of a field in the axial gauge is the axial gauge** (Core, `def:axial-gauge`,
`eq:axial-gauge`): if `F₀` is in the axial gauge, the transports of its averages along the chains
are trivial, so that `F` has those of `F₀` iff they are trivial.  Upstream's form, relative to a
configuration, is `CoreLean.RetainedGauge.InAxialGauge.inAxialGauge_iff`. -/
theorem IsAxialGauge.isAxialGaugeOf_iff {F₀ F : GField G S.size} (h₀ : D.IsAxialGauge 𝔱 hr F₀) :
    D.IsAxialGaugeOf 𝔱 hr F₀ F ↔ D.IsAxialGauge 𝔱 hr F := by
  simp only [IsAxialGaugeOf, IsAxialGauge, HasChainSteps] at h₀ ⊢
  exact forall_congr' fun x ↦ forall₂_congr fun n hn ↦ by rw [h₀ x n hn]

variable {D 𝔱 hr} in
/-- **A field in the axial gauge of a sequence is in that of a sequence with smaller domains**
(Core, the proof of `lem:localised-background`: "the blocks of this sequence are blocks of the new
one or lie in them with the beginnings of their chains"): if `Ω'_j ⊆ Ω_j` for all `j`, the chain
of a site for `{Ω'_j}` is the beginning of its chain for `{Ω_j}`. -/
theorem IsAxialGauge.of_Ω_subset
    {F : GField G S.size} (h : D.IsAxialGauge 𝔱 hr F) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) : D'.IsAxialGauge 𝔱 hr F :=
  fun x m hm ↦ h x m
    (hm.trans_le ((D.toDomSeq.mem_iff _ _).1 (hΩ _ ((D'.toDomSeq.mem_iff _ _).2 le_rfl))))

/-- **The trivial field is in the axial gauge** of every rule which transports the trivial field
trivially (`TransportRule.TransportsOne`), such as the mean and the axial rules: its averages are
trivial (`fieldAverage_one`). -/
theorem isAxialGauge_one (h𝔱 : 𝔱.TransportsOne) :
    D.IsAxialGauge 𝔱 hr 1 := fun x n _ ↦ by
  unfold TransportRule.chainStep
  split_ifs with h
  · rw [fieldAverage_one]
    exact h𝔱 n h _
  · rfl

/-- The fields with given steps form a Borel set. -/
theorem measurableSet_hasChainSteps (a : ℕ → Site S.size → G.carrier) :
    MeasurableSet {F : GField G S.size | D.HasChainSteps 𝔱 hr a F} := by
  simp only [HasChainSteps, Set.ofPred_forall]
  refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact 𝔱.measurable_chainStep hr n x (measurableSet_singleton _)

/-- The fields in the axial gauge form a Borel set. -/
theorem measurableSet_isAxialGauge :
    MeasurableSet {F : GField G S.size | D.IsAxialGauge 𝔱 hr F} :=
  D.measurableSet_hasChainSteps 𝔱 hr 1

/-- The pairs `(F₀, F)` with `F` in the axial gauge of `F₀` form a Borel set. -/
theorem measurableSet_isAxialGaugeOf :
    MeasurableSet {p : GField G S.size × GField G S.size | D.IsAxialGaugeOf 𝔱 hr p.1 p.2} := by
  simp only [IsAxialGaugeOf, HasChainSteps, Set.ofPred_forall]
  refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_eq_fun ((𝔱.measurable_chainStep hr n x).comp measurable_snd)
    ((𝔱.measurable_chainStep hr n x).comp measurable_fst)

/-- The value at the level `n` of the chain of a fine site of the transformation which gives `F`
the steps `a`: `eq:axial-transformation` along the chain, upstream's `CoreLean.Axial.rep` with the
values `1` from the level `j` on. -/
def axialRepAt (a : ℕ → Site S.size → G.carrier) (F : GField G S.size) (j n : ℕ)
    (x : Site S.size) : G.carrier :=
  Axial.rep (X := fun _ ↦ Site S.size) j (fun _ ↦ id) (fun _ _ ↦ 1) a
    (fun m ↦ 𝔱.chainStep hr F m) n x

/-- **The transformation which gives a field the steps `a`** (Core, `lem:axial-representative`,
`eq:axial-transformation`): at a site `x₀` of a block `B^j(y)`, `y ∈ Γ_j`, with the chain
`x₀, …, x_j = y`, it is `u(x_j) = 1`, `u(x_n) = (a n x₀)⁻¹ u(x_{n+1}) M^n(F)_𝔱(x_{n+1}, x_n)`. -/
def axialRepTo (a : ℕ → Site S.size → G.carrier) (F : GField G S.size) :
    GaugeTransform G.carrier S.size :=
  GaugeTransform.ofFun fun x ↦ axialRepAt 𝔱 hr a F (D.toDomSeq.sc x) 0 x

/-- **The representative of `F` in the axial gauge of `F₀`** (Core, `lem:axial-representative`,
`eq:axial-transformation`): the transformation of `𝒢_𝐁` which puts `F` in the axial gauge of
`F₀`. -/
def axialRepOf (F₀ F : GField G S.size) : GaugeTransform G.carrier S.size :=
  D.axialRepTo 𝔱 hr (𝔱.chainStep hr F₀) F

/-- **The transformation to the axial gauge** (Core, `lem:axial-representative` with the right
side `1`, `eq:axial-transformation`): `u(x_j) = 1`, `u(x_n) = u(x_{n+1}) M^n(F)_𝔱(x_{n+1}, x_n)`
along the chain of a site of a block `B^j(y)`. -/
def axialRep (F : GField G S.size) : GaugeTransform G.carrier S.size :=
  D.axialRepTo 𝔱 hr 1 F

variable {D 𝔱 hr} {a : ℕ → Site S.size → G.carrier}

/-- Below the top level `j`, `eq:axial-transformation`: `u(x_n) = a_n⁻¹ u(x_{n+1}) M^n(F)_𝔱`. -/
theorem axialRepAt_of_lt {F : GField G S.size} {j n : ℕ} (h : n < j) (x : Site S.size) :
    axialRepAt 𝔱 hr a F j n x =
      (a n x)⁻¹ * axialRepAt 𝔱 hr a F j (n + 1) x * 𝔱.chainStep hr F n x := by
  rw [axialRepAt, Axial.rep_of_lt h]
  rfl

/-- From the top level `j` on, the representative is `1`. -/
theorem axialRepAt_of_ge {F : GField G S.size} {j n : ℕ} (h : j ≤ n) (x : Site S.size) :
    axialRepAt 𝔱 hr a F j n x = 1 := by
  rw [axialRepAt, Axial.rep_of_ge h]

/-- `axialRepAt` from the level `n` on reads only the steps of the orders `m ≥ n`. -/
theorem axialRepAt_congr {a' : ℕ → Site S.size → G.carrier} {F F' : GField G S.size} {j n : ℕ}
    {x y : Site S.size} (ha : ∀ m, n ≤ m → m < j → a m x = a' m y)
    (h : ∀ m, n ≤ m → m < j → 𝔱.chainStep hr F m x = 𝔱.chainStep hr F' m y) :
    axialRepAt 𝔱 hr a F j n x = axialRepAt 𝔱 hr a' F' j n y := by
  induction hd : j - n generalizing n with
  | zero => rw [axialRepAt_of_ge (by omega), axialRepAt_of_ge (by omega)]
  | succ d ih =>
    rw [axialRepAt_of_lt (n := n) (by omega), axialRepAt_of_lt (n := n) (by omega),
      ha n le_rfl (by omega), h n le_rfl (by omega),
      ih (n := n + 1) (fun m hm hmj ↦ ha m (by omega) hmj) (fun m hm hmj ↦ h m (by omega) hmj)
        (by omega)]

/-- Below a level `n` at which the steps of `F` and `a` are trivial, `axialRepAt` is its value at
`n`. -/
theorem axialRepAt_eq_of_forall_lt {F : GField G S.size} {j n : ℕ} {x : Site S.size}
    (ha : ∀ m < n, a m x = 1) (h : ∀ m < n, 𝔱.chainStep hr F m x = 1) {m : ℕ} (hm : m ≤ n) :
    axialRepAt 𝔱 hr a F j m x = axialRepAt 𝔱 hr a F j n x := by
  induction hd : n - m generalizing m with
  | zero => rw [show m = n by omega]
  | succ d ih =>
    by_cases hj : m < j
    · rw [axialRepAt_of_lt hj, ha m (by omega), h m (by omega), inv_one, one_mul, mul_one,
        ih (m := m + 1) (by omega) (by omega)]
    · rw [axialRepAt_of_ge (n := m) (by omega), axialRepAt_of_ge (n := n) (by omega)]

/-- The scale of the centre of the cell of a scale `n ≤ j(x)` of a site `x` is `j(x)`: the cell
lies in the block of `x`. -/
theorem sc_centre_cubeOf {n : ℕ} {x : Site S.size} (h : n ≤ D.toDomSeq.sc x) :
    D.toDomSeq.sc ((S.cells n (h.trans (D.toDomSeq.sc_le x))).centre
      ((S.cells n (h.trans (D.toDomSeq.sc_le x))).cubeOf x)) = D.toDomSeq.sc x := by
  have hk := D.toDomSeq.sc_le x
  refine (D.cubeOf_mem_layer_iff (hj := hk).1 ?_).symm
  rw [Scales.cubeOf_centre_cubeOf _ hk h]
  exact D.cubeOf_mem_layer_iff.2 rfl

/-- At the centre of the cell of scale `n ≤ j(x)` of a site `x`, the transformation is
`axialRepAt` at the level `n` of `x`: the values at the different levels agree (the proof of
`lem:axial-representative`). -/
theorem axialRepTo_centre_cubeOf (ha : S.IsChainSteps a) (F : GField G S.size) {n : ℕ}
    {x : Site S.size} (h : n ≤ D.toDomSeq.sc x) :
    ⇑(D.axialRepTo 𝔱 hr a F) ((S.cells n (h.trans (D.toDomSeq.sc_le x))).centre
      ((S.cells n (h.trans (D.toDomSeq.sc_le x))).cubeOf x)) =
      axialRepAt 𝔱 hr a F (D.toDomSeq.sc x) n x := by
  have hn := h.trans (D.toDomSeq.sc_le x)
  simp only [axialRepTo, GaugeTransform.coe_ofFun]
  rw [sc_centre_cubeOf h, axialRepAt_eq_of_forall_lt (fun m hm ↦ ha.centre_of_lt hn hm _)
      (fun m hm ↦ 𝔱.chainStep_centre_of_lt hr F hn hm _) (Nat.zero_le n)]
  exact axialRepAt_congr (fun m hm _ ↦ ha.centre_cubeOf_of_le hn hm x)
    fun m hm _ ↦ 𝔱.chainStep_centre_cubeOf_of_le hr F hn hm x

/-- The transformation lies in `𝒢_𝐁`: it is `1` at the points of the determining set. -/
theorem axialRepTo_mem_detGauges (ha : S.IsChainSteps a) (F : GField G S.size) :
    D.axialRepTo 𝔱 hr a F ∈ D.detGauges G := by
  intro i hi y hy
  have hsc : D.toDomSeq.sc ((S.cells i hi).centre y) = i :=
    (D.mem_sdiff_iff_eq_sc.1 (D.mem_layer.1 hy)).symm
  simp only [axialRepTo, GaugeTransform.ofFun_apply, hsc]
  rw [axialRepAt_eq_of_forall_lt (n := i) (fun m hm ↦ ha.centre_of_lt hi hm y)
    (fun m hm ↦ 𝔱.chainStep_centre_of_lt hr F hi hm y) (Nat.zero_le i), axialRepAt_of_ge le_rfl]

/-- **Existence**: `F^u` has the steps `a` for `u = axialRepTo a F`. -/
theorem hasChainSteps_gauge_axialRepTo (ha : S.IsChainSteps a) (F : GField G S.size) :
    D.HasChainSteps 𝔱 hr a (F.gauge ⇑(D.axialRepTo 𝔱 hr a F)) := by
  intro x n hn
  have hk : D.toDomSeq.sc x ≤ S.k := D.toDomSeq.sc_le x
  rw [𝔱.chainStep_gauge hr F _ (n := n) (by omega), axialRepTo_centre_cubeOf ha F (n := n + 1) hn,
    axialRepTo_centre_cubeOf ha F hn.le, axialRepAt_of_lt hn]
  group

/-- **Uniqueness**: a transformation `u ∈ 𝒢_𝐁` which gives `F` the steps `a` is
`axialRepTo a F`. -/
theorem eq_axialRepTo_of_hasChainSteps_gauge {F : GField G S.size}
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G)
    (hF : D.HasChainSteps 𝔱 hr a (F.gauge ⇑u)) : u = D.axialRepTo 𝔱 hr a F := by
  refine GaugeTransform.ext fun x ↦ ?_
  set j := D.toDomSeq.sc x
  have hk : j ≤ S.k := D.toDomSeq.sc_le x
  -- along the chain of `x`, `u(x_n)` is `axialRepAt` at the level `n`, by downward induction
  have key : ∀ d n (hn : n ≤ j), j - n = d →
      ⇑u ((S.cells n (hn.trans hk)).centre ((S.cells n (hn.trans hk)).cubeOf x)) =
        axialRepAt 𝔱 hr a F j n x := by
    intro d
    induction d with
    | zero =>
      intro n hn hd
      obtain rfl : n = j := by omega
      rw [axialRepAt_of_ge le_rfl]
      have hlay : (S.cells j hk).cubeOf x ∈ D.layer j hk := by
        rw [D.mem_layer, D.mem_sdiff_iff_eq_sc, sc_centre_cubeOf le_rfl]
      exact hu j hk _ hlay
    | succ d ih =>
      intro n hn hd
      have h := hF x n (by omega)
      rw [𝔱.chainStep_gauge hr F _ (n := n) (by omega)] at h
      rw [axialRepAt_of_lt (n := n) (by omega), ← ih (n + 1) (by omega) (by omega), ← h]
      group
  have h0 := key j 0 (Nat.zero_le _) (Nat.sub_zero _)
  rw [Scales.centre_cubeOf_zero] at h0
  exact h0

/-- Exactly one `u ∈ 𝒢_𝐁` gives `F` the steps `a`. -/
theorem existsUnique_hasChainSteps_gauge (ha : S.IsChainSteps a) (F : GField G S.size) :
    ∃! u : GaugeTransform G.carrier S.size,
      u ∈ D.detGauges G ∧ D.HasChainSteps 𝔱 hr a (F.gauge ⇑u) :=
  ⟨D.axialRepTo 𝔱 hr a F, ⟨axialRepTo_mem_detGauges ha F, hasChainSteps_gauge_axialRepTo ha F⟩,
    fun _ hu ↦ eq_axialRepTo_of_hasChainSteps_gauge hu.1 hu.2⟩

/-- **Locality along the chains** (`lem:axial-representative`, "`u` on `B^j(y)` depends only on
`U` and `U₀` on the bonds of `B^j(y)`", in the form which does not involve the locality of the
averages and the transports): the value of the transformation at a site reads only the steps `a`
and the transports of `F` along the chain of the site. -/
theorem axialRepTo_apply_congr {a' : ℕ → Site S.size → G.carrier} {F F' : GField G S.size}
    {x : Site S.size} (ha : ∀ n < D.toDomSeq.sc x, a n x = a' n x)
    (h : ∀ n < D.toDomSeq.sc x, 𝔱.chainStep hr F n x = 𝔱.chainStep hr F' n x) :
    D.axialRepTo 𝔱 hr a F x = D.axialRepTo 𝔱 hr a' F' x :=
  axialRepAt_congr (fun m _ hm ↦ ha m hm) fun m _ hm ↦ h m hm

/-! #### The axial gauge of a field: `lem:axial-representative` -/

/-- **`lem:axial-representative`, existence**: the representative lies in `𝒢_𝐁`. -/
theorem axialRepOf_mem_detGauges (F₀ F : GField G S.size) :
    D.axialRepOf 𝔱 hr F₀ F ∈ D.detGauges G :=
  axialRepTo_mem_detGauges (𝔱.isChainSteps_chainStep hr F₀) F

/-- **`lem:axial-representative`, existence**: `F^u` is in the axial gauge of `F₀` for
`u = axialRepOf F₀ F`. -/
theorem isAxialGaugeOf_gauge_axialRepOf (F₀ F : GField G S.size) :
    D.IsAxialGaugeOf 𝔱 hr F₀ (F.gauge ⇑(D.axialRepOf 𝔱 hr F₀ F)) :=
  hasChainSteps_gauge_axialRepTo (𝔱.isChainSteps_chainStep hr F₀) F

/-- **`lem:axial-representative`, uniqueness**: a transformation `u ∈ 𝒢_𝐁` which puts `F` in the
axial gauge of `F₀` is `axialRepOf F₀ F`. -/
theorem eq_axialRepOf_of_isAxialGaugeOf_gauge {F₀ F : GField G S.size}
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G)
    (hF : D.IsAxialGaugeOf 𝔱 hr F₀ (F.gauge ⇑u)) : u = D.axialRepOf 𝔱 hr F₀ F :=
  eq_axialRepTo_of_hasChainSteps_gauge hu hF

/-- **`lem:axial-representative`**: exactly one `u ∈ 𝒢_𝐁` puts `F` in the axial gauge of `F₀`. -/
theorem existsUnique_isAxialGaugeOf_gauge (F₀ F : GField G S.size) :
    ∃! u : GaugeTransform G.carrier S.size,
      u ∈ D.detGauges G ∧ D.IsAxialGaugeOf 𝔱 hr F₀ (F.gauge ⇑u) :=
  existsUnique_hasChainSteps_gauge (𝔱.isChainSteps_chainStep hr F₀) F

/-- A gauge transform of a field in the axial gauge of `F₀` is in the axial gauge of the gauge
transform of `F₀`: both sides of `eq:axial-gauge` are conjugated by the same values. -/
theorem IsAxialGaugeOf.gauge {F₀ F : GField G S.size} (hF : D.IsAxialGaugeOf 𝔱 hr F₀ F)
    (w : Site S.size → G.carrier) : D.IsAxialGaugeOf 𝔱 hr (F₀.gauge w) (F.gauge w) := by
  intro x n hn
  have hk : n + 1 ≤ S.k := (Nat.succ_le_of_lt hn).trans (D.toDomSeq.sc_le x)
  rw [𝔱.chainStep_gauge hr F w hk, 𝔱.chainStep_gauge hr F₀ w hk, hF x n hn]

/-- **A gauge transformation constant along the chains preserves the axial gauge** (Core, the
proof of `lem:boundary-covariance`(i): "the transform by `ŵ` of a configuration in the axial gauge
is in the axial gauge, because `ŵ` is constant on the blocks of the points of the determining
set"): if `u` takes the same value at the points `x_{n+1}` and `x_n` of the chain of every fine
site `x`, for the orders `n < j(x)`, then the transform by `u` of a field in the axial gauge is in
the axial gauge.  The steps of the chain are conjugated by these values (`chainStep_gauge`). -/
theorem IsAxialGauge.gauge {F : GField G S.size} (hF : D.IsAxialGauge 𝔱 hr F)
    {u : Site S.size → G.carrier}
    (hu : ∀ x, ∀ n (hn : n < D.toDomSeq.sc x),
      u ((S.cells (n + 1) (hn.trans_le (D.toDomSeq.sc_le x))).centre
          ((S.cells (n + 1) (hn.trans_le (D.toDomSeq.sc_le x))).cubeOf x)) =
        u ((S.cells n (hn.trans_le (D.toDomSeq.sc_le x)).le).centre
          ((S.cells n (hn.trans_le (D.toDomSeq.sc_le x)).le).cubeOf x))) :
    D.IsAxialGauge 𝔱 hr (F.gauge u) := by
  rw [isAxialGauge_iff] at hF ⊢
  intro x n hn
  rw [𝔱.chainStep_gauge hr F u (hn.trans_le (D.toDomSeq.sc_le x)), hF x n hn, mul_one, hu x n hn,
    mul_inv_cancel]

/-- **`lem:axial-representative`, covariance**: for every gauge transformation `w`, the
representative of `F^w` in the axial gauge of `F₀^w` is `w u w⁻¹`, `u` the representative of `F`
in the axial gauge of `F₀`.  The Core states it for `w` constant on the blocks `Δ(y)`, `y ∈ 𝐁`;
it holds for every `w` (as upstream's `CoreLean.Axial.axial_representative_covariant`). -/
theorem axialRepOf_gauge (F₀ F : GField G S.size) (w : GaugeTransform G.carrier S.size) :
    D.axialRepOf 𝔱 hr (F₀.gauge ⇑w) (F.gauge ⇑w) = w * D.axialRepOf 𝔱 hr F₀ F * w⁻¹ := by
  refine (eq_axialRepOf_of_isAxialGaugeOf_gauge ?_ ?_).symm
  · intro i hi y hy
    simp only [GaugeTransform.mul_apply, GaugeTransform.inv_apply,
      axialRepOf_mem_detGauges F₀ F i hi y hy, mul_one, mul_inv_cancel]
  · have h := (isAxialGaugeOf_gauge_axialRepOf (D := D) (𝔱 := 𝔱) (hr := hr) F₀ F).gauge ⇑w
    have e : ⇑(w * D.axialRepOf 𝔱 hr F₀ F * w⁻¹) * ⇑w = ⇑w * ⇑(D.axialRepOf 𝔱 hr F₀ F) := by
      rw [← GaugeTransform.coe_mul, inv_mul_cancel_right, GaugeTransform.coe_mul]
    rw [GField.gauge_gauge] at h
    rw [GField.gauge_gauge, e]
    exact h

/-- **`lem:axial-representative`, covariance**: the field `F^w` put in the axial gauge of `F₀^w`
is `(F^u)^w`, `F^u` being `F` put in the axial gauge of `F₀`. -/
theorem gauge_gauge_axialRepOf (F₀ F : GField G S.size) (w : GaugeTransform G.carrier S.size) :
    (F.gauge ⇑w).gauge ⇑(D.axialRepOf 𝔱 hr (F₀.gauge ⇑w) (F.gauge ⇑w)) =
      (F.gauge ⇑(D.axialRepOf 𝔱 hr F₀ F)).gauge ⇑w := by
  rw [axialRepOf_gauge, GField.gauge_gauge, GField.gauge_gauge, ← GaugeTransform.coe_mul,
    inv_mul_cancel_right, GaugeTransform.coe_mul]

/-- **The gauge fixing**: two fields in the axial gauge of `F₀` in one orbit of `𝒢_𝐁` are
equal. -/
theorem gauge_eq_self_of_isAxialGaugeOf {F₀ F : GField G S.size}
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G)
    (hF : D.IsAxialGaugeOf 𝔱 hr F₀ F) (hFu : D.IsAxialGaugeOf 𝔱 hr F₀ (F.gauge ⇑u)) :
    F.gauge ⇑u = F := by
  have h1 : D.axialRepOf 𝔱 hr F₀ F = 1 :=
    (eq_axialRepOf_of_isAxialGaugeOf_gauge (D.detGauges G).one_mem
      (by rwa [GaugeTransform.coe_one, GField.gauge_one])).symm
  rw [eq_axialRepOf_of_isAxialGaugeOf_gauge hu hFu, h1, GaugeTransform.coe_one]
  exact GField.gauge_one F

/-! #### The axial gauge with the right side `1` -/

/-- **`lem:axial-representative` with the right side `1`, existence**: `axialRep F ∈ 𝒢_𝐁`. -/
theorem axialRep_mem_detGauges (F : GField G S.size) : D.axialRep 𝔱 hr F ∈ D.detGauges G :=
  axialRepTo_mem_detGauges S.isChainSteps_one F

/-- **`lem:axial-representative` with the right side `1`, existence**: `F^u` is in the axial
gauge for `u = axialRep F`. -/
theorem isAxialGauge_gauge_axialRep (F : GField G S.size) :
    D.IsAxialGauge 𝔱 hr (F.gauge ⇑(D.axialRep 𝔱 hr F)) :=
  hasChainSteps_gauge_axialRepTo S.isChainSteps_one F

/-- **`lem:axial-representative` with the right side `1`, uniqueness**: a transformation
`u ∈ 𝒢_𝐁` which takes `F` to the axial gauge is `axialRep F`. -/
theorem eq_axialRep_of_isAxialGauge_gauge {F : GField G S.size}
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G)
    (hF : D.IsAxialGauge 𝔱 hr (F.gauge ⇑u)) : u = D.axialRep 𝔱 hr F :=
  eq_axialRepTo_of_hasChainSteps_gauge hu hF

/-- **`lem:axial-representative` with the right side `1`**: exactly one `u ∈ 𝒢_𝐁` takes `F` to
the axial gauge. -/
theorem existsUnique_isAxialGauge_gauge (F : GField G S.size) :
    ∃! u : GaugeTransform G.carrier S.size,
      u ∈ D.detGauges G ∧ D.IsAxialGauge 𝔱 hr (F.gauge ⇑u) :=
  existsUnique_hasChainSteps_gauge S.isChainSteps_one F

/-- A field in the axial gauge is its own representative: `axialRep F = 1`. -/
theorem axialRep_eq_one {F : GField G S.size} (hF : D.IsAxialGauge 𝔱 hr F) :
    D.axialRep 𝔱 hr F = 1 :=
  (eq_axialRep_of_isAxialGauge_gauge (D.detGauges G).one_mem
    (by rwa [GaugeTransform.coe_one, GField.gauge_one])).symm

/-- **The gauge fixing**: two fields in the axial gauge in one orbit of `𝒢_𝐁` are equal. -/
theorem gauge_eq_self_of_isAxialGauge {F : GField G S.size}
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) (hF : D.IsAxialGauge 𝔱 hr F)
    (hFu : D.IsAxialGauge 𝔱 hr (F.gauge ⇑u)) : F.gauge ⇑u = F := by
  rw [eq_axialRep_of_isAxialGauge_gauge hu hFu, axialRep_eq_one hF]
  exact GField.gauge_one F

end DomainSeq

end WilsonLoop

/-! ### Upstream's axial gauge relative to a configuration -/

namespace RetainedGauge

variable {N : ℕ} {S : Lattices.SeqDom} {t : TransportRule}
  {U₀ U₁ U : Config N (SequenceAverages.N0 S)}

/-- Every configuration is in the axial gauge of itself (Core, `def:axial-gauge`). -/
theorem InAxialGauge.refl (S : Lattices.SeqDom) (t : TransportRule)
    (U : Config N (SequenceAverages.N0 S)) :
    InAxialGauge S t U U :=
  fun _ _ _ _ _ _ ↦ rfl

/-- `U` is in the axial gauge of `U₀` iff `U₀` is in that of `U`: both say that the transports of
the averages of the two configurations from the parents agree on the determining blocks. -/
theorem InAxialGauge.symm (h : InAxialGauge S t U₀ U) : InAxialGauge S t U U₀ :=
  fun y j hj z hz x ↦ (h y j hj z hz x).symm

/-- Being in the axial gauge of one another is transitive. -/
theorem InAxialGauge.trans (h₁ : InAxialGauge S t U₀ U₁) (h₂ : InAxialGauge S t U₁ U) :
    InAxialGauge S t U₀ U :=
  fun y j hj z hz x ↦ (h₂ y j hj z hz x).trans (h₁ y j hj z hz x)

/-- **The axial gauge of a configuration in the axial gauge of `U₁` is the axial gauge of `U₁`**
(Core, `def:axial-gauge`; upstream's form of `DomainSeq.IsAxialGauge.isAxialGaugeOf_iff`): if
`U₀` is in the axial gauge of `U₁`, a configuration is in the axial gauge of `U₀` iff it is in
that of `U₁`.  At `U₁ = 1` this is the axial gauge of the mean rule, in which our minimal
configurations are taken. -/
theorem InAxialGauge.inAxialGauge_iff (h : InAxialGauge S t U₁ U₀) :
    InAxialGauge S t U₀ U ↔ InAxialGauge S t U₁ U :=
  ⟨h.trans, h.symm.trans⟩

end RetainedGauge

end CoreLean
