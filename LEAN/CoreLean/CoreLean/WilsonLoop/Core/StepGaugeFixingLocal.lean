module

public import CoreLean.WilsonLoop.Core.BallCubes
public import CoreLean.WilsonLoop.Core.CellCentreBall
public import CoreLean.WilsonLoop.Core.GaugeFixingTermLocality
public import CoreLean.WilsonLoop.Core.StepGaugeFixingSetting
public import CoreLean.WilsonLoop.Core.StepLocalTerms

/-!
# The gauge fixing of a step as a sum of local functions of the domains

The proof of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The
gauge fixing and the Jacobian") writes the gauge fixing `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})` of a step as
the sum over the points `y ∈ Γ_{n+1}` of the functions
`G_y(A) = Σ_{x ∈ B¹(y) \ {y}} a((e^{iB'}V^{(n)})(y, x) V^{(n)}(y, x)^{-1})`, each local in the union
`Y_y` of the cubes of `π_n` which meet the open ball of radius `M a_n / 2` about `y`, at most `2⁴`
cubes; collecting the points with the same union gives the functions `G_Y` of the domains, with at
most `C M⁴` points for each `Y`.

This file defines the unions `Y_y` (`Scales.gaugeFixingCubes`), states the functions of the points
(`DomainSeq.IsStepGaugeFixingPointTerms`, `DomainSeq.exists_stepGaugeFixingPointTerms`) and
collects them into the functions of the domains (`DomainSeq.stepGaugeFixingDomainTerms`), which
proves `DomainSeq.exists_stepGaugeFixing_eq_sum`.

## Main definitions

* `Scales.gaugeFixingCubes S e n he hn y`: the union `Y_y` of the cubes of `π_n` (the grid of side
  `M a_n = L^{e+n} a₀`) near the point `y` of `T^{(n+1)}`; `Scales.gaugeFixingDomain`, the same as
  a domain.  Upstream's unions `CoreLean.WalkFamilies.yUnion` (`RemUnions.lean`) carry the same
  ball with the cells `StepCubes.ballCells`, always `2⁴` of them; for `D.toSeqDom` they contain
  the cubes of `Y_y` and are in general more, and the bridge to upstream is through the ball
  (`DomainSeq.dist_ef_levelPoint_lt_iff`).
* `Scales.gaugeFixingRadius S e n`: the radius `(L^{e+n} - 1)/2` of the `ℓ^∞`-ball of `Y_y`,
  upstream's half side `Blocks.half L (e + n)` of the cells of the order `e + n`.
* `DomainSeq.IsStepGaugeFixingPointTerms`: functions `G_y` of the points of `T^{(n+1)}`, local in
  `Y_y`, holomorphic and bounded on a polydisc, which sum over `Γ_{n+1}` to the gauge fixing.
* `DomainSeq.stepGaugeFixingDomainTerms`: `G_Y = Σ_{y ∈ Γ_{n+1}, Y_y = Y} G_y`.

## Main statements

* `Scales.card_gaugeFixingCubes_le`, `Scales.isConn_gaugeFixingCubes`,
  `Scales.linSize_gaugeFixingCubes_le`, `Scales.mem_unionSites_gaugeFixingCubes`: `Y_y` is a
  polymer of at most `2⁴` cubes with `d ≤ 15`, and contains the sites within `(L^{e+n} - 1)/2` of
  `y` (upstream's `card_yUnion_le`, `yUnion_ball`).
* `DomainSeq.dist_ef_levelPoint_lt_iff`,
  `DomainSeq.mem_unionSites_gaugeFixingCubes_of_dist_lt`: upstream's open ball of the radius
  `M a_n / 2` about the point of `y` is the `ℓ^∞`-ball of the radius `(L^{e+n} - 1)/2` about its
  centre, and at a smaller block size it lies in `Y_y`.
* `Scales.card_filter_gaugeFixingCubes_eq_le`: at most `2⁴ M⁴` points `y` have `Y_y = Y`
  (upstream's `card_yUnion_filter_le'`), from the general count
  `CubeGrid.card_filter_subset_le_of_centre_mem`.
* `DomainSeq.IsStepGaugeFixingPointTerms.norm_stepGaugeFixingDomainTerms_le`: `|G_Y| ≤ 2⁴ C M⁴`.
* `DomainSeq.IsStepGaugeFixingPointTerms.isStepGaugeFixingTerms`: the functions `G_Y` of the
  domains have the properties of `DomainSeq.IsStepGaugeFixingTerms`, with the bound `2⁴ C M⁴`.
* `DomainSeq.centre_cast_mem_unionSites_gaugeFixingCubes`: the points of `T^{(n)}` within
  `(M - 1)/2` of `L y` lie in `Y_y`.
* `DomainSeq.dependsOn_stepGaugeFixingPointTerm`: for `M ≥ 15 L` the function of a point at every
  setting depends on the values of `A` in `Y_y` only (`RetainedUnit.gaugeYW_congr_of_dinf_le`).
* `DomainSeq.exists_analyticOnNhd_and_norm_le_stepGaugeFixingPointTerm`: the functions of the
  points at a setting of the step are holomorphic and bounded on a polydisc of a radius uniform in
  `M` (stated, not proved; upstream's `gaugeY_Y` is to discharge it).
* `DomainSeq.exists_stepGaugeFixingPointTerms`: the functions of the points exist, from these
  statements and the sum of `Core/StepGaugeFixingSetting.lean`.
* `DomainSeq.exists_stepGaugeFixing_eq_sum`: the gauge fixing as a sum of local functions of the
  domains.

## Implementation notes

* **The name.**  "Block" means the blocks `B(y)` of side `L` in this tree (`blockIdx`,
  `blockConst`); the unions `Y_y` are named after the gauge fixing, as `CubeGrid.jacobianCubes`
  (the unions `X_c` of the Jacobian) after theirs.
* **The ball.**  The open ball of radius `M a_n / 2 = L^{e+n} a₀ / 2` about `y` contains the sites
  within the `ℓ^∞`-distance `(L^{e+n} - 1) / 2` of `y` (`Scales.dist_emb_lt_pow_iff`), and a cube
  meets it iff it contains such a site (`CubeGrid.ballCubes`, see its module docstring).
* **The setting.**  The structures read the points `Γ_{n+1}` of `Ω_{n+1}` and the gauge fixing of
  the sequence `D`, and assume nothing of its Dirichlet domain; only the existence statements are
  in the torus setting of a step (`DomainSeq.IsStepSetting`).  In the setting on a support
  (Core `def:step-setting` with `W_s ⊇ W` and a proper Dirichlet domain), `lem:remainder-local`
  takes the quadruples on `Y ∩ W`; that dependence is not stated here.
* **The block size.**  `exists_stepGaugeFixing_eq_sum` asks `M_c ≥ 2` on top of the block size of
  the functions of the points, so that `M = L^e ≥ L`: then the points of `T^{(n+1)}` are centres of
  cubes of a grid finer than `π_n`, and each cube of `π_n` contains `L^{4(e-1)}` of them.  The
  block size is existential, so this does not weaken the statement.

## References

* Balaban Core, `lem:remainder-local` and its proof, `eq:gauge-fixing-function`, `lem:pair-terms`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup Blocks

namespace Scales

variable (S : Scales) (e n : ℕ) (he : e + n ≤ S.mT + S.k) (hn : n + 1 ≤ S.k)

/-- **The radius of the ball of `Y_y`**: `(L^{e+n} - 1)/2`, upstream's half side
`Blocks.half L (e + n)` of the cells of the order `e + n`; the sites within it of a site are those
of the open ball of the radius `M a_n / 2 = L^{e+n} a₀ / 2` (`Scales.dist_emb_lt_pow_iff`). -/
def gaugeFixingRadius : ℕ := Blocks.half S.L (e + n)

/-- **The union `Y_y` of the cubes near a point of `T^{(n+1)}`** (Balaban Core, the proof of
`lem:remainder-local`, "The gauge fixing and the Jacobian"): the cubes of the grid `π_n` of side
`M a_n = L^{e+n} a₀` which meet the open ball of radius `M a_n / 2` about the point `y`, that is,
which contain a site within the `ℓ^∞`-distance `(L^{e+n} - 1) / 2` of `y`.  Upstream's
`CoreLean.WalkFamilies.yUnion` carries the same ball with more cells in general (see the module
docstring). -/
def gaugeFixingCubes (y : (S.cells (n + 1) hn).Idx) : Finset (S.grid (e + n) he).Idx :=
  (S.grid (e + n) he).ballCubes ((S.cells (n + 1) hn).centre y) (S.gaugeFixingRadius e n)

/-- `Y_y` is a domain: the cubes which meet a ball form a polymer (`CubeGrid.isConn_ballCubes`). -/
def gaugeFixingDomain (y : (S.cells (n + 1) hn).Idx) : Cubes.domains (S.grid (e + n) he).num :=
  ⟨S.gaugeFixingCubes e n he hn y, Cubes.mem_domains.2 CubeGrid.isConn_ballCubes⟩

variable {S e n he hn}

@[simp]
theorem coe_gaugeFixingDomain (y : (S.cells (n + 1) hn).Idx) :
    (S.gaugeFixingDomain e n he hn y : Finset (S.grid (e + n) he).Idx) =
      S.gaugeFixingCubes e n he hn y :=
  rfl

theorem gaugeFixingDomain_eq_iff {y : (S.cells (n + 1) hn).Idx}
    {Y : Cubes.domains (S.grid (e + n) he).num} :
    S.gaugeFixingDomain e n he hn y = Y ↔ S.gaugeFixingCubes e n he hn y = Y :=
  Subtype.ext_iff

/-- The diameter `L^{e+n} - 1` of the ball of `Y_y` is less than the side `L^{e+n}` of the cubes
of `π_n`. -/
theorem two_mul_gaugeFixingRadius_lt :
    2 * S.gaugeFixingRadius e n < (S.grid (e + n) he).side := by
  have := Blocks.two_half_add_one S.odd_L (e + n)
  change 2 * Blocks.half S.L (e + n) < S.L ^ (e + n)
  omega

/-- The radius of the ball of `Y_y` is monotone in the exponent `e` of the block size
(`Blocks.half_mono`). -/
theorem gaugeFixingRadius_mono {e' : ℕ} (h : e' ≤ e) :
    S.gaugeFixingRadius e' n ≤ S.gaugeFixingRadius e n :=
  Blocks.half_mono S.L (by omega)

/-- **`Y_y` contains the sites near `y`**: the sites within the `ℓ^∞`-distance `(L^{e+n} - 1)/2`
of `y` (upstream's `yUnion_ball`). -/
theorem mem_unionSites_gaugeFixingCubes {y : (S.cells (n + 1) hn).Idx} {x : Site S.size}
    (h : dinf x ((S.cells (n + 1) hn).centre y) ≤ S.gaugeFixingRadius e n) :
    x ∈ (S.grid (e + n) he).unionSites (S.gaugeFixingCubes e n he hn y) :=
  CubeGrid.mem_unionSites_ballCubes h

/-- The point `y` lies in the union of the cubes of `Y_y`. -/
theorem centre_mem_unionSites_gaugeFixingCubes (y : (S.cells (n + 1) hn).Idx) :
    (S.cells (n + 1) hn).centre y ∈
      (S.grid (e + n) he).unionSites (S.gaugeFixingCubes e n he hn y) :=
  mem_unionSites_gaugeFixingCubes (by simp)

/-- **`Y_y` is a polymer** (`CubeGrid.isConn_ballCubes`). -/
theorem isConn_gaugeFixingCubes (y : (S.cells (n + 1) hn).Idx) :
    Cubes.IsConn (S.gaugeFixingCubes e n he hn y) :=
  CubeGrid.isConn_ballCubes

/-- **`Y_y` has at most `2⁴` cubes** (`CubeGrid.card_ballCubes_le`; upstream's
`card_yUnion_le`). -/
theorem card_gaugeFixingCubes_le (y : (S.cells (n + 1) hn).Idx) :
    #(S.gaugeFixingCubes e n he hn y) ≤ 2 ^ 4 :=
  CubeGrid.card_ballCubes_le two_mul_gaugeFixingRadius_lt

/-- **`d_n(Y_y) ≤ 15`** (`CubeGrid.linSize_ballCubes_le`). -/
theorem linSize_gaugeFixingCubes_le (y : (S.cells (n + 1) hn).Idx) :
    (S.grid (e + n) he).linSize (S.gaugeFixingCubes e n he hn y) ≤ 15 :=
  CubeGrid.linSize_ballCubes_le two_mul_gaugeFixingRadius_lt

/-- **At most `2⁴ M⁴` points of `T^{(n+1)}` have the same union `Y_y`**, for `M = L^e ≥ L`
(upstream's `card_yUnion_filter_le'`): they lie in `Y_y`, a union of at most `2⁴` cubes of side
`L^{e+n}`, each of which has `L^{4(e-1)}` points of `T^{(n+1)}`
(`CubeGrid.card_filter_subset_le_of_centre_mem`). -/
theorem card_filter_gaugeFixingCubes_eq_le (he1 : 1 ≤ e) (P : Finset (S.cells (n + 1) hn).Idx)
    (Y : Finset (S.grid (e + n) he).Idx) :
    #{y ∈ P | S.gaugeFixingCubes e n he hn y = Y} ≤ 2 ^ 4 * (S.L ^ e) ^ 4 := by
  obtain h | ⟨y₀, hy₀⟩ := (P.filter fun y ↦ S.gaugeFixingCubes e n he hn y = Y).eq_empty_or_nonempty
  · simp [h]
  obtain ⟨-, rfl⟩ := mem_filter.1 hy₀
  refine (card_le_card (monotone_filter_right _ fun y _ hy ↦ hy.le)).trans <|
    (CubeGrid.card_filter_subset_le_of_centre_mem (pow_dvd_pow S.L (by omega))
      (fun y _ ↦ centre_mem_unionSites_gaugeFixingCubes y) _).trans <|
    Nat.mul_le_mul (card_gaugeFixingCubes_le y₀) (Nat.pow_le_pow_left ?_ 4)
  refine Nat.div_le_of_le_mul ?_
  change S.L ^ (e + n) ≤ S.L ^ (n + 1) * S.L ^ e
  rw [← pow_add]
  exact Nat.pow_le_pow_right S.L_pos (by omega)

end Scales

namespace DomainSeq

section Ball

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {n : ℕ}

/-- **Upstream's ball about a point of `T^{(n+1)}` is the `ℓ^∞`-ball of the radius
`(L^{e+n} - 1)/2` about its centre**: for a sequence of domains with the block size `M = L^e`, a
fine site `z` is in the open ball of the radius `M a_n / 2` about upstream's point
`levelPoint (n + 1) y` of `D.toSeqDom` (the ball of upstream's `WalkFamilies.gaugeY_Y` and
`yUnion_ball`) iff it is within `(L^{e+n} - 1)/2` of the centre of the cell of `y`. -/
theorem dist_ef_levelPoint_lt_iff (D : DomainSeq S e he R) (hn : n + 1 ≤ S.k)
    (y : Site (S.cellNum (n + 1))) (z : Site (SequenceAverages.N0 D.toSeqDom)) :
    dist (D.toSeqDom.ef z) (RetainedGauge.levelPoint D.toSeqDom (n + 1)
        (y.cast (D.cellNum_eq_nn hn))) <
      ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) * Lattices.sp D.toSeqDom.L D.toSeqDom.k n / 2 ↔
      dinf (z.cast D.size_eq_N0.symm) ((S.cells (n + 1) hn).centre y) ≤
        S.gaugeFixingRadius e n := by
  have hr : ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) * Lattices.sp D.toSeqDom.L D.toSeqDom.k n =
      (S.L : ℝ) ^ (e + n) * S.spacing 0 := by
    change ((S.L ^ e : ℕ) : ℝ) * Lattices.sp S.L S.k n = _
    rw [Scales.sp_eq_spacing, S.spacing_eq_pow_mul, Nat.cast_pow, ← mul_assoc, ← pow_add]
  rw [D.ef_eq_emb, D.levelPoint_cast hn, hr]
  exact Scales.dist_emb_lt_pow_iff _ _ _ _

/-- **Upstream's ball at a smaller block size lies in `Y_y`**: for the sequence regarded with the
block size `L^m`, `m ≤ e` (in particular the walk sequence of `M/L`), the fine sites in the open
ball of the radius `L^m a_n / 2` about upstream's point of `y` are sites of the union `Y_y` of the
cubes of `π_n` near `y` (`mem_unionSites_gaugeFixingCubes`). -/
theorem mem_unionSites_gaugeFixingCubes_of_dist_lt (D : DomainSeq S e he R) (hn : n + 1 ≤ S.k)
    {m : ℕ} (hm : m ≤ e) (y : Site (S.cellNum (n + 1)))
    {z : Site (SequenceAverages.N0 (D.reblock m hm).toSeqDom)}
    (hz : dist ((D.reblock m hm).toSeqDom.ef z) (RetainedGauge.levelPoint (D.reblock m hm).toSeqDom
        (n + 1) (y.cast ((D.reblock m hm).cellNum_eq_nn hn))) <
      (((D.reblock m hm).toSeqDom.L ^ (D.reblock m hm).toSeqDom.mM : ℕ) : ℝ) *
        Lattices.sp (D.reblock m hm).toSeqDom.L (D.reblock m hm).toSeqDom.k n / 2) :
    z.cast (D.reblock m hm).size_eq_N0.symm ∈
      (S.grid (e + n) (by omega)).unionSites (S.gaugeFixingCubes e n (by omega) hn y) := by
  exact Scales.mem_unionSites_gaugeFixingCubes
    ((((D.reblock m hm).dist_ef_levelPoint_lt_iff hn y z).1 hz).trans
      (Scales.gaugeFixingRadius_mono hm))

open SequenceAverages MultiscaleAverages in
/-- **The points of `T^{(n)}` near `L y` lie in `Y_y`**: a point `w` of upstream's lattice
`T^{(n)}` with `2 |w - L y|_∞ < M = L^e`, `L y` the point of `T^{(n)}` of a point `y` of
`T^{(n+1)}` (upstream's `up`), is at the distance `|w - L y|_∞ a_n < M a_n / 2` from `y`, so that
the centre of its cell lies in the union `Y_y` of the cubes of `π_n` near `y`
(`dist_ef_levelPoint_lt_iff`). -/
theorem centre_cast_mem_unionSites_gaugeFixingCubes (D : DomainSeq S e he R) (hn : n + 1 ≤ S.k)
    (y : Site (S.cellNum (n + 1))) (w : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n))
    (hw : 2 * dinf w (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
      (y.cast (D.cellNum_eq_nn hn))) < S.L ^ e) :
    (S.cells n (by omega)).centre (w.cast (D.cellNum_eq_nn (by omega)).symm) ∈
      (S.grid (e + n) (by omega)).unionSites (S.gaugeFixingCubes e n (by omega) hn y) := by
  set x := (S.cells n (by omega)).centre (w.cast (D.cellNum_eq_nn (by omega)).symm)
  have h := (D.dist_ef_levelPoint_lt_iff hn y (x.cast D.size_eq_N0)).1
  rw [Site.cast_symm_cast] at h
  refine Scales.mem_unionSites_gaugeFixingCubes (h ?_)
  have hx : D.toSeqDom.ef (x.cast D.size_eq_N0) = RetainedGauge.levelPoint D.toSeqDom n w := by
    have := D.levelPoint_cast (by omega : n ≤ S.k) (w.cast (D.cellNum_eq_nn (by omega)).symm)
    rw [Site.cast_cast_symm] at this
    rw [D.ef_eq_emb, Site.cast_symm_cast]
    exact this.symm
  rw [hx, ← RetainedGauge.levelPoint_up D.toSeqDom (by simpa using hn),
    RetainedUnit.dist_levelPoint D.toSeqDom (by simp; omega)]
  have hsp : 0 < Lattices.sp D.toSeqDom.L D.toSeqDom.k n := Lattices.sp_pos D.toSeqDom.Lpos n
  have hw' : (2 * dinf w (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
      (y.cast (D.cellNum_eq_nn hn))) : ℝ) < ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) := by
    exact_mod_cast hw
  push_cast at hw' ⊢
  nlinarith

end Ball

section Terms

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Points

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The gauge fixing of a step as a sum of local functions of the points** (Balaban Core, the
proof of `lem:remainder-local`, "The gauge fixing and the Jacobian"), on the polydisc
`‖A‖_∞ < ρ`: functions `G_y` of the `𝔤^c`-valued functions `A` on `𝖻^*(𝒪)`, for the points `y` of
`T^{(n+1)}`, which depend on the values of `A` at the bonds in the union `Y_y` of the cubes near `y`
only (`Scales.gaugeFixingCubes`), are holomorphic and bounded by `C` on the polydisc, and at real
`A` sum over the points `y ∈ Γ_{n+1}` to the gauge fixing `𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})`
(`stepGaugeFixing`). -/
structure IsStepGaugeFixingPointTerms {r : ℝ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (hG : G.LieInput) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) (ρ C : ℝ)
    (Gy : (S.cells (n + 1) hn).Idx →
      ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ) : Prop where
  /-- `G_y` depends on the values of `A` at the bonds in `Y_y` only. -/
  dependsOn : ∀ y, DependsOn (Gy y)
    ((D.stepFluctGeometry n hn).bondsIn (S.gaugeFixingCubes e n (by omega) hn y) : Set _)
  /-- `G_y` is holomorphic on the polydisc. -/
  analyticOnNhd : ∀ y, AnalyticOnNhd ℂ (Gy y) (Metric.ball 0 ρ)
  /-- The bound `|G_y| ≤ C` on the polydisc. -/
  norm_le : ∀ y, ∀ A ∈ Metric.ball 0 ρ, ‖Gy y A‖ ≤ C
  /-- At real `A` of the polydisc the functions of the points of `Γ_{n+1}` sum to the gauge
  fixing. -/
  sum_eq : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < ρ →
    ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)), Gy y (fun b ↦ LieSpace.toLieC hG (A b)) =
      (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℂ)

variable (D : DomainSeq S e he R) {hG : G.LieInput} {n : ℕ} (hn : n + 1 ≤ S.k) in
/-- **The functions of the domains** (Balaban Core, the proof of `lem:remainder-local`):
`G_Y = Σ_{y ∈ Γ_{n+1}, Y_y = Y} G_y` for functions `G_y` of the points of `T^{(n+1)}`. -/
def stepGaugeFixingDomainTerms
    (Gy : (S.cells (n + 1) hn).Idx →
      ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ)
    (Y : Cubes.domains (S.grid (e + n) (by omega)).num)
    (A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) : ℂ :=
  ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)) with
    S.gaugeFixingDomain e n (by omega) hn y = Y, Gy y A

namespace IsStepGaugeFixingPointTerms

variable {r : ℝ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {hG : G.LieInput} {a₀v a₁v : ℝ}
  {n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {ρ C : ℝ}
  {Gy : (S.cells (n + 1) hn).Idx →
    ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ}

omit [NeZero N] [NeZero R] in
/-- **The bound of the functions of the domains**: `|G_Y| ≤ 2⁴ C M⁴`, since at most `2⁴ M⁴` points
`y` have `Y_y = Y` (`Scales.card_filter_gaugeFixingCubes_eq_le`). -/
theorem norm_stepGaugeFixingDomainTerms_le
    (h : D.IsStepGaugeFixingPointTerms hr hG a₀v a₁v n hn V ρ C Gy) (he1 : 1 ≤ e)
    (Y : Cubes.domains (S.grid (e + n) (by omega)).num)
    {A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG} (hA : A ∈ Metric.ball 0 ρ) :
    ‖D.stepGaugeFixingDomainTerms hn Gy Y A‖ ≤ 2 ^ 4 * C * ((S.L ^ e : ℕ) : ℝ) ^ 4 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.norm_le (fun _ ↦ 0) A hA)
  have hcard : #{y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)) |
      S.gaugeFixingDomain e n (by omega) hn y = Y} ≤ 2 ^ 4 * (S.L ^ e) ^ 4 := by
    simp only [Scales.gaugeFixingDomain_eq_iff]
    exact Scales.card_filter_gaugeFixingCubes_eq_le he1 _ _
  rw [stepGaugeFixingDomainTerms]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C fun y _ ↦ h.norm_le y A hA).trans ?_)
  rw [nsmul_eq_mul]
  calc _ ≤ ((2 ^ 4 * (S.L ^ e) ^ 4 : ℕ) : ℝ) * C :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hC
    _ = _ := by push_cast; ring

omit [NeZero N] [NeZero R] in
/-- **The functions of the points collected by domains** (Balaban Core, the proof of
`lem:remainder-local`): `G_Y = Σ_{y ∈ Γ_{n+1}, Y_y = Y} G_y` depends on `A` in `Y` only, is
holomorphic on the polydisc, vanishes unless `#(Y) ≤ 2⁴`, is bounded by `2⁴ C M⁴` (at most `2⁴M⁴`
points `y` have `Y_y = Y`, `Scales.card_filter_gaugeFixingCubes_eq_le`), and the functions of the
domains sum to the gauge fixing at real `A`. -/
theorem isStepGaugeFixingTerms (h : D.IsStepGaugeFixingPointTerms hr hG a₀v a₁v n hn V ρ C Gy)
    (he1 : 1 ≤ e) :
    D.IsStepGaugeFixingTerms hr hG a₀v a₁v n hn V ρ (2 ^ 4 * C * ((S.L ^ e : ℕ) : ℝ) ^ 4)
      (D.stepGaugeFixingDomainTerms hn Gy) where
  dependsOn Y := dependsOn_finsetSum _ fun y hy ↦ by
    rw [← (mem_filter.1 hy).2]
    exact h.dependsOn y
  analyticOnNhd Y := Finset.analyticOnNhd_fun_sum _ fun y _ ↦ h.analyticOnNhd y
  norm_le Y A hA := h.norm_stepGaugeFixingDomainTerms_le he1 Y hA
  eq_zero_of_card_lt Y hY := funext fun A ↦ sum_eq_zero fun y hy ↦ absurd
    ((mem_filter.1 hy).2 ▸ Scales.card_gaugeFixingCubes_le y) (not_le.2 hY)
  sum_eq A hA := by
    rw [← h.sum_eq A hA]
    exact sum_fiberwise _ _ _

end IsStepGaugeFixingPointTerms

end Points

open RetainedUnit SequenceAverages Lattices in
/-- **The functions of the points are holomorphic and bounded on a polydisc** (Balaban Core, the
proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": `G_y` is holomorphic in `A` on
`‖A‖_∞ < r_*` with `|G_y| ≤ C L⁴ ‖B'‖²_∞`): for a connected `G` and `L ≥ 28` there is a block size
`M_c` such that for the logarithm radius `r_G` there is a radius `ρ > 0`, depending on `G`, `L` and
`r_G` only, with the following property, for all numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` and
every block size `M = L^e ≥ M_c`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the
order `n` with `ε₁ ≤ ε₀`, at every setting `σ` of upstream's coordinates of the radius
`r_0(r_G/(16L))` which is the setting of the step at the background `U_{n+1}` of the mean rule, the
function `G_y = stepGaugeFixingPointTerm σ 1 y` of every point `y` is holomorphic on the polydisc
`‖A‖_∞ < ρ` and bounded there by `3 L⁴`.

The order of the binders records that `ρ` does not depend on `a^v_0, a^v_1, B₃` nor on the block
size.  Stated, not proved.

**The route.**  Off `Γ_{n+1}` the function is `0`.  On `Γ_{n+1}` it is upstream's
`CoreLean.RetainedUnit.gaugeY_Y` (`RemGaugeY.lean`, sorry-free): holomorphy and the bound
`3 (2h + 1)⁴ = 3 L⁴` of `gaugeY` at `(1 + 2L³C_b) ‖gA‖ < a_7` and
`(1 + 2L³C_b) ‖gA‖ + 2L³ C_ul ((1 + 2L³C_b) ‖gA‖)² ≤ c'`, at a configuration whose quadruple is
admissible for a family `𝔔` of the walk sequence with `𝔔 q 0 ⊆ QSmall G c 9 q`, on a set `Ys`
containing the ball of the radius `(M/L) a_n / 2` about `y`.  Its constants `c, C_b, c'` are chosen
before the sequence, from `G`, `h = (L - 1)/2` and `r_M = r_G/(16L)` only, so that `ρ`, chosen
from them, `a_7` and `C_ul`, is uniform in `M`; `‖lieCForm A‖ = ‖A‖` transfers the polydisc.
* *The admissibility.*  That of the background of the step for the walks of the sequence regarded
  with the block size `M/L` (`IsStepSetting.walkConfig_admissible_stepBackground_reblock`, for
  constants `W` of the walks with `LocalisationWalkConstants.AdmitsBackground`), on `Ys = univ`,
  so that the ball condition is void.
* *The order of the constants.*  The threshold `c` of `gaugeY_Y` depends on `r_M`, hence on `r`,
  while the constants `W` of the walks enter `M_c` (through `L·M_walk ≤ M`) and are chosen before
  `r`.  So fix `W` with `w ≥ max(w₀, 3)` before `r` (`w₀` of `exists_admitsBackground`), and after
  `r` shrink `W.cE` to `min(W.cE, c)`: `walkBlock` does not read `cE`, and the cutoff of
  `exists_admitsBackground` for the shrunk constants goes into `ε₀`.  Alternatively use the family
  with `𝔔 q 0 = QSmall G c 9 q` directly, since `gaugeY_Y` reads only `Φ ∈ 𝔔 q 0` on one cube.
* *The sign of `B₃`.*  The reblocked admissibility asks `0 ≤ B₃` and `ε₁ ≤ a^v_1`, while the
  statement is for all `B₃`: for `B₃ < 0` use the regularity with `max(B₃, 0) ε₁`
  (`IsStepSetting.mem_regularFields_max_stepBackgroundField`), which the reblocked lemma does not
  take yet; `ε₁ ≤ ε₀` gives `ε₁ ≤ a^v_1`.

Upstream's unions `yUnion` are not used: their cells `StepCubes.ballCells` are always `2⁴`, in
general more than the cubes of `Y_y`. -/
theorem exists_analyticOnNhd_and_norm_le_stepGaugeFixingPointTerm [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ ρ > (0 : ℝ), ∀ (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∀ e : ℕ, Mc ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∀ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        σ.IsStepAt D.toSeqDom
          ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0) →
        ∀ y, AnalyticOnNhd ℂ (D.stepGaugeFixingPointTerm hG hn σ 1 y) (Metric.ball 0 ρ) ∧
          ∀ A ∈ Metric.ball 0 ρ, ‖D.stepGaugeFixingPointTerm hG hn σ 1 y A‖ ≤ 3 * (L : ℝ) ^ 4 := by
  -- the background is admissible for the walks, and `gaugeY_Y` applies (see the route)
  have _ := @DomainSeq.IsStepSetting.walkConfig_admissible_stepBackground_reblock
  sorry

omit [CompactSpace G.carrier] in
open RetainedUnit SequenceAverages MultiscaleAverages in
/-- **The function of a point depends on the values of `A` in `Y_y` only** (Balaban Core, the proof
of `lem:remainder-local`, "The gauge fixing and the Jacobian": `G_y` depends on `A` restricted to
`Y_y`): for a block size `M = L^e ≥ 15 L`, every setting `σ` of upstream's coordinates of the
order `n`, of any radius, every `g` and every point `y` of `T^{(n+1)}`, the function
`stepGaugeFixingPointTerm σ g y` depends on the values of `A` at the bonds of `𝖻^*(𝒪)` in the union
`Y_y` of the cubes of `π_n` near `y` only (`Scales.gaugeFixingCubes`).

At the reference configuration of `σ`, upstream's `gaugeY` at `y` reads its argument at the bonds
with both ends within `5 (3h + 1)` of `L y` only (`RetainedUnit.gaugeYW_congr_of_dinf_le`), and
`2 · 5 (3h + 1) < 15 L ≤ M`, so that these bonds lie in `Y_y`
(`centre_cast_mem_unionSites_gaugeFixingCubes`).  The Core's statement is in the setting of a
step; the locality holds at every setting and needs no smallness. -/
theorem dependsOn_stepGaugeFixingPointTerm {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) (hG : G.LieInput) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hLe : 15 * S.L ≤ S.L ^ e) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)
    (g : ℝ) (y : (S.cells (n + 1) hn).Idx) :
    DependsOn (D.stepGaugeFixingPointTerm hG hn σ g y)
      ((D.stepFluctGeometry n hn).bondsIn (S.gaugeFixingCubes e n (by omega) hn y) : Set _) := by
  intro A₁ A₂ hA
  have hL : D.toSeqDom.L = 2 * hS D.toSeqDom + 1 := L_eq D.toSeqDom
  -- the points of `T^{(n)}` within `5 (3h + 1)` of `L y` lie in `Y_y`
  have hY : ∀ w, dinf w (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
      (Site.cast (D.cellNum_eq_nn hn) y)) ≤ 5 * (3 * hS D.toSeqDom + 1) →
      (S.cells n (by omega)).centre (Site.cast (D.cellNum_eq_nn (by omega)).symm w) ∈
        (S.grid (e + n) (by omega)).unionSites (S.gaugeFixingCubes e n (by omega) hn y) :=
    fun w hw ↦ centre_cast_mem_unionSites_gaugeFixingCubes D hn y w (by
      have : S.L = 2 * hS D.toSeqDom + 1 := hL
      omega)
  simp only [stepGaugeFixingPointTerm, gaugeY_eq_W]
  refine gaugeYW_congr_of_dinf_le D.toSeqDom (by simp; omega) _ _ _ _ _ (fun _ _ _ _ ↦ rfl)
    fun ν z h₁ h₂ ↦ ?_
  rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
  by_cases hb : (ν, Site.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) z) ∈
      (D.stepCoordinateSets n hn).starBonds
  · rw [lieCForm_apply_of_mem _ hb, lieCForm_apply_of_mem _ hb, hA _ ?_]
    rw [Finset.mem_coe, stepFluctGeometry, FluctuationGeometry.mem_bondsIn_comapBonds,
      Scales.stepGeometry_eq_fluctuationGeometry, Scales.endCubes_fluctuationGeometry_subset_iff]
    refine ⟨?_, ?_⟩
    · convert hY z h₁ using 2
      exact congrArg _ (Site.cast_cast _ _ z)
    · convert hY _ h₂ using 2
      exact (congrArg (· + unit _ ν) (Site.cast_cast _ _ z)).trans (Site.cast_add_unit _ z ν).symm
  · rw [lieCForm_apply_of_notMem _ hb, lieCForm_apply_of_notMem _ hb]

/-- **The gauge fixing as a sum of local functions of the points** (Balaban Core, the proof of
`lem:remainder-local`, "The gauge fixing and the Jacobian"): for a connected `G` and `L ≥ 28` there
is a block size `M_c` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃`
of `thm:minimiser` there are numbers `ρ > 0` and `C ≥ 0` with the following property, for every
block size `M = L^e ≥ M_c`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the order
`n` with `ε₁ ≤ ε₀`, and for the mean rule, there are functions `G_y` of the `𝔤^c`-valued functions
`A` on `𝖻^*(𝒪)`, for the points `y` of `T^{(n+1)}`, which depend on the values of `A` at the bonds
in the union `Y_y` of the cubes of `π_n` which meet the open ball of radius `M a_n / 2` about `y`
only, are holomorphic and bounded by `C` on the polydisc `‖A‖_∞ < ρ`, and for real `A` with
`‖A‖_∞ < ρ` sum over `y ∈ Γ_{n+1}` to the gauge fixing `𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})`:
`DomainSeq.IsStepGaugeFixingPointTerms`.

In the Core `G_y(A) = Σ_{x ∈ B¹(y) \ {y}} a((e^{iB'}V^{(n)})(y, x) V^{(n)}(y, x)^{-1})`
(`TransportRule.gaugeFixingFunction`, grouped by blocks by `Scales.offCentrePoints_eq_biUnion`),
with `|G_y| ≤ C L⁴ ‖B'‖_∞²`; the bound `C` here is upstream's `3 L⁴` (`gaugeY_Y`), uniform in `M`.

**The proof.**  `G_y = stepGaugeFixingPointTerm σ 1 y` at a setting `σ` of the step at the
background of the mean rule, of the radius `r_0(r_G/(16L))` (`exists_isStepAt_stepBackground`), on
the polydisc of the radius `ρ = min(ρ_h, r_*)`.  Their sum is the gauge fixing below the radius
`r_*` of `stepGaugeFixingRadius` (`IsStepSetting.sum_stepGaugeFixingPointTerm_of_isStepAt`, at which
`V^{(n)}` is a setting of our coordinates by `exists_isStepCoordinateSetting`): upstream's
`gaugeFix_eq_gaugeFixingFunction_of_trans_eq_one`, the transports of `σ.Vref` from the points of
`Γ_{n+1}` being `1` and the moved field being `Ψ` on their blocks.  Their locality in `Y_y` is
`dependsOn_stepGaugeFixingPointTerm`, for `M ≥ 15 L`.  Their holomorphy and the bound `3 L⁴` on the
polydisc of the radius `ρ_h` is `exists_analyticOnNhd_and_norm_le_stepGaugeFixingPointTerm`, which
upstream's `gaugeY_Y` is to discharge (see its docstring for the route).  The bound `ε₀` makes
`max(B₃, 0) ε₁` small for the settings and `ε₁ ≤ a^v_1`.

Upstream's `CoreLean.WalkFamilies.remainder_local` (`RemLocalWrap.lean`) does not give this
statement: it concludes the post-`T₂` functions of the walk sequences and assumes the reality of
the fluctuation remainder (`hreal`). -/
theorem exists_stepGaugeFixingPointTerms [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ e : ℕ, Mc ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∃ Gy : (S.cells (n + 1) hn).Idx →
            ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ,
          D.IsStepGaugeFixingPointTerms hr hG a₀v a₁v n hn V ρ C Gy := by
  obtain ⟨Mc₁, h₁⟩ := exists_analyticOnNhd_and_norm_le_stepGaugeFixingPointTerm hG hL
  refine ⟨max Mc₁ (15 * L), fun {r} hr a₀v a₁v B₃ ha₁ ↦ ?_⟩
  obtain ⟨ρ₁, hρ₁, h₁⟩ := h₁ hr
  obtain ⟨β, hβ, hcs⟩ := exists_isStepCoordinateSetting G r L
  obtain ⟨a, ha, hσ⟩ := exists_isStepAt_stepBackground G hr hG L
  have hc₂ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos (by omega)
  refine ⟨min ρ₁ (stepGaugeFixingRadius N r L),
    lt_min hρ₁ (stepGaugeFixingRadius_pos hr.pos (by omega)), 3 * (L : ℝ) ^ 4, by positivity,
    fun e he ↦ ?_⟩
  obtain ⟨ε₂, hε₂, h₁⟩ :=
    h₁ a₀v a₁v B₃ ha₁ e ((le_max_left _ _).trans he)
  -- the smallness of `max(B₃, 0) ε₁` asked by the settings, and `ε₁ ≤ a^v_1`
  set m := min a₁v (min β (min a (regAvgSmallConst G r L / 2))) with hm_def
  have hm : 0 < m := lt_min ha₁ (lt_min hβ (lt_min ha (half_pos hc₂)))
  have hB : 0 < max B₃ 0 + 1 := by positivity
  refine ⟨min ε₂ (m / (max B₃ 0 + 1)), lt_min hε₂ (div_pos hm hB),
    fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hε ↦ ?_⟩
  have hLMc : S.L ≤ max Mc₁ (15 * L) := by have := le_max_right Mc₁ (15 * L); omega
  have hε₁m : ε₁ * (max B₃ 0 + 1) ≤ m := (le_div_iff₀ hB).1 (hε.trans (min_le_right _ _))
  have hε₁ := hset.nonneg
  have hmε : max B₃ 0 * ε₁ ≤ m := by linarith
  have hεa : ε₁ ≤ a₁v :=
    (le_mul_of_one_le_right hε₁ (by linarith [le_max_right B₃ 0])).trans
      (hε₁m.trans (min_le_left _ _))
  have hmβ : m ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hma : m ≤ a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmc : m ≤ regAvgSmallConst G r L / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨σ, hσS⟩ := (hσ hSL).2 hn hset hLMc (hmε.trans hma) (TransportRule.mean S hr hG)
  have hcsS := hcs hr hG hSL hn hset hLMc hεa (hmε.trans hmβ) (TransportRule.mean S hr hG)
  have hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L := by
    rw [hSL]
    linarith
  have hA := h₁ hSL hn (hset.mono_blockSize (le_max_left _ _))
    (hε.trans (min_le_left _ _)) σ hσS
  refine ⟨D.stepGaugeFixingPointTerm hG hn σ 1, ⟨fun y ↦ ?_, fun y ↦ ?_, fun y A hA' ↦ ?_,
    fun A hA' ↦ ?_⟩⟩
  · exact D.dependsOn_stepGaugeFixingPointTerm hG hn (hSL ▸ (le_max_right _ _).trans he) σ 1 y
  · exact (hA y).1.mono (Metric.ball_subset_ball (min_le_left _ _))
  · exact (hA y).2 A (Metric.ball_subset_ball (min_le_left _ _) hA')
  · refine hset.sum_stepGaugeFixingPointTerm_of_isStepAt hLMc hεa hsmall hcsS hσS zero_le_one A ?_
    rw [one_mul]
    exact hA'.le.trans ((min_le_right _ _).trans_eq (by rw [hSL]))

/-- **The gauge fixing as a sum of local functions** (Balaban Core, the proof of
`lem:remainder-local`, "The gauge fixing and the Jacobian"): for a connected `G` and `L ≥ 28` there
is a block size `M_c` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃`
of `thm:minimiser` there are numbers `ρ > 0` and `C ≥ 0` with the following property, for every
block size `M = L^e ≥ M_c`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the order
`n` with `ε₁ ≤ ε₀`, and for the mean rule, there are functions `G_Y` of the `𝔤^c`-valued functions
`A` on `𝖻^*(𝒪)`, for the domains `Y ∈ 𝐃_n`, which depend on the values of `A` at the bonds in `Y`
only, are holomorphic and bounded by `C M⁴` on the polydisc `‖A‖_∞ < ρ`, vanish unless
`#(Y) ≤ 2⁴`, and for real `A` with `‖A‖_∞ < ρ` sum to the gauge fixing
`𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})` (`stepGaugeFixing`): `DomainSeq.IsStepGaugeFixingTerms`.

The proof: `G_Y = Σ_{y ∈ Γ_{n+1}, Y_y = Y} G_y` for the functions `G_y` of the points
(`exists_stepGaugeFixingPointTerms`), with `Y_y` the union of the at most `2⁴` cubes of `π_n` near
`y` and at most `2⁴ M⁴` points `y` with `Y_y = Y`
(`DomainSeq.IsStepGaugeFixingPointTerms.isStepGaugeFixingTerms`).  The block size `M_c ≥ 2` gives
`M ≥ L`, so that the points of `T^{(n+1)}` are centres of the cubes of a finer grid than `π_n`. -/
theorem exists_stepGaugeFixing_eq_sum [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ e : ℕ, Mc ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∃ GY : Cubes.domains (S.grid (e + n) (by omega)).num →
            ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ,
          D.IsStepGaugeFixingTerms hr hG a₀v a₁v n hn V ρ (C * ((L ^ e : ℕ) : ℝ) ^ 4) GY := by
  obtain ⟨Mc, h⟩ := exists_stepGaugeFixingPointTerms hG hL
  refine ⟨max Mc 2, fun hr a₀v a₁v B₃ ha₁ ↦ ?_⟩
  obtain ⟨ρ, hρ, C, hC, h⟩ := h hr a₀v a₁v B₃ ha₁
  refine ⟨ρ, hρ, 2 ^ 4 * C, by positivity, fun e he ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h e ((le_max_left _ _).trans he)
  refine ⟨ε₀, hε₀, fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hε ↦ ?_⟩
  obtain ⟨Gy, hGy⟩ := h hSL hn (hset.mono_blockSize (le_max_left _ _)) hε
  have he1 : 1 ≤ e := by
    by_contra h0
    have : L ^ e = 1 := by rw [show e = 0 by omega, pow_zero]
    have := (le_max_right Mc 2).trans he
    omega
  subst hSL
  exact ⟨_, hGy.isStepGaugeFixingTerms he1⟩

end Terms

end DomainSeq

end CoreLean.WilsonLoop
