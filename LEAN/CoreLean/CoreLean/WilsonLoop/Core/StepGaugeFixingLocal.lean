module

public import CoreLean.WilsonLoop.Core.BallCubes
public import CoreLean.WilsonLoop.Core.CellCentreBall
public import CoreLean.WilsonLoop.Core.StepGaugeFixingSmall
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
* `DomainSeq.exists_stepGaugeFixingPointTerms`: the functions of the points exist (stated, not
  proved).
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
with `|G_y| ≤ C L⁴ ‖B'‖_∞²`; the bound `C` here is the Core's `C L⁴ r_*²` with `r_* ≤ ρ`, uniform
in `M`.

**The route of the proof.**
1. *The ball.*  Upstream's lemmas on the functions of the points read the open ball of the radius
   `L^{m_M} a_n / 2` of upstream's sequence (`(M/L) a_n / 2` at the walk sequence) about upstream's
   point of `y`: `gaugeY_Y` asks admissibility on a set containing
   it, and the locality `gaugeYW_local` (`RemTermLocal.lean`) is on the enlargement `□̃⁹` of a walk
   cube, which upstream's `RemUnionCube.lean` puts in that ball.  The ball is the `ℓ^∞`-ball of the
   radius `(L^{e+n} - 1)/2` about the centre of `y` (`DomainSeq.dist_ef_levelPoint_lt_iff`), and at
   the block size `M/L` of the walks it lies in `Y_y`
   (`DomainSeq.mem_unionSites_gaugeFixingCubes_of_dist_lt`).  Upstream's unions `yUnion` are not
   used: their cells `StepCubes.ballCells` are always the `2⁴` cells centred at `(⌊x/a⌋ + j) a`,
   `j ∈ {0, 1}⁴`, which for `D.toSeqDom` contain the cubes of `Y_y` and are in general more
   (`Y_y` is one cube when `y` is the centre of a cube of `π_n`); the two unions are related by an
   inclusion only, which does not carry locality in `yUnion` to locality in `Y_y`.
2. *The setting.*  The setting of a step is upstream's walk step `IsWalkStep` with an admissible
   background, for the sequence `D.toSeqDom` regarded with the block size `M/L`
   (`DomainSeq.IsStepSetting.walkConfig_admissible_stepBackground_reblock`), once
   `M_c ≥ L·M_walk` for constants of the walks with `LocalisationWalkConstants.AdmitsBackground`
   (`exists_admitsBackground`).
3. *The coordinates.*  The functions `A` on `𝖻^*(𝒪)` and the moved field of the step
   (`stepMovedField`) as upstream's `Form1` and `Psi σ (gX) = moveC σ.Vref (Bprime σ (gX))`: at a
   setting `σ` of upstream which is a coordinate setting of the data of the step
   (`IsStepSetting.isUnitFormSetting`), `B'` is upstream's
   (`DomainSeq.IsStepCoordinateSetting.cast_Bprime_eq_linearisedForm`) and the moved field is
   upstream's on the blocks `B(L y)`, `y ∈ Γ_{n+1}`
   (`DomainSeq.IsStepCoordinateSetting.stepMovedField_cast_apply_eq_Psi`).
4. *The functions.*  Upstream has the functions of the points, `CoreLean.RetainedUnit.gaugeY` with
   `sum_gaugeY` (`RemLocalFamilies.lean`), with their holomorphy and the bound `3 (2h + 1)⁴`
   (uniform in `M`) at a background admissible on a set containing the ball about `y`
   (`gaugeY_Y`, `RemGaugeY.lean`, sorry-free), and their locality (`gaugeYW_local`).
5. *The gauge fixing.*  The functions `G_y = DomainSeq.stepGaugeFixingPointTerm σ 1 y` (upstream's
   `gaugeY` at `X = A` on `𝖻^*`, zero elsewhere) sum at real `A` to the gauge fixing of the step
   (`DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm`), through
   `gaugeFix_eq_gaugeFixingFunction_of_trans_eq_one` (`GaugeFixingBridge.lean`): the transports of
   `σ.Vref` from the points of `Γ_{n+1}` are `1` and the moved field is `Ψ` on their blocks.
   At a fluctuation with `‖A‖_∞ ≤ r_*` (`stepGaugeFixingRadius`, depending on `N`, `r_G` and `L`
   only) and the setting of the radius `r_0(r_G/(16L))`, the hypotheses of that lemma hold
   (`DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm_of_le_radius`): `‖C(gX)‖_∞ ≤ a_7` by the
   bound of upstream's `C` (`norm_Cmap_ofReal_smul_le`), and the moved field lies in the domain of
   the mean (`DomainSeq.IsStepSetting.meanDomain_stepMovedField`).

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
  -- Step 1 of the route: upstream's ball about the point of `y` lies in `Y_y`.
  have _ := @DomainSeq.mem_unionSites_gaugeFixingCubes_of_dist_lt
  -- Step 2 of the route: the admissible background of the step on the walk sequence.
  have _ := @DomainSeq.IsStepSetting.walkConfig_admissible_stepBackground_reblock
  -- Step 3 of the route: upstream's `B'` of the step is ours, and the moved field of the step is
  -- upstream's `Ψ` on the blocks of `Γ_{n+1}`.
  have _ := @DomainSeq.IsStepCoordinateSetting.cast_Bprime_eq_linearisedForm
  have _ := @DomainSeq.IsStepCoordinateSetting.stepMovedField_cast_apply_eq_Psi
  -- Step 5 of the route: the functions of the points sum to the gauge fixing at a small real `A`.
  have _ := @DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm_of_le_radius
  sorry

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
