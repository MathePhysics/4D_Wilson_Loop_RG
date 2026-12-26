module

public import CoreLean.WilsonLoop.Core.BallCubes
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

This file defines the unions `Y_y` (`Scales.blockCubes`), states the functions of the points
(`DomainSeq.IsStepGaugeFixingBlockTerms`, `DomainSeq.exists_stepGaugeFixingBlockTerms`) and
collects them into the functions of the domains
(`DomainSeq.IsStepGaugeFixingBlockTerms.domainTerms`), which proves
`DomainSeq.exists_stepGaugeFixing_eq_sum`.

## Main definitions

* `Scales.blockCubes S e n he hn y`: the union `Y_y` of the cubes of `π_n` (the grid of side
  `M a_n = L^{e+n} a₀`) near the point `y` of `T^{(n+1)}`; `Scales.blockDomain`, the same as a
  domain.
* `DomainSeq.IsStepGaugeFixingBlockTerms`: functions `G_y` of the points of `T^{(n+1)}`, local in
  `Y_y`, holomorphic and bounded on a polydisc, which sum over `Γ_{n+1}` to the gauge fixing.
* `DomainSeq.IsStepGaugeFixingBlockTerms.domainTerms`: `G_Y = Σ_{y ∈ Γ_{n+1}, Y_y = Y} G_y`.

## Main statements

* `Scales.card_blockCubes_le`: `Y_y` has at most `2⁴` cubes.
* `DomainSeq.IsStepGaugeFixingBlockTerms.norm_domainTerms_le`: `|G_Y| ≤ 2⁴ C M⁴`.
* `DomainSeq.IsStepGaugeFixingBlockTerms.isStepGaugeFixingTerms`: the functions `G_Y` of the
  domains have the properties of `DomainSeq.IsStepGaugeFixingTerms`, with the bound `2⁴ C M⁴`.
* `DomainSeq.exists_stepGaugeFixingBlockTerms`: the functions of the points exist (stated, not
  proved).
* `DomainSeq.exists_stepGaugeFixing_eq_sum`: the gauge fixing as a sum of local functions of the
  domains.

## Implementation notes

* **The ball.**  The open ball of radius `M a_n / 2 = L^{e+n} a₀ / 2` about `y`, with `L` odd,
  contains the sites within the `ℓ^∞`-distance `(L^{e+n} - 1) / 2` of `y`, and a cube meets it iff
  it contains such a site (`CubeGrid.ballCubes`, see its module docstring).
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

open _root_.CoreLean.GaugeGroup

namespace Scales

variable (S : Scales) (e n : ℕ) (he : e + n ≤ S.mT + S.k) (hn : n + 1 ≤ S.k)

/-- **The union `Y_y` of the cubes near a point of `T^{(n+1)}`** (Balaban Core, the proof of
`lem:remainder-local`, "The gauge fixing and the Jacobian"): the cubes of the grid `π_n` of side
`M a_n = L^{e+n} a₀` which meet the open ball of radius `M a_n / 2` about the point `y`, that is,
which contain a site within the `ℓ^∞`-distance `(L^{e+n} - 1) / 2` of `y`. -/
def blockCubes (y : (S.cells (n + 1) hn).Idx) : Finset (S.grid (e + n) he).Idx :=
  (S.grid (e + n) he).ballCubes ((S.cells (n + 1) hn).centre y) ((S.L ^ (e + n) - 1) / 2)

/-- `Y_y` is a domain: the cubes which meet a ball form a polymer (`CubeGrid.isConn_ballCubes`). -/
def blockDomain (y : (S.cells (n + 1) hn).Idx) : Cubes.domains (S.grid (e + n) he).num :=
  ⟨S.blockCubes e n he hn y, Cubes.mem_domains.2 CubeGrid.isConn_ballCubes⟩

variable {S e n he hn}

@[simp]
theorem coe_blockDomain (y : (S.cells (n + 1) hn).Idx) :
    (S.blockDomain e n he hn y : Finset (S.grid (e + n) he).Idx) = S.blockCubes e n he hn y :=
  rfl

/-- **`Y_y` has at most `2⁴` cubes** (`CubeGrid.card_ballCubes_le`): the diameter `L^{e+n} - 1`
of the ball is less than the side `L^{e+n}` of the cubes. -/
theorem card_blockCubes_le (y : (S.cells (n + 1) hn).Idx) :
    #(S.blockCubes e n he hn y) ≤ 2 ^ 4 :=
  CubeGrid.card_ballCubes_le <| by
    have := pow_pos S.L_pos (e + n)
    change 2 * ((S.L ^ (e + n) - 1) / 2) < S.L ^ (e + n)
    omega

/-- The point `y` lies in the union of the cubes of `Y_y`. -/
theorem centre_mem_unionSites_blockCubes (y : (S.cells (n + 1) hn).Idx) :
    (S.cells (n + 1) hn).centre y ∈ (S.grid (e + n) he).unionSites (S.blockCubes e n he hn y) :=
  CubeGrid.mem_unionSites_ballCubes (by simp)

/-- **At most `2⁴ M⁴` points of `T^{(n+1)}` have the same union `Y_y`**, for `M = L^e ≥ L`: they
lie in `Y_y`, a union of at most `2⁴` cubes of side `L^{e+n}`, each of which has `L^{4(e-1)}`
points of `T^{(n+1)}` (`CubeGrid.card_pointsIn_unionSites`). -/
theorem card_filter_blockCubes_eq_le (he1 : 1 ≤ e) (P : Finset (S.cells (n + 1) hn).Idx)
    (Y : Finset (S.grid (e + n) he).Idx) :
    #{y ∈ P | S.blockCubes e n he hn y = Y} ≤ 2 ^ 4 * (S.L ^ e) ^ 4 := by
  obtain h | ⟨y₀, hy₀⟩ := (P.filter fun y ↦ S.blockCubes e n he hn y = Y).eq_empty_or_nonempty
  · simp [h]
  obtain ⟨-, rfl⟩ := mem_filter.1 hy₀
  have hdvd : (S.cells (n + 1) hn).side ∣ (S.grid (e + n) he).side :=
    pow_dvd_pow S.L (by omega)
  calc #{y ∈ P | S.blockCubes e n he hn y = S.blockCubes e n he hn y₀}
      ≤ #((S.cells (n + 1) hn).pointsIn
          ((S.grid (e + n) he).unionSites (S.blockCubes e n he hn y₀))) :=
        card_le_card fun y hy ↦ CubeGrid.mem_pointsIn.2 <| by
          rw [← (mem_filter.1 hy).2]
          exact centre_mem_unionSites_blockCubes y
    _ = #(S.blockCubes e n he hn y₀) *
          ((S.grid (e + n) he).side / (S.cells (n + 1) hn).side) ^ 4 :=
        CubeGrid.card_pointsIn_unionSites hdvd _
    _ ≤ 2 ^ 4 * (S.L ^ e) ^ 4 := by
        refine Nat.mul_le_mul (card_blockCubes_le y₀) (Nat.pow_le_pow_left ?_ 4)
        refine Nat.div_le_of_le_mul ?_
        change S.L ^ (e + n) ≤ S.L ^ (n + 1) * S.L ^ e
        rw [← pow_add]
        exact Nat.pow_le_pow_right S.L_pos (by omega)

end Scales

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Blocks

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The gauge fixing of a step as a sum of local functions of the points** (Balaban Core, the
proof of `lem:remainder-local`, "The gauge fixing and the Jacobian"), on the polydisc
`‖A‖_∞ < ρ`: functions `G_y` of the `𝔤^c`-valued functions `A` on `𝖻^*(𝒪)`, for the points `y` of
`T^{(n+1)}`, which depend on the values of `A` at the bonds in the union `Y_y` of the cubes near `y`
only (`Scales.blockCubes`), are holomorphic and bounded by `C` on the polydisc, and at real `A`
sum over the points `y ∈ Γ_{n+1}` to the gauge fixing `𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})`
(`stepGaugeFixing`). -/
structure IsStepGaugeFixingBlockTerms {r : ℝ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (hG : G.LieInput) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) (ρ C : ℝ)
    (Gy : (S.cells (n + 1) hn).Idx →
      ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ) : Prop where
  /-- `G_y` depends on the values of `A` at the bonds in `Y_y` only. -/
  dependsOn : ∀ y, DependsOn (Gy y)
    ((D.stepFluctGeometry n hn).bondsIn (S.blockCubes e n (by omega) hn y) : Set _)
  /-- `G_y` is holomorphic on the polydisc. -/
  analyticOnNhd : ∀ y, AnalyticOnNhd ℂ (Gy y) (Metric.ball 0 ρ)
  /-- The bound `|G_y| ≤ C` on the polydisc. -/
  norm_le : ∀ y, ∀ A ∈ Metric.ball 0 ρ, ‖Gy y A‖ ≤ C
  /-- At real `A` of the polydisc the functions of the points of `Γ_{n+1}` sum to the gauge
  fixing. -/
  sum_eq : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < ρ →
    ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)), Gy y (fun b ↦ LieSpace.toLieC hG (A b)) =
      (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℂ)

namespace IsStepGaugeFixingBlockTerms

variable {r : ℝ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {hG : G.LieInput} {a₀v a₁v : ℝ}
  {n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {ρ C : ℝ}
  {Gy : (S.cells (n + 1) hn).Idx →
    ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ}

variable (D hn Gy) in
/-- **The functions of the domains** (Balaban Core, the proof of `lem:remainder-local`):
`G_Y = Σ_{y ∈ Γ_{n+1}, Y_y = Y} G_y`. -/
def domainTerms (Y : Cubes.domains (S.grid (e + n) (by omega)).num)
    (A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) : ℂ :=
  ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)) with
    S.blockDomain e n (by omega) hn y = Y, Gy y A

omit [NeZero N] [NeZero R] in
/-- **The bound of the functions of the domains**: `|G_Y| ≤ 2⁴ C M⁴`, since at most `2⁴ M⁴` points
`y` have `Y_y = Y` (`Scales.card_filter_blockCubes_eq_le`). -/
theorem norm_domainTerms_le (h : D.IsStepGaugeFixingBlockTerms hr hG a₀v a₁v n hn V ρ C Gy)
    (he1 : 1 ≤ e) (hC : 0 ≤ C) (Y : Cubes.domains (S.grid (e + n) (by omega)).num)
    {A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG} (hA : A ∈ Metric.ball 0 ρ) :
    ‖domainTerms D hn Gy Y A‖ ≤ 2 ^ 4 * C * ((S.L ^ e : ℕ) : ℝ) ^ 4 := by
  have hcard : #{y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)) |
      S.blockDomain e n (by omega) hn y = Y} ≤ 2 ^ 4 * (S.L ^ e) ^ 4 :=
    (card_le_card fun y hy ↦ mem_filter.2
      ⟨(mem_filter.1 hy).1, congrArg Subtype.val (mem_filter.1 hy).2⟩).trans
      (Scales.card_filter_blockCubes_eq_le he1 _ _)
  rw [domainTerms]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C fun y _ ↦ h.norm_le y A hA).trans ?_)
  rw [nsmul_eq_mul]
  calc _ ≤ ((2 ^ 4 * (S.L ^ e) ^ 4 : ℕ) : ℝ) * C :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hC
    _ = _ := by push_cast; ring

omit [NeZero N] [NeZero R] in
/-- **The functions of the points collected by domains** (Balaban Core, the proof of
`lem:remainder-local`): `G_Y = Σ_{y ∈ Γ_{n+1}, Y_y = Y} G_y` depends on `A` in `Y` only, is
holomorphic on the polydisc, vanishes unless `#(Y) ≤ 2⁴`, is bounded by `2⁴ C M⁴` (at most `2⁴M⁴`
points `y` have `Y_y = Y`, `Scales.card_filter_blockCubes_eq_le`), and the functions of the
domains sum to the gauge fixing at real `A`. -/
theorem isStepGaugeFixingTerms (h : D.IsStepGaugeFixingBlockTerms hr hG a₀v a₁v n hn V ρ C Gy)
    (he1 : 1 ≤ e) (hC : 0 ≤ C) :
    D.IsStepGaugeFixingTerms hr hG a₀v a₁v n hn V ρ (2 ^ 4 * C * ((S.L ^ e : ℕ) : ℝ) ^ 4)
      (domainTerms D hn Gy) where
  dependsOn Y := dependsOn_finsetSum _ fun y hy ↦ by
    rw [← (mem_filter.1 hy).2]
    exact h.dependsOn y
  analyticOnNhd Y := Finset.analyticOnNhd_fun_sum _ fun y _ ↦ h.analyticOnNhd y
  norm_le Y A hA := h.norm_domainTerms_le he1 hC Y hA
  eq_zero_of_card_lt Y hY := funext fun A ↦ sum_eq_zero fun y hy ↦ absurd
    ((mem_filter.1 hy).2 ▸ Scales.card_blockCubes_le y) (not_le.2 hY)
  sum_eq A hA := by
    rw [← h.sum_eq A hA]
    exact sum_fiberwise _ _ _

end IsStepGaugeFixingBlockTerms

end Blocks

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
`DomainSeq.IsStepGaugeFixingBlockTerms`.

In the Core `G_y(A) = Σ_{x ∈ B¹(y) \ {y}} a((e^{iB'}V^{(n)})(y, x) V^{(n)}(y, x)^{-1})`
(`TransportRule.gaugeFixingFunction`, grouped by blocks by `Scales.offCentrePoints_eq_biUnion`),
with `|G_y| ≤ C L⁴ ‖B'‖_∞²`; the bound `C` here is the Core's `C L⁴ r_*²` with `r_* ≤ ρ`, uniform
in `M`.

**The route of the proof.**  Upstream has these functions: `CoreLean.WalkFamilies.gaugeY` with
`sum_gaugeY` (`RemLocalFamilies.lean`), and their holomorphy and the bound `3 (2h + 1)⁴` (uniform in
`M`) at a background admissible on a set containing the ball about `y` (`gaugeY_Y`,
`RemGaugeY.lean`, sorry-free), with the admissible background of `background_admissible`
(`BGA4.lean`).  They meet the gauge fixing of a step through
`gaugeFix_averaged_eq_gaugeFixingFunction` (`GaugeFixingBridge.lean`).  What is missing is a bridge
from the setting of a step of a domain sequence (`DomainSeq.IsStepSetting`) to upstream's walk step
(`IsWalkStep`) with an admissible background for the reblocked sequence `D.toSeqDom`. -/
theorem exists_stepGaugeFixingBlockTerms [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ e : ℕ, Mc ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∃ Gy : (S.cells (n + 1) hn).Idx →
            ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ,
          D.IsStepGaugeFixingBlockTerms hr hG a₀v a₁v n hn V ρ C Gy := by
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
(`exists_stepGaugeFixingBlockTerms`), with `Y_y` the union of the at most `2⁴` cubes of `π_n` near
`y` and at most `2⁴ M⁴` points `y` with `Y_y = Y`
(`DomainSeq.IsStepGaugeFixingBlockTerms.isStepGaugeFixingTerms`).  The block size `M_c ≥ 2` gives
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
  obtain ⟨Mc, h⟩ := exists_stepGaugeFixingBlockTerms hG hL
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
  exact ⟨_, hGy.isStepGaugeFixingTerms he1 hC⟩

end DomainSeq

end CoreLean.WilsonLoop
