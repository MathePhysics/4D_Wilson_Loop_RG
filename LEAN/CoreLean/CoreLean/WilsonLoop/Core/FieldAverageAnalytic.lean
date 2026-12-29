module

public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic

/-!
# The averages `M^j` along analytic families

The lifts of Supplement `S-lem:level-lift`, `B_j = (1/i) log M^j(·)`, are analytic because the
averages `M^j` are holomorphic in the configuration near the trivial one (Core
`prop:relative-average-order`(i), `lem:average-domain`(ii)) and the logarithm is holomorphic near
`1` (Core `lem:logarithm`, `GaugeGroup.LieSpace.analyticAt_logChart_comp`).  This file states the
first along real analytic families of gauge fields through `1`, the form in which the analyticity
of the moved minimisers is stated (`ZeroCouplingSetting.analyticAt_levelMinimiser`).

## Main definitions

* `GField.AvgLoopsLtInBelow S r j V`: the loops of the averages of `V` below the level `j` lie in
  the open ball of radius `r` (`MultiscaleAverages.MpowAvgLoopsLtIn`).

## Main statements

* `GField.avgLoopsLtInBelow_iff`: the condition read on the averages `fieldAverage`.
* `GField.avgLoopsLtInBelow_of_plaqDev_le` (Core `lem:average-domain`(i)): it holds if the
  averages have plaquettes at most `α` with `√N · 4L² α < r`.
* `exists_avgLoopsLtInBelow_of_mem_regularFields` (Core `lem:average-domain`(i),
  `prop:regular-averages`(ii)): the regular fields with a small constant satisfy it.
* `analyticAt_fieldAverage_apply_of_avgLoopsLtInBelow`: along a family `V(p)` of gauge fields of the
  fine lattice whose values are real analytic at `p₀`, with the loops of the averages of `V(p₀)` in
  the ball, the values of the averages `M^j(V(p))` (`fieldAverage`) are real analytic at `p₀`;
  `GField.AnalyticFamilyAt.fieldAverage`: the same for analytic families.
* `analyticAt_fieldAverage_apply`: the case `V(p₀) = 1` (`GField.avgLoopsLtInBelow_one`).

## Implementation notes

The averages are upstream's holomorphic `Mpow` with the domain and the logarithm of the Core
(`toConfig_fieldAverage_cast`), holomorphic along complex families through the trivial
configuration (`MultiscaleAverages.analyticAt_Mpow_inBall_apply`); the real statement follows by
`Config.analyticAt_comp_of_forall_analyticAt`.

## References

* Core `def:average`, `lem:average-domain`(i), (ii), `prop:regular-averages`(ii),
  `prop:relative-average-order`(i).
* Supplement `S-lem:level-lift`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open MultiscaleAverages

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p₀ : E}

/-- **The loops of the averages of a gauge field below a level lie strictly inside the ball**
(Core `def:average`, `lem:average-domain`): at every level `i < j`, `i < k`, the loops of every
bond of the average `M^i V` lie in the open ball of radius `r` about `1` (`Config.AvgLoopsLtIn`),
so that `M^{i+1} V` takes the first branch of `eq:average` and is holomorphic in the field there:
the condition `MultiscaleAverages.MpowAvgLoopsLtIn` on upstream's `Mpow` with the domain
`‖W - 1‖ < r` and the logarithm of the Core, read on the configuration of `V`. -/
def GField.AvgLoopsLtInBelow (S : Scales) (r : ℝ) (j : ℕ) (V : GField G S.size) : Prop :=
  MpowAvgLoopsLtIn S.blockRadius S.mT S.k r j (V.cast S.size_eq_nn).toConfig

omit [CompactSpace G.carrier] in
/-- The loops below a level lie in the ball below every lower level. -/
theorem GField.AvgLoopsLtInBelow.mono {S : Scales} {j j' : ℕ} {V : GField G S.size}
    (h : V.AvgLoopsLtInBelow S r j) (hj : j' ≤ j) : V.AvgLoopsLtInBelow S r j' :=
  MpowAvgLoopsLtIn.mono h hj

omit [CompactSpace G.carrier] in
/-- **The loops of the averages of the trivial field are trivial**: they lie in every open ball
about `1` (`mpowAvgLoopsLtIn_one`). -/
theorem GField.avgLoopsLtInBelow_one (S : Scales) (hr : 0 < r) (j : ℕ) :
    (1 : GField G S.size).AvgLoopsLtInBelow S r j := by
  rw [GField.AvgLoopsLtInBelow, GField.cast_one, GField.toConfig_one]
  exact mpowAvgLoopsLtIn_one hr j

/-- **The condition read on the averages of our lattices**: the loops of the averages of `V` below
the level `j` lie in the open ball of radius `r` if and only if, at every level `i < j`, `i < k`,
the average `M^i V` (`fieldAverage`), read on the unit lattice of `T^{(i+1)}`, satisfies
`Config.AvgLoopsLtIn r L` (`toConfig_fieldAverage_cast`, `Config.avgLoopsLtIn_cast_iff`). -/
theorem GField.avgLoopsLtInBelow_iff (S : Scales) (hr : G.IsLogRadius r) {j : ℕ}
    {V : GField G S.size} :
    V.AvgLoopsLtInBelow S r j ↔ ∀ i, i < j → ∀ hik : i < S.k,
      Config.AvgLoopsLtIn r S.L
        ((fieldAverage S hr i hik.le V).cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig := by
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ forall_congr' fun hik ↦ ?_
  rw [← Config.avgLoopsLtIn_cast_iff S.L_eq_two_mul_blockRadius_add_one
      (Scales.cellNum_eq_nn hik) (by rw [← S.L_eq_two_mul_blockRadius_add_one,
        ← Scales.cellNum_eq_nn hik, S.L_mul_cellNum_succ (by omega), Scales.cellNum_eq_nn hik.le,
        nn_succ _ _ _ _ hik]), ← GField.toConfig_cast, GField.cast_cast,
    ← toConfig_fieldAverage_cast hr S hik.le, ← GField.toConfig_cast, GField.cast_cast]

/-- **The loops of the averages lie in the ball if the averages have small plaquettes** (Core
`lem:average-domain`(i) at every level below `j`): if at every level `i < j`, `i < k`, the
plaquettes of the average `M^i V` (`fieldAverage`) are at most `α ≥ 0` with `√N · 4L² α < r`,
the loops of the averages of `V` below the level `j` lie in the open ball of radius `r`: they lie
in the closed ball of radius `√N · 4L² α` (`avgLoopsIn_of_plaqDev_le`, from
`lem:block-holonomies`). -/
theorem GField.avgLoopsLtInBelow_of_plaqDev_le [NeZero N] (S : Scales) (hr : G.IsLogRadius r)
    {j : ℕ} {V : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) < r)
    (hP : ∀ i, i < j → ∀ (hik : i < S.k) (p : Site (S.cellNum i) × Fin 4 × Fin 4),
      (plaqDev (fieldAverage S hr i hik.le V) p : ℝ) ≤ α) :
    V.AvgLoopsLtInBelow S r j :=
  (GField.avgLoopsLtInBelow_iff S hr).2 fun i hi hik ↦
    (avgLoopsIn_of_plaqDev_le S.odd_L _ hα le_rfl fun p ↦ by
      rw [plaqDev_cast]; exact hP i hi hik _).avgLoopsLtIn hsmall

/-- **The loops of the averages of a regular field lie strictly inside the ball** (Core,
`lem:average-domain`(i): the loops of the averages of a regular configuration lie within `r_G/2` of
`1`, its averages having small plaquettes at every level, `prop:regular-averages`; for
configurations small on a cube `RelativeAverage.loopsIn_inBall_moveC` and
`RetainedUnit.loopsIn_inBall_Mpow_moveC_of_plaqWith` show it): for every log radius `r` and scale
factor `L` there is `α₀ > 0` such that on every torus with the scale factor `L`, at every level
`p ≤ k`, the loops of the averages below the level `p` of every field regular for the domains of
the level `p` with a constant `0 ≤ α ≤ α₀` lie in the open ball of radius `r`.

The domains `Ω_i`, `i ≤ p`, of the torus sequence of the order `p` are the torus, so the plaquettes
of `U` are at most `α (a₀/a_i)²` and those of `M^i U` at most `2α`
(`plaqDev_fieldAverage_le_two_mul_of_cells`); with `α₀ = c₂/2`, `c₂ ≤ α_M`, the loops lie in the
ball of radius `√N · 8L² α ≤ r/2` (`GField.avgLoopsLtInBelow_of_plaqDev_le`).  For `N = 0` every
configuration is trivial. -/
theorem exists_avgLoopsLtInBelow_of_mem_regularFields [ConnectedSpace G.carrier]
    (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ α₀ > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {p : ℕ} (hp : p ≤ S.k) {α : ℝ}, 0 ≤ α → α ≤ α₀ → ∀ U : GField G S.size,
      SupportField.restrict Finset.univ U ∈
        regularFields (DomainSeq.torus S e he R p hp) Finset.univ hG α →
      U.AvgLoopsLtInBelow S r p := by
  rcases eq_or_ne N 0 with rfl | hN
  · refine ⟨1, one_pos, fun {S} _ e he R _ p hp α _ _ U _ ↦ ?_⟩
    rw [GField.AvgLoopsLtInBelow, Subsingleton.elim (U.cast S.size_eq_nn).toConfig 1]
    exact mpowAvgLoopsLtIn_one hr.pos p
  have : NeZero N := ⟨hN⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {S} hSL ↦ absurd hSL S.L_pos.ne'⟩
  have hc₂ := regAvgSmallConst_pos G hr.pos hL
  refine ⟨regAvgSmallConst G r L / 2, half_pos hc₂, fun {S} hSL e he R _ p hp α hα hαc U hU ↦ ?_⟩
  subst hSL
  have hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * (2 * α)) < r := by
    have h8 := sqrt_mul_eight_mul_le_of_le_avgDomainConst S.L_pos
      ((by linarith : 2 * α ≤ regAvgSmallConst G r S.L).trans (min_le_left _ _))
    nlinarith [hr.pos]
  refine GField.avgLoopsLtInBelow_of_plaqDev_le S hr (by positivity) hsmall fun i hi hik q ↦ ?_
  have hU' := hU.1 i hik.le
  rw [DomainSeq.torus_Ω_of_le hi.le, Finset.inter_univ, SupportField.extend_restrict_univ] at hU'
  exact plaqDev_fieldAverage_le_two_mul_of_cells S hr hik.le CubeGrid.isUnion_univ le_rfl hα
    (by linarith) (fun x ν ρ hx ↦ plaqDev_le_of_forall_mem_plaquettesIn (by positivity) hU' hx) q
    (Finset.subset_univ _)

/-- **The averages are analytic along the analytic families through a field whose averages have
their loops in the ball** (Core `lem:average-domain`(ii), `prop:relative-average-order`(i)): if
the values of the gauge fields `V(p)` of the fine lattice are real analytic at `p₀` and the loops of
the averages of `V(p₀)` up to the level `j` lie in the open ball of radius `r`, then the values of
`M^j(V(p))` (`fieldAverage`), `j ≤ k`, are real analytic at `p₀`.  The averages are upstream's
holomorphic `Mpow` with the domain and the logarithm of the Core (`toConfig_fieldAverage_cast`),
holomorphic along complex families through such a field
(`MultiscaleAverages.analyticAt_Mpow_inBall_apply`); the real statement follows by
`Config.analyticAt_comp_of_forall_analyticAt`. -/
theorem analyticAt_fieldAverage_apply_of_avgLoopsLtInBelow (S : Scales) (hr : G.IsLogRadius r)
    {V : E → GField G S.size} (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    {j : ℕ} (h₀ : (V p₀).AvgLoopsLtInBelow S r j) (hj : j ≤ S.k) (μ : Fin 4)
    (y : Site (S.cellNum j)) :
    AnalyticAt ℝ (fun p ↦ ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat)) p₀ := by
  have e (p : E) : ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat) =
      ((Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
        ((V p).cast S.size_eq_nn).toConfig j μ (y.cast (Scales.cellNum_eq_nn hj)) : GLN) :
          Mat) := by
    rw [← toConfig_fieldAverage_cast hr S hj]
    simp only [GField.toConfig, GField.cast_apply_cast]
  simp only [e]
  refine Config.analyticAt_comp_of_forall_analyticAt
    (U := fun p ↦ ((V p).cast S.size_eq_nn).toConfig)
    (F := fun U ↦ ((Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU U j μ
      (y.cast (Scales.cellNum_eq_nn hj)) : GLN) : Mat)) (fun U X₀ hU hU₀ ↦ ?_) fun σ w ↦ ?_
  · exact analyticAt_Mpow_inBall_apply hr.lt_one.le hU j hj (hU₀ ▸ h₀) μ _
  · simp only [GField.toConfig, GField.cast_apply_eq]
    exact hV σ _

/-- **The averages are analytic along analytic families through `1`** (Core
`lem:average-domain`(ii), `prop:relative-average-order`(i), at the trivial field): if the values
of the gauge fields `V(p)` of the fine lattice are real analytic at `p₀` and `V(p₀) = 1`, then the
values of `M^j(V(p))` (`fieldAverage`), `j ≤ k`, are real analytic at `p₀`: the case
`GField.avgLoopsLtInBelow_one` of `analyticAt_fieldAverage_apply_of_avgLoopsLtInBelow`. -/
theorem analyticAt_fieldAverage_apply (S : Scales) (hr : G.IsLogRadius r)
    {V : E → GField G S.size} (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (h1 : V p₀ = 1) {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (y : Site (S.cellNum j)) :
    AnalyticAt ℝ (fun p ↦ ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat)) p₀ :=
  analyticAt_fieldAverage_apply_of_avgLoopsLtInBelow S hr hV
    (by rw [h1]; exact GField.avgLoopsLtInBelow_one S hr.pos j) hj μ y

/-- **The averages of an analytic family of gauge fields through a field whose averages have their
loops in the ball form an analytic family**
(`analyticAt_fieldAverage_apply_of_avgLoopsLtInBelow`). -/
theorem GField.AnalyticFamilyAt.fieldAverage {S : Scales} (hr : G.IsLogRadius r)
    {V : E → GField G S.size} (hV : GField.AnalyticFamilyAt V p₀) {j : ℕ}
    (h₀ : (V p₀).AvgLoopsLtInBelow S r j) (hj : j ≤ S.k) :
    GField.AnalyticFamilyAt (fun p ↦ _root_.CoreLean.WilsonLoop.fieldAverage S hr j hj (V p)) p₀ :=
  fun μ y ↦ analyticAt_fieldAverage_apply_of_avgLoopsLtInBelow S hr hV h₀ hj μ y

end WilsonLoop

end CoreLean
