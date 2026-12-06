import CoreLean.WilsonLoop.Core.UnitAverageEstimates
import CoreLean.UnitAverageBond
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.ImplicitFunction
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic
import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.Contracting

/-!
# The fixed point `D̃` of `lem:unit-average-bond`(iii)

The fixed point `D̃(B)(c)` of the map `Φ_c(z) = C̃(B - δ_c (L q_c)⁻¹ z)(c)` in the ball of radius
`a_7` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`(iii)), under the
hypothesis of the lemma (`IsNearTrivialWith`, `Core/UnitAverageNearTrivial.lean`): its existence,
uniqueness and bound, its analyticity in `B` and in `A` at a fixed `u`, its part of the second
order, and its reality (part (iv)).  The estimates of `q_c` and `C̃` it rests on are in
`Core/UnitAverageEstimates.lean`.

## Main definitions

* `CoreLean.WilsonLoop.unitFixedMap`, `unitD`: the map `Φ_c` and its fixed point `D̃(B)(c)` in the
  ball of radius `a_7`.

## Main statements

* `existsUnique_unitFixedPoint`, `norm_le_of_unitFixedPoint`, `norm_unitD_apply_le`: exactly one
  fixed point with `‖z‖ ≤ a_7`, of norm at most `C_ul ‖B‖_c²` (upstream's
  `UnitAverageBond.unit_fixed_point`, `unit_fixed_bound`).
* `analyticOnNhd_unitD_apply_comp`: `D̃` is analytic jointly in the configuration and the form;
  `analyticOnNhd_unitD_apply`, `analyticOnNhd_unitD_apply_gauge` and the source's holomorphy
  `differentiableOn_unitD_apply`, `differentiableOn_unitD_apply_gauge`.
* `norm_unitD_apply_sub_unitC_apply_le`: `‖D̃(B)(c) - C̃(B)(c)‖ ≤ 96 L⁶ C_ul ‖B‖_c³ / r_0²`, and
  `iteratedFDeriv_two_unitD_apply`: the part of the second order of `D̃` is `C̃^{(2)}`.
* `mapsTo_unitFixedMap`: `Φ_c` maps the ball of radius `a_7` into itself.
* `lem:unit-average-bond`(iv): `inverse_unitQc_mapsTo_lie` (`(L q_c)⁻¹` preserves `𝔤`),
  `unitFixedMap_mem_lie` (`Φ_c` maps the ball of `𝔤` into `𝔤`), `mem_lie_of_unitFixedPoint` and
  `unitD_apply_mem_lie` (the fixed point lies in `𝔤`); on `𝔤^c`, sorried:
  `mem_lieC_of_unitFixedPoint`, and from it `unitD_apply_mem_lieC`.

## Implementation notes

* **Analyticity.**  The Core obtains the holomorphy of `D̃` as the uniform limit of the holomorphic
  iterates of `Φ_c`.  Here it is the analytic implicit function theorem
  (`analyticOnNhd_of_isFixedPt_of_lipschitzOnWith`,
  `ForMathlib/Analysis/Analytic/ImplicitFunction.lean`)
  applied to the analytic family `Φ_c` of contractions, which gives analyticity rather than
  holomorphy: the part of the second order is an iterated derivative, which the Cauchy estimates
  (`AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line`) control only for analytic maps.
* **Total definitions.**  `D̃(B)(c)` is the unique fixed point of `Φ_c` in the ball of radius
  `a_7` of `M_N(ℂ)`, and zero where there is not exactly one.  Being unique in that ball, it is
  unique in the ball of `𝔤^c`, where it lies (`unitD_apply_mem_lieC`).
* **The fixed point in `𝔤`.**  As in the Core, `Φ_c` maps the closed ball of `𝔤` of radius `a_7`
  into itself; its fixed point in the ball of `M_N(ℂ)` then lies in that closed set, as the limit
  of the iterates of `Φ_c` at `0` (`LipschitzOnWith.mem_of_isFixedPt`), with no appeal to the
  completeness of the ball of `𝔤`.
* **What rests on a leaf.**  The statement on `𝔤^c` of part (iv) (`mem_lieC_of_unitFixedPoint`,
  and through it `unitD_apply_mem_lieC`) is stated with a `sorry`; everything else in this file,
  the statements on `𝔤` included, rests on no leaf.

## References

* Core, `lem:unit-average-bond`(iii), (iv), `prop:unit-linearising`.
-/

open Matrix Metric

open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

section UnitAverageFixedPoint

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}

/-! ### The fixed point `D̃` -/

variable (r L V)

/-- **The map `Φ_c`** (Core, the proof of `lem:unit-average-bond`(iii)):
`Φ_c(z) = C̃(B - δ_c (L q_c)⁻¹ z)(c)`, where `δ_c Z` is the form with the value `Z` at the
central bond `b_0(c)` and `0` on the other bonds (`Form1.single`).  Its fixed point in the ball
of radius `a_7` is `D̃(B)(c)` (`unitD`). -/
def unitFixedMap (c : Fin 4 × Site m) (B : Form1 N (L * m)) (z : Mat) : Mat :=
  unitC r L V
    (B - Form1.single (unitCentralBond L c) (Ring.inverse ((L : ℂ) • unitQc r L V c) z)) c.1 c.2

open Classical in
/-- **The fixed point `D̃`** (Core, `lem:unit-average-bond`(iii)): `D̃(B)(c)` is the unique
solution `z` of `z = C̃(B - δ_c (L q_c)⁻¹ z)(c)` (`unitFixedMap`) with `‖z‖ ≤ a_7`, and `0` at the
bonds where there is not exactly one such solution; under the hypothesis of the lemma there is
exactly one for `‖B‖_c ≤ a_7` (`existsUnique_unitFixedPoint`).  Proposition `unit-linearising`(ii)
of the Core assembles these values over the bonds of a setting into the solution of
`D̃(B) = C̃(B - h D̃(B))`. -/
def unitD (B : Form1 N (L * m)) : Form1 N m := fun μ y ↦
  if h : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V (μ, y) B z then
    h.exists.choose else 0

variable {r L V}

/-- Where the fixed point problem at `c` has exactly one solution in the ball of radius `a_7`,
`D̃(B)(c)` is that solution. -/
theorem unitD_apply_spec {c : Fin 4 × Site m} {B : Form1 N (L * m)}
    (h : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitFixedRadius r L ∧
      unitD r L V B c.1 c.2 = unitFixedMap r L V c B (unitD r L V B c.1 c.2) := by
  have e : unitD r L V B c.1 c.2 = h.exists.choose := by simp only [unitD, h, ↓reduceDIte]
  rw [e]
  exact h.exists.choose_spec

/-- Where the fixed point problem at `c` has exactly one solution in the ball of radius `a_7`,
every solution in that ball is `D̃(B)(c)`. -/
theorem unitD_apply_eq {c : Fin 4 × Site m} {B : Form1 N (L * m)}
    (h : ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L) (hfix : z = unitFixedMap r L V c B z) :
    unitD r L V B c.1 c.2 = z :=
  h.unique (unitD_apply_spec h) ⟨hz, hfix⟩

section Estimates

variable {G : GaugeGroup N} {c : Fin 4 × Site m}
  {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}

/-! #### The fixed point, from upstream's `CoreLean.UnitAverageBond`

Upstream's abstract fixed point problem `z = 𝒞(B - ι z)` is taken on the normed space of the forms,
with `𝒞 = C̃(·)(c)`, `ι z = δ_c (L q_c)⁻¹ z` and `1_{B^1(c)} B` in the place of `B`; the bounds of
`eq:unit-remainder` it asks for hold on the ball of radius `r_0/4` of the forms, whose norm is at
least `‖·‖_c`. -/

/-- `eq:unit-remainder`, the bound, for the supremum norm of the forms. -/
theorem norm_unitC_apply_le_of_norm_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {X : Form1 N (L * m)} (hX : ‖X‖ ≤ unitRadius r L / 4) :
    ‖unitC r L V X c.1 c.2‖ ≤ 4 * ‖X‖ ^ 2 / unitRadius r L ^ 2 := by
  have hc := blockNorm_le_norm c X
  refine (norm_unitC_apply_le hr hL hm h (hc.trans hX)).trans ?_
  gcongr
  exact apply_nonneg _ _

/-- `eq:unit-remainder`, the Lipschitz bound, for the supremum norm of the forms. -/
theorem norm_unitC_apply_sub_le_of_norm_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {X X' : Form1 N (L * m)} (hX : ‖X‖ ≤ unitRadius r L / 4) (hX' : ‖X'‖ ≤ unitRadius r L / 4) :
    ‖unitC r L V X c.1 c.2 - unitC r L V X' c.1 c.2‖ ≤
      16 / unitRadius r L ^ 2 * max ‖X‖ ‖X'‖ * ‖X - X'‖ := by
  refine (norm_unitC_apply_sub_le hr hL hm h ((blockNorm_le_norm c X).trans hX)
    ((blockNorm_le_norm c X').trans hX')).trans ?_
  have hr0 := unitRadius_pos hr.pos hL.pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (max_le_max (blockNorm_le_norm c X) (blockNorm_le_norm c X')) (by positivity))
    (blockNorm_le_norm c _) (apply_nonneg _ _) (by positivity)

/-- The map `Φ_c` reads `B` on the bonds of `B^1(c)` only:
`Φ_c(z) = C̃(1_{B^1(c)} B - δ_c (L q_c)⁻¹ z)(c)`, upstream's `𝒞(B - ι z)`. -/
theorem unitFixedMap_eq_restrictOn (hL : Odd L) (hm : 2 ≤ m) (B : Form1 N (L * m)) (z : Mat) :
    unitFixedMap r L V c B z = unitC r L V (Form1.restrictOn (blockPair L c.1 c.2) B -
      Form1.single (unitCentralBond L c) (Ring.inverse ((L : ℂ) • unitQc r L V c) z)) c.1 c.2 :=
  unitC_apply_congr hL hm fun _ _ hw hw' ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      Form1.restrictOn_apply_of_mem B ⟨hw, hw'⟩]

/-- **`lem:unit-average-bond`(iii), the fixed point**: for `‖B‖_c ≤ a_7` the equation
`z = C̃(B - δ_c (L q_c)⁻¹ z)(c)` (`unitFixedMap`) has exactly one solution with `‖z‖ ≤ a_7`, the
value `D̃(B)(c)` of `unitD` (`unitD_apply_spec_of_le`, `unitD_apply_eq_of_le`): upstream's
`CoreLean.UnitAverageBond.unit_fixed_point`.  Its holomorphy and its part of the second order:
`differentiableOn_unitD_apply`, `differentiableOn_unitD_apply_gauge`,
`iteratedFDeriv_two_unitD_apply`. -/
theorem existsUnique_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z := by
  obtain ⟨z, ⟨hz, hfix⟩, huniq⟩ := UnitAverageBond.unit_fixed_point (Nat.one_le_cast.2 hL.pos)
    (unitRadius_pos hr.pos hL.pos) (unitRadius_le_one hL.pos)
    (((Form1.single (unitCentralBond L c)).comp
      (Ring.inverse ((L : ℂ) • unitQc r L V c))).restrictScalars ℝ)
    (norm_single_inverse_unitQc_le hr hL hm h) (fun X ↦ unitC r L V X c.1 c.2)
    (fun _ ↦ norm_unitC_apply_le_of_norm_le hr hL hm h)
    (fun _ _ ↦ norm_unitC_apply_sub_le_of_norm_le hr hL hm h)
    (Form1.restrictOn (blockPair L c.1 c.2) B) hB
  exact ⟨z, ⟨hz, hfix.symm.trans (unitFixedMap_eq_restrictOn hL hm B z).symm⟩,
    fun z' hz' ↦ huniq z' ⟨hz'.1, (unitFixedMap_eq_restrictOn hL hm B z').symm.trans hz'.2.symm⟩⟩

/-- **`lem:unit-average-bond`(iii), the bound of the fixed point**:
`‖D̃(B)(c)‖ ≤ C_ul ‖B‖_c²`: upstream's `CoreLean.UnitAverageBond.unit_fixed_bound`. -/
theorem norm_le_of_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) :
    ‖z‖ ≤ unitConst r L * blockNorm L c B ^ 2 := by
  rw [unitFixedMap_eq_restrictOn hL hm] at hfix
  have hb := UnitAverageBond.unit_fixed_bound (Nat.one_le_cast.2 hL.pos)
    (unitRadius_pos hr.pos hL.pos) (unitRadius_le_one hL.pos)
    (((Form1.single (unitCentralBond L c)).comp
      (Ring.inverse ((L : ℂ) • unitQc r L V c))).restrictScalars ℝ)
    (norm_single_inverse_unitQc_le hr hL hm h) (fun X ↦ unitC r L V X c.1 c.2)
    (fun _ ↦ norm_unitC_apply_le_of_norm_le hr hL hm h)
    (Form1.restrictOn (blockPair L c.1 c.2) B) hB hz hfix.symm
  rw [unitConst, blockNorm_eq_norm_restrictOn]
  exact hb.trans_eq (by ring)

/-- **`lem:unit-average-bond`(iii)**: for `‖B‖_c ≤ a_7`, `D̃(B)(c)` is a fixed point of `Φ_c` in
the ball of radius `a_7`. -/
theorem unitD_apply_spec_of_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitFixedRadius r L ∧
      unitD r L V B c.1 c.2 = unitFixedMap r L V c B (unitD r L V B c.1 c.2) :=
  unitD_apply_spec (existsUnique_unitFixedPoint hr hL hm h hB)

/-- **`lem:unit-average-bond`(iii)**: for `‖B‖_c ≤ a_7`, every fixed point of `Φ_c` in the ball
of radius `a_7` is `D̃(B)(c)`. -/
theorem unitD_apply_eq_of_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L) (hfix : z = unitFixedMap r L V c B z) :
    unitD r L V B c.1 c.2 = z :=
  unitD_apply_eq (existsUnique_unitFixedPoint hr hL hm h hB) hz hfix

/-- **`lem:unit-average-bond`(iii), the bound of `D̃`**: `‖D̃(B)(c)‖ ≤ C_ul ‖B‖_c²` for
`‖B‖_c ≤ a_7`. -/
theorem norm_unitD_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ‖unitD r L V B c.1 c.2‖ ≤ unitConst r L * blockNorm L c B ^ 2 :=
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  norm_le_of_unitFixedPoint hr hL hm h hB hD.1 hD.2

/-! #### The holomorphy of `D̃`

The Core obtains the holomorphy of `D̃(·)(c)` as the uniform limit of the holomorphic iterates of
`Φ_c`.  Here `D̃(·)(c)` is shown analytic, which is stronger, by the analytic implicit function
theorem (`analyticOnNhd_of_isFixedPt_of_lipschitzOnWith`): `Φ_c` is analytic jointly in `B`, in
`A` at a fixed `u`, and in `z` (`analyticAt_unitFixedMap_comp`), it is a contraction of the ball of
radius `a_7` (`lipschitzOnWith_unitFixedMap`), and the fixed point lies inside that ball
(`norm_unitD_apply_lt`). -/

/-- **The arguments of `C̃` in `Φ_c`** (Core, the proof of `lem:unit-average-bond`(iii)): for
`‖B‖_c ≤ a_7` and `‖z‖ ≤ a_7`, `‖B - δ_c (L q_c)⁻¹ z‖_c ≤ (1 + 2 L³) a_7 ≤ r_0/4`. -/
theorem blockNorm_sub_single_inverse_unitQc_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L) :
    blockNorm L c
      (B - Form1.single (unitCentralBond L c) (Ring.inverse ((L : ℂ) • unitQc r L V c) z)) ≤
        unitRadius r L / 4 := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL.pos
  have h0 := unitRadius_pos hr.pos hL.pos
  have ha := (UnitAverageBond.arg_small hL1 h0 (unitRadius_le_one hL.pos)
    (((Form1.single (unitCentralBond L c)).comp
      (Ring.inverse ((L : ℂ) • unitQc r L V c))).restrictScalars ℝ)
    (norm_single_inverse_unitQc_le hr hL hm h) (0 : Form1 N (L * m))
    (by rw [norm_zero]; positivity) hz).2
  have hs := (blockNorm_le_norm c _).trans (norm_single_inverse_unitQc_le hr hL hm h z)
  have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
  have ha0 : 0 ≤ unitFixedRadius r L := (norm_nonneg z).trans hz
  calc blockNorm L c (B - _)
      ≤ blockNorm L c B + blockNorm L c (Form1.single (unitCentralBond L c)
          (Ring.inverse ((L : ℂ) • unitQc r L V c) z)) := by
        rw [sub_eq_add_neg, ← blockNorm_neg c (Form1.single _ _)]
        exact blockNorm_add_le c _ _
    _ ≤ unitFixedRadius r L + 2 * L ^ 3 * unitFixedRadius r L := by
        gcongr
        exact hs.trans (by gcongr)
    _ ≤ 3 * L ^ 3 * unitFixedRadius r L := by nlinarith
    _ ≤ unitRadius r L / 4 := ha

/-- **`Φ_c` is a contraction** (Core, the proof of `lem:unit-average-bond`(iii)): for
`‖B‖_c ≤ a_7`, `Φ_c` has the Lipschitz constant `1/2` on the closed ball of radius `a_7`, by
`eq:unit-remainder` (upstream's `CoreLean.UnitAverageBond.lipschitz_ball`). -/
theorem lipschitzOnWith_unitFixedMap (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    LipschitzOnWith (1 / 2) (unitFixedMap r L V c B) (closedBall 0 (unitFixedRadius r L)) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
  rw [mem_closedBall_zero_iff] at hz hz'
  rw [dist_eq_norm, dist_eq_norm, unitFixedMap_eq_restrictOn hL hm,
    unitFixedMap_eq_restrictOn hL hm]
  have hl := UnitAverageBond.lipschitz_ball (Nat.one_le_cast.2 hL.pos)
    (unitRadius_pos hr.pos hL.pos) (unitRadius_le_one hL.pos)
    (((Form1.single (unitCentralBond L c)).comp
      (Ring.inverse ((L : ℂ) • unitQc r L V c))).restrictScalars ℝ)
    (norm_single_inverse_unitQc_le hr hL hm h) (fun X ↦ unitC r L V X c.1 c.2)
    (fun _ _ ↦ norm_unitC_apply_sub_le_of_norm_le hr hL hm h)
    (Form1.restrictOn (blockPair L c.1 c.2) B) hB hz hz'
  exact hl.trans_eq (by norm_num)

/-- **`Φ_c` maps the closed ball of radius `a_7` into itself** (Core, the proof of
`lem:unit-average-bond`(iii)): for `‖B‖_c ≤ a_7`, by `eq:unit-remainder` (upstream's
`CoreLean.UnitAverageBond.maps_ball`). -/
theorem mapsTo_unitFixedMap (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    Set.MapsTo (unitFixedMap r L V c B) (closedBall 0 (unitFixedRadius r L))
      (closedBall 0 (unitFixedRadius r L)) := fun z hz ↦ by
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [unitFixedMap_eq_restrictOn hL hm]
  exact UnitAverageBond.maps_ball (Nat.one_le_cast.2 hL.pos) (unitRadius_pos hr.pos hL.pos)
    (unitRadius_le_one hL.pos) (((Form1.single (unitCentralBond L c)).comp
      (Ring.inverse ((L : ℂ) • unitQc r L V c))).restrictScalars ℝ)
    (norm_single_inverse_unitQc_le hr hL hm h) (fun X ↦ unitC r L V X c.1 c.2)
    (fun _ ↦ norm_unitC_apply_le_of_norm_le hr hL hm h)
    (Form1.restrictOn (blockPair L c.1 c.2) B) hB hz

/-- `D̃(B)(c)` lies inside the ball of radius `a_7`: `‖D̃(B)(c)‖ ≤ C_ul a_7² < a_7` for
`‖B‖_c ≤ a_7` (`norm_unitD_apply_le`), since `12 L³ C_ul a_7 = L⁻³ ≤ 1`. -/
theorem norm_unitD_apply_lt (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ‖unitD r L V B c.1 c.2‖ < unitFixedRadius r L := by
  have ha := unitFixedRadius_pos hr.pos hL.pos
  have hC := unitConst_pos hr.pos hL.pos
  have hCa := unitConst_mul_unitFixedRadius_le hr.pos hL.pos
  have hb := blockNorm_nonneg c B
  calc ‖unitD r L V B c.1 c.2‖ ≤ unitConst r L * blockNorm L c B ^ 2 :=
        norm_unitD_apply_le hr hL hm h hB
    _ ≤ unitConst r L * unitFixedRadius r L ^ 2 := by gcongr
    _ = unitConst r L * unitFixedRadius r L * unitFixedRadius r L := by ring
    _ ≤ 1 / 12 * unitFixedRadius r L := by gcongr
    _ < unitFixedRadius r L := by linarith

/-- **`Φ_c` is analytic, jointly in the configuration, in `B` and in `z`** (Core, the proof of
`lem:unit-average-bond`(iii)): along families `V(p)`, `B(p)`, `z(p)` analytic at `p₀`, where at `p₀`
the hypothesis of the lemma holds, `‖B‖_c ≤ a_7` and `‖z‖ ≤ a_7`, the map
`p ↦ Φ_c(z(p)) = C̃(B(p) - δ_c (L q_c)⁻¹ z(p))(c)`, formed with `V(p)`, is analytic at `p₀`:
`L q_c` is (`analyticAt_smul_unitQc_comp`), hence so is its inverse at the unit `L q_c(V(p₀))`
(`isUnit_unitQc`), and `C̃` is analytic along analytic families (`analyticAt_unitC_apply_comp`). -/
theorem analyticAt_unitFixedMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {V : E → Config N (L * m)}
    {B : E → Form1 N (L * m)} {z : E → Mat} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (hB : AnalyticAt ℂ B p₀)
    (hz : AnalyticAt ℂ z p₀) (h : IsNearTrivialWith L G (V p₀) c (unitNearRadius r L) u A)
    (hB₀ : blockNorm L c (B p₀) ≤ unitFixedRadius r L) (hz₀ : ‖z p₀‖ ≤ unitFixedRadius r L) :
    AnalyticAt ℂ (fun p ↦ unitFixedMap r L (V p) c (B p) (z p)) p₀ := by
  have hρ := unitNearRadius_le_unitRadius hr.pos hL.pos
  have hV₀ := h.avgLoopsLtAt hr hL hm hρ
  obtain ⟨q, hq⟩ := isUnit_unitQc hr hL hm h
  have hW : AnalyticAt ℂ (fun p ↦ Ring.inverse ((L : ℂ) • unitQc r L (V p) c)) p₀ :=
    (analyticAt_inverse (𝕜 := ℂ) q).comp_of_eq
      (analyticAt_smul_unitQc_comp hL hr.lt_one.le hV hV₀) hq.symm
  have hX : AnalyticAt ℂ (fun p ↦ B p - Form1.single (unitCentralBond L c)
      (Ring.inverse ((L : ℂ) • unitQc r L (V p) c) (z p))) p₀ :=
    hB.sub ((Form1.single (unitCentralBond L c)).analyticAt _ |>.comp_of_eq (hW.clm_apply hz) rfl)
  have h0 := unitRadius_pos hr.pos hL.pos
  have hX₀ := (blockNorm_sub_single_inverse_unitQc_le hr hL hm h hB₀ hz₀).trans_lt
    (show unitRadius r L / 4 < unitRadius r L by linarith)
  exact analyticAt_unitC_apply_comp hL hr.lt_one.le hV hX hV₀
    (h.avgLoopsLtAt_moveC hr hL hm hρ hX₀)
    ((norm_blockAverage_mul_inv_sub_one_le hr hL hm h hX₀).trans_lt (by norm_num))

/-- **`D̃` is analytic, jointly in the configuration and the form** (Core,
`lem:unit-average-bond`(iii)): along families `V(p)` and `B(p)` analytic on an open set `U` of a
complex Banach space, such that at each `p ∈ U` the hypothesis of the lemma holds for `V(p)` and
`‖B(p)‖_c ≤ a_7`, the map `p ↦ D̃(B(p))(c)` formed with `V(p)` is analytic on `U`: it is the fixed
point of the analytic family `Φ_c` of contractions (`analyticAt_unitFixedMap_comp`,
`lipschitzOnWith_unitFixedMap`), inside the ball (`norm_unitD_apply_lt`), hence analytic by the
analytic implicit function theorem (`analyticOnNhd_of_isFixedPt_of_lipschitzOnWith`). -/
theorem analyticOnNhd_unitD_apply_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {V : E → Config N (L * m)}
    {B : E → Form1 N (L * m)} {U : Set E} (hU : IsOpen U)
    (hV : ∀ p ∈ U, ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p)
    (hB : ∀ p ∈ U, AnalyticAt ℂ B p)
    (hN : ∀ p ∈ U, ∃ (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
      IsNearTrivialWith L G (V p) c (unitNearRadius r L) u A)
    (hB₀ : ∀ p ∈ U, blockNorm L c (B p) ≤ unitFixedRadius r L) :
    AnalyticOnNhd ℂ (fun p ↦ unitD r L (V p) (B p) c.1 c.2) U := by
  have ha := (unitFixedRadius_pos hr.pos hL.pos).ne'
  choose! u' A' hN using hN
  refine analyticOnNhd_of_isFixedPt_of_lipschitzOnWith (𝕜 := ℂ) (K := 1 / 2)
    (Φ := fun q : E × Mat ↦ unitFixedMap r L (V q.1) c (B q.1) q.2)
    (s := closedBall 0 (unitFixedRadius r L)) hU (by norm_num) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hV' : ∀ σ w, AnalyticAt ℂ (fun q : E × Mat ↦ ((V q.1 σ w : GLN) : Mat))
        (p, unitD r L (V p) (B p) c.1 c.2) := fun σ w ↦ (hV p hp σ w).comp_of_eq analyticAt_fst rfl
    have hB' : AnalyticAt ℂ (fun q : E × Mat ↦ B q.1) (p, unitD r L (V p) (B p) c.1 c.2) :=
      (hB p hp).comp_of_eq analyticAt_fst rfl
    have hΦ := analyticAt_unitFixedMap_comp (V := fun q ↦ V q.1) (B := fun q ↦ B q.1)
      (z := fun q ↦ q.2) (p₀ := (p, unitD r L (V p) (B p) c.1 c.2)) hr hL hm hV' hB'
      analyticAt_snd (hN p hp) (by exact hB₀ p hp)
      (by exact (unitD_apply_spec_of_le hr hL hm (hN p hp) (hB₀ p hp)).1)
    exact hΦ
  · dsimp only
    exact (unitD_apply_spec_of_le hr hL hm (hN p hp) (hB₀ p hp)).2.symm
  · dsimp only
    exact lipschitzOnWith_unitFixedMap hr hL hm (hN p hp) (hB₀ p hp)
  · rw [interior_closedBall _ ha, mem_ball_zero_iff]
    exact norm_unitD_apply_lt hr hL hm (hN p hp) (hB₀ p hp)

/-- **`lem:unit-average-bond`(iii), analyticity of `D̃` in `B`**: `D̃(·)(c)` is analytic on
`‖B‖_c < a_7` (`analyticOnNhd_unitD_apply_comp`). -/
theorem analyticOnNhd_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    AnalyticOnNhd ℂ (fun B ↦ unitD r L V B c.1 c.2) {B | blockNorm L c B < unitFixedRadius r L} :=
  analyticOnNhd_unitD_apply_comp (V := fun _ ↦ V) hr hL hm (isOpen_setOf_blockNorm_lt c _)
    (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_id) (fun _ _ ↦ ⟨u, A, h⟩)
    fun _ hB ↦ le_of_lt hB

/-- **`lem:unit-average-bond`(iii), analyticity of `D̃` in `A` at a fixed `u`**: with
`V = (e^{iA})^{u⁻¹}`, `D̃(B)(c)` is analytic in `A` on `‖A‖_c < r_0²/(32 L³)` (`unitNearRadius`),
for `‖B‖_c ≤ a_7`: at each such `A` the hypothesis of the lemma holds
(`isNearTrivialWith_gauge_moveC_one`), and the values of `(e^{iA})^{u⁻¹}` are analytic in `A`
(`analyticOnNhd_unitD_apply_comp`). -/
theorem analyticOnNhd_unitD_apply_gauge (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    AnalyticOnNhd ℂ
      (fun A ↦ unitD r L ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) B c.1 c.2)
      {A | blockNorm L c A < unitNearRadius r L} :=
  analyticOnNhd_unitD_apply_comp (B := fun _ ↦ B) hr hL hm (isOpen_setOf_blockNorm_lt c _)
    (fun _ _ σ w ↦ Config.analyticAt_gauge_apply
      (AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) analyticAt_id) _ σ w)
    (fun _ _ ↦ analyticAt_const)
    (fun _ hA ↦ ⟨u, _, isNearTrivialWith_gauge_moveC_one hu hu₁ (le_of_lt hA)⟩) fun _ _ ↦ hB

/-- **`lem:unit-average-bond`(iii), holomorphy of `D̃` in `B`**: `D̃(·)(c)` is holomorphic on
`‖B‖_c < a_7`; it is even analytic there (`analyticOnNhd_unitD_apply`). -/
theorem differentiableOn_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitD r L V B c.1 c.2)
      {B | blockNorm L c B < unitFixedRadius r L} :=
  (analyticOnNhd_unitD_apply hr hL hm h).differentiableOn

/-- **`lem:unit-average-bond`(iii), holomorphy of `D̃` in `A` at a fixed `u`**: with
`V = (e^{iA})^{u⁻¹}`, `D̃(B)(c)` is holomorphic in `A` on `‖A‖_c < r_0²/(32 L³)`
(`unitNearRadius`), for `‖B‖_c ≤ a_7`; it is even analytic there
(`analyticOnNhd_unitD_apply_gauge`). -/
theorem differentiableOn_unitD_apply_gauge (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    DifferentiableOn ℂ
      (fun A ↦ unitD r L ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) B c.1 c.2)
      {A | blockNorm L c A < unitNearRadius r L} :=
  (analyticOnNhd_unitD_apply_gauge hr hL hm hu hu₁ hB).differentiableOn

/-- **`D̃ - C̃` vanishes to the third order** (Core, the proof of `lem:unit-average-bond`(iii)):
for `‖B‖_c ≤ a_7`, `‖D̃(B)(c) - C̃(B)(c)‖ ≤ 96 L⁶ C_ul ‖B‖_c³ / r_0²`.  As in the Core:
`D̃(B)(c) - C̃(B)(c) = Φ_c(D̃(B)(c)) - Φ_c(0)`, and `eq:unit-remainder` with
`‖δ_c (L q_c)⁻¹ D̃(B)(c)‖_c ≤ 2 L³ C_ul ‖B‖_c²` and
`max {‖B‖_c, ‖B - δ_c (L q_c)⁻¹ D̃(B)(c)‖_c} ≤ (1 + 2 L³ C_ul a_7) ‖B‖_c ≤ 3 L³ ‖B‖_c`. -/
theorem norm_unitD_apply_sub_unitC_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ‖unitD r L V B c.1 c.2 - unitC r L V B c.1 c.2‖ ≤
      96 * L ^ 6 * unitConst r L * blockNorm L c B ^ 3 / unitRadius r L ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL.pos
  have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
  have h0 := unitRadius_pos hr.pos hL.pos
  have hC := unitConst_pos hr.pos hL.pos
  have h12 := twelve_mul_unitConst_mul_unitFixedRadius hr.pos hL.pos
  have hb := blockNorm_nonneg c B
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  have hDb := norm_unitD_apply_le hr hL hm h hB
  set b := blockNorm L c B
  set D := unitD r L V B c.1 c.2
  set W := Ring.inverse ((L : ℂ) • unitQc r L V c)
  have hs : blockNorm L c (Form1.single (unitCentralBond L c) (W D)) ≤
      2 * L ^ 3 * (unitConst r L * b ^ 2) :=
    (blockNorm_le_norm c _).trans ((norm_single_inverse_unitQc_le hr hL hm h D).trans (by gcongr))
  have hC0 : unitC r L V B c.1 c.2 = unitFixedMap r L V c B 0 := by
    simp [unitFixedMap]
  have hB0 : b ≤ unitRadius r L / 4 := by
    have := blockNorm_sub_single_inverse_unitQc_le hr hL hm h hB (z := 0)
      (norm_zero.trans_le ((norm_nonneg D).trans hD.1))
    rwa [map_zero, map_zero, sub_zero] at this
  -- `2 L³ C_ul ‖B‖_c ≤ 1/6`
  have hCb : 2 * L ^ 3 * unitConst r L * b ≤ 1 / 6 := by
    have : 2 * L ^ 3 * unitConst r L * b ≤ 2 * L ^ 3 * unitConst r L * unitFixedRadius r L := by
      gcongr
    have hinv : ((L : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL3
    nlinarith
  have hmax : max (blockNorm L c (B - Form1.single (unitCentralBond L c) (W D))) b ≤
      3 * L ^ 3 * b := by
    refine max_le ?_ (by nlinarith)
    calc blockNorm L c (B - Form1.single (unitCentralBond L c) (W D))
        ≤ b + blockNorm L c (Form1.single (unitCentralBond L c) (W D)) := by
          rw [sub_eq_add_neg, ← blockNorm_neg c (Form1.single _ _)]
          exact blockNorm_add_le c _ _
      _ ≤ b + 2 * L ^ 3 * (unitConst r L * b ^ 2) := by gcongr
      _ = b + (2 * L ^ 3 * unitConst r L * b) * b := by ring
      _ ≤ b + 1 / 6 * b := by gcongr
      _ ≤ 3 * L ^ 3 * b := by nlinarith
  have hdiff : blockNorm L c ((B - Form1.single (unitCentralBond L c) (W D)) - B) ≤
      2 * L ^ 3 * (unitConst r L * b ^ 2) := by
    rw [sub_sub_cancel_left, blockNorm_neg]
    exact hs
  calc ‖D - unitC r L V B c.1 c.2‖
      = ‖unitC r L V (B - Form1.single (unitCentralBond L c) (W D)) c.1 c.2 -
          unitC r L V B c.1 c.2‖ := by
        congr 2
        exact hD.2
    _ ≤ 16 / unitRadius r L ^ 2 *
          max (blockNorm L c (B - Form1.single (unitCentralBond L c) (W D))) b *
          blockNorm L c ((B - Form1.single (unitCentralBond L c) (W D)) - B) :=
        norm_unitC_apply_sub_le hr hL hm h
          (by exact blockNorm_sub_single_inverse_unitQc_le hr hL hm h hB hD.1) (by exact hB0)
    _ ≤ 16 / unitRadius r L ^ 2 * (3 * L ^ 3 * b) * (2 * L ^ 3 * (unitConst r L * b ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmax (by positivity)) hdiff
          (blockNorm_nonneg c _) (by positivity)
    _ = 96 * L ^ 6 * unitConst r L * b ^ 3 / unitRadius r L ^ 2 := by ring

/-- **`lem:unit-average-bond`(iii), the part of the second order of `D̃`**: the quadratic term
`½ D²D̃(0)(B, B)` of the Taylor expansion of `D̃(·)(c)` at `0` is `C̃^{(2)}(B)(c)`, for every form
`B`.  As in the Core: `D̃(·)(c) - C̃(·)(c)` vanishes to the third order
(`norm_unitD_apply_sub_unitC_apply_le`), so that along the line `t ↦ t B` it has no Taylor
coefficient of order two (`AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line`); both maps are
analytic near `0` (`analyticOnNhd_unitD_apply`, `IsNearTrivialWith.analyticOnNhd_unitC_apply`). -/
theorem iteratedFDeriv_two_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (B : Form1 N (L * m)) :
    (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (fun B ↦ unitD r L V B c.1 c.2) 0 (fun _ ↦ B) =
      unitC2 r L V B c.1 c.2 := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  have ha := unitFixedRadius_pos hr.pos hL.pos
  have har : unitFixedRadius r L ≤ unitRadius r L := by
    linarith [unitFixedRadius_le_unitRadius_div_two hr.pos hL.pos]
  set s := {B : Form1 N (L * m) | blockNorm L c B < unitFixedRadius r L}
  have hf := analyticOnNhd_unitD_apply hr hL hm h
  have hg : AnalyticOnNhd ℂ (fun B ↦ unitC r L V B c.1 c.2) s :=
    (h.analyticOnNhd_unitC_apply hr hL hm
      (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos)).mono fun _ hB ↦
        (show _ < _ from hB).trans_le har
  have hs0 : (0 : Form1 N (L * m)) ∈ s := by simpa [s, blockNorm_zero] using ha
  set b := blockNorm L c B
  have hb := blockNorm_nonneg c B
  -- along the line `t ↦ t B`, `D̃ - C̃` vanishes to the third order
  have hline : ∀ t : ℂ, ‖t‖ < unitFixedRadius r L / (b + 1) →
      blockNorm L c (0 + t • B) < unitFixedRadius r L := fun t ht ↦ by
    rw [zero_add, blockNorm_smul]
    rw [lt_div_iff₀ (by positivity)] at ht
    nlinarith [norm_nonneg t]
  have hzero := (hf.sub hg).iteratedFDeriv_apply_eq_zero_of_line (x := 0) (v := B) (k := 2)
    (K := 96 * L ^ 6 * unitConst r L * b ^ 3 / unitRadius r L ^ 2) (by positivity) hline
    fun t ht ↦ by
      refine (norm_unitD_apply_sub_unitC_apply_le hr hL hm h (hline t ht).le).trans_eq ?_
      rw [zero_add, blockNorm_smul]
      ring
  rw [iteratedFDeriv_sub_apply (hf 0 hs0).contDiffAt (hg 0 hs0).contDiffAt,
    sub_apply, sub_eq_zero] at hzero
  rw [hzero, unitC2_apply]

/-! #### `lem:unit-average-bond`(iv): the fixed point is real -/

/-- **`(L q_c)⁻¹` maps `𝔤` to itself** (Core, the proof of `lem:unit-average-bond`(iv)): if `A` has
values in `𝔤` on the bonds of `B^1(c)`, `L q_c` is an invertible map (`isUnit_unitQc`) which maps
the finite-dimensional real space `𝔤` into itself (`unitQc_mapsTo_lie`), hence onto itself, so
that its inverse maps `𝔤` into itself (`LinearMap.mapsTo_of_leftInverse`). -/
theorem inverse_unitQc_mapsTo_lie (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie) :
    Set.MapsTo (Ring.inverse ((L : ℂ) • unitQc r L V c) : Mat →L[ℂ] Mat) G.lie G.lie := by
  set T : Mat →L[ℂ] Mat := (L : ℂ) • unitQc r L V c
  have hT : Set.MapsTo T G.lie G.lie := fun Z hZ ↦ by
    have := G.smul_mem_lie (unitQc_mapsTo_lie hG hr hL hm h hA hZ) L
    rwa [Complex.ofReal_natCast] at this
  have hinv : Function.LeftInverse (Ring.inverse T : Mat →L[ℂ] Mat) T := fun Z ↦ by
    change (Ring.inverse T * T) Z = Z
    rw [Ring.inverse_mul_cancel T (isUnit_unitQc hr hL hm h)]
    rfl
  exact LinearMap.mapsTo_of_leftInverse (p := GaugeGroup.lieSubmodule hG)
    (f := (T : Mat →ₗ[ℂ] Mat).restrictScalars ℝ) hinv hT

/-- **`Φ_c` maps the ball of `𝔤` into `𝔤`** (Core, the proof of `lem:unit-average-bond`(iv)): if
`A` and `B` have values in `𝔤` on the bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, then `Φ_c(z) ∈ 𝔤` for
`z ∈ 𝔤` with `‖z‖ ≤ a_7`: the argument `B - δ_c (L q_c)⁻¹ z` of `C̃` has values in `𝔤`
(`inverse_unitQc_mapsTo_lie`) and `‖·‖_c ≤ r_0/4` (`blockNorm_sub_single_inverse_unitQc_le`), so
that `C̃` of it lies in `𝔤` (`unitC_apply_mem_lie`). -/
theorem unitFixedMap_mem_lie (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat} (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hzg : z ∈ G.lie) : unitFixedMap r L V c B z ∈ G.lie := by
  refine unitC_apply_mem_lie hG hr hL hm h hA (fun σ w hw hw' ↦ ?_)
    ((blockNorm_sub_single_inverse_unitQc_le hr hL hm h hB hz).trans_lt
      (by linarith [unitRadius_pos hr.pos hL.pos]))
  rw [Pi.sub_apply, Pi.sub_apply, Form1.single_apply]
  refine hG.sub_mem (hBg σ w hw hw') ?_
  split_ifs
  exacts [inverse_unitQc_mapsTo_lie hG hr hL hm h hA hzg, G.zero_mem_lie]

/-- **`lem:unit-average-bond`(iv), the fixed point is real**: if `A` and `B` have values in `𝔤`
on the bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, the fixed point lies in `𝔤`: `Φ_c` contracts the
ball of radius `a_7` (`lipschitzOnWith_unitFixedMap`) and maps its closed subset of the elements of
`𝔤` into itself (`mapsTo_unitFixedMap`, `unitFixedMap_mem_lie`), so that its fixed point lies in
that subset (`LipschitzOnWith.mem_of_isFixedPt`).  The hypothesis
`G.LieInput` is as in `unitQc_mapsTo_lie`: it holds for the Core's compact connected `G`
(`GaugeGroup.lieInput_of_isClosed`), and the statement is true without it (Yamabe's theorem),
which is out of scope here. -/
theorem mem_lie_of_unitFixedPoint (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat} (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) : z ∈ G.lie := by
  -- the closed ball of `𝔤` of radius `a_7`, which `Φ_c` maps into itself
  set t := closedBall (0 : Mat) (unitFixedRadius r L) ∩ G.lie
  have ht : IsClosed t := isClosed_closedBall.inter hG.isClosed_lie
  have hmaps : Set.MapsTo (unitFixedMap r L V c B) t t := fun z' hz' ↦
    ⟨mapsTo_unitFixedMap hr hL hm h hB hz'.1,
      unitFixedMap_mem_lie hG hr hL hm h hA hBg hB (mem_closedBall_zero_iff.1 hz'.1) hz'.2⟩
  have hne : t.Nonempty :=
    ⟨0, mem_closedBall_self (unitFixedRadius_pos hr.pos hL.pos).le, G.zero_mem_lie⟩
  exact ((lipschitzOnWith_unitFixedMap hr hL hm h hB).mem_of_isFixedPt (by norm_num) ht
    Set.inter_subset_left hmaps hne (mem_closedBall_zero_iff.2 hz) hfix.symm).2

/-- **`lem:unit-average-bond`(iv), `D̃` is real**: if `A` and `B` have values in `𝔤` on the bonds
of `B^1(c)` and `‖B‖_c ≤ a_7`, then `D̃(B)(c) ∈ 𝔤` (`mem_lie_of_unitFixedPoint`, with its
hypothesis `G.LieInput`). -/
theorem unitD_apply_mem_lie (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) : unitD r L V B c.1 c.2 ∈ G.lie :=
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  mem_lie_of_unitFixedPoint hG hr hL hm h hA hBg hB hD.1 hD.2

/-- **`lem:unit-average-bond`(iii), the fixed point in `𝔤^c`**: if `A` and `B` have values in
`𝔤^c` on the bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, the fixed point of `Φ_c` in the ball of radius
`a_7` lies in `𝔤^c`. -/
theorem mem_lieC_of_unitFixedPoint (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat} (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) : z ∈ G.lieC := by
  sorry

/-- **`lem:unit-average-bond`(iii), `D̃` on `𝔤^c`**: if `A` and `B` have values in `𝔤^c` on the
bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, then `D̃(B)(c) ∈ 𝔤^c`. -/
theorem unitD_apply_mem_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) : unitD r L V B c.1 c.2 ∈ G.lieC :=
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  mem_lieC_of_unitFixedPoint hG hr hL hm h hA hBg hB hD.1 hD.2

end Estimates

end UnitAverageFixedPoint

end WilsonLoop

end CoreLean
