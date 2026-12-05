import CoreLean.WilsonLoop.Core.UnitAverage

/-!
# The average on the unit lattice at one bond: `lem:unit-average-bond` and the fixed point `D̃`

The estimates of the average on the unit lattice at one bond `c` of the block lattice (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`), for a configuration `V`
which is, after a gauge transformation `u` with values in `G` and `u(c_-) = 1`, the small field
`e^{iA}` on the bonds of the two blocks `B^1(c)` of `c` (`IsNearTrivialWith`): the holomorphy and
the bounds of the left side `F` of `eq:unit-average`, the form `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}`
and its inverse, the bounds `eq:unit-remainder` of the remainder `C̃`, the fixed point
`D̃(B)(c)` of `Φ_c(z) = C̃(B - δ_c (L q_c)⁻¹ z)(c)`, and the reality of these objects.  The
objects themselves are in `Core/UnitAverage.lean`.

## Main definitions

* `CoreLean.WilsonLoop.avgHoloRadius`, `unitRadius`, `unitFixedRadius`, `unitConst`,
  `unitNearRadius`: the numbers `r_M`, `r_0`, `a_7`, `C_ul` and `r_0²/(32 L³)`.
* `CoreLean.WilsonLoop.blockNorm`: the norm `‖Y‖_c = ‖Y‖_{∞, B^1(c)}`;
  `CoreLean.WilsonLoop.IsNearTrivialWith`: the hypothesis of `lem:unit-average-bond`.
* `CoreLean.WilsonLoop.unitFixedMap`, `unitD`: the map `Φ_c` and its fixed point `D̃(B)(c)` in the
  ball of radius `a_7` (`lem:unit-average-bond`(iii)).

## Main statements

* `CoreLean.WilsonLoop.twelve_mul_unitConst_mul_unitFixedRadius`: `12 L³ C_ul a_7 = L⁻³`.
* `lem:unit-average-bond`, sorried: (i) `norm_blockAverage_mul_inv_sub_one_le`,
  `norm_unitAvgLog_apply_le_one`, `differentiableOn_unitAvgLog_apply`,
  `differentiableOn_unitAvgLog_apply_gauge`, `exists_unitQc_eq`, `isUnit_unitQc`,
  `norm_inverse_unitQc_le`, `norm_unitQ_apply_le`; (ii) `norm_unitC_apply_le`,
  `norm_unitC_apply_sub_le`, `norm_unitC2_apply_le`; (iii) `existsUnique_unitFixedPoint`,
  `norm_le_of_unitFixedPoint`, `differentiableOn_unitD_apply`, `differentiableOn_unitD_apply_gauge`,
  `iteratedFDeriv_two_unitD_apply`; (iv) `unitQc_mapsTo_lie`, `unitC_apply_mem_lie`,
  `mem_lie_of_unitFixedPoint`; on `𝔤^c`, `unitQc_mapsTo_lieC`, `unitC_apply_mem_lieC`,
  `mem_lieC_of_unitFixedPoint`.
* Proved from them: `unitD_apply_spec_of_le`, `unitD_apply_eq_of_le`, `norm_unitD_apply_le`,
  `unitD_apply_mem_lie`, `unitD_apply_mem_lieC`.

## Implementation notes

* **Upstream.**  The analytic content of the lemma is proved upstream in abstract form, for
  holomorphic maps of normed spaces: `CoreLean.UnitAverageQ` (the inverse of `q_c`),
  `CoreLean.UnitRemainder` (`eq:unit-remainder`), `CoreLean.UnitAverageBond` (the fixed point).
  Each sorried statement says which; applying them needs the forms on the bonds of `B^1(c)` as a
  normed space with the norm `‖·‖_c`, the next unit.
* `r_M = r_G/(16L)` is the number of `lem:average-domain` as its proof fixes it.
* `‖Y‖_c` is the largest norm, for the operator norm of `M_N(ℂ)`, of the values of `Y` on the
  positive bonds with both ends in `B^1(c_-) ∪ B^1(c_+)`.
* **Total definitions.**  `D̃(B)(c)` is the unique fixed point of `Φ_c` in the ball of radius
  `a_7` of `M_N(ℂ)`, and zero where there is not exactly one.  Being unique in that ball, it is
  unique in the ball of `𝔤^c`, where it lies (`unitD_apply_mem_lieC`).
* **`𝔤^c`.**  The Core states the lemma for forms `A`, `B` with values in `𝔤^c`.  The hypothesis
  `IsNearTrivialWith` asks nothing of the values of `A`, and the statements hold for all forms
  `B`; the statements on `𝔤^c` and `𝔤` ask for these values where they are needed.  As in
  upstream's `Algebra`, the closure of `𝔤` under the bracket (`lem:lie-algebra`) is the hypothesis
  `G.LieInput`.

## References

* Core, `lem:average-domain`, `lem:unit-average-bond`, `def:coordinate-setting`,
  `prop:unit-linearising`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

section UnitAverageEstimates

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}

/-! ### The numbers and the hypothesis of `lem:unit-average-bond` -/

variable (r L)

/-- The number `r_M = r_G/(16L)` of `lem:average-domain`, as its proof fixes it: for a form `A`
with `‖A‖_∞ < r_M` on the bonds of `B^1(c)`, the average `M(e^{iA}U)(c)` of a gauge field `U` with
small plaquettes is holomorphic in `A`. -/
def avgHoloRadius : ℝ := r / (16 * L)

/-- **The number `r_0 = min{(256 L)⁻¹, r_M/4}`** of `lem:unit-average-bond`. -/
def unitRadius : ℝ := min (256 * L : ℝ)⁻¹ (avgHoloRadius r L / 4)

/-- **The number `a_7 = r_0²/(192 L⁶)`** of `lem:unit-average-bond`, the radius of the ball of
the fixed point `D̃`. -/
def unitFixedRadius : ℝ := unitRadius r L ^ 2 / (192 * L ^ 6)

/-- **The number `C_ul = 16/r_0²`** of `lem:unit-average-bond`. -/
def unitConst : ℝ := 16 / unitRadius r L ^ 2

/-- The radius `r_0²/(32 L³)` of the forms `A` of the hypothesis of `lem:unit-average-bond`
(`IsNearTrivialWith`). -/
def unitNearRadius : ℝ := unitRadius r L ^ 2 / (32 * L ^ 3)

variable {r L}

theorem unitRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < unitRadius r L := by
  have : (0 : ℝ) < L := Nat.cast_pos.2 hL
  exact lt_min (by positivity) (by unfold avgHoloRadius; positivity)

/-- `12 L³ C_ul a_7 = L⁻³` (`lem:unit-average-bond`), the contraction factor of the fixed point
problem. -/
theorem twelve_mul_unitConst_mul_unitFixedRadius (hr : 0 < r) (hL : 0 < L) :
    12 * (L : ℝ) ^ 3 * unitConst r L * unitFixedRadius r L = ((L : ℝ) ^ 3)⁻¹ := by
  have h0 := (unitRadius_pos hr hL).ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  unfold unitConst unitFixedRadius
  field_simp
  ring

variable (L)

/-- **The norm `‖Y‖_c = ‖Y‖_{∞, B^1(c)}`** (Core, `lem:unit-average-bond`, `def:norms`(i)) of a
form of the unit lattice: the largest norm of its values on the positive bonds with both ends in
the two blocks `B^1(c_-) ∪ B^1(c_+)` of the bond `c` of the block lattice. -/
def blockNorm (c : Fin 4 × Site m) (Y : Form1 N (L * m)) : ℝ :=
  ⨆ b : {b : Fin 4 × Site (L * m) //
    blockPair L c.1 c.2 b.2 ∧ blockPair L c.1 c.2 (b.2 + unit _ b.1)}, ‖Y b.1.1 b.1.2‖

/-- **The hypothesis of `lem:unit-average-bond`** at the bond `c` of the block lattice, with the
gauge transformation `u` and the `1`-form `A`: `u` has values in `G` on the sites of `B^1(c)` and
`u(c_-) = 1`, `‖A‖_c ≤ ρ`, and `V^u = e^{iA}` on the bonds of `B^1(c)`.  The Core takes
`ρ = r_0²/(32 L³)`; a setting of the coordinates (`def:coordinate-setting`(iii)) asks it at every
bond of the setting. -/
structure IsNearTrivialWith (G : GaugeGroup N) (V : Config N (L * m)) (c : Fin 4 × Site m)
    (ρ : ℝ) (u : Site (L * m) → GLN) (A : Form1 N (L * m)) : Prop where
  /-- The transformation has values in `G` on the sites of the two blocks. -/
  mem : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier
  /-- The transformation is `1` at `c_-`. -/
  apply_minus : u (scaleSite L c.2) = 1
  /-- The form is small on the bonds of the two blocks. -/
  blockNorm_le : blockNorm L c A ≤ ρ
  /-- The transformed configuration is `e^{iA}` on the bonds of the two blocks. -/
  gauge_eq : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
    V.gauge u σ w = expU (Complex.I • A σ w)

variable {L}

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

/-! ### `lem:unit-average-bond`, sorried -/

section Estimates

variable {G : GaugeGroup N} {c : Fin 4 × Site m}
  {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}

/-- **`lem:unit-average-bond`(i), the matrix under the logarithm**: for `‖B‖_c < r_0` it lies
within `1/4` of `1`. -/
theorem norm_blockAverage_mul_inv_sub_one_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖(((moveC V B).blockAverage r L c.1 c.2 * (V.blockAverage r L c.1 c.2)⁻¹ : GLN) : Mat) -
      1‖ ≤ 1 / 4 := by
  sorry

/-- **`lem:unit-average-bond`(i), the bound**: for `‖B‖_c < r_0` the left side of
`eq:unit-average` has a norm of at most `1`. -/
theorem norm_unitAvgLog_apply_le_one (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitAvgLog r L V B c.1 c.2‖ ≤ 1 := by
  sorry

/-- **`lem:unit-average-bond`(i), holomorphy in `B`**: the left side of `eq:unit-average` at `c`
is holomorphic on `‖B‖_c < r_0`.  The left side of `eq:unit-average` is upstream's
`CoreLean.RelativeAverage.relLog` with the average of `def:average` in the place of `avgM`; the
bridge, which would give this from the holomorphy of `relLog`, is pending. -/
theorem differentiableOn_unitAvgLog_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2)
      {B | blockNorm L c B < unitRadius r L} := by
  sorry

/-- **`lem:unit-average-bond`(i), holomorphy in `A` at a fixed `u`**: with
`V = (e^{iA})^{u⁻¹}`, the left side of `eq:unit-average` at `c` is holomorphic in `A` on
`‖A‖_c < r_0²/(32 L³)` (`unitNearRadius`), for `‖B‖_c < r_0`.  The left side of
`eq:unit-average` is upstream's `CoreLean.RelativeAverage.relLog` with the average of
`def:average` in the place of `avgM`; the bridge, which would give this from the holomorphy of
`relLog`, is pending. -/
theorem differentiableOn_unitAvgLog_apply_gauge (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    DifferentiableOn ℂ
      (fun A ↦ unitAvgLog r L ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) B c.1 c.2)
      {A | blockNorm L c A < unitNearRadius r L} := by
  sorry

/-- **`lem:unit-average-bond`(i), the form of `q_c`**: `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}`, with the
first end `z_c` of the central bond and a linear map `E_c` of norm at most `1/4`. The bound on `E_c`
follows from upstream `CoreLean.UnitAverageQ.E_small` once the forms on the bonds of `B^1(c)` are
bridged to a normed space (next PR). -/
theorem exists_unitQc_eq (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    ∃ E : Mat →L[ℂ] Mat, ‖E‖ ≤ 1 / 4 ∧ ∀ Z, unitQc r L V c Z =
      ((L : ℂ) ^ 4)⁻¹ •
        (Ad (u (unitCentralBond L c).2) Z + E (Ad (u (unitCentralBond L c).2) Z)) := by
  sorry

/-- **`lem:unit-average-bond`(i): `q_c` is invertible** (by `exists_unitQc_eq` and the Neumann
series). Follows from `exists_unitQc_eq`, upstream `CoreLean.UnitAverageQ.q_inverse_bound` and
`‖Ad_u‖ = 1` for unitary `u` (next PR). -/
theorem isUnit_unitQc (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    IsUnit ((L : ℂ) • unitQc r L V c) := by
  sorry

/-- **`lem:unit-average-bond`(i): `‖(L q_c)⁻¹‖ ≤ 2 L³`**: the norm of `(L q_c)⁻¹` as an operator on
`M_N(ℂ)` with its operator norm.  Follows from `exists_unitQc_eq`, upstream
`CoreLean.UnitAverageQ.q_inverse_bound` and `‖Ad_u‖ = 1` for unitary `u` (next PR). -/
theorem norm_inverse_unitQc_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    ‖Ring.inverse ((L : ℂ) • unitQc r L V c)‖ ≤ 2 * L ^ 3 := by
  sorry

/-- **`lem:unit-average-bond`(i): `‖L (Q̃ B)(c)‖ ≤ ‖B‖_c / r_0`.** -/
theorem norm_unitQ_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (B : Form1 N (L * m)) :
    ‖(L : ℂ) • unitQ r L V B c.1 c.2‖ ≤ blockNorm L c B / unitRadius r L := by
  sorry

/-- **`lem:unit-average-bond`(ii), `eq:unit-remainder`, the bound**: for `‖B‖_c ≤ r_0/4`,
`‖C̃(B)(c)‖ ≤ 4 ‖B‖_c² / r_0²`.  Follows from upstream `CoreLean.UnitRemainder.remainder_square`
once the forms on the bonds of `B^1(c)` are bridged to a normed space (next PR). -/
theorem norm_unitC_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitRadius r L / 4) :
    ‖unitC r L V B c.1 c.2‖ ≤ 4 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 := by
  sorry

/-- **`lem:unit-average-bond`(ii), `eq:unit-remainder`, the Lipschitz bound**: for
`‖B‖_c, ‖B'‖_c ≤ r_0/4`,
`‖C̃(B)(c) - C̃(B')(c)‖ ≤ 16/r_0² · max{‖B‖_c, ‖B'‖_c} ‖B - B'‖_c`.  Follows from upstream
`CoreLean.UnitRemainder.remainder_lipschitz` once the forms on the bonds of `B^1(c)` are bridged to
a normed space (next PR). -/
theorem norm_unitC_apply_sub_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B B' : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitRadius r L / 4)
    (hB' : blockNorm L c B' ≤ unitRadius r L / 4) :
    ‖unitC r L V B c.1 c.2 - unitC r L V B' c.1 c.2‖ ≤
      16 / unitRadius r L ^ 2 * max (blockNorm L c B) (blockNorm L c B') *
        blockNorm L c (B - B') := by
  sorry

/-- **`lem:unit-average-bond`(ii), the part of the second order**:
`‖C̃^{(2)}(B)(c)‖ ≤ 8 ‖B‖_c² / r_0²`.  The Core states it for `‖B‖_c ≤ r_0/4`; `C̃^{(2)}` being
quadratic (`unitC2_smul`) and local, it holds for all `B`. -/
theorem norm_unitC2_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (B : Form1 N (L * m)) :
    ‖unitC2 r L V B c.1 c.2‖ ≤ 8 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 := by
  sorry

/-- **`lem:unit-average-bond`(iii), the fixed point**: for `‖B‖_c ≤ a_7` the equation
`z = C̃(B - δ_c (L q_c)⁻¹ z)(c)` (`unitFixedMap`) has exactly one solution with `‖z‖ ≤ a_7`, the
value `D̃(B)(c)` of `unitD` (`unitD_apply_spec_of_le`, `unitD_apply_eq_of_le`).  Its holomorphy
and its part of the second order: `differentiableOn_unitD_apply`,
`differentiableOn_unitD_apply_gauge`, `iteratedFDeriv_two_unitD_apply`.  Follows from upstream
`CoreLean.UnitAverageBond.unit_fixed_point` and `CoreLean.UnitAverageBond.unit_fixed_point_analytic`
(`UnitAverageAssembly.lean`) once the forms on the bonds of `B^1(c)` are bridged to a normed space
(next PR). -/
theorem existsUnique_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    ∃! z : Mat, ‖z‖ ≤ unitFixedRadius r L ∧ z = unitFixedMap r L V c B z := by
  sorry

/-- **`lem:unit-average-bond`(iii), the bound of the fixed point**:
`‖D̃(B)(c)‖ ≤ C_ul ‖B‖_c²`.  Follows from upstream `CoreLean.UnitAverageBond.unit_fixed_bound`
once the forms on the bonds of `B^1(c)` are bridged to a normed space (next PR). -/
theorem norm_le_of_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat}
    (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) :
    ‖z‖ ≤ unitConst r L * blockNorm L c B ^ 2 := by
  sorry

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

/-- **`lem:unit-average-bond`(iii), holomorphy of `D̃` in `B`**: `D̃(·)(c)` is holomorphic on
`‖B‖_c < a_7`. -/
theorem differentiableOn_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitD r L V B c.1 c.2)
      {B | blockNorm L c B < unitFixedRadius r L} := by
  sorry

/-- **`lem:unit-average-bond`(iii), holomorphy of `D̃` in `A` at a fixed `u`**: with
`V = (e^{iA})^{u⁻¹}`, `D̃(B)(c)` is holomorphic in `A` on `‖A‖_c < r_0²/(32 L³)`
(`unitNearRadius`), for `‖B‖_c ≤ a_7`. -/
theorem differentiableOn_unitD_apply_gauge (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitFixedRadius r L) :
    DifferentiableOn ℂ
      (fun A ↦ unitD r L ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) B c.1 c.2)
      {A | blockNorm L c A < unitNearRadius r L} := by
  sorry

/-- **`lem:unit-average-bond`(iii), the part of the second order of `D̃`**: the quadratic term
`½ D²D̃(0)(B, B)` of the Taylor expansion of `D̃(·)(c)` at `0` is `C̃^{(2)}(B)(c)`. -/
theorem iteratedFDeriv_two_unitD_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (B : Form1 N (L * m)) :
    (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (fun B ↦ unitD r L V B c.1 c.2) 0 (fun _ ↦ B) =
      unitC2 r L V B c.1 c.2 := by
  sorry

/-- **`lem:unit-average-bond`(iv), `q_c` is real**: if `A` has values in `𝔤`, `q_c` maps `𝔤` to
itself. -/
theorem unitQc_mapsTo_lie (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie) :
    Set.MapsTo (unitQc r L V c) G.lie G.lie := by
  sorry

/-- **`lem:unit-average-bond`(iv), `C̃` is real**: if `A` and `B` have values in `𝔤` on the bonds
of `B^1(c)` and `‖B‖_c < r_0`, then `C̃(B)(c) ∈ 𝔤`. -/
theorem unitC_apply_mem_lie (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B < unitRadius r L) : unitC r L V B c.1 c.2 ∈ G.lie := by
  sorry

/-- **`lem:unit-average-bond`(iv), the fixed point is real**: if `A` and `B` have values in `𝔤`
on the bonds of `B^1(c)` and `‖B‖_c ≤ a_7`, the fixed point lies in `𝔤`. -/
theorem mem_lie_of_unitFixedPoint (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) {z : Mat} (hz : ‖z‖ ≤ unitFixedRadius r L)
    (hfix : z = unitFixedMap r L V c B z) : z ∈ G.lie := by
  sorry

/-- **`lem:unit-average-bond`(iv), `D̃` is real**: if `A` and `B` have values in `𝔤` on the bonds
of `B^1(c)` and `‖B‖_c ≤ a_7`, then `D̃(B)(c) ∈ 𝔤`. -/
theorem unitD_apply_mem_lie (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lie)
    (hB : blockNorm L c B ≤ unitFixedRadius r L) : unitD r L V B c.1 c.2 ∈ G.lie :=
  have hD := unitD_apply_spec_of_le hr hL hm h hB
  mem_lie_of_unitFixedPoint hr hL hm h hA hBg hB hD.1 hD.2

/-! #### The statements on `𝔤^c`

The Core states `lem:unit-average-bond` for forms `A` and `B` with values in `𝔤^c`, and its
objects as maps of `𝔤^c`.  The objects here being defined on all of `M_N(ℂ)`, the following say
that they preserve `𝔤^c`.  As in upstream's `Algebra`, the closure of `𝔤` under the bracket
(`lem:lie-algebra`) is the hypothesis `G.LieInput`. -/

/-- **`lem:unit-average-bond`(i), `q_c` is a map of `𝔤^c`**: if `A` has values in `𝔤^c` on the
bonds of `B^1(c)`, `q_c` maps `𝔤^c` to itself. -/
theorem unitQc_mapsTo_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC) :
    Set.MapsTo (unitQc r L V c) G.lieC G.lieC := by
  sorry

/-- **`lem:unit-average-bond`(ii), `C̃` on `𝔤^c`**: if `A` and `B` have values in `𝔤^c` on the
bonds of `B^1(c)` and `‖B‖_c < r_0`, then `C̃(B)(c) ∈ 𝔤^c`. -/
theorem unitC_apply_mem_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC)
    {B : Form1 N (L * m)}
    (hBg : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → B σ w ∈ G.lieC)
    (hB : blockNorm L c B < unitRadius r L) : unitC r L V B c.1 c.2 ∈ G.lieC := by
  sorry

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

end UnitAverageEstimates

end WilsonLoop

end CoreLean
