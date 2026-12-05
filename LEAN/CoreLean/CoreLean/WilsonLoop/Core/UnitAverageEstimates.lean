import CoreLean.WilsonLoop.Core.UnitAverageLoops
import CoreLean.WilsonLoop.GaugeGroup
import CoreLean.WilsonLoop.GaugeGroup.Adjoint
import CoreLean.UnitAverageBond
import CoreLean.UnitAverageQ
import CoreLean.UnitRemainder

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
* `CoreLean.WilsonLoop.blockNorm`: the norm `‖Y‖_c = ‖Y‖_{∞, B^1(c)}`, the seminorm
  `Form1.supNormOn` of the two blocks of `c`;
  `CoreLean.WilsonLoop.IsNearTrivialWith`: the hypothesis of `lem:unit-average-bond`.
* `CoreLean.WilsonLoop.unitFixedMap`, `unitD`: the map `Φ_c` and its fixed point `D̃(B)(c)` in the
  ball of radius `a_7` (`lem:unit-average-bond`(iii)).

## Main statements

* `CoreLean.WilsonLoop.twelve_mul_unitConst_mul_unitFixedRadius`: `12 L³ C_ul a_7 = L⁻³`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.avgLoopsLtAt_moveC`, `IsNearTrivialWith.avgLoopsLtAt`:
  under the hypothesis of the lemma, the loops of `c` of `V` and of `e^{iB}V` (`‖B‖_c < r_0`)
  lie strictly inside the ball of radius `r_G` (an open subset of `𝒪_c`,
  `Core/UnitAverageLoops.lean`); `isNearTrivialWith_gauge_moveC_one`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_eq_Qpl`,
  `IsNearTrivialWith.unitQc_apply_eq_Qpl`: under the hypothesis of the lemma, `Q̃ = Q^{pl}(V)`
  at `c` (`def:unit-average`(i)), with upstream's `RelativeAverage.Qpl`.
* `lem:unit-average-bond`, sorried: (i) `norm_blockAverage_mul_inv_sub_one_le` (the bound `1/4`),
  `exists_unitQc_eq`; (ii) `norm_unitC2_apply_le`; (iii) `differentiableOn_unitD_apply`,
  `differentiableOn_unitD_apply_gauge`, `iteratedFDeriv_two_unitD_apply`; (iv) `unitQc_mapsTo_lie`,
  `unitC_apply_mem_lie`, `mem_lie_of_unitFixedPoint`; on `𝔤^c`, `unitQc_mapsTo_lieC`,
  `unitC_apply_mem_lieC`, `mem_lieC_of_unitFixedPoint`.
* Proved from these leaves and upstream's lemmas: (i) `norm_unitAvgLog_apply_le_half`,
  `norm_unitAvgLog_apply_le_one` (`RegularAverages.norm_LogM_le`),
  `differentiableOn_unitAvgLog_apply`, `differentiableOn_unitAvgLog_apply_gauge` (upstream's
  holomorphy of `avgM`, through `Core/UnitAverageBridge.lean`), `norm_unitQ_apply_le`
  (`CauchyBanach.norm_fderiv_le`), `exists_inverse_unitQc`,
  `isUnit_unitQc`, `norm_inverse_unitQc_le` (`UnitAverageQ.q_inverse_bound`),
  `exists_unitQc_eq_of_lieC` (`E_c` is a map of `𝔤^c`); (ii) `norm_unitC_apply_le_of_lt`,
  `norm_unitC_apply_le` (`UnitRemainder.remainder_square`), `norm_unitC_apply_sub_le`
  (`UnitRemainder.remainder_lipschitz`); (iii) `existsUnique_unitFixedPoint`,
  `norm_le_of_unitFixedPoint` (`UnitAverageBond.unit_fixed_point`, `unit_fixed_bound`),
  `unitD_apply_spec_of_le`, `unitD_apply_eq_of_le`, `norm_unitD_apply_le`, `unitD_apply_mem_lie`,
  `unitD_apply_mem_lieC`.

## Implementation notes

* **Upstream.**  The analytic content of (i)–(iii) is proved upstream in abstract form, for
  holomorphic maps of normed spaces: `CoreLean.UnitAverageQ` (the inverse of `q_c`),
  `CoreLean.UnitRemainder` (`eq:unit-remainder`), `CoreLean.UnitAverageBond` (the fixed point).
  They are applied on the normed space of the forms of the unit lattice with its supremum norm,
  which is at least `‖·‖_c` (`blockNorm_le_norm`), to `C̃(·)(c)` and to the restriction
  `1_{B^1(c)} B` of `B`, whose norm is `‖B‖_c` (`blockNorm_eq_norm_restrictOn`): `C̃(·)(c)` reads
  `B` on the bonds of `B^1(c)` only (`unitC_restrictOn`).
* **Holomorphy.**  Upstream's `UnitRemainder` asked for an analytic remainder; its two bounds of
  `eq:unit-remainder` now ask for a complex differentiable one, which is what (i) gives
  (`differentiableOn_unitAvgLog_apply`), Mathlib lacking the analyticity of holomorphic maps of
  several variables.
* **The loops.**  The Core bounds the loops of `e^{iB}V` through the product formula of
  `lem:product` and `‖Ψ(B, A)‖_c ≤ 3 r_0`; here the loops, closed at `c_-` where `u = 1`, are
  those of `e^{iB^u} e^{iA}`, and the product of the two exponentials on each bond gives the
  bound `e^{6L(‖B‖_c + ‖A‖_c)} - 1 < r_G` directly
  (`exp_six_mul_sub_one_lt_of_lt_unitRadius`).  Upstream's `avgM` is holomorphic where the loops
  lie within `1` of `1`, so that `lem:average-domain`(ii) is not needed.  The bound `1/4` of the
  matrix under the logarithm (`β_c`, the straight transport, the covariance) is the remaining
  leaf of the first statement of (i).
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

/-- `r_0 ≤ (256 L)⁻¹ ≤ 1`. -/
theorem unitRadius_le_one (hL : 0 < L) : unitRadius r L ≤ 1 :=
  (min_le_left _ _).trans (inv_le_one_of_one_le₀ (by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    linarith))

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
the two blocks `B^1(c_-) ∪ B^1(c_+)` of the bond `c` of the block lattice (`blockNorm_eq_iSup`),
the seminorm `Form1.supNormOn` of these blocks. -/
def blockNorm (c : Fin 4 × Site m) (Y : Form1 N (L * m)) : ℝ :=
  Form1.supNormOn (blockPair L c.1 c.2) Y

variable {L}

/-- `‖Y‖_c` is the supremum norm of the restriction of `Y` to the bonds of `B^1(c)`, extended by
zero: the bridge through which the abstract estimates on normed spaces apply. -/
theorem blockNorm_eq_norm_restrictOn (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c Y = ‖Form1.restrictOn (blockPair L c.1 c.2) Y‖ :=
  rfl

/-- `‖Y‖_c` is the largest norm of the values of `Y` on the bonds of `B^1(c)`. -/
theorem blockNorm_eq_iSup (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c Y = ⨆ b : Form1.bondsIn (blockPair L c.1 c.2), ‖Y b.1.1 b.1.2‖ :=
  Form1.supNormOn_eq_iSup Y

/-- `‖Y‖_c` is the seminorm `‖Y‖_{∞,X}` of the two blocks `X = B^1(c_-) ∪ B^1(c_+)`. -/
@[simp]
theorem blockNorm_eq_supNormOn (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c Y = Form1.supNormOn (blockPair L c.1 c.2) Y :=
  rfl

theorem blockNorm_zero (c : Fin 4 × Site m) : blockNorm L c (0 : Form1 N (L * m)) = 0 :=
  map_zero _

/-- The triangle inequality for `‖·‖_c`. -/
theorem blockNorm_add_le (c : Fin 4 × Site m) (Y Y' : Form1 N (L * m)) :
    blockNorm L c (Y + Y') ≤ blockNorm L c Y + blockNorm L c Y' :=
  map_add_le_add _ Y Y'

theorem blockNorm_smul (c : Fin 4 × Site m) (a : ℂ) (Y : Form1 N (L * m)) :
    blockNorm L c (a • Y) = ‖a‖ * blockNorm L c Y :=
  map_smul_eq_mul _ a Y

theorem blockNorm_neg (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c (-Y) = blockNorm L c Y :=
  map_neg_eq_map _ Y

theorem blockNorm_sub_comm (c : Fin 4 × Site m) (Y Y' : Form1 N (L * m)) :
    blockNorm L c (Y - Y') = blockNorm L c (Y' - Y) :=
  map_sub_rev _ Y Y'

theorem blockNorm_nonneg (c : Fin 4 × Site m) (Y : Form1 N (L * m)) : 0 ≤ blockNorm L c Y :=
  apply_nonneg _ Y

/-- `‖Y‖_c` is at most the supremum norm of `Y` over all bonds. -/
theorem blockNorm_le_norm (c : Fin 4 × Site m) (Y : Form1 N (L * m)) : blockNorm L c Y ≤ ‖Y‖ :=
  Form1.supNormOn_le_norm Y

/-- On the ball of radius `a` of the forms, `‖·‖_c < a`. -/
theorem blockNorm_lt_of_mem_ball {c : Fin 4 × Site m} {a : ℝ} {B : Form1 N (L * m)}
    (hB : B ∈ Metric.ball 0 a) : blockNorm L c B < a :=
  (blockNorm_le_norm c B).trans_lt (mem_ball_zero_iff.1 hB)

/-- The forms with `‖Y‖_c < a` are an open set of the forms. -/
theorem isOpen_setOf_blockNorm_lt (c : Fin 4 × Site m) (a : ℝ) :
    IsOpen {Y : Form1 N (L * m) | blockNorm L c Y < a} :=
  isOpen_lt Form1.continuous_supNormOn continuous_const

variable (L)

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

/-- Under the hypothesis of `lem:unit-average-bond`, the gauge transformation has a value in `G` at
the first end `z_c` of the central bond, a site of the two blocks (`blockPair_unitCentralBond`). -/
theorem IsNearTrivialWith.apply_unitCentralBond_mem {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c ρ u A)
    (hL : Odd L) (hm : 2 ≤ m) : u (unitCentralBond L c).2 ∈ G.carrier :=
  h.mem _ (blockPair_unitCentralBond hL hm c)

/-! ### The loops of the bond, and `Q̃ = Q^{pl}` -/

/-- `r_0 ≤ r_M/4 = r_G/(64 L)`. -/
theorem unitRadius_le (hL : 0 < L) : unitRadius r L ≤ r / (64 * L) := by
  have : (0 : ℝ) < L := Nat.cast_pos.2 hL
  refine (min_le_right _ _).trans_eq ?_
  unfold avgHoloRadius
  field_simp
  ring

/-- `r_0²/(32 L³) ≤ r_0`: the forms `A` of the hypothesis of `lem:unit-average-bond` are smaller
than `r_0`. -/
theorem unitNearRadius_le_unitRadius (hr : 0 < r) (hL : 0 < L) :
    unitNearRadius r L ≤ unitRadius r L := by
  have h0 := unitRadius_pos hr hL
  have h1 := unitRadius_le_one (r := r) hL
  have hL3 : (1 : ℝ) ≤ 32 * L ^ 3 := by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    nlinarith [pow_le_pow_left₀ zero_le_one this 3]
  unfold unitNearRadius
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The constant of the loops is below `r_G`** (Core, the proof of `lem:unit-average-bond`): for
`b < r_0` and `a ≤ r_0`, `e^{6L(b + a)} - 1 < r_G`; indeed `6L(b + a) < 12 L r_0 ≤ 3 r_G/16`. -/
theorem exp_six_mul_sub_one_lt_of_lt_unitRadius (hr : 0 < r) (hr₁ : r < 1) (hL : 0 < L) {a b : ℝ}
    (ha : a ≤ unitRadius r L) (hb : b < unitRadius r L) : Real.exp (6 * L * (b + a)) - 1 < r := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hle := unitRadius_le (r := r) hL
  have hs : 6 * L * (b + a) < 3 * r / 16 := by
    have h12 : 6 * L * (b + a) < 12 * L * unitRadius r L := by nlinarith
    have : 12 * L * (r / (64 * L)) = 3 * r / 16 := by field_simp; ring
    nlinarith
  have ht0 : 0 < 3 * r / 16 := by positivity
  have ht1 : 3 * r / 16 < 1 := by linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval' ht0 ht1
  have hfrac : 1 / (1 - 3 * r / 16) - 1 < r := by
    rw [div_sub_one (by linarith), div_lt_iff₀ (by linarith)]
    nlinarith
  linarith [Real.exp_lt_exp.2 hs]

/-- **Under the hypothesis of `lem:unit-average-bond`, the loops of `e^{iB}V` lie strictly inside
the ball of radius `r_G`** for `‖B‖_c < r_0` (an open subset of `𝒪_c`): they lie within
`e^{6L(‖B‖_c + ‖A‖_c)} - 1 < r_G` of `1` (`norm_hol_lpathZ_moveC_sub_one_le`). -/
theorem IsNearTrivialWith.avgLoopsLtAt_moveC {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    (moveC V B).AvgLoopsLtAt r L c.1 c.2 :=
  avgLoopsLtAt_moveC_of_lt hL hm h.mem h.apply_minus h.gauge_eq
    (exp_six_mul_sub_one_lt_of_lt_unitRadius hr.pos hr.lt_one hL.pos (h.blockNorm_le.trans hρ) hB)

/-- Under the hypothesis of `lem:unit-average-bond`, the loops of `V` lie strictly inside the ball
of radius `r_G`. -/
theorem IsNearTrivialWith.avgLoopsLtAt {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c ρ u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ unitRadius r L) :
    V.AvgLoopsLtAt r L c.1 c.2 := by
  have h0 := h.avgLoopsLtAt_moveC hr hL hm hρ (B := 0)
    (by simpa [blockNorm_zero] using unitRadius_pos hr.pos hL.pos)
  rwa [AverageHolo.moveC_zero] at h0

/-- **`Q̃ = Q^{pl}(V)` under the hypothesis of `lem:unit-average-bond`** (Core,
`def:unit-average`(i)): `(Q̃ B)(c)` is upstream's `Q^{pl}(V) B` at the image `L y` of the first
end of `c`, for odd `L`, `m ≥ 2` and every form `B` (`unitQ_apply_eq_Qpl`). -/
theorem IsNearTrivialWith.unitQ_apply_eq_Qpl {G : GaugeGroup N} {c : Fin 4 × Site m}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (B : Form1 N (L * m)) :
    unitQ r L V B c.1 c.2 = RelativeAverage.Qpl V (scaleSite L c.2) c.1 (L / 2) B :=
  WilsonLoop.unitQ_apply_eq_Qpl hL
    (h.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos)) B

/-- **`q_c` through `Q^{pl}` under the hypothesis of `lem:unit-average-bond`**:
`q_c Z = Q^{pl}(V)(δ_{b_0(c)} Z)` at the image `L y` of the first end of `c`
(`unitQc_apply_eq_Qpl`). -/
theorem IsNearTrivialWith.unitQc_apply_eq_Qpl {G : GaugeGroup N} {c : Fin 4 × Site m}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (Z : Mat) :
    unitQc r L V c Z =
      RelativeAverage.Qpl V (scaleSite L c.2) c.1 (L / 2) (Form1.single (unitCentralBond L c) Z) :=
  WilsonLoop.unitQc_apply_eq_Qpl hL
    (h.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos)) Z

/-- **`V = (e^{iA})^{u⁻¹}` satisfies the hypothesis of `lem:unit-average-bond`** with `u` and `A`,
for `u` with values in `G` on the two blocks of `c`, `u(c_-) = 1` and `‖A‖_c ≤ ρ`. -/
theorem isNearTrivialWith_gauge_moveC_one {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
    {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    (hA : blockNorm L c A ≤ ρ) :
    IsNearTrivialWith L G ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) c ρ u A where
  mem := hu
  apply_minus := hu₁
  blockNorm_le := hA
  gauge_eq σ w _ _ := by simp [Config.gauge, moveC, mul_assoc]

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

/-- **`lem:unit-average-bond`(i), a bound stronger than the source's `1`**: for `‖B‖_c < r_0`
the left side of `eq:unit-average` has a norm of at most `1/2`, by the bound `1/4` of the matrix
under the logarithm and `‖log W‖ ≤ 2‖W - 1‖` (upstream's `RegularAverages.norm_LogM_le`).  The
constant `1/2` is that of this proof; the Core's proof gives `-log(3/4)`. -/
theorem norm_unitAvgLog_apply_le_half (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitAvgLog r L V B c.1 c.2‖ ≤ 1 / 2 := by
  have h4 := norm_blockAverage_mul_inv_sub_one_le hr hL hm h hB
  have hI : ‖(1 / Complex.I : ℂ)‖ = 1 := by simp
  rw [unitAvgLog, norm_smul, hI, one_mul]
  exact (RegularAverages.norm_LogM_le (h4.trans (by norm_num))).trans (by linarith)

/-- **`lem:unit-average-bond`(i), the bound**: for `‖B‖_c < r_0` the left side of
`eq:unit-average` has a norm of at most `1` (`norm_unitAvgLog_apply_le_half`). -/
theorem norm_unitAvgLog_apply_le_one (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitAvgLog r L V B c.1 c.2‖ ≤ 1 :=
  (norm_unitAvgLog_apply_le_half hr hL hm h hB).trans (by norm_num)

/-- **`lem:unit-average-bond`(i), holomorphy in `B`**: the left side of `eq:unit-average` at `c`
is holomorphic on `‖B‖_c < r_0`.  There the loops of `e^{iB}V` lie strictly inside the ball of
radius `r_G` (`IsNearTrivialWith.avgLoopsLtAt_moveC`), where the block average is upstream's
holomorphic `avgM` (`differentiableOn_unitAvgLog_apply_of_forall`, `Core/UnitAverageBridge.lean`),
and the matrix under the logarithm lies within `1/4` of `1`. -/
theorem differentiableOn_unitAvgLog_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitAvgLog r L V B c.1 c.2)
      {B | blockNorm L c B < unitRadius r L} := by
  have hρ := unitNearRadius_le_unitRadius hr.pos hL.pos
  exact differentiableOn_unitAvgLog_apply_of_forall hL hr.lt_one.le
    (h.avgLoopsLtAt hr hL hm hρ) fun B hB ↦ ⟨h.avgLoopsLtAt_moveC hr hL hm hρ hB,
      (norm_blockAverage_mul_inv_sub_one_le hr hL hm h hB).trans_lt (by norm_num)⟩

/-- **`lem:unit-average-bond`(i), holomorphy in `A` at a fixed `u`**: with
`V = (e^{iA})^{u⁻¹}`, the left side of `eq:unit-average` at `c` is holomorphic in `A` on
`‖A‖_c < r_0²/(32 L³)` (`unitNearRadius`), for `‖B‖_c < r_0`: at each such `A` the hypothesis of
the lemma holds (`isNearTrivialWith_gauge_moveC_one`), and the values of `(e^{iA})^{u⁻¹}` are
holomorphic in `A` (`differentiableAt_unitAvgLog_apply_comp`). -/
theorem differentiableOn_unitAvgLog_apply_gauge (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hu : ∀ w, blockPair L c.1 c.2 w → u w ∈ G.carrier) (hu₁ : u (scaleSite L c.2) = 1)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    DifferentiableOn ℂ
      (fun A ↦ unitAvgLog r L ((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) B c.1 c.2)
      {A | blockNorm L c A < unitNearRadius r L} := by
  intro A₀ hA₀
  have hρ := unitNearRadius_le_unitRadius hr.pos hL.pos
  have h := isNearTrivialWith_gauge_moveC_one (G := G) hu hu₁ (le_of_lt hA₀)
  have hV : ∀ σ w, DifferentiableAt ℂ (fun A ↦
      ((((moveC (1 : Config N (L * m)) A).gauge fun w ↦ (u w)⁻¹) σ w : GLN) : Mat)) A₀ :=
    fun σ w ↦ Config.differentiableAt_gauge_apply
      (AverageHolo.differentiableAt_moveC_apply (fun _ _ ↦ differentiableAt_const _)
        differentiableAt_id) _ σ w
  exact (differentiableAt_unitAvgLog_apply_comp (B := fun _ ↦ B) hL hr.lt_one.le hV
    (differentiableAt_const _) (h.avgLoopsLtAt hr hL hm hρ) (h.avgLoopsLtAt_moveC hr hL hm hρ hB)
    ((norm_blockAverage_mul_inv_sub_one_le hr hL hm h hB).trans_lt
      (by norm_num))).differentiableWithinAt

/-- **`lem:unit-average-bond`(i), the form of `q_c`**: `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}`, with the
first end `z_c` of the central bond and a linear map `E_c` of norm at most `1/4`; on `𝔤^c`,
`exists_unitQc_eq_of_lieC`.  The Core's proof: the covariance `eq:unit-average-gauge`, the value
`L⁻³` of the linear part at the trivial field, `lem:holomorphic-estimates`(i) for
`G(A', B) - G(0, B)` (upstream's `RelativeAverage.holomorphic_estimates`) and the arithmetic of
upstream's `CoreLean.UnitAverageQ.E_small`. -/
theorem exists_unitQc_eq (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    ∃ E : Mat →L[ℂ] Mat, ‖E‖ ≤ 1 / 4 ∧ ∀ Z, unitQc r L V c Z =
      ((L : ℂ) ^ 4)⁻¹ •
        (Ad (u (unitCentralBond L c).2) Z + E (Ad (u (unitCentralBond L c).2) Z)) := by
  sorry

/-- **`lem:unit-average-bond`(i): `L q_c` has an inverse of norm at most `2 L³`**: from
`L q_c = L⁻³ (I + E_c) Ad_{u(z_c)}` (`exists_unitQc_eq`) by the series of Neumann and
`‖Ad_{u(z_c)}⁻¹‖ ≤ 1`, upstream's `CoreLean.UnitAverageQ.q_inverse_bound`. -/
theorem exists_inverse_unitQc (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    ∃ W : Mat →L[ℂ] Mat, (L : ℂ) • unitQc r L V c * W = 1 ∧
      W * ((L : ℂ) • unitQc r L V c) = 1 ∧ ‖W‖ ≤ 2 * L ^ 3 := by
  obtain ⟨E, hE, hq⟩ := exists_unitQc_eq hr hL hm h
  set w := u (unitCentralBond L c).2
  have hw : w ∈ G.carrier := h.apply_unitCentralBond_mem hL hm
  rcases subsingleton_or_nontrivial Mat with hN | hN
  · exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _, by rw [norm_zero]; positivity⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  have e : (L : ℂ) • unitQc r L V c = ((L : ℝ) ^ 3)⁻¹ • ((1 + E) * RelativeAverage.AdL w) := by
    ext1 Z
    have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
    simp only [smul_apply, hq, smul_smul, mul_apply_eq_comp,
      add_apply, one_apply_eq_self, RelativeAverage.AdL_apply]
    rw [← Complex.coe_smul]
    congr 1
    push_cast
    field_simp
  obtain ⟨W, h1, h2, hn⟩ := UnitAverageQ.q_inverse_bound hL0 hE (Ad := RelativeAverage.AdL w)
    (Adinv := RelativeAverage.AdL w⁻¹) (by ext1 Z; simp [← Ad_mul]) (by ext1 Z; simp [← Ad_mul])
    (RelativeAverage.norm_AdL_le_one_of_mem G (G.carrier.inv_mem hw))
  exact ⟨W, e ▸ h1, e ▸ h2, hn⟩

/-- **`lem:unit-average-bond`(i): `q_c` is invertible** (by `exists_unitQc_eq` and the series of
Neumann, `exists_inverse_unitQc`). -/
theorem isUnit_unitQc (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    IsUnit ((L : ℂ) • unitQc r L V c) :=
  have ⟨W, h1, h2, _⟩ := exists_inverse_unitQc hr hL hm h
  ⟨⟨_, W, h1, h2⟩, rfl⟩

/-- **`lem:unit-average-bond`(i): `‖(L q_c)⁻¹‖ ≤ 2 L³`**: the norm of `(L q_c)⁻¹` as an operator on
`M_N(ℂ)` with its operator norm (`exists_inverse_unitQc`). -/
theorem norm_inverse_unitQc_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    ‖Ring.inverse ((L : ℂ) • unitQc r L V c)‖ ≤ 2 * L ^ 3 := by
  obtain ⟨W, h1, h2, hn⟩ := exists_inverse_unitQc hr hL hm h
  rwa [show (L : ℂ) • unitQc r L V c = ((⟨_, W, h1, h2⟩ : (Mat →L[ℂ] Mat)ˣ) : Mat →L[ℂ] Mat)
    from rfl, Ring.inverse_unit]

/-- **`δ_c (L q_c)⁻¹ z` has a norm of at most `2 L³ ‖z‖`** (Core, the proof of
`lem:unit-average-bond`(iii)). -/
theorem norm_single_inverse_unitQc_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (z : Mat) :
    ‖Form1.single (unitCentralBond L c) (Ring.inverse ((L : ℂ) • unitQc r L V c) z)‖ ≤
      2 * L ^ 3 * ‖z‖ := by
  rw [Form1.norm_single]
  exact (ContinuousLinearMap.le_opNorm _ z).trans
    (mul_le_mul_of_nonneg_right (norm_inverse_unitQc_le hr hL hm h) (norm_nonneg _))

/-- **`lem:unit-average-bond`(i): `‖L (Q̃ B)(c)‖ ≤ ‖B‖_c / r_0`**: Cauchy's estimate at `0` for
`F(·)(c)`, holomorphic and bounded by `1/2` on the ball of radius `r_0`
(upstream's `CauchyBanach.norm_fderiv_le`), applied to `1_{B^1(c)} B`, whose norm is `‖B‖_c`. -/
theorem norm_unitQ_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (B : Form1 N (L * m)) :
    ‖(L : ℂ) • unitQ r L V B c.1 c.2‖ ≤ blockNorm L c B / unitRadius r L := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have hD := CauchyBanach.norm_fderiv_le (M := 1 / 2) h0
    ((differentiableOn_unitAvgLog_apply hr hL hm h).mono fun _ ↦ blockNorm_lt_of_mem_ball)
    (fun _ hX ↦ norm_unitAvgLog_apply_le_half hr hL hm h (blockNorm_lt_of_mem_ball hX))
    (X := 0) (by rw [norm_zero]; positivity)
  rw [← unitQ_restrictOn hL hm B, unitQ_apply, smul_smul, mul_inv_cancel₀ hL', one_smul,
    blockNorm_eq_norm_restrictOn]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (hD.trans_eq ?_) (norm_nonneg _)
  field_simp

/-! #### `eq:unit-remainder`, from upstream's `CoreLean.UnitRemainder`

The function `g(B) = C̃(B)(c)` of the proof of `lem:unit-average-bond`(ii) is holomorphic on
`‖B‖_c < r_0`, bounded there by `2`, and vanishes at `0` with its derivative, by (i).  On the
normed space of the forms, whose norm is at least `‖·‖_c` (`blockNorm_le_norm`), upstream's
abstract bounds apply to it; by the locality of `C̃` (`unitC_restrictOn`) they apply to `B` through
the restriction `1_{B^1(c)} B`, whose norm is `‖B‖_c` (`blockNorm_eq_norm_restrictOn`). -/

/-- `C̃(·)(c)` is holomorphic on `‖B‖_c < r_0` (by `lem:unit-average-bond`(i)). -/
theorem differentiableOn_unitC_apply (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitC r L V B c.1 c.2) {B | blockNorm L c B < unitRadius r L} :=
  (differentiableOn_unitAvgLog_apply hr hL hm h).sub
    (Form1.eval c ∘L ((L : ℂ) • unitQ r L V)).differentiable.differentiableOn

/-- `‖C̃(B)(c)‖ ≤ 2` for `‖B‖_c < r_0` (Core, the proof of `lem:unit-average-bond`(ii), by (i)). -/
theorem norm_unitC_apply_le_two (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitC r L V B c.1 c.2‖ ≤ 2 := by
  have h1 := norm_unitAvgLog_apply_le_one hr hL hm h hB
  have h2 := (norm_unitQ_apply_le hr hL hm h B).trans
    ((div_le_one (unitRadius_pos hr.pos hL.pos)).2 hB.le)
  calc ‖unitC r L V B c.1 c.2‖ =
        ‖unitAvgLog r L V B c.1 c.2 - (L : ℂ) • unitQ r L V B c.1 c.2‖ := rfl
    _ ≤ 1 + 1 := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = 2 := by norm_num

/-- `C̃(·)(c)` vanishes to the second order at `0` (by `lem:unit-average-bond`(i)). -/
theorem hasFDerivAt_unitC_apply_zero (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    HasFDerivAt (fun B ↦ unitC r L V B c.1 c.2) (0 : Form1 N (L * m) →L[ℂ] Mat) 0 :=
  hasFDerivAt_unitC_apply hL.pos.ne' <|
    (differentiableOn_unitAvgLog_apply hr hL hm h).differentiableAt <|
      (isOpen_setOf_blockNorm_lt c _).mem_nhds (by simpa using unitRadius_pos hr.pos hL.pos)

/-- `C̃(·)(c)` is holomorphic on the ball of radius `r_0` of the forms. -/
theorem differentiableOn_unitC_apply_ball (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    DifferentiableOn ℂ (fun B ↦ unitC r L V B c.1 c.2) (Metric.ball 0 (unitRadius r L)) :=
  (differentiableOn_unitC_apply hr hL hm h).mono fun _ ↦ blockNorm_lt_of_mem_ball

/-- **`eq:unit-remainder`, the bound on the ball of radius `r_0`**: for `‖B‖_c < r_0`,
`‖C̃(B)(c)‖ ≤ 4 ‖B‖_c² / r_0²`; upstream's `CoreLean.UnitRemainder.remainder_square` applied to
`1_{B^1(c)} B`.  The Core states it for `‖B‖_c ≤ r_0/4` (`norm_unitC_apply_le`). -/
theorem norm_unitC_apply_le_of_lt (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖unitC r L V B c.1 c.2‖ ≤ 4 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 := by
  rw [blockNorm_eq_norm_restrictOn] at hB
  rw [← unitC_restrictOn hL hm, blockNorm_eq_norm_restrictOn]
  exact UnitRemainder.remainder_square (unitRadius_pos hr.pos hL.pos)
    (differentiableOn_unitC_apply_ball hr hL hm h)
    (fun _ hX ↦ norm_unitC_apply_le_two hr hL hm h (blockNorm_lt_of_mem_ball hX)) (by simp)
    (hasFDerivAt_unitC_apply_zero hr hL hm h) (mem_ball_zero_iff.2 hB)

/-- **`lem:unit-average-bond`(ii), `eq:unit-remainder`, the bound**: for `‖B‖_c ≤ r_0/4`,
`‖C̃(B)(c)‖ ≤ 4 ‖B‖_c² / r_0²` (`norm_unitC_apply_le_of_lt`, from upstream's
`CoreLean.UnitRemainder.remainder_square`). -/
theorem norm_unitC_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitRadius r L / 4) :
    ‖unitC r L V B c.1 c.2‖ ≤ 4 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 :=
  norm_unitC_apply_le_of_lt hr hL hm h
    (hB.trans_lt (by linarith [unitRadius_pos hr.pos hL.pos]))

/-- **`lem:unit-average-bond`(ii), `eq:unit-remainder`, the Lipschitz bound**: for
`‖B‖_c, ‖B'‖_c ≤ r_0/4`,
`‖C̃(B)(c) - C̃(B')(c)‖ ≤ 16/r_0² · max{‖B‖_c, ‖B'‖_c} ‖B - B'‖_c`: upstream's
`CoreLean.UnitRemainder.remainder_lipschitz` applied to `1_{B^1(c)} B` and `1_{B^1(c)} B'`. -/
theorem norm_unitC_apply_sub_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B B' : Form1 N (L * m)} (hB : blockNorm L c B ≤ unitRadius r L / 4)
    (hB' : blockNorm L c B' ≤ unitRadius r L / 4) :
    ‖unitC r L V B c.1 c.2 - unitC r L V B' c.1 c.2‖ ≤
      16 / unitRadius r L ^ 2 * max (blockNorm L c B) (blockNorm L c B') *
        blockNorm L c (B - B') := by
  rw [blockNorm_eq_norm_restrictOn] at hB hB'
  rw [← unitC_restrictOn hL hm B, ← unitC_restrictOn hL hm B', blockNorm_eq_norm_restrictOn c B,
    blockNorm_eq_norm_restrictOn c B', blockNorm_eq_norm_restrictOn c (B - B'), map_sub]
  exact UnitRemainder.remainder_lipschitz (unitRadius_pos hr.pos hL.pos)
    (differentiableOn_unitC_apply_ball hr hL hm h)
    (fun _ hX ↦ norm_unitC_apply_le_two hr hL hm h (blockNorm_lt_of_mem_ball hX))
    (hasFDerivAt_unitC_apply_zero hr hL hm h).fderiv hB hB'

/-- **`lem:unit-average-bond`(ii), the part of the second order**:
`‖C̃^{(2)}(B)(c)‖ ≤ 8 ‖B‖_c² / r_0²`.  The Core states it for `‖B‖_c ≤ r_0/4`; `C̃^{(2)}` being
quadratic (`unitC2_smul`) and local, it holds for all `B`. -/
theorem norm_unitC2_apply_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (B : Form1 N (L * m)) :
    ‖unitC2 r L V B c.1 c.2‖ ≤ 8 * blockNorm L c B ^ 2 / unitRadius r L ^ 2 := by
  sorry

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

/-- **`lem:unit-average-bond`(i), `E_c` is a map of `𝔤^c`**: if `A` has values in `𝔤^c` on the
bonds of `B^1(c)`, the map `E_c` of `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}` (`exists_unitQc_eq`) maps
`𝔤^c` to itself, as the Core's `E_c`, a linear map of `𝔤^c`: on `𝔤^c` it is
`E_c = L⁴ q_c Ad_{u(z_c)}⁻¹ - I`, and `q_c` (`unitQc_mapsTo_lieC`) and `Ad_{u(z_c)}⁻¹`, with
`u(z_c) ∈ G` (`IsNearTrivialWith.apply_unitCentralBond_mem`), preserve `𝔤^c`. -/
theorem exists_unitQc_eq_of_lieC (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hA : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lieC) :
    ∃ E : Mat →L[ℂ] Mat, ‖E‖ ≤ 1 / 4 ∧ Set.MapsTo E G.lieC G.lieC ∧ ∀ Z, unitQc r L V c Z =
      ((L : ℂ) ^ 4)⁻¹ •
        (Ad (u (unitCentralBond L c).2) Z + E (Ad (u (unitCentralBond L c).2) Z)) := by
  obtain ⟨E, hE, hq⟩ := exists_unitQc_eq hr hL hm h
  refine ⟨E, hE, fun W hW ↦ ?_, hq⟩
  set w := u (unitCentralBond L c).2
  have hw : w⁻¹ ∈ G.carrier := G.carrier.inv_mem (h.apply_unitCentralBond_mem hL hm)
  have hZ : Ad w⁻¹ W ∈ G.lieC := G.Ad_mem_lieC_of_mem_carrier hw hW
  have hAd : Ad w (Ad w⁻¹ W) = W := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hL4 : ((L : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL.pos.ne')
  have e : E W = ((L : ℂ) ^ 4) • unitQc r L V c (Ad w⁻¹ W) - W := by
    rw [hq, hAd, smul_smul, mul_inv_cancel₀ hL4, one_smul, add_sub_cancel_left]
  rw [e]
  exact (GaugeGroup.lieCSubmodule hG).sub_mem
    ((GaugeGroup.lieCSubmodule hG).smul_mem _ (unitQc_mapsTo_lieC hG hr hL hm h hA hZ)) hW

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
