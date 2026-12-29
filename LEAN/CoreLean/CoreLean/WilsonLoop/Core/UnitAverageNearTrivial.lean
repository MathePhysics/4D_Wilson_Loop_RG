module

public import CoreLean.WilsonLoop.Core.BlockAverageNearOne
public import CoreLean.WilsonLoop.Core.UnitAverageLoops
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Convex.Basic
public import CoreLean.WilsonLoop.GaugeGroup

/-!
# The hypothesis of `lem:unit-average-bond`: a field near a gauge transform of the trivial field

The numbers, the norm `‖·‖_c` and the hypothesis of the lemma on the average on the unit lattice
at one bond `c` of the block lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:unit-average-bond`): a configuration `V` which is, after a gauge transformation `u` with
values in `G` and `u(c_-) = 1`, the small field `e^{iA}` on the bonds of the two blocks `B^1(c)`
of `c` (`IsNearTrivialWith`).  Under this hypothesis the loops of `c` of `V` and of `e^{iB}V` lie
strictly inside the ball of radius `r_G`, `Q̃ = Q^{pl}(V)` at `c`, and the matrix under the
logarithm of `eq:unit-average` lies within `1/4` of `1` (the first statement of
`lem:unit-average-bond`(i)).  The other estimates of the lemma are
`Core/UnitAverageEstimates.lean` and `Core/UnitAverageFixedPoint.lean`.

## Main definitions

* `CoreLean.WilsonLoop.avgHoloRadius`, `unitRadius`, `unitFixedRadius`, `unitConst`,
  `unitNearRadius`: the numbers `r_M`, `r_0`, `a_7`, `C_ul` and `r_0²/(32 L³)`.
* `CoreLean.WilsonLoop.blockNorm`: the norm `‖Y‖_c = ‖Y‖_{∞, B^1(c)}`, the seminorm
  `Form1.supNormOn` of the two blocks of `c`;
  `CoreLean.WilsonLoop.IsNearTrivialWith`: the hypothesis of `lem:unit-average-bond`.

## Main statements

* `CoreLean.WilsonLoop.twelve_mul_unitConst_mul_unitFixedRadius`: `12 L³ C_ul a_7 = L⁻³`;
  `unitNearRadius_lt_unitRadius_div_four`: `r_0²/(32 L³) < r_0/4`;
  `natCast_mul_unitNearRadius_le`: `L r_0²/(32 L³) ≤ 2^{-14}`;
  `three_mul_unitFixedRadius_le_unitNearRadius`: `3 a_7 ≤ r_0²/(32 L³)`.
* `CoreLean.WilsonLoop.unitFixedRadius_le_one_div_192`, `le_unitFixedRadius_div_two_of_mul_le`:
  `a_7 ≤ 1/192`, and `a_8 ≤ a_7/2` under the hypothesis on `a_8` of `thm:fluctuation-coordinates`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.congr_config`, `IsNearTrivialWith.mono`,
  `IsNearTrivialWith.move`: the hypothesis of the lemma reads the configuration on the bonds of
  `B^1(c)` only, holds with every larger radius, and survives a small move `V ↦ e^{iB}V`, with the
  same gauge, the form `Ψ(B^u, A)` (upstream's `psi`) and the radius `(3/2)(‖B‖_c + ρ)`.
* `CoreLean.WilsonLoop.blockNorm_realPart_le`, `blockNorm_imaginaryPart_le`: the real and
  imaginary parts of a form have smaller `‖·‖_c`; `convex_setOf_blockNorm_add_smul_lt`,
  `isOpen_setOf_blockNorm_add_smul_lt`: the complex parameters `s` with `‖X + sY‖_c < a` form an
  open convex set.
* `CoreLean.WilsonLoop.IsNearTrivialWith.avgLoopsLtAt_moveC`, `IsNearTrivialWith.avgLoopsLtAt`:
  under the hypothesis of the lemma, the loops of `c` of `V` and of `e^{iB}V` (`‖B‖_c < r_0`)
  lie strictly inside the ball of radius `r_G` (an open subset of `𝒪_c`,
  `Core/UnitAverageLoops.lean`); `isNearTrivialWith_gauge_moveC_one`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_eq_Qpl`,
  `IsNearTrivialWith.unitQc_apply_eq_Qpl`: under the hypothesis of the lemma, `Q̃ = Q^{pl}(V)`
  at `c` (`def:unit-average`(i)), with upstream's `RelativeAverage.Qpl`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.norm_blockAverage_moveC_gauge_sub_one_le`,
  `IsNearTrivialWith.norm_blockAverage_gauge_sub_one_le`: the averages at `c` of `(e^{iB}V)^u` and
  of `V^u` lie within `1/9` of `1`.
* `CoreLean.WilsonLoop.norm_blockAverage_mul_inv_sub_one_le`: `lem:unit-average-bond`(i), the
  matrix `M(e^{iB}V)(c) M(V)(c)⁻¹` under the logarithm lies within `1/4` of `1` for `‖B‖_c < r_0`;
  `IsNearTrivialWith.norm_blockAverage_mul_inv_sub_one_le`: the same for `‖A‖_c ≤ ρ ≤ r_0/4`.

## Implementation notes

* **The loops.**  The Core bounds the loops of `e^{iB}V` through the product formula of
  `lem:product` and `‖Ψ(B, A)‖_c ≤ 3 r_0`; here the loops, closed at `c_-` where `u = 1`, are
  those of `e^{iB^u} e^{iA}`, and the product of the two exponentials on each bond gives the
  bound `e^{6L(‖B‖_c + ‖A‖_c)} - 1 < r_G` directly
  (`exp_six_mul_sub_one_lt_of_lt_unitRadius`).  Upstream's `avgM` is holomorphic where the loops
  lie within `1` of `1`, so that `lem:average-domain`(ii) is not needed.
* **The bound `1/4`.**  As in the Core, the covariance of the average with `u(c_-) = 1`
  (`Config.blockAverage_gauge`, which asks only `u(c_-) ∈ G`) moves the matrix under the logarithm
  to `M((e^{iB}V)^u)(c) M(V^u)(c)⁻¹`, and both averages are bounded by multiplying out the
  exponentials (`Config.norm_blockAverage_sub_one_le`, `Core/BlockAverageNearOne.lean`).  With the
  bound `s = ‖B‖_c + ‖A‖_c < (33/32) r_0` of the values of `(e^{iB}V)^u` on the bonds, in place of
  the Core's `3 r_0` (and `s < (5/4) r_0` for `‖A‖_c ≤ r_0/4`), each average lies within `1/9`
  of `1` (the Core: `0.1`), and the quotient within `(2/9)/(8/9) = 1/4` (the Core: `0.2/0.9`).
* `r_M = r_G/(16L)` is the number of `lem:average-domain` as its proof fixes it.
* `‖Y‖_c` is the largest norm, for the operator norm of `M_N(ℂ)`, of the values of `Y` on the
  positive bonds with both ends in `B^1(c_-) ∪ B^1(c_+)`.
* **`𝔤^c`.**  The Core states the lemma for forms `A` with values in `𝔤^c`.  The hypothesis
  `IsNearTrivialWith` asks nothing of the values of `A`.

## References

* Core, `lem:average`(iii), `lem:average-domain`, `lem:unit-average-bond`,
  `def:coordinate-setting`, `def:unit-average`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open AverageHolo

section UnitAverageNearTrivial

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

theorem unitFixedRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < unitFixedRadius r L := by
  have := unitRadius_pos hr hL
  have : (0 : ℝ) < L := Nat.cast_pos.2 hL
  unfold unitFixedRadius
  positivity

theorem unitNearRadius_nonneg : 0 ≤ unitNearRadius r L := by
  unfold unitNearRadius
  positivity

/-- `r_0²/(32 L³) ≤ 2 r_0²/(32 L³)`: the Core's radius of the hypothesis of `lem:unit-average-bond`
is within the radius `r_0²/(16 L³)` of the statements of `lem:unit-average-bond`(i) here. -/
theorem unitNearRadius_le_two_mul : unitNearRadius r L ≤ 2 * unitNearRadius r L := by
  linarith [unitNearRadius_nonneg (r := r) (L := L)]

theorem unitConst_pos (hr : 0 < r) (hL : 0 < L) : 0 < unitConst r L := by
  have := unitRadius_pos hr hL
  unfold unitConst
  positivity

/-- `r_0 ≤ (256 L)⁻¹ ≤ 1`. -/
theorem unitRadius_le_one (hL : 0 < L) : unitRadius r L ≤ 1 :=
  (min_le_left _ _).trans (inv_le_one_of_one_le₀ (by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    linarith))

/-- `a_7 ≤ r_0/2`. -/
theorem unitFixedRadius_le_unitRadius_div_two (hr : 0 < r) (hL : 0 < L) :
    unitFixedRadius r L ≤ unitRadius r L / 2 := by
  have h0 := unitRadius_pos hr hL
  have h1 := unitRadius_le_one (r := r) hL
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL6 : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ hL1
  rw [unitFixedRadius, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]

/-- `12 L³ C_ul a_7 = L⁻³` (`lem:unit-average-bond`), the contraction factor of the fixed point
problem. -/
theorem twelve_mul_unitConst_mul_unitFixedRadius (hr : 0 < r) (hL : 0 < L) :
    12 * (L : ℝ) ^ 3 * unitConst r L * unitFixedRadius r L = ((L : ℝ) ^ 3)⁻¹ := by
  have h0 := (unitRadius_pos hr hL).ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  unfold unitConst unitFixedRadius
  field_simp
  ring

/-- `C_ul a_7 = 1/(12 L⁶) ≤ 1/12` (`twelve_mul_unitConst_mul_unitFixedRadius`). -/
theorem unitConst_mul_unitFixedRadius_le (hr : 0 < r) (hL : 0 < L) :
    unitConst r L * unitFixedRadius r L ≤ 1 / 12 := by
  have h12 := twelve_mul_unitConst_mul_unitFixedRadius hr hL
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 hL)
  have hinv : ((L : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL3
  nlinarith [mul_pos (unitConst_pos hr hL) (unitFixedRadius_pos hr hL)]

/-- `a_7 ≤ 1/192`: `0 < r_0 ≤ 1` and `L ≥ 1`. -/
theorem unitFixedRadius_le_one_div_192 (hr : 0 < r) (hL : 0 < L) :
    unitFixedRadius r L ≤ 1 / 192 := by
  have h0 := unitRadius_pos hr hL
  have h1 := unitRadius_le_one (r := r) hL
  have hL6 : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ (Nat.one_le_cast.2 hL)
  rw [unitFixedRadius, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul h1 h1 h0.le zero_le_one]

/-- **`a_8 ≤ a_7/2`** for a number `a_8` with the hypothesis
`(2 + 4 L³ C_ul) a_8 ≤ a_7` of `thm:fluctuation-coordinates` (Core, `lem:unit-average-bond`;
the proof of `prop:boundary-change`(ii) uses `a_8 ≤ a_7/2 ≤ 1/384`,
`unitFixedRadius_le_one_div_192`). -/
theorem le_unitFixedRadius_div_two_of_mul_le (hr : 0 < r) (hL : 0 < L) {a : ℝ}
    (ha : (2 + 4 * L ^ 3 * unitConst r L) * a ≤ unitFixedRadius r L) :
    a ≤ unitFixedRadius r L / 2 := by
  have hc : 0 ≤ 4 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr hL
    positivity
  rcases lt_or_ge a 0 with h | h
  · linarith [unitFixedRadius_pos hr hL]
  · nlinarith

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

/-- The real part of a form, bond by bond, has `‖·‖_c` at most that of the form. -/
theorem blockNorm_realPart_le (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c (ℜ Y : Form1 N (L * m)) ≤ blockNorm L c Y :=
  Form1.supNormOn_realPart_le Y

/-- The imaginary part of a form, bond by bond, has `‖·‖_c` at most that of the form. -/
theorem blockNorm_imaginaryPart_le (c : Fin 4 × Site m) (Y : Form1 N (L * m)) :
    blockNorm L c (ℑ Y : Form1 N (L * m)) ≤ blockNorm L c Y :=
  Form1.supNormOn_imaginaryPart_le Y

/-- The complex parameters `s` with `‖X + sY‖_c < a` form a convex set: `‖·‖_c` is a seminorm. -/
theorem convex_setOf_blockNorm_add_smul_lt (c : Fin 4 × Site m) (X Y : Form1 N (L * m))
    (a : ℝ) : Convex ℝ {s : ℂ | blockNorm L c (X + s • Y) < a} := by
  simpa only [Seminorm.mem_ball_zero, blockNorm] using
    ((Form1.supNormOn (blockPair L c.1 c.2)).convex_ball 0 a).setOf_add_smul_mem (𝕜 := ℂ) X Y

/-- The complex parameters `s` with `‖X + sY‖_c < a` form an open set. -/
theorem isOpen_setOf_blockNorm_add_smul_lt (c : Fin 4 × Site m) (X Y : Form1 N (L * m))
    (a : ℝ) : IsOpen {s : ℂ | blockNorm L c (X + s • Y) < a} :=
  (isOpen_setOf_blockNorm_lt c a).preimage (continuous_const.add (continuous_id.smul
    continuous_const))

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

section Move

variable {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
  {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}

/-- **The hypothesis of `lem:unit-average-bond` is local in the configuration**: it reads `V` on
the bonds of `B^1(c)` only. -/
theorem IsNearTrivialWith.congr_config (h : IsNearTrivialWith L G V c ρ u A)
    {V' : Config N (L * m)}
    (hV : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V' σ w = V σ w) :
    IsNearTrivialWith L G V' c ρ u A where
  mem := h.mem
  apply_minus := h.apply_minus
  blockNorm_le := h.blockNorm_le
  gauge_eq σ w hw hw' := by
    rw [← h.gauge_eq σ w hw hw']
    simp only [Config.gauge, hV σ w hw hw']

/-- The hypothesis of `lem:unit-average-bond` with a radius `ρ` holds with every larger radius. -/
theorem IsNearTrivialWith.mono (h : IsNearTrivialWith L G V c ρ u A) {ρ' : ℝ} (hρ : ρ ≤ ρ') :
    IsNearTrivialWith L G V c ρ' u A :=
  { h with blockNorm_le := h.blockNorm_le.trans hρ }

/-- **A small move keeps the hypothesis of `lem:unit-average-bond`**: if `V` satisfies the
hypothesis at `c` with `u`, `A` and the radius `ρ`, and `‖B‖_c + ρ ≤ 1/6`, then `e^{iB}V`
satisfies it with the same `u`, the radius `(3/2)(‖B‖_c + ρ)` and the form
`A' = Ψ(B^u, A)`, `B^u = Ad_u B` (upstream's `psi`, `eq:product`).  Indeed
`(e^{iB}V)^u = e^{iB^u} e^{iA} = e^{iΨ(B^u, A)}` on the bonds of `B^1(c)` (`exp_I_psi`), and
`‖Ψ(B^u, A)‖ ≤ (3/2)(‖B^u‖ + ‖A‖)` (`norm_psi_le_mul`), `Ad_u` being an isometry for `u` with
values in `G`.

This is ours.  The Core says before `lem:unit-average-bond` that its statements "need of [the
configuration] only that it is, after a gauge transformation with values in `G` which is the
identity at `c_-`, a small complex field", and the proof of `lem:unit-average-bond` moves `e^{iB}V`
to `e^{iB^u} e^{iA}` by the covariance; the proof of `thm:fluctuation-coordinates`(iii) does not
apply the lemma at `e^{iB'}V^ref`.  It is used here for the charts centred at `Ψ(W, B̃)` (ledger
#294, `isRealUnitAverage_glue_fluctCoord`). -/
theorem IsNearTrivialWith.move (h : IsNearTrivialWith L G V c ρ u A) {B : Form1 N (L * m)}
    (hB : blockNorm L c B + ρ ≤ 1 / 6) :
    IsNearTrivialWith L G (moveC V B) c (3 / 2 * (blockNorm L c B + ρ)) u
      (fun σ w ↦ psi (RelativeAverage.AdF u B σ w) (A σ w)) := by
  have hs : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      ‖RelativeAverage.AdF u B σ w‖ + ‖A σ w‖ ≤ blockNorm L c B + ρ := by
    intro σ w hw hw'
    have hb : (σ, w) ∈ Form1.bondsIn (blockPair L c.1 c.2) := ⟨hw, hw'⟩
    have hAd : ‖RelativeAverage.AdF u B σ w‖ = ‖B σ w‖ :=
      RelativeAverage.norm_AdL_apply (G.unitary _ (h.mem w hw)) (B σ w)
    have hB' := Form1.norm_apply_le_supNormOn B hb
    have hA' := (Form1.norm_apply_le_supNormOn A hb).trans h.blockNorm_le
    rw [hAd]
    exact add_le_add hB' hA'
  have h0 : 0 ≤ blockNorm L c B + ρ :=
    add_nonneg (blockNorm_nonneg c B) ((blockNorm_nonneg c A).trans h.blockNorm_le)
  refine ⟨h.mem, h.apply_minus, (Form1.supNormOn_le_iff (by positivity)).2 fun b hb ↦
    (norm_psi_le_mul ((hs _ _ hb.1 hb.2).trans hB)).trans
      (mul_le_mul_of_nonneg_left (hs _ _ hb.1 hb.2) (by norm_num)), fun σ w hw hw' ↦ ?_⟩
  have hlog := ((hs σ w hw hw').trans hB).trans_lt BakerCampbellHausdorff.one_sixth_lt_log_two
  rw [← RelativeAverage.moveC_gauge, AverageHolo.moveC, h.gauge_eq σ w hw hw']
  refine Units.ext ?_
  simp only [Units.val_mul, expU_val]
  exact (exp_I_psi hlog).symm

end Move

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

/-- `r_0²/(32 L³) ≤ r_G/64`. -/
theorem unitNearRadius_le_div_64 (hr : 0 < r) (hL : 0 < L) : unitNearRadius r L ≤ r / 64 := by
  have h₁ := (unitNearRadius_le_unitRadius hr hL).trans (unitRadius_le hL)
  have h₂ : r / (64 * L) ≤ r / 64 := div_le_div_of_nonneg_left hr.le (by norm_num)
    (by linarith [(Nat.one_le_cast (α := ℝ)).2 hL])
  linarith

/-- `3 a_7 ≤ r_0²/(32 L³)`: a move by a form of norm at most `a_7` of a configuration of the
hypothesis of `lem:unit-average-bond` stays within twice its radius
(`IsNearTrivialWith.move`, `(3/2)(a_7 + r_0²/(32 L³)) ≤ r_0²/(16 L³)`). -/
theorem three_mul_unitFixedRadius_le_unitNearRadius (hL : 0 < L) :
    3 * unitFixedRadius r L ≤ unitNearRadius r L := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  unfold unitFixedRadius unitNearRadius
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 := sq_nonneg (unitRadius r L)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hL3 (mul_nonneg h0 hL0)]

/-- `2 r_0²/(32 L³) ≤ r_G`: the radius of the hypothesis of `lem:unit-average-bond` is within half
the radius `r_G` of `lem:logarithm`, so that in a real setting the forms `A` have values in `𝔤`
(`IsNearTrivialWith.valuedIn_lie`). -/
theorem two_mul_unitNearRadius_le (hr : 0 < r) (hL : 0 < L) : 2 * unitNearRadius r L ≤ r := by
  linarith [unitNearRadius_le_div_64 hr hL]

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

/-! ### The matrix under the logarithm: the bound `1/4` -/

/-- `L r_0 ≤ 1/256`. -/
theorem natCast_mul_unitRadius_le (hL : 0 < L) : (L : ℝ) * unitRadius r L ≤ 1 / 256 := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  calc (L : ℝ) * unitRadius r L ≤ L * (256 * L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hL'.le
    _ = 1 / 256 := by field_simp

/-- `L r_0²/(32 L³) ≤ 2^{-14}`, for `r_G > 0`: the radius of the hypothesis of
`lem:unit-average-bond` is within the radius `IsNearTrivialWith.goodAt_of_mem` asks of a field
near a gauge transform of the trivial field for the transports of its blocks to be means. -/
theorem natCast_mul_unitNearRadius_le (hr : 0 < r) (hL : 0 < L) :
    (L : ℝ) * unitNearRadius r L ≤ 1 / 16384 := by
  have hL' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have h0 := (unitRadius_pos hr hL).le
  have h1 := natCast_mul_unitRadius_le (r := r) hL
  have h2 := unitRadius_le_one (r := r) hL
  have hL3 : (L : ℝ) ≤ L ^ 3 := le_self_pow₀ hL' (by norm_num)
  unfold unitNearRadius
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul h1 h2 h0 (by positivity), mul_le_mul_of_nonneg_left hL3 (sq_nonneg
    (unitRadius r L))]

/-- `r_0²/(32 L³) ≤ r_0/32`. -/
theorem unitNearRadius_le_unitRadius_div_32 (hr : 0 < r) (hL : 0 < L) :
    unitNearRadius r L ≤ unitRadius r L / 32 := by
  have h0 := unitRadius_pos hr hL
  have h1 := unitRadius_le_one (r := r) hL
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 hL)
  unfold unitNearRadius
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The arithmetic of the bound `1/4`: for `0 ≤ t ≤ 1/200`, `e^{6t} - 1 ≤ 1/32`. -/
private theorem exp_six_mul_sub_one_le {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 200) :
    Real.exp (6 * t) - 1 ≤ 1 / 32 := by
  have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 6 * t)
    (by rw [abs_le]; constructor <;> linarith))).2
  nlinarith

/-- The arithmetic of the bound `1/4`: for `0 ≤ t ≤ 1/200`,
`e^{2(e^{6t} - 1)} e^t - 1 ≤ 1/9`; indeed `2(e^{6t} - 1) ≤ 1/16`, `e^{1/16} ≤ 1 + 1/16 + 1/256` and
`e^t ≤ 1 + 1/200 + 1/200²`. -/
private theorem exp_two_mul_exp_six_mul_sub_one_mul_exp_sub_one_le {t : ℝ} (ht₀ : 0 ≤ t)
    (ht : t ≤ 1 / 200) : Real.exp (2 * (Real.exp (6 * t) - 1)) * Real.exp t - 1 ≤ 1 / 9 := by
  have hexp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x ≤ 1 + x + x ^ 2 := fun x h0 h1 ↦ by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x)
      (by rw [abs_le]; constructor <;> linarith))).2
    linarith
  have h6 := exp_six_mul_sub_one_le ht₀ ht
  have h6₀ : 0 ≤ Real.exp (6 * t) - 1 := by linarith [Real.add_one_le_exp (6 * t)]
  have h1 : Real.exp (2 * (Real.exp (6 * t) - 1)) ≤ 1 + 1 / 16 + (1 / 16) ^ 2 :=
    (Real.exp_le_exp.2 (by linarith)).trans (hexp _ (by norm_num) (by norm_num))
  have h2 : Real.exp t ≤ 1 + 1 / 200 + (1 / 200) ^ 2 :=
    (Real.exp_le_exp.2 ht).trans (hexp _ (by norm_num) (by norm_num))
  have := mul_le_mul h1 h2 (Real.exp_pos t).le (by norm_num)
  linarith

variable {G : GaugeGroup N} {c : Fin 4 × Site m} {ρ : ℝ}
  {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}

/-- **The average of `(e^{iB}V)^u` is near `1`** under the hypothesis of `lem:unit-average-bond`
with `‖A‖_c ≤ ρ ≤ r_0/4` (Core, the proof of the lemma, "A bounded holomorphic function"): for
`‖B‖_c < r_0`, `(e^{iB}V)^u = e^{iB^u} V^u` (`RelativeAverage.moveC_gauge`) has values within
`e^s - 1` of `1` on the bonds of `B^1(c)`, `s = ‖B‖_c + ‖A‖_c`
(`norm_moveC_gauge_apply_sub_one_le`), with `L s ≤ 5/1024 ≤ 1/200`, so that its average at `c`
lies within `1/9` of `1` (`Config.norm_blockAverage_sub_one_le`).  The Core's hypothesis is
`ρ = r_0²/(32 L³) ≤ r_0/32`; the larger radius `r_0/4` serves the bounds in `A` of the proof of
`lem:unit-average-bond`(i). -/
theorem IsNearTrivialWith.norm_blockAverage_moveC_gauge_sub_one_le
    (h : IsNearTrivialWith L G V c ρ u A) (hL : Odd L) (hm : 2 ≤ m)
    (hρ : ρ ≤ unitRadius r L / 4) {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖(((moveC (V.gauge u) (RelativeAverage.AdF u B)).blockAverage r L c.1 c.2 : GLN) : Mat) -
      1‖ ≤ 1 / 9 := by
  set s := blockNorm L c B + blockNorm L c A
  have hs₀ : 0 ≤ s := add_nonneg (blockNorm_nonneg c B) (blockNorm_nonneg c A)
  have hLs : (L : ℝ) * s ≤ 1 / 200 := by
    have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h1 := natCast_mul_unitRadius_le (r := r) hL.pos
    have hA := h.blockNorm_le.trans hρ
    have : (L : ℝ) * s ≤ L * unitRadius r L * (5 / 4) := by
      simp only [s]
      nlinarith
    linarith
  have hLs₀ : 0 ≤ (L : ℝ) * s := mul_nonneg (Nat.cast_nonneg L) hs₀
  have e : 6 * (L : ℝ) * s = 6 * (L * s) := by ring
  have hU := fun σ w hw hw' ↦ norm_moveC_gauge_apply_sub_one_le (B := B) h.mem h.gauge_eq σ w hw hw'
  have h6 : Real.exp (6 * L * s) - 1 ≤ 1 / 2 := by
    rw [e]
    exact (exp_six_mul_sub_one_le hLs₀ hLs).trans (by norm_num)
  refine (Config.norm_blockAverage_sub_one_le (r := r) hL hm hs₀ hU h6).trans ?_
  rw [e]
  exact exp_two_mul_exp_six_mul_sub_one_mul_exp_sub_one_le hLs₀ hLs

/-- **The average of `V^u` is near `1`** under the hypothesis of `lem:unit-average-bond` with
`‖A‖_c ≤ ρ ≤ r_0/4`: the case `B = 0` of
`IsNearTrivialWith.norm_blockAverage_moveC_gauge_sub_one_le`. -/
theorem IsNearTrivialWith.norm_blockAverage_gauge_sub_one_le
    (h : IsNearTrivialWith L G V c ρ u A) (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (hρ : ρ ≤ unitRadius r L / 4) :
    ‖(((V.gauge u).blockAverage r L c.1 c.2 : GLN) : Mat) - 1‖ ≤ 1 / 9 := by
  have h0 := h.norm_blockAverage_moveC_gauge_sub_one_le hL hm hρ (B := 0)
    (by simpa [blockNorm_zero] using unitRadius_pos hr hL.pos)
  have e : RelativeAverage.AdF u (0 : Form1 N (L * m)) = 0 := by
    funext μ z
    simp [RelativeAverage.AdF, Ad]
  rwa [e, AverageHolo.moveC_zero] at h0

/-- **The matrix under the logarithm lies within `1/4` of `1`** under the hypothesis of
`lem:unit-average-bond` with `‖A‖_c ≤ ρ ≤ r_0/4`, for `‖B‖_c < r_0`.  By the covariance of the
average (`Config.blockAverage_gauge`, with `u(c_-) = 1`),
`M(e^{iB}V)(c) M(V)(c)⁻¹ = M((e^{iB}V)^u)(c) M(V^u)(c)⁻¹`, two matrices within `δ = 1/9` of `1`
(`IsNearTrivialWith.norm_blockAverage_moveC_gauge_sub_one_le`), whence the bound
`2δ/(1 - δ) = 1/4` (`Units.norm_mul_inv_sub_one_le`).  The Core's proof bounds both averages by
`0.1`, through the product formula of `lem:product`, and obtains `0.2/0.9`; it uses the bound for
the forms `A'` with `‖A'‖_c < r_0` of the function `G(A', B)` of its proof, and the radius `r_0/4`
serves the same purpose here. -/
theorem IsNearTrivialWith.norm_blockAverage_mul_inv_sub_one_le
    (h : IsNearTrivialWith L G V c ρ u A) (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (hρ : ρ ≤ unitRadius r L / 4) {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖(((moveC V B).blockAverage r L c.1 c.2 * (V.blockAverage r L c.1 c.2)⁻¹ : GLN) : Mat) -
      1‖ ≤ 1 / 4 := by
  have : NeZero m := ⟨by omega⟩
  have hmem : u (scaleSite L c.2) ∈ G.carrier := h.apply_minus ▸ G.carrier.one_mem
  have e₁ := Config.blockAverage_gauge r L (moveC V B) u c.1 c.2 hmem
  have e₂ := Config.blockAverage_gauge r L V u c.1 c.2 hmem
  rw [← RelativeAverage.moveC_gauge, h.apply_minus, one_mul] at e₁
  rw [h.apply_minus, one_mul] at e₂
  have e : (moveC V B).blockAverage r L c.1 c.2 * (V.blockAverage r L c.1 c.2)⁻¹ =
      (moveC (V.gauge u) (RelativeAverage.AdF u B)).blockAverage r L c.1 c.2 *
        ((V.gauge u).blockAverage r L c.1 c.2)⁻¹ := by
    rw [e₁, e₂]
    group
  rw [e, Units.val_mul]
  refine (Units.norm_mul_inv_sub_one_le _ _
    (h.norm_blockAverage_moveC_gauge_sub_one_le hL hm hρ hB)
    (h.norm_blockAverage_gauge_sub_one_le hr hL hm hρ) (by norm_num)).trans ?_
  norm_num

/-- `r_0²/(32 L³) < r_0/4`: the room between the radius of the hypothesis of
`lem:unit-average-bond` and that of the bound `1/4`, which the continuation of the statements on
`𝔤` to `𝔤^c` uses (`Core/UnitAverageLieC.lean`). -/
theorem unitNearRadius_lt_unitRadius_div_four (hr : 0 < r) (hL : 0 < L) :
    unitNearRadius r L < unitRadius r L / 4 :=
  (unitNearRadius_le_unitRadius_div_32 hr hL).trans_lt (by linarith [unitRadius_pos hr hL])

/-- `r_0²/(32 L³) ≤ r_0/4`: the radius of the hypothesis of `lem:unit-average-bond` is within the
radius of the bound `1/4`. -/
theorem unitNearRadius_le_unitRadius_div_four (hr : 0 < r) (hL : 0 < L) :
    unitNearRadius r L ≤ unitRadius r L / 4 :=
  (unitNearRadius_lt_unitRadius_div_four hr hL).le

/-- **`lem:unit-average-bond`(i), the matrix under the logarithm**: for `‖B‖_c < r_0` it lies
within `1/4` of `1`.  This specialises `IsNearTrivialWith.norm_blockAverage_mul_inv_sub_one_le`
(any `ρ ≤ r_0/4`) to `ρ = r_0²/(32 L³)`. -/
theorem norm_blockAverage_mul_inv_sub_one_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    {B : Form1 N (L * m)} (hB : blockNorm L c B < unitRadius r L) :
    ‖(((moveC V B).blockAverage r L c.1 c.2 * (V.blockAverage r L c.1 c.2)⁻¹ : GLN) : Mat) -
      1‖ ≤ 1 / 4 :=
  h.norm_blockAverage_mul_inv_sub_one_le hr.pos hL hm
    (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos) hB

end UnitAverageNearTrivial

end WilsonLoop

end CoreLean
